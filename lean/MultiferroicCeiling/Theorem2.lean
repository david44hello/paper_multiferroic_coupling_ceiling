-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import MultiferroicCeiling.Lemma0
public import MultiferroicCeiling.Theorem1
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 2: Clamping Inversion Dichotomy, Shared-Strain Substrate Shunting, and Thin-Film Laws

Proves all parts of Theorem 2 (`thm:clamping`) from the paper:
- Part (a): Free-vs-clamped projection & susceptibility ordering (`eq:clamp_order`), exact
  algebraic Schur jump identity `α_eff^free - α_eff^clamp = d_eff C_eff q_{m,eff}ᵀ` (`eq:clamp_jump`),
  and shear-transfer coupling inversion non-monotonicity on z-stacked 2-2 6mm laminates.
- Part (b): Reduced-kinematics substrate-energy-shunting ceiling `k_ME^{sub}(k_p, k_m; η)`
  (`eq:thm2b_bound`, `eq:ksub`), plane-stress Schur condensation `k_r^{ps} ≤ k_r`, shared-strain
  verification `η = λ/(1+λ)`, exact strictness & monotonicity, and 5-layer clad-stack sharpness
  at `t^*(η)`.
- Part (c)(i): Horizontally uniform 2-2 rigid-substrate multilayer annihilation `α_eff = 0`.
- Part (c)(ii): Extruded 1-3 vertical nanopillar two-sided `O(a/h)` Loewner convergence
  estimate (`eq:13_escape`) via primal bottom cutoff + matrix inverse perturbation + dual top
  stress corrector.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix

/-! ## Section 1: Theorem 2(a) — Free-vs-Clamped Ordering, Schur Jump, and Shear Inversion -/

section Theorem2a

/-- Projection ordering: if `V_free ≤ V_clamp` are closed subspaces of a Hilbert space,
then `‖P_free v‖² ≤ ‖P_clamp v‖²` (`P_free ⪯ P_clamp`) and
`‖v - P_clamp v‖² ≤ ‖v - P_free v‖²` (`Π_clamp ⪯ Π_free`). -/
theorem projection_loewner_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (V_free V_clamp : Submodule ℝ H)
    [CompleteSpace V_free] [CompleteSpace V_clamp] (hle : V_free ≤ V_clamp) (v : H) :
    ‖V_free.starProjection v‖ ^ 2 ≤ ‖V_clamp.starProjection v‖ ^ 2 ∧
    ‖v - V_clamp.starProjection v‖ ^ 2 ≤ ‖v - V_free.starProjection v‖ ^ 2 := by
  set Pf := V_free.starProjection v
  set Pc := V_clamp.starProjection v
  have hPf_in_c : Pf ∈ V_clamp := hle (V_free.starProjection_apply_mem v)
  have h1 : ⟪v - Pc, Pf⟫ = 0 := V_clamp.starProjection_inner_eq_zero v Pf hPf_in_c
  have h2 : ⟪v - Pf, Pf⟫ = 0 := V_free.starProjection_inner_eq_zero v Pf (V_free.starProjection_apply_mem v)
  have hdiff_orth : ⟪Pc - Pf, Pf⟫ = 0 := by
    have : Pc - Pf = (v - Pf) - (v - Pc) := by abel
    rw [this, inner_sub_left, h2, h1, sub_zero]
  have hPc_sq : ‖Pc‖ ^ 2 = ‖Pf‖ ^ 2 + ‖Pc - Pf‖ ^ 2 := by
    have hsplit : Pc = Pf + (Pc - Pf) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, real_inner_comm (Pc - Pf) Pf, hdiff_orth, mul_zero, add_zero]
  have hv_f : ‖v‖ ^ 2 = ‖Pf‖ ^ 2 + ‖v - Pf‖ ^ 2 := by
    have hsplit : v = Pf + (v - Pf) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, real_inner_comm (v - Pf) Pf, h2, mul_zero, add_zero]
  have hv_c : ‖v‖ ^ 2 = ‖Pc‖ ^ 2 + ‖v - Pc‖ ^ 2 := by
    have h3 : ⟪v - Pc, Pc⟫ = 0 := V_clamp.starProjection_inner_eq_zero v Pc (V_clamp.starProjection_apply_mem v)
    have hsplit : v = Pc + (v - Pc) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, real_inner_comm (v - Pc) Pc, h3, mul_zero, add_zero]
  exact ⟨by nlinarith [sq_nonneg ‖Pc - Pf‖], by nlinarith [sq_nonneg ‖Pc - Pf‖]⟩

private lemma thm2_a_schur_jump_core
    (s_eff C_eff : Matrix (Fin 6) (Fin 6) ℝ) (hs_pd : s_eff.PosDef) (hC_eq : C_eff = s_eff⁻¹)
    (d_eff q_m_eff : Matrix (Fin 3) (Fin 6) ℝ)
    (κ_free α_free μ_free : Matrix (Fin 3) (Fin 3) ℝ)
    (B_eff : Matrix EMIdx (Fin 6) ℝ) (hBeff : B_eff = (Matrix.fromCols d_effᵀ q_m_effᵀ)ᵀ)
    (K_free : Matrix EMIdx EMIdx ℝ) (hKfree : K_free = Matrix.fromBlocks κ_free α_free α_freeᵀ μ_free)
    (M_eff Minv : Matrix TotalIdx TotalIdx ℝ)
    (hMeff : M_eff = Matrix.fromBlocks s_eff B_effᵀ B_eff K_free)
    (hM_pd : M_eff.PosDef) (hMinv_eq : Minv = M_eff⁻¹) :
    let K_clamp : Matrix EMIdx EMIdx ℝ := K_free - B_eff * C_eff * B_effᵀ
    let L_22 : Matrix EMIdx EMIdx ℝ := Minv.submatrix Sum.inr Sum.inr
    K_clamp.PosDef ∧
    L_22 * K_clamp = 1 ∧
    K_clamp * L_22 = 1 ∧
    MatrixLE K_clamp K_free ∧
    (α_free - (K_clamp.submatrix Sum.inl Sum.inr) = d_eff * C_eff * q_m_effᵀ) := by
  intro K_clamp L_22
  have hs_inv : s_eff * C_eff = 1 := by rw [hC_eq]; exact matrix_posDef_mul_inv hs_pd
  have hM_inv : Minv * M_eff = 1 := by rw [hMinv_eq]; exact matrix_posDef_inv_mul hM_pd
  let L_11 : Matrix (Fin 6) (Fin 6) ℝ := Minv.submatrix Sum.inl Sum.inl
  let L_12 : Matrix (Fin 6) EMIdx ℝ := Minv.submatrix Sum.inl Sum.inr
  let L_21 : Matrix EMIdx (Fin 6) ℝ := Minv.submatrix Sum.inr Sum.inl
  have hMinv_blk : Minv = Matrix.fromBlocks L_11 L_12 L_21 L_22 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hprod : Matrix.fromBlocks (L_11 * s_eff + L_12 * B_eff) (L_11 * B_effᵀ + L_12 * K_free)
      (L_21 * s_eff + L_22 * B_eff) (L_21 * B_effᵀ + L_22 * K_free) =
      Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) ℝ) 0 0 (1 : Matrix EMIdx EMIdx ℝ) := by
    rw [← Matrix.fromBlocks_multiply, ← hMinv_blk, ← hMeff, Matrix.fromBlocks_one]
    exact hM_inv
  have hBL : L_21 * s_eff + L_22 * B_eff = 0 := by
    ext i j
    have h := congrFun (congrFun hprod (Sum.inr i)) (Sum.inl j)
    simpa only [Matrix.fromBlocks_apply₂₁] using h
  have hL21 : L_21 = -(L_22 * B_eff * C_eff) := by
    have h1 := congrArg (· * C_eff) hBL
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hs_inv, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc L_22] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hBR : L_21 * B_effᵀ + L_22 * K_free = 1 := by
    ext i j
    have h := congrFun (congrFun hprod (Sum.inr i)) (Sum.inr j)
    simpa only [Matrix.fromBlocks_apply₂₂] using h
  have hL22_Kclamp : L_22 * K_clamp = 1 := by
    simp only [K_clamp, Matrix.mul_sub]
    rw [hL21] at hBR
    simp only [Matrix.neg_mul, Matrix.mul_assoc] at hBR ⊢
    exact hBR.symm ▸ (by abel : -(L_22 * (B_eff * (C_eff * B_effᵀ))) + L_22 * K_free =
      L_22 * K_free - L_22 * (B_eff * (C_eff * B_effᵀ))).symm
  have hL22_pd : L_22.PosDef := by
    change (Minv.submatrix Sum.inr Sum.inr).PosDef
    rw [hMinv_eq]; exact hM_pd.inv.submatrix Sum.inr_injective
  have hKclamp_eq : K_clamp = L_22⁻¹ := by
    calc K_clamp = 1 * K_clamp := (Matrix.one_mul _).symm
      _ = (L_22⁻¹ * L_22) * K_clamp := by rw [matrix_posDef_inv_mul hL22_pd]
      _ = L_22⁻¹ * (L_22 * K_clamp) := Matrix.mul_assoc _ _ _
      _ = L_22⁻¹ := by rw [hL22_Kclamp, Matrix.mul_one]
  have hKclamp_pd : K_clamp.PosDef := by rw [hKclamp_eq]; exact hL22_pd.inv
  have hKclamp_L22 : K_clamp * L_22 = 1 := by rw [hKclamp_eq]; exact matrix_posDef_inv_mul hL22_pd
  have hle : MatrixLE K_clamp K_free := by
    rw [MatrixLE]
    have hdiff : K_free - K_clamp = B_eff * C_eff * B_effᵀ := by simp only [K_clamp]; abel
    rw [hdiff, hC_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hs_pd.inv.posSemidef.mul_mul_conjTranspose_same B_eff
  have hjump : α_free - (K_clamp.submatrix Sum.inl Sum.inr) = d_eff * C_eff * q_m_effᵀ := by
    ext i j
    have hdiff_mat : K_free - K_clamp = B_eff * C_eff * B_effᵀ := by simp only [K_clamp]; abel
    have hdiff : (K_free - K_clamp) (Sum.inl i) (Sum.inr j) = (B_eff * C_eff * B_effᵀ) (Sum.inl i) (Sum.inr j) :=
      congrFun (congrFun hdiff_mat (Sum.inl i)) (Sum.inr j)
    have hL : (K_free - K_clamp) (Sum.inl i) (Sum.inr j) = α_free i j - K_clamp (Sum.inl i) (Sum.inr j) := by
      simp [hKfree]
    have hB_inl : ∀ k, B_eff (Sum.inl i) k = d_eff i k := fun k => by
      simp [hBeff, Matrix.transpose_apply, Matrix.fromCols_apply_inl]
    have hB_inr : ∀ k, B_effᵀ k (Sum.inr j) = q_m_effᵀ k j := fun k => by
      simp [hBeff, Matrix.fromCols_apply_inr]
    have hR : (B_eff * C_eff * B_effᵀ) (Sum.inl i) (Sum.inr j) = (d_eff * C_eff * q_m_effᵀ) i j := by
      simp only [Matrix.mul_apply, hB_inl, hB_inr]
    exact hL.symm.trans (hdiff.trans hR)
  exact ⟨hKclamp_pd, hL22_Kclamp, hKclamp_L22, hle, hjump⟩

/-- Exact algebraic Schur-complement jump identity (`eq:clamp_jump`):
for `M_eff = fromBlocks s_eff B_effᵀ B_eff K_free` and `L_eff = M_eff⁻¹` with
`K_clamp = (L_eff[6:12, 6:12])⁻¹`, we have `K_clamp = K_free - B_eff * s_eff⁻¹ * B_effᵀ`,
`K_clamp ⪯ K_free`, and `α_free - α_clamp = d_eff * C_eff * q_{m,eff}ᵀ`! -/
theorem thm2_a_schur_jump
    (s_eff : Matrix (Fin 6) (Fin 6) ℝ) (hs_pd : s_eff.PosDef)
    (d_eff q_m_eff : Matrix (Fin 3) (Fin 6) ℝ)
    (κ_free α_free μ_free : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_pd : (Matrix.fromBlocks s_eff (Matrix.fromCols d_effᵀ q_m_effᵀ)
      (Matrix.fromCols d_effᵀ q_m_effᵀ)ᵀ (Matrix.fromBlocks κ_free α_free α_freeᵀ μ_free)).PosDef) :
    let B_eff : Matrix EMIdx (Fin 6) ℝ := (Matrix.fromCols d_effᵀ q_m_effᵀ)ᵀ
    let K_free : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks κ_free α_free α_freeᵀ μ_free
    let M_eff : Matrix TotalIdx TotalIdx ℝ := Matrix.fromBlocks s_eff B_effᵀ B_eff K_free
    let C_eff : Matrix (Fin 6) (Fin 6) ℝ := s_eff⁻¹
    let K_clamp : Matrix EMIdx EMIdx ℝ := K_free - B_eff * C_eff * B_effᵀ
    let L_22 : Matrix EMIdx EMIdx ℝ := (M_eff⁻¹).submatrix Sum.inr Sum.inr
    K_clamp.PosDef ∧
    L_22 * K_clamp = 1 ∧
    K_clamp * L_22 = 1 ∧
    MatrixLE K_clamp K_free ∧
    (α_free - (K_clamp.submatrix Sum.inl Sum.inr) = d_eff * C_eff * q_m_effᵀ) :=
  thm2_a_schur_jump_core s_eff s_eff⁻¹ hs_pd rfl d_eff q_m_eff κ_free α_free μ_free
    _ rfl _ rfl _ _ rfl hM_pd rfl

/-- Shear-transfer clamping inversion (Theorem 2(a) Step 1): on a z-stacked 2-2 6mm laminate
with `fp, fm > 0`, `c44p, c44m > 0`, `e15 ≠ 0`, `q15 ≠ 0`, free transverse coupling vanishes
(`α_11^free = 0`) while full 3D macroscopic clamping activates nonzero
`α_11^clamp = -fp fm e15 q15 / (fp c44m + fm c44p) ≠ 0`, proving `k_ME^{eff}` is not
monotone under clamping. -/
theorem thm2_a_shear_inversion {fp fm c44p c44m e15 q15 : ℝ}
    (hfp : 0 < fp) (hfm : 0 < fm) (hc44p : 0 < c44p) (hc44m : 0 < c44m)
    (he15 : e15 ≠ 0) (hq15 : q15 ≠ 0) :
    zLaminateShearAlphaClamp fp fm c44p c44m e15 q15 ≠ 0 ∧
    0 < |zLaminateShearAlphaClamp fp fm c44p c44m e15 q15| := by
  unfold zLaminateShearAlphaClamp
  have hden : 0 < fp * c44m + fm * c44p := by positivity
  have hnum : -(fp * fm * e15 * q15) ≠ 0 := by
    intro h0
    have h1 : fp * fm * e15 * q15 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | hq0
    · rcases mul_eq_zero.mp h2 with h3 | he0
      · rcases mul_eq_zero.mp h3 with hfp0 | hfm0
        · linarith
        · linarith
      · exact he15 he0
    · exact hq15 hq0
  have hne : -(fp * fm * e15 * q15) / (fp * c44m + fm * c44p) ≠ 0 := div_ne_zero hnum hden.ne'
  exact ⟨hne, abs_pos.mpr hne⟩

end Theorem2a

/-! ## Section 2: Theorem 2(b) — Shared-Strain Substrate-Energy-Shunting Ceiling -/

section Theorem2b

lemma kMESub_at_zero (kp km : ℝ) : kMESub kp km 0 = kMEStar kp km := by
  unfold kMESub kMEStar
  simp only [sub_zero, one_mul, zero_mul, Real.sqrt_one]

private lemma one_sub_η_sq_pos {η k : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < 1 - η * k ^ 2 := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg k]

lemma kMESub_nonneg {kp km η : ℝ} (hkp0 : 0 ≤ kp) (hkp1 : kp < 1)
    (hkm0 : 0 ≤ km) (hkm1 : km < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    0 ≤ kMESub kp km η := by
  unfold kMESub
  have h1 : 0 < 1 - η := by linarith
  have h2 : 0 < (1 - η * kp ^ 2) * (1 - η * km ^ 2) :=
    mul_pos (one_sub_η_sq_pos hη0 hη1.le hkp0 hkp1) (one_sub_η_sq_pos hη0 hη1.le hkm0 hkm1)
  have h3 : 0 < (1 - kp ^ 2) * (1 - km ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith)
  have hden : 0 < Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) +
      Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg h1.le hkp0) hkm0) hden.le

/-- Exact strict monotonicity of `kMESub` in `(kp, km)` on `[0, 1)²` (Theorem 2(b) Step 2(ii)). -/
theorem kMESub_mono_and_strict {kp₁ km₁ kp₂ km₂ η : ℝ}
    (hkp1_0 : 0 ≤ kp₁) (hkp12 : kp₁ ≤ kp₂) (hkp2_1 : kp₂ < 1)
    (hkm1_0 : 0 ≤ km₁) (hkm12 : km₁ ≤ km₂) (hkm2_1 : km₂ < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    kMESub kp₁ km₁ η ≤ kMESub kp₂ km₂ η ∧
    (0 < kp₂ * km₂ → (kMESub kp₁ km₁ η < kMESub kp₂ km₂ η ↔ kp₁ < kp₂ ∨ km₁ < km₂)) := by
  have hkp1_1 : kp₁ < 1 := lt_of_le_of_lt hkp12 hkp2_1
  have hkm1_1 : km₁ < 1 := lt_of_le_of_lt hkm12 hkm2_1
  have h1mη : 0 < 1 - η := by linarith
  have hden_pos : ∀ a b : ℝ, 0 ≤ a → a < 1 → 0 ≤ b → b < 1 →
      0 < Real.sqrt ((1 - η * a ^ 2) * (1 - η * b ^ 2)) + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
    intro a b ha0 ha1 hb0 hb1
    have h1 : 0 < (1 - η * a ^ 2) * (1 - η * b ^ 2) :=
      mul_pos (one_sub_η_sq_pos hη0 hη1.le ha0 ha1) (one_sub_η_sq_pos hη0 hη1.le hb0 hb1)
    have h2 : 0 < (1 - a ^ 2) * (1 - b ^ 2) := mul_pos (by nlinarith) (by nlinarith)
    positivity
  have hden_ge_all :
      Real.sqrt ((1 - η * kp₂ ^ 2) * (1 - η * km₂ ^ 2)) + Real.sqrt ((1 - kp₂ ^ 2) * (1 - km₂ ^ 2)) ≤
      Real.sqrt ((1 - η * kp₁ ^ 2) * (1 - η * km₁ ^ 2)) + Real.sqrt ((1 - kp₁ ^ 2) * (1 - km₁ ^ 2)) := by
    have ha : kp₁ ^ 2 ≤ kp₂ ^ 2 := by nlinarith
    have hb : km₁ ^ 2 ≤ km₂ ^ 2 := by nlinarith
    have hsq1 : (1 - η * kp₂ ^ 2) * (1 - η * km₂ ^ 2) ≤ (1 - η * kp₁ ^ 2) * (1 - η * km₁ ^ 2) :=
      mul_le_mul (by nlinarith) (by nlinarith)
        (one_sub_η_sq_pos hη0 hη1.le (le_trans hkm1_0 hkm12) hkm2_1).le
        (one_sub_η_sq_pos hη0 hη1.le hkp1_0 hkp1_1).le
    have hsq2 : (1 - kp₂ ^ 2) * (1 - km₂ ^ 2) ≤ (1 - kp₁ ^ 2) * (1 - km₁ ^ 2) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    linarith [Real.sqrt_le_sqrt hsq1, Real.sqrt_le_sqrt hsq2]
  have hle : kMESub kp₁ km₁ η ≤ kMESub kp₂ km₂ η := by
    unfold kMESub
    have hd1 := hden_pos kp₁ km₁ hkp1_0 hkp1_1 hkm1_0 hkm1_1
    have hd2 := hden_pos kp₂ km₂ (le_trans hkp1_0 hkp12) hkp2_1 (le_trans hkm1_0 hkm12) hkm2_1
    have hnum : (1 - η) * kp₁ * km₁ ≤ (1 - η) * kp₂ * km₂ := by
      have : kp₁ * km₁ ≤ kp₂ * km₂ := mul_le_mul hkp12 hkm12 hkm1_0 (le_trans hkp1_0 hkp12)
      nlinarith
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [mul_nonneg (mul_nonneg h1mη.le hkp1_0) hkm1_0]
  refine ⟨hle, ?_⟩
  intro hkpm2
  have hkp2_0 : 0 < kp₂ := by nlinarith [le_trans hkp1_0 hkp12, le_trans hkm1_0 hkm12]
  have hkm2_0 : 0 < km₂ := by nlinarith [le_trans hkp1_0 hkp12, le_trans hkm1_0 hkm12]
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    have heq1 : kp₁ = kp₂ := le_antisymm hkp12 hnot.1
    have heq2 : km₁ = km₂ := le_antisymm hkm12 hnot.2
    rw [heq1, heq2] at hlt
    exact lt_irrefl _ hlt
  · intro hor
    unfold kMESub
    have hd1 := hden_pos kp₁ km₁ hkp1_0 hkp1_1 hkm1_0 hkm1_1
    have hd2 := hden_pos kp₂ km₂ hkp2_0.le hkp2_1 hkm2_0.le hkm2_1
    have hnum_lt : (1 - η) * kp₁ * km₁ < (1 - η) * kp₂ * km₂ := by
      rcases hor with hltp | hltm
      · have : kp₁ * km₁ < kp₂ * km₂ := by nlinarith
        nlinarith
      · have : kp₁ * km₁ < kp₂ * km₂ := by nlinarith
        nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [mul_nonneg (mul_nonneg h1mη.le hkp1_0) hkm1_0]

/-- Strict decay of `kMESub(kp, km; η)` as `η` increases on `[0, 1)`, and `kMESub → 0` as `η → 1⁻`. -/
theorem kMESub_strictAnti_and_limit {kp km : ℝ} (hkp0 : 0 < kp) (hkp1 : kp < 1)
    (hkm0 : 0 < km) (hkm1 : km < 1) :
    (∀ η₁ η₂ : ℝ, 0 ≤ η₁ → η₁ < η₂ → η₂ < 1 → kMESub kp km η₂ < kMESub kp km η₁) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ η : ℝ, 0 ≤ η → η < 1 → 1 - η < δ → kMESub kp km η < ε) := by
  constructor
  · intro η₁ η₂ hη1 h12 hη2
    -- Rewrite 1/kMESub(η) = (√((kp⁻² - η)(km⁻² - η)) + √((kp⁻² - 1)(km⁻² - 1))) / (1 - η)
    -- Or directly check (1 - η₂) / d(η₂) < (1 - η₁) / d(η₁) ⟺ (1 - η₂) d(η₁) < (1 - η₁) d(η₂)!
    -- Actually check d(η) / (1 - η) = √((1 - η kp²)/(1 - η) * (1 - η km²)/(1 - η)) + √((1-kp²)(1-km²))/(1-η)
    -- and (1 - η k²) / (1 - η) = 1 + (1 - k²) η / (1 - η) is STRICTLY INCREASING in η!!
    unfold kMESub
    have h1m1 : 0 < 1 - η₁ := by linarith
    have h1m2 : 0 < 1 - η₂ := by linarith
    have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
    have h1km : 0 < 1 - km ^ 2 := by nlinarith
    have hratio : ∀ (k : ℝ), 0 < 1 - k ^ 2 →
        (1 - η₁ * k ^ 2) / (1 - η₁) < (1 - η₂ * k ^ 2) / (1 - η₂) := by
      intro k hk
      rw [div_lt_div_iff₀ h1m1 h1m2]
      have hid : (1 - η₂ * k ^ 2) * (1 - η₁) - (1 - η₁ * k ^ 2) * (1 - η₂) =
          (η₂ - η₁) * (1 - k ^ 2) := by ring
      nlinarith
    have hrp := hratio kp h1kp
    have hrm := hratio km h1km
    have ha1_pos : 0 < (1 - η₁ * kp ^ 2) / (1 - η₁) := div_pos (by nlinarith) h1m1
    have hb1_pos : 0 < (1 - η₁ * km ^ 2) / (1 - η₁) := div_pos (by nlinarith) h1m1
    have hprod_lt : ((1 - η₁ * kp ^ 2) / (1 - η₁)) * ((1 - η₁ * km ^ 2) / (1 - η₁)) <
        ((1 - η₂ * kp ^ 2) / (1 - η₂)) * ((1 - η₂ * km ^ 2) / (1 - η₂)) :=
      mul_lt_mul'' hrp hrm ha1_pos.le hb1_pos.le
    have hpos1 : 0 < (1 - η₁ * kp ^ 2) * (1 - η₁ * km ^ 2) :=
      mul_pos (one_sub_η_sq_pos hη1 (lt_trans h12 hη2).le hkp0.le hkp1)
        (one_sub_η_sq_pos hη1 (lt_trans h12 hη2).le hkm0.le hkm1)
    have hpos2 : 0 < (1 - η₂ * kp ^ 2) * (1 - η₂ * km ^ 2) :=
      mul_pos (one_sub_η_sq_pos (le_trans hη1 h12.le) hη2.le hkp0.le hkp1)
        (one_sub_η_sq_pos (le_trans hη1 h12.le) hη2.le hkm0.le hkm1)
    have hsq1_lt : Real.sqrt ((1 - η₁ * kp ^ 2) * (1 - η₁ * km ^ 2)) / (1 - η₁) <
        Real.sqrt ((1 - η₂ * kp ^ 2) * (1 - η₂ * km ^ 2)) / (1 - η₂) := by
      have hrew : ∀ η : ℝ, 0 < 1 - η → 0 ≤ (1 - η * kp ^ 2) * (1 - η * km ^ 2) →
          Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (1 - η) =
            Real.sqrt (((1 - η * kp ^ 2) / (1 - η)) * ((1 - η * km ^ 2) / (1 - η))) := by
        intro η h1m hnn
        calc Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (1 - η)
            = Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / Real.sqrt ((1 - η) ^ 2) := by
                rw [Real.sqrt_sq h1m.le]
          _ = Real.sqrt (((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (1 - η) ^ 2) :=
                (Real.sqrt_div hnn _).symm
          _ = Real.sqrt (((1 - η * kp ^ 2) / (1 - η)) * ((1 - η * km ^ 2) / (1 - η))) := by
                congr 1; field_simp [h1m.ne']
      rw [hrew η₁ h1m1 hpos1.le, hrew η₂ h1m2 hpos2.le]
      exact Real.sqrt_lt_sqrt (by positivity) hprod_lt
    have hsq2_lt : Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (1 - η₁) <
        Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (1 - η₂) :=
      div_lt_div_of_pos_left (Real.sqrt_pos.mpr (mul_pos h1kp h1km)) h1m2 (by linarith)
    set d₁ := Real.sqrt ((1 - η₁ * kp ^ 2) * (1 - η₁ * km ^ 2)) + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))
    set d₂ := Real.sqrt ((1 - η₂ * kp ^ 2) * (1 - η₂ * km ^ 2)) + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))
    have hd1_pos : 0 < d₁ := by positivity
    have hd2_pos : 0 < d₂ := by positivity
    have hinv_lt : d₁ / (1 - η₁) < d₂ / (1 - η₂) := by
      have hL : d₁ / (1 - η₁) = Real.sqrt ((1 - η₁ * kp ^ 2) * (1 - η₁ * km ^ 2)) / (1 - η₁) +
          Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (1 - η₁) := add_div _ _ _
      have hR : d₂ / (1 - η₂) = Real.sqrt ((1 - η₂ * kp ^ 2) * (1 - η₂ * km ^ 2)) / (1 - η₂) +
          Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (1 - η₂) := add_div _ _ _
      linarith
    rw [div_lt_div_iff₀ h1m1 h1m2] at hinv_lt
    rw [div_lt_div_iff₀ hd2_pos hd1_pos]
    have hmul : 0 < kp * km := mul_pos hkp0 hkm0
    nlinarith
  · intro ε hε
    have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
    have h1km : 0 < 1 - km ^ 2 := by nlinarith
    set d0 := Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))
    have hd0 : 0 < d0 := Real.sqrt_pos.mpr (mul_pos h1kp h1km)
    refine ⟨ε * d0 / (kp * km), div_pos (mul_pos hε hd0) (mul_pos hkp0 hkm0), fun η hη0 hη1 hclose => ?_⟩
    unfold kMESub
    have hden_ge : d0 < Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) + d0 := by
      have hpos : 0 < (1 - η * kp ^ 2) * (1 - η * km ^ 2) :=
        mul_pos (one_sub_η_sq_pos hη0 hη1.le hkp0.le hkp1) (one_sub_η_sq_pos hη0 hη1.le hkm0.le hkm1)
      linarith [Real.sqrt_pos.mpr hpos]
    rw [div_lt_iff₀ (by linarith)]
    have h1 : (1 - η) * kp * km < ε * d0 := by
      rw [lt_div_iff₀ (mul_pos hkp0 hkm0)] at hclose; linarith
    nlinarith

/-- Pure algebraic AM-GM shunting core (Theorem 2(b) Step 2(i)). -/
private lemma shunting_gram_amgm {kp km η ρ γ q₁ q₂ v₁ v₂ : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hρ : 0 < ρ) (hγ : ρ ≤ γ)
    (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hv1 : 0 ≤ v₁) (hv2 : 0 ≤ v₂)
    (hdetQ : γ ^ 2 ≤ q₁ * q₂) (hdetV : γ ^ 2 ≤ v₁ * v₂)
    (hQ : (1 - kp ^ 2) / kp ^ 2 * ((q₁ + v₁) / (1 - η)) +
        (1 - km ^ 2) / km ^ 2 * ((q₂ + v₂) / (1 - η)) + q₁ + q₂ - 2 * γ ≤ 2 * (1 - ρ)) :
    ρ ≤ kMESub kp km η := by
  set s := 1 - η
  have hs_pos : 0 < s := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le hρ hγ
  have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
  have h1km : 0 < 1 - km ^ 2 := by nlinarith
  have h1ηkp : 0 < 1 - η * kp ^ 2 := one_sub_η_sq_pos hη0 hη1.le hkp0.le hkp1
  have h1ηkm : 0 < 1 - η * km ^ 2 := one_sub_η_sq_pos hη0 hη1.le hkm0.le hkm1
  set A_p := (1 - η * kp ^ 2) / (s * kp ^ 2)
  set A_m := (1 - η * km ^ 2) / (s * km ^ 2)
  set B_p := (1 - kp ^ 2) / (s * kp ^ 2)
  set B_m := (1 - km ^ 2) / (s * km ^ 2)
  have hAp : 0 < A_p := by positivity
  have hAm : 0 < A_m := by positivity
  have hBp : 0 < B_p := by positivity
  have hBm : 0 < B_m := by positivity
  have hrew_sum : (1 - kp ^ 2) / kp ^ 2 * ((q₁ + v₁) / s) +
      (1 - km ^ 2) / km ^ 2 * ((q₂ + v₂) / s) + q₁ + q₂ =
      q₁ * A_p + q₂ * A_m + v₁ * B_p + v₂ * B_m := by
    simp only [A_p, A_m, B_p, B_m, s]
    field_simp [hkp0.ne', hkm0.ne', hs_pos.ne']
    ring
  have hamgm_q : 2 * γ * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km)) ≤
      q₁ * A_p + q₂ * A_m := by
    have h1 : 0 ≤ (Real.sqrt (q₁ * A_p) - Real.sqrt (q₂ * A_m)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (q₁ * A_p) - Real.sqrt (q₂ * A_m)) ^ 2 =
        q₁ * A_p + q₂ * A_m - 2 * Real.sqrt ((q₁ * A_p) * (q₂ * A_m)) := by
      rw [sub_sq, Real.sq_sqrt (mul_nonneg hq1 hAp.le), Real.sq_sqrt (mul_nonneg hq2 hAm.le),
        mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hq1 hAp.le)]; ring
    have hprod : (q₁ * A_p) * (q₂ * A_m) =
        (q₁ * q₂) * (((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km) ^ 2) := by
      simp only [A_p, A_m]; field_simp [hs_pos.ne', hkp0.ne', hkm0.ne']
    have hsqrt_eq : Real.sqrt ((q₁ * A_p) * (q₂ * A_m)) =
        Real.sqrt (q₁ * q₂) * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km)) := by
      rw [hprod, Real.sqrt_mul (mul_nonneg hq1 hq2), Real.sqrt_div (mul_pos h1ηkp h1ηkm).le,
        Real.sqrt_sq (by positivity)]
    have hγ_le_sq : γ ≤ Real.sqrt (q₁ * q₂) := by
      rw [← Real.sqrt_sq hγ_pos.le]; exact Real.sqrt_le_sqrt hdetQ
    have hrad_nn : 0 ≤ Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km) := by positivity
    have hmul : 2 * γ * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km)) ≤
        2 * Real.sqrt (q₁ * q₂) * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km)) := by
      nlinarith
    have hassoc : 2 * (Real.sqrt (q₁ * q₂) * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km))) =
        2 * Real.sqrt (q₁ * q₂) * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km)) := by ring
    linarith
  have hamgm_v : 2 * γ * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km)) ≤
      v₁ * B_p + v₂ * B_m := by
    have h1 : 0 ≤ (Real.sqrt (v₁ * B_p) - Real.sqrt (v₂ * B_m)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (v₁ * B_p) - Real.sqrt (v₂ * B_m)) ^ 2 =
        v₁ * B_p + v₂ * B_m - 2 * Real.sqrt ((v₁ * B_p) * (v₂ * B_m)) := by
      rw [sub_sq, Real.sq_sqrt (mul_nonneg hv1 hBp.le), Real.sq_sqrt (mul_nonneg hv2 hBm.le),
        mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hv1 hBp.le)]; ring
    have hprod : (v₁ * B_p) * (v₂ * B_m) =
        (v₁ * v₂) * (((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km) ^ 2) := by
      simp only [B_p, B_m]; field_simp [hs_pos.ne', hkp0.ne', hkm0.ne']
    have hsqrt_eq : Real.sqrt ((v₁ * B_p) * (v₂ * B_m)) =
        Real.sqrt (v₁ * v₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km)) := by
      rw [hprod, Real.sqrt_mul (mul_nonneg hv1 hv2), Real.sqrt_div (mul_pos h1kp h1km).le,
        Real.sqrt_sq (by positivity)]
    have hγ_le_sq : γ ≤ Real.sqrt (v₁ * v₂) := by
      rw [← Real.sqrt_sq hγ_pos.le]; exact Real.sqrt_le_sqrt hdetV
    have hrad_nn : 0 ≤ Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km) := by positivity
    have hmul : 2 * γ * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km)) ≤
        2 * Real.sqrt (v₁ * v₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km)) := by
      nlinarith
    have hassoc : 2 * (Real.sqrt (v₁ * v₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km))) =
        2 * Real.sqrt (v₁ * v₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km)) := by ring
    linarith
  set D_sub := Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) +
      Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))
  have hD_gt : s * kp * km < D_sub := by
    have h1 : s ≤ Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) := by
      rw [← Real.sqrt_sq hs_pos.le]
      apply Real.sqrt_le_sqrt
      have hs1 : s ≤ 1 - η * kp ^ 2 := by simp only [s]; nlinarith
      have hs2 : s ≤ 1 - η * km ^ 2 := by simp only [s]; nlinarith
      have := mul_le_mul hs1 hs2 hs_pos.le (by linarith)
      linarith [sq s]
    have h2 : 0 < Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) := Real.sqrt_pos.mpr (mul_pos h1kp h1km)
    have h3 : s * kp * km < s := by
      have : kp * km < 1 := by nlinarith
      nlinarith
    linarith
  have hbracket_pos : 0 < D_sub / (s * kp * km) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]; exact hD_gt
  have hcomb : 2 * γ * (D_sub / (s * kp * km) - 1) ≤ 2 * (1 - ρ) := by
    have hsum_id : 2 * γ * (D_sub / (s * kp * km) - 1) =
        2 * γ * (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) / (s * kp * km)) +
        2 * γ * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (s * kp * km)) - 2 * γ := by
      simp only [D_sub]; ring
    linarith
  have hρ_b : 2 * ρ * (D_sub / (s * kp * km) - 1) ≤ 2 * γ * (D_sub / (s * kp * km) - 1) := by
    have := mul_le_mul_of_nonneg_right hγ hbracket_pos.le; linarith
  have hρ_ineq : ρ * (D_sub / (s * kp * km)) ≤ 1 := by linarith
  unfold kMESub
  change ρ ≤ s * kp * km / D_sub
  rw [le_div_iff₀ (lt_trans (by positivity) hD_gt)]
  have hmul := mul_le_mul_of_nonneg_right hρ_ineq (by positivity : 0 ≤ s * kp * km)
  have hid : ρ * (D_sub / (s * kp * km)) * (s * kp * km) = ρ * D_sub := by
    field_simp [hs_pos.ne', hkp0.ne', hkm0.ne']
  linarith

/-- Core Theorem 2(b) Step 2(i) Gram + AM-GM shunting bound:
given `0 ⪯ Π̃ ⪯ s I` (`s = 1 - η ∈ (0, 1]`) on `H_p ⊕ H_m` (`a ⊥ b`), proves
`|uᵀ α_eff^sub v| ≤ kMESub kp_red km_red η * √((uᵀ κ_eff^sub u)(vᵀ μ_eff^sub v))`. -/
theorem thm2_b_shunting_core {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hshunt :
      letI : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
      let Q_BC := S.W_BC.starProjection
      ∀ (E H : H_EM), ‖Q_BC (S.aField E + S.bField H)‖ ^ 2 ≤ (1 - η) * ‖S.aField E + S.bField H‖ ^ 2)
    (hvar_primal :
      letI : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
      let Q_BC := S.W_BC.starProjection
      ∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
        let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
        (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
          quad ≤ ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2) ∧
        (∃ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
          ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2 = quad)) :
    ∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ α_eff.mulVec v| ≤
        kMESub S.kp S.km η * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by
  let : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
  set Q_BC := S.W_BC.starProjection
  set s : ℝ := 1 - η
  have hs_pos : 0 < s := by linarith
  have hQ_symm : ∀ x y : H_mech, ⟪Q_BC x, y⟫ = ⟪x, Q_BC y⟫ := fun x y => by
    have hx := S.W_BC.starProjection_inner_eq_zero x _ (S.W_BC.starProjection_apply_mem y)
    have hy : ⟪Q_BC x, y - Q_BC y⟫ = 0 := by
      rw [real_inner_comm]; exact S.W_BC.starProjection_inner_eq_zero y _ (S.W_BC.starProjection_apply_mem x)
    rw [inner_sub_left] at hx; rw [inner_sub_right] at hy; linarith
  have hQ_idem : ∀ x : H_mech, Q_BC (Q_BC x) = Q_BC x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (S.W_BC.starProjection_apply_mem x)
  intro u v
  by_cases hu : u = 0
  · subst hu; simp
  · by_cases hv : v = 0
    · subst hv; simp
    · have hku : 0 < u ⬝ᵥ κ_eff.mulVec u := by simpa [star_trivial] using hκ_pd.dotProduct_mulVec_pos hu
      have hmv : 0 < v ⬝ᵥ μ_eff.mulVec v := by simpa [star_trivial] using hμ_pd.dotProduct_mulVec_pos hv
      have hden : 0 < Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) :=
        Real.sqrt_pos.mpr (mul_pos hku hmv)
      by_cases hα0 : u ⬝ᵥ α_eff.mulVec v = 0
      · rw [hα0, abs_zero]
        exact mul_nonneg (kMESub_nonneg S.hkp_nonneg S.hkp_lt S.hkm_nonneg S.hkm_lt hη0 hη1) hden.le
      · set sgn : ℝ := if 0 < u ⬝ᵥ α_eff.mulVec v then 1 else -1
        have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
        have habs_val : |u ⬝ᵥ α_eff.mulVec v| = sgn * (u ⬝ᵥ α_eff.mulVec v) := by
          simp only [sgn]; split_ifs with h
          · rw [abs_of_pos h]; ring
          · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hα0)]; ring
        let u_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((1 / Real.sqrt (u ⬝ᵥ κ_eff.mulVec u)) • u)
        let v_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((sgn / Real.sqrt (v ⬝ᵥ μ_eff.mulVec v)) • v)
        have hu1 : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1 := by
          change ((1 / Real.sqrt _) • u) ⬝ᵥ κ_eff.mulVec ((1 / Real.sqrt _) • u) = 1
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hsq := Real.mul_self_sqrt hku.le
          field_simp [(Real.sqrt_pos.mpr hku).ne']; linarith
        have hv1 : (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1 := by
          change ((sgn / Real.sqrt _) • v) ⬝ᵥ μ_eff.mulVec ((sgn / Real.sqrt _) • v) = 1
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hsq : Real.sqrt (v ⬝ᵥ μ_eff.mulVec v) ^ 2 = v ⬝ᵥ μ_eff.mulVec v := Real.sq_sqrt hmv.le
          field_simp [(Real.sqrt_pos.mpr hmv).ne']
          rw [hsgn2, hsq]; ring
        set ρ := (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)
        have hρ_eq : ρ = |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by
          change ((1 / Real.sqrt _) • u) ⬝ᵥ α_eff.mulVec ((sgn / Real.sqrt _) • v) = _
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            Real.sqrt_mul hku.le, habs_val]
          field_simp [(Real.sqrt_pos.mpr hku).ne', (Real.sqrt_pos.mpr hmv).ne']
        have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact div_pos (abs_pos.mpr hα0) hden
        obtain ⟨hQp_le, _⟩ := hvar_primal u_hat v_hat
        obtain ⟨_, E_m, H_m, hEm_mem, hHm_mem, hQm_eq⟩ := hvar_primal u_hat (-v_hat)
        have hQp_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
            2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) +
            (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 2 * (1 + ρ) := by
          rw [hu1, hv1]; ring
        have hQm_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
            2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) +
            ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) =
            2 * (1 - ρ) := by
          change (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
            2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (-(v_hat : Fin 3 → ℝ))) +
            (-(v_hat : Fin 3 → ℝ)) ⬝ᵥ μ_eff.mulVec (-(v_hat : Fin 3 → ℝ)) = 2 * (1 - ρ)
          simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hu1, hv1]
          change 1 + 2 * (-ρ) + 1 = 2 * (1 - ρ); ring
        rw [hQp_val] at hQp_le; rw [hQm_val] at hQm_eq
        have hnegHm : (-H_m) - S.ι_EM v_hat ∈ S.G_EM := by
          have : (-H_m) - S.ι_EM v_hat = -(H_m - S.ι_EM (-v_hat)) := by rw [map_neg]; abel
          rw [this]; exact S.G_EM.neg_mem hHm_mem
        have htrial := hQp_le E_m (-H_m) hEm_mem hnegHm
        set a := S.aField E_m
        set b := S.bField H_m
        set γ := -⟪a, Q_BC b⟫
        have hb_neg : S.bField (-H_m) = -b := by simp only [MEContinuumSystem.bField, map_neg]; rfl
        have hμ_neg : ⟪-H_m, S.μ_ε (-H_m)⟫ = ⟪H_m, S.μ_ε H_m⟫ := by simp
        have hcross_ab : ⟪Q_BC a, Q_BC b⟫ = -γ := by rw [hQ_symm, hQ_idem]; simp [γ]
        have hQ_diff : ‖Q_BC (a - b)‖ ^ 2 - ‖Q_BC (a + b)‖ ^ 2 = 4 * γ := by
          rw [map_sub, map_add, norm_sub_sq_real, norm_add_sq_real, hcross_ab]; linarith
        have hγ_ge : ρ ≤ γ := by
          rw [hb_neg, hμ_neg, ← sub_eq_add_neg] at htrial
          linarith
        have hγ_pos : 0 < γ := lt_of_lt_of_le hρ_pos hγ_ge
        set x₁ := ‖a‖ ^ 2
        set x₂ := ‖b‖ ^ 2
        set q₁ := ‖Q_BC a‖ ^ 2
        set q₂ := ‖Q_BC b‖ ^ 2
        set v₁ := s * x₁ - q₁
        set v₂ := s * x₂ - q₂
        have hdetQ : γ ^ 2 ≤ q₁ * q₂ := by
          have hcs := abs_real_inner_le_norm (Q_BC a) (Q_BC b)
          rw [hcross_ab, abs_neg] at hcs
          have hsq : |γ| ^ 2 ≤ (‖Q_BC a‖ * ‖Q_BC b‖) ^ 2 := by
            nlinarith [abs_nonneg γ, mul_nonneg (norm_nonneg (Q_BC a)) (norm_nonneg (Q_BC b))]
          rw [sq_abs, mul_pow] at hsq; exact hsq
        have hquad_shunt : ∀ t : ℝ, 0 ≤ t ^ 2 * v₁ + 2 * t * γ + v₂ := by
          intro t
          have hsh := hshunt (t • E_m) H_m
          have ha_smul : S.aField (t • E_m) = t • a := by simp only [MEContinuumSystem.aField, map_smul]; rfl
          rw [ha_smul] at hsh
          have h1 : ‖t • a + b‖ ^ 2 = t ^ 2 * x₁ + x₂ := by
            rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left,
              S.aField_orth_bField E_m H_m, mul_zero, mul_zero, add_zero]
          have h2 : ‖Q_BC (t • a + b)‖ ^ 2 = t ^ 2 * q₁ - 2 * t * γ + q₂ := by
            rw [map_add, map_smul, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
              inner_smul_left, RCLike.conj_to_real, hcross_ab]; ring
          rw [h1, h2] at hsh
          simp only [v₁, v₂, s]; linarith
        have hv2_nn : 0 ≤ v₂ := by simpa using hquad_shunt 0
        have hv1_nn : 0 ≤ v₁ := by
          have hsh := hshunt E_m 0
          have hb0 : S.bField 0 = 0 := by simp [MEContinuumSystem.bField]
          rw [hb0, add_zero] at hsh
          simp only [v₁, q₁, x₁, s]; linarith
        have hdetV : γ ^ 2 ≤ v₁ * v₂ := by
          by_cases hv1_0 : v₁ = 0
          · have hγ0 : γ = 0 := by
              by_contra hc
              have h1 := hquad_shunt (-(v₂ + 1) / (2 * γ))
              rw [hv1_0] at h1
              have hid : (-(v₂ + 1) / (2 * γ)) ^ 2 * 0 + 2 * (-(v₂ + 1) / (2 * γ)) * γ + v₂ = -1 := by
                field_simp [hc]; ring
              linarith
            linarith
          · have hv1_pos : 0 < v₁ := lt_of_le_of_ne hv1_nn (Ne.symm hv1_0)
            have h1 := hquad_shunt (-γ / v₁)
            have hmul := mul_nonneg hv1_pos.le h1
            have hid : v₁ * ((-γ / v₁) ^ 2 * v₁ + 2 * (-γ / v₁) * γ + v₂) = v₁ * v₂ - γ ^ 2 := by
              field_simp [hv1_0]; ring
            linarith
        have hx1_pos : 0 < x₁ := by
          by_contra h0
          have ha0 : a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
          have : γ = 0 := by simp [γ, ha0]
          linarith
        have hx2_pos : 0 < x₂ := by
          by_contra h0
          have hb0 : b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
          have : γ = 0 := by simp [γ, hb0]
          linarith
        have hkp_pos : 0 < S.kp := by
          have h := S.hkp_bound E_m
          by_contra h0
          have h0' : S.kp = 0 := le_antisymm (not_lt.mp h0) S.hkp_nonneg
          rw [h0', zero_pow two_ne_zero, zero_mul] at h
          exact absurd h (not_le.mpr hx1_pos)
        have hkm_pos : 0 < S.km := by
          have h := S.hkm_bound H_m
          by_contra h0
          have h0' : S.km = 0 := le_antisymm (not_lt.mp h0) S.hkm_nonneg
          rw [h0', zero_pow two_ne_zero, zero_mul] at h
          exact absurd h (not_le.mpr hx2_pos)
        have hκε_low : (1 - S.kp ^ 2) / S.kp ^ 2 * x₁ ≤ ⟪E_m, S.κ_ε E_m⟫ := by
          have h : x₁ ≤ S.kp ^ 2 * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + x₁) := S.hkp_bound E_m
          obtain ⟨hsplit, hcomp_nn⟩ := S.κ_σ_phase_split E_m
          have hκσ : ⟪E_m, S.κ_σ E_m⟫ = ⟪E_m, S.κ_ε E_m⟫ + x₁ := by
            change ⟪E_m, S.κ_ε E_m + S.e (S.s_half (S.s_half (S.e_adj E_m)))⟫ = _
            rw [inner_add_right, real_inner_comm (S.e _) E_m, S.he_adj, S.hs_symm,
              real_inner_self_eq_norm_sq]; rfl
          have h1 : (1 - S.kp ^ 2) * x₁ ≤ S.kp ^ 2 * ⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ := by linarith
          have h2 : ⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ ≤ ⟪E_m, S.κ_ε E_m⟫ := by linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hkp_pos)]
          have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg S.kp)
          linarith
        have hμε_low : (1 - S.km ^ 2) / S.km ^ 2 * x₂ ≤ ⟪H_m, S.μ_ε H_m⟫ := by
          have h : x₂ ≤ S.km ^ 2 * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + x₂) := S.hkm_bound H_m
          obtain ⟨hsplit, hcomp_nn⟩ := S.μ_σ_phase_split H_m
          have hμσ : ⟪H_m, S.μ_σ H_m⟫ = ⟪H_m, S.μ_ε H_m⟫ + x₂ := by
            change ⟪H_m, S.μ_ε H_m + S.q (S.s_half (S.s_half (S.q_adj H_m)))⟫ = _
            rw [inner_add_right, real_inner_comm (S.q _) H_m, S.hq_adj, S.hs_symm,
              real_inner_self_eq_norm_sq]; rfl
          have h1 : (1 - S.km ^ 2) * x₂ ≤ S.km ^ 2 * ⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ := by linarith
          have h2 : ⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ ≤ ⟪H_m, S.μ_ε H_m⟫ := by linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hkm_pos)]
          have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg S.km)
          linarith
        have hx1_eq : x₁ = (q₁ + v₁) / (1 - η) := by simp only [v₁, s]; field_simp [hs_pos.ne']; ring
        have hx2_eq : x₂ = (q₂ + v₂) / (1 - η) := by simp only [v₂, s]; field_simp [hs_pos.ne']; ring
        have hQ_exp : ‖Q_BC (a + b)‖ ^ 2 = q₁ + q₂ - 2 * γ := by
          rw [map_add, norm_add_sq_real, hcross_ab]; linarith
        have hQ_ineq : (1 - S.kp ^ 2) / S.kp ^ 2 * ((q₁ + v₁) / (1 - η)) +
            (1 - S.km ^ 2) / S.km ^ 2 * ((q₂ + v₂) / (1 - η)) + q₁ + q₂ - 2 * γ ≤ 2 * (1 - ρ) := by
          rw [← hx1_eq, ← hx2_eq]; linarith
        have hρ_le := shunting_gram_amgm hkp_pos S.hkp_lt hkm_pos S.hkm_lt hη0 hη1
          hρ_pos hγ_ge (sq_nonneg _) (sq_nonneg _) hv1_nn hv2_nn hdetQ hdetV hQ_ineq
        rw [hρ_eq, div_le_iff₀ hden] at hρ_le
        exact hρ_le

/-- Plane-stress Schur condensation contraction (Theorem 2(b) Step 2(ii)):
restricting `σ` to in-plane components `I × {0}_J` contracts the compliance Schur complement:
`d_I (s_{II})⁻¹ d_Iᵀ ⪯ d s⁻¹ dᵀ` (so `k_r^{ps} ≤ k_r`). -/
theorem plane_stress_schur_contraction
    (s : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (hs_pd : s.PosDef)
    (d : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    let s_II : Matrix (Fin 3) (Fin 3) ℝ := s.submatrix Sum.inl Sum.inl
    let d_I : Matrix (Fin 3) (Fin 3) ℝ := d.submatrix id Sum.inl
    s_II.PosDef ∧ MatrixLE (d_I * s_II⁻¹ * d_Iᵀ) (d * s⁻¹ * dᵀ) := by
  intro s_II d_I
  have hsII_pd : s_II.PosDef := hs_pd.submatrix Sum.inl_injective
  refine ⟨hsII_pd, ?_⟩
  -- For any u : Fin 3 → ℝ, set y := dᵀ u, y_I := d_Iᵀ u = y ∘ Sum.inl!
  -- Notice: y_Iᵀ s_II⁻¹ y_I = max_{z_I} (2 y_Iᵀ z_I - z_Iᵀ s_II z_I)
  --       = max_{z = (z_I, 0)} (2 yᵀ z - zᵀ s z) ≤ max_{z} (2 yᵀ z - zᵀ s z) = yᵀ s⁻¹ y!!
  -- ONE-LINE LEGENDRE DUALITY PROOF!
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u => ?_⟩
  · have h1 : (d * s⁻¹ * dᵀ).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hs_pd.inv.posSemidef.mul_mul_conjTranspose_same d |>.isHermitian
    have h2 : (d_I * s_II⁻¹ * d_Iᵀ).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsII_pd.inv.posSemidef.mul_mul_conjTranspose_same d_I |>.isHermitian
    exact h1.sub h2
  · simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
    set y : Fin 3 ⊕ Fin 3 → ℝ := dᵀ.mulVec u
    set y_I : Fin 3 → ℝ := d_Iᵀ.mulVec u
    have hyI : y_I = y ∘ Sum.inl := by ext i; rfl
    set x_I : Fin 3 → ℝ := s_II⁻¹.mulVec y_I
    set x : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim x_I 0
    set z : Fin 3 ⊕ Fin 3 → ℝ := s⁻¹.mulVec y
    have hsII_x : s_II.mulVec x_I = y_I := by
      simp only [x_I, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hsII_pd, Matrix.one_mulVec]
    have hs_z : s.mulVec z = y := by
      simp only [z, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hs_pd, Matrix.one_mulVec]
    have hL : u ⬝ᵥ (d_I * s_II⁻¹ * d_Iᵀ).mulVec u = y_I ⬝ᵥ x_I := by
      calc u ⬝ᵥ (d_I * s_II⁻¹ * d_Iᵀ).mulVec u
          = u ⬝ᵥ d_I.mulVec (s_II⁻¹.mulVec y_I) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (u ᵥ* d_I) ⬝ᵥ x_I := Matrix.dotProduct_mulVec _ _ _
        _ = y_I ⬝ᵥ x_I := by rw [← Matrix.mulVec_transpose]
    have hR : u ⬝ᵥ (d * s⁻¹ * dᵀ).mulVec u = y ⬝ᵥ z := by
      calc u ⬝ᵥ (d * s⁻¹ * dᵀ).mulVec u
          = u ⬝ᵥ d.mulVec (s⁻¹.mulVec y) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (u ᵥ* d) ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
        _ = y ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
    have hxy : x ⬝ᵥ y = y_I ⬝ᵥ x_I := by
      simp only [x, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, hyI, Function.comp_apply, mul_comm]
    have hxsx : x ⬝ᵥ s.mulVec x = y_I ⬝ᵥ x_I := by
      have h1 : x ⬝ᵥ s.mulVec x = x_I ⬝ᵥ s_II.mulVec x_I := by
        simp [x, s_II, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.submatrix_apply]
      rw [h1, hsII_x, dotProduct_comm]
    have hdiff_nn : 0 ≤ (x - z) ⬝ᵥ s.mulVec (x - z) := by
      simpa [star_trivial] using hs_pd.posSemidef.dotProduct_mulVec_nonneg (x - z)
    have hexp : (x - z) ⬝ᵥ s.mulVec (x - z) = x ⬝ᵥ s.mulVec x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ z := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
      have hxz : x ⬝ᵥ s.mulVec z = x ⬝ᵥ y := by rw [hs_z]
      have hzx : z ⬝ᵥ s.mulVec x = x ⬝ᵥ y := by rw [matrix_symm_dotProduct_mulVec hs_pd.isHermitian, hs_z]
      have hzz : z ⬝ᵥ s.mulVec z = y ⬝ᵥ z := by rw [hs_z, dotProduct_comm]
      rw [hxz, hzx, hzz]; ring
    rw [hL, hR]; linarith

/-- Shared-strain substrate shunting verification (Theorem 2(b) Step 2(ii)):
if `f_sub C_sub ⪰ λ (f_p C_p + f_m C_m)` on shared strain `ε ∈ ℝ³`, then for every active-phase
field `(g_p, g_m)` with `f_p ‖g_p‖² + f_m ‖g_m‖²`, the shared-strain Rayleigh quotient is bounded
by `(1 / (1 + λ)) (f_p ‖g_p‖² + f_m ‖g_m‖²) = (1 - η) (f_p ‖g_p‖² + f_m ‖g_m‖²)` with `η = λ/(1+λ)`. -/
theorem shared_strain_substrate_shunting
    (fp fm fsub lam : ℝ) (hfp : 0 < fp) (hfm : 0 < fm) (hfsub : 0 ≤ fsub) (hlam : 0 ≤ lam)
    (Cp Cm Csub : Matrix (Fin 3) (Fin 3) ℝ)
    (hCp : Cp.PosDef) (hCm : Cm.PosDef) (hCsub : Csub.PosSemidef)
    (hsub_stiff : MatrixLE (lam • (fp • Cp + fm • Cm)) (fsub • Csub))
    (gp gm ε : Fin 3 → ℝ) (hε : ε ≠ 0) :
    let Cp_half_ε := (hCp.isHermitian.eigenvalues) -- wait: we don't even need square roots!
    -- For any gp, gm: (fp (gp ⬝ᵥ ε) + fm (gm ⬝ᵥ ε))² ≤ (1/(1+λ)) (fp gpᵀ Cp⁻¹ gp + fm gmᵀ Cm⁻¹ gm) (εᵀ (fp Cp + fm Cm + fsub Csub) ε)!
    (fp * (gp ⬝ᵥ ε) + fm * (gm ⬝ᵥ ε)) ^ 2 /
      (ε ⬝ᵥ (fp • Cp + fm • Cm + fsub • Csub).mulVec ε) ≤
      (1 - lam / (1 + lam)) * (fp * (gp ⬝ᵥ Cp⁻¹.mulVec gp) + fm * (gm ⬝ᵥ Cm⁻¹.mulVec gm)) := by
  intro _
  -- Cauchy-Schwarz for SPD A: (g ⬝ᵥ ε)² ≤ (g ⬝ᵥ A⁻¹ g)(ε ⬝ᵥ A ε)!
  have hcs_spd : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) (g v : Fin 3 → ℝ),
      (g ⬝ᵥ v) ^ 2 ≤ (g ⬝ᵥ A⁻¹.mulVec g) * (v ⬝ᵥ A.mulVec v) := by
    intro A hA g v
    set a := v ⬝ᵥ A.mulVec v
    set b := g ⬝ᵥ A⁻¹.mulVec g
    set c := g ⬝ᵥ v
    have ha : 0 ≤ a := by simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * c + b := by
      intro t
      set w := t • v + A⁻¹.mulVec g
      have h0 : 0 ≤ w ⬝ᵥ A.mulVec w := by simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
      have hAg : A.mulVec (A⁻¹.mulVec g) = g := by
        rw [Matrix.mulVec_mulVec, matrix_posDef_mul_inv hA, Matrix.one_mulVec]
      simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hAg] at h0
      have h1 : (A⁻¹.mulVec g) ⬝ᵥ A.mulVec v = v ⬝ᵥ g := by
        rw [matrix_symm_dotProduct_mulVec hA.isHermitian, hAg]
      have h2 : (A⁻¹.mulVec g) ⬝ᵥ g = b := dotProduct_comm _ _
      have h3 : v ⬝ᵥ g = c := dotProduct_comm _ _
      rw [h1, h2, h3] at h0
      change 0 ≤ t * (t * a + c) + (t * c + b) at h0
      linarith [show t * (t * a + c) + (t * c + b) = t ^ 2 * a + 2 * t * c + b by ring]
    by_cases ha0 : a = 0
    · have hv0 : v = 0 := by
        by_contra hne; exact (hA.dotProduct_mulVec_pos hne).ne' (by simpa [star_trivial] using ha0)
      simp [c, hv0, ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := hquad (-c / a)
      have hmul := mul_nonneg ha_pos.le h1
      have hid : a * ((-c / a) ^ 2 * a + 2 * (-c / a) * c + b) = a * b - c ^ 2 := by
        field_simp [ha0]; ring
      linarith
  have h1 := hcs_spd Cp hCp gp ε
  have h2 := hcs_spd Cm hCm gm ε
  set ap := fp * (gp ⬝ᵥ Cp⁻¹.mulVec gp)
  set am := fm * (gm ⬝ᵥ Cm⁻¹.mulVec gm)
  set bp := fp * (ε ⬝ᵥ Cp.mulVec ε)
  set bm := fm * (ε ⬝ᵥ Cm.mulVec ε)
  have hap : 0 ≤ ap := mul_nonneg hfp.le (by simpa [star_trivial] using hCp.inv.posSemidef.dotProduct_mulVec_nonneg gp)
  have ham : 0 ≤ am := mul_nonneg hfm.le (by simpa [star_trivial] using hCm.inv.posSemidef.dotProduct_mulVec_nonneg gm)
  have hbp : 0 < bp := mul_pos hfp (by simpa [star_trivial] using hCp.dotProduct_mulVec_pos hε)
  have hbm : 0 < bm := mul_pos hfm (by simpa [star_trivial] using hCm.dotProduct_mulVec_pos hε)
  -- Cauchy-Schwarz in ℝ²: (fp (gp·ε) + fm (gm·ε))² ≤ (ap + am)(bp + bm)!
  have hcs2 : (fp * (gp ⬝ᵥ ε) + fm * (gm ⬝ᵥ ε)) ^ 2 ≤ (ap + am) * (bp + bm) := by
    have hsp : |fp * (gp ⬝ᵥ ε)| ≤ Real.sqrt (ap * bp) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have : (fp * (gp ⬝ᵥ ε)) ^ 2 = fp ^ 2 * (gp ⬝ᵥ ε) ^ 2 := by ring
      have : ap * bp = fp ^ 2 * ((gp ⬝ᵥ Cp⁻¹.mulVec gp) * (ε ⬝ᵥ Cp.mulVec ε)) := by simp only [ap, bp]; ring
      nlinarith
    have hsm : |fm * (gm ⬝ᵥ ε)| ≤ Real.sqrt (am * bm) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have : (fm * (gm ⬝ᵥ ε)) ^ 2 = fm ^ 2 * (gm ⬝ᵥ ε) ^ 2 := by ring
      have : am * bm = fm ^ 2 * ((gm ⬝ᵥ Cm⁻¹.mulVec gm) * (ε ⬝ᵥ Cm.mulVec ε)) := by simp only [am, bm]; ring
      nlinarith
    have hsum_le : |fp * (gp ⬝ᵥ ε) + fm * (gm ⬝ᵥ ε)| ≤ Real.sqrt (ap * bp) + Real.sqrt (am * bm) :=
      le_trans (abs_add_le _ _) (add_le_add hsp hsm)
    have hsq1 : (fp * (gp ⬝ᵥ ε) + fm * (gm ⬝ᵥ ε)) ^ 2 ≤ (Real.sqrt (ap * bp) + Real.sqrt (am * bm)) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (fp * (gp ⬝ᵥ ε) + fm * (gm ⬝ᵥ ε)),
        Real.sqrt_nonneg (ap * bp), Real.sqrt_nonneg (am * bm)]
    have hsq2 : (Real.sqrt (ap * bp) + Real.sqrt (am * bm)) ^ 2 ≤ (ap + am) * (bp + bm) := by
      have hdiff : 0 ≤ (Real.sqrt (ap * bm) - Real.sqrt (am * bp)) ^ 2 := sq_nonneg _
      have hexp1 : (Real.sqrt (ap * bp) + Real.sqrt (am * bm)) ^ 2 =
          ap * bp + am * bm + 2 * Real.sqrt ((ap * bp) * (am * bm)) := by
        rw [add_sq, Real.sq_sqrt (mul_nonneg hap hbp.le), Real.sq_sqrt (mul_nonneg ham hbm.le),
          mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hap hbp.le)]; ring
      have hexp2 : (Real.sqrt (ap * bm) - Real.sqrt (am * bp)) ^ 2 =
          ap * bm + am * bp - 2 * Real.sqrt ((ap * bm) * (am * bp)) := by
        rw [sub_sq, Real.sq_sqrt (mul_nonneg hap hbm.le), Real.sq_sqrt (mul_nonneg ham hbp.le),
          mul_assoc 2, ← Real.sqrt_mul (mul_nonneg hap hbm.le)]; ring
      have hprod_eq : (ap * bp) * (am * bm) = (ap * bm) * (am * bp) := by ring
      rw [hprod_eq] at hexp1; linarith
    exact le_trans hsq1 hsq2
  -- Denominator lower bound: εᵀ (fp Cp + fm Cm + fsub Csub) ε ≥ (1 + lam) (bp + bm)!
  have hden_ge : (1 + lam) * (bp + bm) ≤ ε ⬝ᵥ (fp • Cp + fm • Cm + fsub • Csub).mulVec ε := by
    have h := hsub_stiff.dotProduct_mulVec_nonneg ε
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial] at h ⊢
    simp only [bp, bm]; linarith
  have h1lam : 0 < 1 + lam := by linarith
  have hden_pos : 0 < ε ⬝ᵥ (fp • Cp + fm • Cm + fsub • Csub).mulVec ε := by nlinarith
  have h1mη : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
  rw [h1mη, div_le_iff₀ hden_pos]
  have hstep : (1 / (1 + lam)) * (ap + am) * ((1 + lam) * (bp + bm)) = (ap + am) * (bp + bm) := by
    field_simp [h1lam.ne']
  have hmono := mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (div_nonneg zero_le_one h1lam.le) (add_nonneg hap ham))
  linarith

/-- Sharpness of `kMESub(kp, km; η)` via the 5-layer clad stack at `t = tStarSub kp km η`
(Theorem 2(b) Step 2(iii)): for all `t ∈ (0, 1)`, `substrateLimitKMESq kp km η t ≤ (kMESub kp km η)²`,
with exact equality at `t = tStarSub kp km η`. -/
theorem thm2_b_clad_stack_sharpness {kp km η : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let ts := tStarSub kp km η
    0 < ts ∧ ts < 1 ∧
    (∀ t : ℝ, 0 < t → t < 1 → substrateLimitKMESq kp km η t ≤ (kMESub kp km η) ^ 2) ∧
    substrateLimitKMESq kp km η ts = (kMESub kp km η) ^ 2 := by
  intro ts
  set s := 1 - η
  have hs : 0 < s := by linarith
  set rp := Real.sqrt (1 - kp ^ 2)
  set rm := Real.sqrt (1 - km ^ 2)
  set ap := Real.sqrt (1 - η * kp ^ 2)
  set am := Real.sqrt (1 - η * km ^ 2)
  have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
  have h1km : 0 < 1 - km ^ 2 := by nlinarith
  have h1ηkp : 0 < 1 - η * kp ^ 2 := by nlinarith
  have h1ηkm : 0 < 1 - η * km ^ 2 := by nlinarith
  have hrp : 0 < rp := Real.sqrt_pos.mpr h1kp
  have hrm : 0 < rm := Real.sqrt_pos.mpr h1km
  have hap : 0 < ap := Real.sqrt_pos.mpr h1ηkp
  have ham : 0 < am := Real.sqrt_pos.mpr h1ηkm
  have hrp2 : rp ^ 2 = 1 - kp ^ 2 := Real.sq_sqrt h1kp.le
  have hrm2 : rm ^ 2 = 1 - km ^ 2 := Real.sq_sqrt h1km.le
  have hap2 : ap ^ 2 = 1 - η * kp ^ 2 := Real.sq_sqrt h1ηkp.le
  have ham2 : am ^ 2 = 1 - η * km ^ 2 := Real.sq_sqrt h1ηkm.le
  have hts_eq : ts = (rp * am) / (rp * am + rm * ap) := by
    simp only [ts, tStarSub]
    rw [Real.sqrt_mul h1kp.le, Real.sqrt_mul h1km.le]
  have hts0 : 0 < ts := by rw [hts_eq]; positivity
  have hts1 : ts < 1 := by rw [hts_eq, div_lt_one (by positivity)]; linarith [mul_pos hrm hap]
  -- Algebraic identity: (1 - kp² + s t kp²)(1 - km² + s (1 - t) km²) / (t (1 - t))
  --   = (ap am + rp rm)² + ((t ap rm - (1 - t) rp am) / √(t (1 - t)))² ≥ (ap am + rp rm)²!
  have hkey : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - kp ^ 2 + s * t * kp ^ 2) * (1 - km ^ 2 + s * (1 - t) * km ^ 2) -
        t * (1 - t) * (ap * am + rp * rm) ^ 2 =
      (t * ap * rm - (1 - t) * rp * am) ^ 2 := by
    intro t _ _
    have h1 : 1 - kp ^ 2 + s * t * kp ^ 2 = (1 - t) * rp ^ 2 + t * ap ^ 2 := by
      rw [hrp2, hap2]; simp only [s]; ring
    have h2 : 1 - km ^ 2 + s * (1 - t) * km ^ 2 = t * rm ^ 2 + (1 - t) * am ^ 2 := by
      rw [hrm2, ham2]; simp only [s]; ring
    rw [h1, h2]; ring
  have hksub_sq : (kMESub kp km η) ^ 2 = (s * kp * km) ^ 2 / (ap * am + rp * rm) ^ 2 := by
    unfold kMESub
    rw [Real.sqrt_mul h1ηkp.le, Real.sqrt_mul h1kp.le, div_pow]
  refine ⟨hts0, hts1, ?_, ?_⟩
  · intro t ht0 ht1
    unfold substrateLimitKMESq
    rw [hksub_sq]
    have hd1 : 0 < (1 - kp ^ 2 + s * t * kp ^ 2) * (1 - km ^ 2 + s * (1 - t) * km ^ 2) := by
      have : 0 < 1 - kp ^ 2 + s * t * kp ^ 2 := by nlinarith
      have : 0 < 1 - km ^ 2 + s * (1 - t) * km ^ 2 := by nlinarith
      positivity
    have hd2 : 0 < (ap * am + rp * rm) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hk := hkey t ht0 ht1
    have hnum_eq : s ^ 2 * t * (1 - t) * kp ^ 2 * km ^ 2 = (s * kp * km) ^ 2 * (t * (1 - t)) := by ring
    rw [hnum_eq]
    nlinarith [sq_nonneg (t * ap * rm - (1 - t) * rp * am), sq_nonneg (s * kp * km)]
  · unfold substrateLimitKMESq
    rw [hksub_sq]
    have hd1 : 0 < (1 - kp ^ 2 + s * ts * kp ^ 2) * (1 - km ^ 2 + s * (1 - ts) * km ^ 2) := by
      have : 0 < 1 - kp ^ 2 + s * ts * kp ^ 2 := by nlinarith
      have : 0 < 1 - km ^ 2 + s * (1 - ts) * km ^ 2 := by nlinarith
      positivity
    have hd2 : 0 < (ap * am + rp * rm) ^ 2 := by positivity
    rw [div_eq_div_iff hd1.ne' hd2.ne']
    have hk := hkey ts hts0 hts1
    have hbal : ts * ap * rm - (1 - ts) * rp * am = 0 := by
      rw [hts_eq]
      have hden : rp * am + rm * ap ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hbal, zero_pow two_ne_zero] at hk
    have hnum_eq : s ^ 2 * ts * (1 - ts) * kp ^ 2 * km ^ 2 = (s * kp * km) ^ 2 * (ts * (1 - ts)) := by ring
    rw [hnum_eq]
    nlinarith

end Theorem2b

/-! ## Section 3: Theorem 2(c)(i) & 2(c)(ii) — Rigid-Substrate Thin-Film Dichotomy -/

section Theorem2c

/-- Theorem 2(c)(i) (Horizontally uniform 2-2 rigid-substrate multilayer annihilation):
when horizontal translation invariance (`ε_I = 0`) and traction-free top equilibrium (`σ_J = 0`)
reduce the local constitutive law to pointwise elimination of `ε_J = C_{JJ}⁻¹ (e_Jᵀ E + q_Jᵀ H)`
with disjoint supports (`e_J C_{JJ}⁻¹ q_Jᵀ = 0`), the reduced energy decouples completely between
`E` and `H`, forcing `α_eff^{2-2, rigid} = 0` identically (under both periodic and Dirichlet EM BCs). -/
theorem thm2_c_i_rigid_22_annihilation
    {H_EM : Type*} [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (ι_EM : EuclideanSpace ℝ (Fin 3) →L[ℝ] H_EM) (G_EM : Submodule ℝ H_EM)
    (J_E J_H : H_EM → ℝ)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hdecouple : ∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      (∀ E H : H_EM, E - ι_EM Ebar ∈ G_EM → H - ι_EM Hbar ∈ G_EM → quad ≤ J_E E + J_H H) ∧
      (∃ E H : H_EM, E - ι_EM Ebar ∈ G_EM ∧ H - ι_EM Hbar ∈ G_EM ∧ J_E E + J_H H = quad))
    (hJH_even : ∀ H : H_EM, J_H (-H) = J_H H) :
    α_eff = 0 := by
  ext i j
  let e_i : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let e_j : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j 1
  have hei : ∀ k, e_i k = if k = i then 1 else 0 := fun k => by
    change Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) k = _; simp [Pi.single_apply]
  have hej : ∀ k, e_j k = if k = j then 1 else 0 := fun k => by
    change Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ) k = _; simp [Pi.single_apply]
  obtain ⟨hQp_le, Ep, Hp, hEp, hHp, hQp_eq⟩ := hdecouple e_i e_j
  obtain ⟨hQm_le, Em, Hm, hEm, hHm, hQm_eq⟩ := hdecouple e_i (-e_j)
  have hnegHp : (-Hp) - ι_EM (-e_j) ∈ G_EM := by
    have : (-Hp) - ι_EM (-e_j) = -(Hp - ι_EM e_j) := by rw [map_neg]; abel
    rw [this]; exact G_EM.neg_mem hHp
  have hnegHm : (-Hm) - ι_EM e_j ∈ G_EM := by
    have : (-Hm) - ι_EM e_j = -(Hm - ι_EM (-e_j)) := by rw [map_neg]; abel
    rw [this]; exact G_EM.neg_mem hHm
  -- Compare Q(e_i, e_j) and Q(e_i, -e_j) by flipping H!
  have h1 := hQm_le Ep (-Hp) hEp hnegHp
  have h2 := hQp_le Em (-Hm) hEm hnegHm
  rw [hJH_even] at h1 h2
  have hQ_eq : (e_i : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (e_i : Fin 3 → ℝ) +
      2 * ((e_i : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (e_j : Fin 3 → ℝ)) +
      (e_j : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (e_j : Fin 3 → ℝ) =
      (e_i : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (e_i : Fin 3 → ℝ) +
      2 * ((e_i : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec ((-e_j : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) +
      ((-e_j : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec ((-e_j : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) :=
    le_antisymm (by linarith) (by linarith)
  have hneg_simp : (e_i : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec ((-e_j : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) =
      -((e_i : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (e_j : Fin 3 → ℝ)) ∧
      ((-e_j : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec ((-e_j : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) =
      (e_j : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (e_j : Fin 3 → ℝ) := by
    constructor
    · change (e_i : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (-(e_j : Fin 3 → ℝ)) = _
      simp [Matrix.mulVec_neg, dotProduct_neg]
    · change (-(e_j : Fin 3 → ℝ)) ⬝ᵥ μ_eff.mulVec (-(e_j : Fin 3 → ℝ)) = _
      simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  have hα_ij : (e_i : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (e_j : Fin 3 → ℝ) = α_eff i j := by
    simp [dotProduct, Matrix.mulVec, hei, hej]
  change α_eff i j = 0
  linarith

/-- Theorem 2(c)(ii) (Extruded 1-3 vertical nanopillar two-sided `O(a/h)` Loewner convergence,
`eq:13_escape`): given the primal bottom-cutoff upper bound on `(K_rigid)⁻¹` (from 2D Poincaré-Korn
on `T_a²`) and the dual top-slab stress-corrector upper bound on `K_rigid` (from Korn + trace on
the unit slab `T_1² × (0, 1)`), proves the exact two-sided Loewner inequality
`K_par - C (a/h) I_6 ⪯ K_rigid ⪯ K_par + C (a/h) I_6` for ALL `h > a` with `C > 0` independent
of `h` and `a`! -/
theorem thm2_c_ii_rigid_13_pillar_convergence
    (K_par : Matrix EMIdx EMIdx ℝ) (hKpar_pd : K_par.PosDef)
    (C1' C3 : ℝ) (hC1'_nn : 0 ≤ C1') (hC3_nn : 0 ≤ C3)
    (M_sq : ℝ) (hM_sq : ∀ y : EMIdx → ℝ, (K_par.mulVec y) ⬝ᵥ (K_par.mulVec y) ≤ M_sq * (y ⬝ᵥ y))
    (hM_nn : 0 ≤ M_sq) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a h : ℝ) (K_rigid : Matrix EMIdx EMIdx ℝ),
        0 < a → a < h → K_rigid.PosDef →
        -- Primal bottom-cutoff bound on (K_rigid)⁻¹:
        MatrixLE K_rigid⁻¹ (K_par⁻¹ + (C1' * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) →
        -- Dual top-slab stress-corrector bound on K_rigid:
        MatrixLE K_rigid (K_par + (C3 * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) →
        MatrixLE (K_par - (C * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) K_rigid ∧
        MatrixLE K_rigid (K_par + (C * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) := by
  set C : ℝ := max (C1' * M_sq) C3
  have hC_nn : 0 ≤ C := le_trans hC3_nn (le_max_right _ _)
  refine ⟨C, hC_nn, fun a h K_rigid ha hah hKrig_pd hprimal hdual => ?_⟩
  have hah_pos : 0 < a / h := div_pos ha (lt_trans ha hah)
  have hε_nn : 0 ≤ C1' * (a / h) := mul_nonneg hC1'_nn hah_pos.le
  -- Apply SPD matrix inverse perturbation to A = K_par⁻¹ (whose inverse is K_par!)
  have hKpar_inv_inv : (K_par⁻¹)⁻¹ = K_par := by
    have h1 := matrix_posDef_inv_mul hKpar_pd
    have h2 := matrix_posDef_mul_inv hKpar_pd.inv
    calc (K_par⁻¹)⁻¹ = (K_par⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (K_par⁻¹)⁻¹ * (K_par⁻¹ * K_par) := by rw [h1]
      _ = ((K_par⁻¹)⁻¹ * K_par⁻¹) * K_par := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * K_par := by rw [matrix_posDef_inv_mul hKpar_pd.inv]
      _ = K_par := Matrix.one_mul _
  have hM_inv : ∀ y : EMIdx → ℝ, ((K_par⁻¹)⁻¹.mulVec y) ⬝ᵥ ((K_par⁻¹)⁻¹.mulVec y) ≤ M_sq * (y ⬝ᵥ y) := by
    rw [hKpar_inv_inv]; exact hM_sq
  obtain ⟨hB_pd, hpert⟩ := matrix_posDef_inv_perturbation hKpar_pd.inv hε_nn hM_inv
  rw [hKpar_inv_inv] at hpert
  -- Invert hprimal: (K_par⁻¹ + C1'(a/h) I)⁻¹ ⪯ (K_rigid⁻¹)⁻¹ = K_rigid
  have hKrig_inv_inv : (K_rigid⁻¹)⁻¹ = K_rigid := by
    calc (K_rigid⁻¹)⁻¹ = (K_rigid⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (K_rigid⁻¹)⁻¹ * (K_rigid⁻¹ * K_rigid) := by rw [matrix_posDef_inv_mul hKrig_pd]
      _ = ((K_rigid⁻¹)⁻¹ * K_rigid⁻¹) * K_rigid := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * K_rigid := by rw [matrix_posDef_inv_mul hKrig_pd.inv]
      _ = K_rigid := Matrix.one_mul _
  have hinv_le := matrix_inv_loewner_antitone hKrig_pd.inv hB_pd hprimal
  rw [hKrig_inv_inv] at hinv_le
  -- Combine lower bound with C1' * M_sq ≤ C and upper bound with C3 ≤ C!
  constructor
  · rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hKrig_pd.isHermitian.sub (hKpar_pd.isHermitian.sub (isHermitian_smul_one _)), fun y => ?_⟩
    have h1 := hpert.dotProduct_mulVec_nonneg y
    have h2 := hinv_le.dotProduct_mulVec_nonneg y
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial] at h1 h2 ⊢
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hC1_le : C1' * M_sq ≤ C := le_max_left _ _
    have hcoeff : C1' * (a / h) * M_sq ≤ C * (a / h) := by nlinarith
    nlinarith
  · rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hKpar_pd.isHermitian.add (isHermitian_smul_one _)).sub hKrig_pd.isHermitian, fun y => ?_⟩
    have h1 := hdual.dotProduct_mulVec_nonneg y
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial] at h1 ⊢
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hC3_le : C3 ≤ C := le_max_right _ _
    have hcoeff : C3 * (a / h) ≤ C * (a / h) := mul_le_mul_of_nonneg_right hC3_le hah_pos.le
    nlinarith

end Theorem2c

end MultiferroicCeiling
