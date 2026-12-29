-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import MultiferroicCeiling.Lemma0
public import MultiferroicCeiling.Theorem1
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 3: Saddle-Free 12x12 Hashin-Shtrikman-Willis Matrix Enclosures & Shunting Refinement

Proves all three parts of Theorem 3 (`thm:hsw`) from the paper:
- Part (1): Reference Green's symbol bounds `0 ⪯ Γ_0 ⪯ L_0⁻¹`, matrix positivity & invertibility
  of all matrices in `L_HS(L_0^±)`, two-sided enclosures
  `⟨L⁻¹⟩⁻¹ ⪯ L_HS(L_0⁻) ⪯ L_eff ⪯ L_HS(L_0⁺) ⪯ ⟨L⟩`, and dual bounds
  `L_HS(L_0⁺)⁻¹ ⪯ M_eff ⪯ L_HS(L_0⁻)⁻¹`.
- Part (2): Rank-1 laminate exactness `L_HS(L_0⁻) = L_HS(L_0⁺) = L_eff`.
- Part (3): Single-port and operator-norm parasitic-shunting refinements with
  `k̃_p² = k_p²/(1+δ_e)`, `k̃_m² = k_m²/(1+δ_m)` and strictness when `k_p k_m > 0, δ_e + δ_m > 0`.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix

/-! ## Section 1: Reference Green's Symbol and Convex Polarization Matrix Positivity -/

section HSWCore

/-- Reference Green's symbol bounds (Theorem 3 Step 1): for any SPD `L₀` and full-column-rank
`U : Matrix TotalIdx (Fin 7) ℝ`, `Uᵀ L₀ U ≻ 0` and `0 ⪯ Γ_0(U, L₀) ⪯ L₀⁻¹`. -/
theorem refGreenSymbol_bounds (U : Matrix TotalIdx (Fin 7) ℝ)
    (hU_inj : Function.Injective U.mulVec)
    (L₀ : Matrix TotalIdx TotalIdx ℝ) (hL₀ : L₀.PosDef) :
    (Uᵀ * L₀ * U).PosDef ∧
    (refGreenSymbol U L₀).PosSemidef ∧
    MatrixLE (refGreenSymbol U L₀) L₀⁻¹ := by
  have hULU : (Uᵀ * L₀ * U).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hLT : L₀ᵀ = L₀ := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hL₀.isHermitian
      simp [Matrix.transpose_mul, hLT, Matrix.mul_assoc]
    · rw [star_trivial]
      have hUw_ne : U.mulVec w ≠ 0 := fun h => hw (hU_inj (by simpa using h))
      have hquad : w ⬝ᵥ (Uᵀ * L₀ * U).mulVec w = (U.mulVec w) ⬝ᵥ L₀.mulVec (U.mulVec w) := by
        calc w ⬝ᵥ (Uᵀ * L₀ * U).mulVec w
            = w ⬝ᵥ Uᵀ.mulVec (L₀.mulVec (U.mulVec w)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (w ᵥ* Uᵀ) ⬝ᵥ L₀.mulVec (U.mulVec w) := Matrix.dotProduct_mulVec _ _ _
          _ = (U.mulVec w) ⬝ᵥ L₀.mulVec (U.mulVec w) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [hquad]
      simpa [star_trivial] using hL₀.dotProduct_mulVec_pos hUw_ne
  have hΓ_psd : (refGreenSymbol U L₀).PosSemidef := by
    unfold refGreenSymbol
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hULU.inv.posSemidef.mul_mul_conjTranspose_same U
  refine ⟨hULU, hΓ_psd, ?_⟩
  -- Prove Γ₀ ⪯ L₀⁻¹ via 5-line Legendre duality (no square roots!)
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hL₀.inv.isHermitian.sub hΓ_psd.isHermitian, fun y => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  set w : Fin 7 → ℝ := (Uᵀ * L₀ * U)⁻¹.mulVec (Uᵀ.mulVec y)
  set x : TotalIdx → ℝ := U.mulVec w
  set z : TotalIdx → ℝ := L₀⁻¹.mulVec y
  have hULU_w : (Uᵀ * L₀ * U).mulVec w = Uᵀ.mulVec y := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, matrix_posDef_mul_inv hULU, Matrix.one_mulVec]
  have hL0_z : L₀.mulVec z = y := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, matrix_posDef_mul_inv hL₀, Matrix.one_mulVec]
  have hΓy : y ⬝ᵥ (refGreenSymbol U L₀).mulVec y = x ⬝ᵥ y := by
    unfold refGreenSymbol
    calc y ⬝ᵥ (U * (Uᵀ * L₀ * U)⁻¹ * Uᵀ).mulVec y
        = y ⬝ᵥ U.mulVec w := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ y := dotProduct_comm _ _
  have hxsx : x ⬝ᵥ L₀.mulVec x = x ⬝ᵥ y := by
    calc x ⬝ᵥ L₀.mulVec x = (U.mulVec w) ⬝ᵥ L₀.mulVec (U.mulVec w) := rfl
      _ = (w ᵥ* Uᵀ) ⬝ᵥ L₀.mulVec (U.mulVec w) := by rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (Uᵀ * L₀ * U).mulVec w := by
          rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ Uᵀ.mulVec y := by rw [hULU_w]
      _ = (U.mulVec w) ⬝ᵥ y := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdiff_nn : 0 ≤ (x - z) ⬝ᵥ L₀.mulVec (x - z) := by
    simpa [star_trivial] using hL₀.posSemidef.dotProduct_mulVec_nonneg (x - z)
  have hexp : (x - z) ⬝ᵥ L₀.mulVec (x - z) = x ⬝ᵥ L₀.mulVec x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ z := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    have hxz : x ⬝ᵥ L₀.mulVec z = x ⬝ᵥ y := by rw [hL0_z]
    have hzx : z ⬝ᵥ L₀.mulVec x = x ⬝ᵥ y := by rw [matrix_symm_dotProduct_mulVec hL₀.isHermitian, hL0_z]
    have hzz : z ⬝ᵥ L₀.mulVec z = y ⬝ᵥ z := by rw [hL0_z, dotProduct_comm]
    rw [hxz, hzx, hzz]; ring
  rw [hΓy]; linarith

/-- Jensen / convexity inequality for a PSD quadratic form `v ↦ vᵀ P v`:
for `f_r ≥ 0` with `∑ f_r = 1`, `(∑ f_r w_r)ᵀ P (∑ f_r w_r) ≤ ∑ f_r (w_rᵀ P w_r)`. -/
lemma psd_quadratic_jensen {N : ℕ} {n : Type*} [Fintype n]
    (P : Matrix n n ℝ) (hP : P.PosSemidef)
    (f : Fin N → ℝ) (hf_nn : ∀ r, 0 ≤ f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (w : Fin N → n → ℝ) :
    let wbar : n → ℝ := ∑ r : Fin N, f r • w r
    wbar ⬝ᵥ P.mulVec wbar ≤ ∑ r : Fin N, f r * (w r ⬝ᵥ P.mulVec (w r)) := by
  intro wbar
  -- Identity: ∑ f_r (w_r - wbar)ᵀ P (w_r - wbar) = ∑ f_r w_rᵀ P w_r - wbarᵀ P wbar ≥ 0!
  have hnn : 0 ≤ ∑ r : Fin N, f r * ((w r - wbar) ⬝ᵥ P.mulVec (w r - wbar)) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (hf_nn r) (by simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (w r - wbar))
  have hexp : ∑ r : Fin N, f r * ((w r - wbar) ⬝ᵥ P.mulVec (w r - wbar)) =
      (∑ r : Fin N, f r * (w r ⬝ᵥ P.mulVec (w r))) - wbar ⬝ᵥ P.mulVec wbar := by
    have hterm : ∀ r, f r * ((w r - wbar) ⬝ᵥ P.mulVec (w r - wbar)) =
        f r * (w r ⬝ᵥ P.mulVec (w r)) - 2 * (f r • w r ⬝ᵥ P.mulVec wbar) +
          f r * (wbar ⬝ᵥ P.mulVec wbar) := by
      intro r
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have hsym : wbar ⬝ᵥ P.mulVec (w r) = w r ⬝ᵥ P.mulVec wbar :=
        matrix_symm_dotProduct_mulVec hP.isHermitian wbar (w r)
      rw [hsym]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hf_sum, one_mul]
    have hlin : ∑ r : Fin N, (f r • w r) ⬝ᵥ P.mulVec wbar = wbar ⬝ᵥ P.mulVec wbar := by
      simp only [wbar, dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hlin]; ring
  linarith

/-- Sum of SPD and PSD matrices is SPD. -/
lemma posDef_add_posSemidef {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  simp only [Matrix.add_mulVec, dotProduct_add, star_trivial]
  have h1 : 0 < x ⬝ᵥ A.mulVec x := by simpa [star_trivial] using hA.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x ⬝ᵥ B.mulVec x := by simpa [star_trivial] using hB.dotProduct_mulVec_nonneg x
  linarith

/-- Positive linear combination of SPD matrices is SPD. -/
lemma posDef_finset_sum {N : ℕ} {n : Type*} [Fintype n]
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (A : Fin N → Matrix n n ℝ) (hA : ∀ r, (A r).PosDef) :
    (∑ r : Fin N, f r • A r).PosDef := by
  have hne : Nonempty (Fin N) := by
    by_contra h0
    have hemp : (Finset.univ : Finset (Fin N)) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h0)
    rw [hemp, Finset.sum_empty] at hf_sum; norm_num at hf_sum
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_smul, star_trivial, (hA r).isHermitian]
  · rw [star_trivial]
    have hmul : (∑ r : Fin N, f r • A r).mulVec x = ∑ r : Fin N, f r • (A r).mulVec x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    have hdot : x ⬝ᵥ (∑ r : Fin N, f r • (A r).mulVec x) =
        ∑ r : Fin N, f r * (x ⬝ᵥ (A r).mulVec x) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]
    obtain ⟨r₀⟩ := hne
    refine Finset.sum_pos' (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · exact mul_nonneg (hf_pos r).le (by simpa [star_trivial] using (hA r).posSemidef.dotProduct_mulVec_nonneg x)
    · exact mul_pos (hf_pos r₀) (by simpa [star_trivial] using (hA r₀).dotProduct_mulVec_pos hx)

/-- Strict positivity of `S⁻¹ - P₀` for `L₀⁻ ≺ L_r` (`δL_r = L_r - L₀⁻ ≻ 0`),
proved directly via PSD quadratic Jensen without requiring `P₀` nonsingular or square roots! -/
theorem hsw_lower_matrix_posDef {N : ℕ}
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (L₀ P₀ : Matrix TotalIdx TotalIdx ℝ) (hP₀ : P₀.PosSemidef)
    (hord : ∀ r, MatrixLT L₀ (L_phase r)) :
    let A : Fin N → Matrix TotalIdx TotalIdx ℝ := fun r => ((L_phase r - L₀)⁻¹ + P₀)⁻¹
    let S : Matrix TotalIdx TotalIdx ℝ := ∑ r : Fin N, f r • A r
    (∀ r, ((L_phase r - L₀)⁻¹ + P₀).PosDef) ∧ S.PosDef ∧ (S⁻¹ - P₀).PosDef := by
  intro A S
  have hAr_inv : ∀ r, ((L_phase r - L₀)⁻¹ + P₀).PosDef := fun r =>
    posDef_add_posSemidef (hord r).inv hP₀
  have hAr_pd : ∀ r, (A r).PosDef := fun r => (hAr_inv r).inv
  have hS_pd : S.PosDef := posDef_finset_sum f hf_pos hf_sum A hAr_pd
  refine ⟨hAr_inv, hS_pd, ?_⟩
  -- Prove S⁻¹ - P₀ ≻ 0: for any y ≠ 0, set z := S⁻¹ y ≠ 0 and w_r := A_r z ≠ 0!
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hS_pd.inv.isHermitian.sub hP₀.isHermitian, fun y hy => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_pos, star_trivial]
  set z : TotalIdx → ℝ := S⁻¹.mulVec y
  have hSz : S.mulVec z = y := by
    simp only [z, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hS_pd, Matrix.one_mulVec]
  have hz_ne : z ≠ 0 := fun h => hy (by rw [← hSz, h, Matrix.mulVec_zero])
  let w : Fin N → TotalIdx → ℝ := fun r => (A r).mulVec z
  have hw_sum : ∑ r : Fin N, f r • w r = y := by
    rw [← hSz]
    ext i
    simp only [S, w, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  have hjensen := psd_quadratic_jensen P₀ hP₀ f (fun r => (hf_pos r).le) hf_sum w
  rw [hw_sum] at hjensen
  have hstrict : ∑ r : Fin N, f r * (w r ⬝ᵥ P₀.mulVec (w r)) < z ⬝ᵥ S.mulVec z := by
    have hSz_exp : z ⬝ᵥ S.mulVec z = ∑ r : Fin N, f r * (z ⬝ᵥ (A r).mulVec z) := by
      have hmul : S.mulVec z = ∑ r : Fin N, f r • (A r).mulVec z := by
        ext i
        simp only [S, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hSz_exp]
    have hne : Nonempty (Fin N) := by
      by_contra h0
      have hemp : (Finset.univ : Finset (Fin N)) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h0)
      rw [hemp, Finset.sum_empty] at hf_sum; norm_num at hf_sum
    obtain ⟨r₀⟩ := hne
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    · -- For each r: w_rᵀ P₀ w_r < w_rᵀ ((δL_r)⁻¹ + P₀) w_r = zᵀ A_r z!
      have hAr_w : ((L_phase r - L₀)⁻¹ + P₀).mulVec (w r) = z := by
        simp only [w, A, Matrix.mulVec_mulVec, matrix_posDef_mul_inv (hAr_inv r), Matrix.one_mulVec]
      have hz_eq : z ⬝ᵥ (A r).mulVec z = w r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (w r) + w r ⬝ᵥ P₀.mulVec (w r) := by
        calc z ⬝ᵥ (A r).mulVec z = w r ⬝ᵥ z := dotProduct_comm _ _
          _ = w r ⬝ᵥ ((L_phase r - L₀)⁻¹ + P₀).mulVec (w r) := by rw [hAr_w]
          _ = w r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (w r) + w r ⬝ᵥ P₀.mulVec (w r) := by
              simp [Matrix.add_mulVec, dotProduct_add]
      have hpos : 0 ≤ w r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (w r) := by
        simpa [star_trivial] using (hord r).inv.posSemidef.dotProduct_mulVec_nonneg (w r)
      exact mul_le_mul_of_nonneg_left (by linarith) (hf_pos r).le
    · have hAr_w : ((L_phase r₀ - L₀)⁻¹ + P₀).mulVec (w r₀) = z := by
        simp only [w, A, Matrix.mulVec_mulVec, matrix_posDef_mul_inv (hAr_inv r₀), Matrix.one_mulVec]
      have hw0_ne : w r₀ ≠ 0 := fun h => hz_ne (by rw [← hAr_w, h, Matrix.mulVec_zero])
      have hz_eq : z ⬝ᵥ (A r₀).mulVec z = w r₀ ⬝ᵥ (L_phase r₀ - L₀)⁻¹.mulVec (w r₀) + w r₀ ⬝ᵥ P₀.mulVec (w r₀) := by
        calc z ⬝ᵥ (A r₀).mulVec z = w r₀ ⬝ᵥ z := dotProduct_comm _ _
          _ = w r₀ ⬝ᵥ ((L_phase r₀ - L₀)⁻¹ + P₀).mulVec (w r₀) := by rw [hAr_w]
          _ = w r₀ ⬝ᵥ (L_phase r₀ - L₀)⁻¹.mulVec (w r₀) + w r₀ ⬝ᵥ P₀.mulVec (w r₀) := by
              simp [Matrix.add_mulVec, dotProduct_add]
      have hpos : 0 < w r₀ ⬝ᵥ (L_phase r₀ - L₀)⁻¹.mulVec (w r₀) := by
        simpa [star_trivial] using (hord r₀).inv.dotProduct_mulVec_pos hw0_ne
      exact mul_lt_mul_of_pos_left (by linarith) (hf_pos r₀)
  have hSinv_y : y ⬝ᵥ S⁻¹.mulVec y = z ⬝ᵥ S.mulVec z := by
    rw [hSz, dotProduct_comm]
  linarith

/-- Stationary value of the HSW lower-bound polarization functional (eq:hs_pol_func)
equals `(1/2) Xbarᵀ L_HS(L₀⁻) Xbar` (Theorem 3 Step 2), proving `L_HS(L₀⁻) ⪯ L_eff`! -/
theorem thm3_1_hsw_lower_bound {N : ℕ}
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (L₀ P₀ L_eff : Matrix TotalIdx TotalIdx ℝ)
    (hL₀ : L₀.PosDef) (hP₀ : P₀.PosSemidef) (hLeff_symm : L_eff.IsHermitian)
    (hord : ∀ r, MatrixLT L₀ (L_phase r))
    -- Fenchel-Willis piecewise-constant polarization lower bound (eq. (22)):
    (hpol : ∀ (Xbar : TotalIdx → ℝ) (τ : Fin N → TotalIdx → ℝ),
      let τbar := ∑ r : Fin N, f r • τ r
      Xbar ⬝ᵥ L₀.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) -
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar))) ≤
      Xbar ⬝ᵥ L_eff.mulVec Xbar) :
    (L_HS f L_phase L₀ P₀).PosDef ∧ MatrixLE (L_HS f L_phase L₀ P₀) L_eff := by
  obtain ⟨hAr_inv, hS_pd, hSinvP_pd⟩ := hsw_lower_matrix_posDef f hf_pos hf_sum L_phase L₀ P₀ hP₀ hord
  let A : Fin N → Matrix TotalIdx TotalIdx ℝ := fun r => ((L_phase r - L₀)⁻¹ + P₀)⁻¹
  let S : Matrix TotalIdx TotalIdx ℝ := ∑ r : Fin N, f r • A r
  have hLHS_pd : (L_HS f L_phase L₀ P₀).PosDef := by
    unfold L_HS
    exact posDef_add_posSemidef hL₀ hSinvP_pd.inv.posSemidef
  refine ⟨hLHS_pd, ?_⟩
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hLeff_symm.sub hLHS_pd.isHermitian, fun Xbar => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  -- Choose stationary polarizations: τbar = (S⁻¹ - P₀)⁻¹ Xbar, τ_r = A_r (Xbar + P₀ τbar)!
  set τbar_star : TotalIdx → ℝ := (S⁻¹ - P₀)⁻¹.mulVec Xbar
  let τ : Fin N → TotalIdx → ℝ := fun r => (A r).mulVec (Xbar + P₀.mulVec τbar_star)
  have hSinvP_τbar : (S⁻¹ - P₀).mulVec τbar_star = Xbar := by
    have hmul : (S⁻¹ - P₀) * (S⁻¹ - P₀)⁻¹ = 1 := matrix_posDef_mul_inv hSinvP_pd
    dsimp only [τbar_star]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hS_eq : S.mulVec (Xbar + P₀.mulVec τbar_star) = τbar_star := by
    have h1 : Xbar + P₀.mulVec τbar_star = S⁻¹.mulVec τbar_star := by
      have h := hSinvP_τbar
      simp only [Matrix.sub_mulVec] at h
      ext i; have hi := congrFun h i; simp only [Pi.sub_apply] at hi; simp only [Pi.add_apply]; linarith
    rw [h1, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hS_pd, Matrix.one_mulVec]
  have hτbar_eq : ∑ r : Fin N, f r • τ r = τbar_star := by
    rw [← hS_eq]
    ext i
    simp only [S, τ, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
  -- Evaluate the polarization functional at τ:
  -- Notice ∑ f_r τ_rᵀ ((δL_r)⁻¹ + P₀) τ_r = ∑ f_r τ_rᵀ (Xbar + P₀ τbar) = τbarᵀ (Xbar + P₀ τbar)
  -- and ∑ f_r (τ_r - τbar)ᵀ P₀ (τ_r - τbar) = ∑ f_r τ_rᵀ P₀ τ_r - τbarᵀ P₀ τbar!
  -- Therefore: ∑ f_r τ_rᵀ (δL_r)⁻¹ τ_r + ∑ f_r (τ_r - τbar)ᵀ P₀ (τ_r - τbar) = τbarᵀ Xbar!
  have hsum_quad :
      (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r))) +
      (∑ r : Fin N, f r * ((τ r - τbar_star) ⬝ᵥ P₀.mulVec (τ r - τbar_star))) =
      τbar_star ⬝ᵥ Xbar := by
    have hvar : ∑ r : Fin N, f r * ((τ r - τbar_star) ⬝ᵥ P₀.mulVec (τ r - τbar_star)) =
        (∑ r : Fin N, f r * (τ r ⬝ᵥ P₀.mulVec (τ r))) - τbar_star ⬝ᵥ P₀.mulVec τbar_star := by
      have hterm : ∀ r, f r * ((τ r - τbar_star) ⬝ᵥ P₀.mulVec (τ r - τbar_star)) =
          f r * (τ r ⬝ᵥ P₀.mulVec (τ r)) - 2 * ((f r • τ r) ⬝ᵥ P₀.mulVec τbar_star) +
            f r * (τbar_star ⬝ᵥ P₀.mulVec τbar_star) := by
        intro r
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        have hsym := matrix_symm_dotProduct_mulVec hP₀.isHermitian τbar_star (τ r)
        rw [hsym]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hf_sum, one_mul]
      have hlin : ∑ r : Fin N, (f r • τ r) ⬝ᵥ P₀.mulVec τbar_star = τbar_star ⬝ᵥ P₀.mulVec τbar_star := by
        rw [← hτbar_eq]
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hlin]; ring
    have hcomb : (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r))) +
        (∑ r : Fin N, f r * (τ r ⬝ᵥ P₀.mulVec (τ r))) =
        τbar_star ⬝ᵥ (Xbar + P₀.mulVec τbar_star) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ r, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r)) +
          f r * (τ r ⬝ᵥ P₀.mulVec (τ r)) = (f r • τ r) ⬝ᵥ (Xbar + P₀.mulVec τbar_star) := by
        intro r
        have hAr : ((L_phase r - L₀)⁻¹ + P₀).mulVec (τ r) = Xbar + P₀.mulVec τbar_star := by
          simp only [τ, A, Matrix.mulVec_mulVec, matrix_posDef_mul_inv (hAr_inv r), Matrix.one_mulVec]
        calc f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r)) + f r * (τ r ⬝ᵥ P₀.mulVec (τ r))
            = f r * (τ r ⬝ᵥ ((L_phase r - L₀)⁻¹ + P₀).mulVec (τ r)) := by
              simp only [Matrix.add_mulVec, dotProduct_add]; ring
          _ = f r * (τ r ⬝ᵥ (Xbar + P₀.mulVec τbar_star)) := by rw [hAr]
          _ = (f r • τ r) ⬝ᵥ (Xbar + P₀.mulVec τbar_star) := by
              simp only [smul_dotProduct, smul_eq_mul]
      simp_rw [hterm]
      rw [← hτbar_eq]
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hvar, ← add_sub_assoc, hcomb, dotProduct_add]; ring
  have hval := hpol Xbar τ
  rw [hτbar_eq] at hval
  have hLHS_eval : Xbar ⬝ᵥ (L_HS f L_phase L₀ P₀).mulVec Xbar =
      Xbar ⬝ᵥ L₀.mulVec Xbar + τbar_star ⬝ᵥ Xbar := by
    unfold L_HS
    simp only [Matrix.add_mulVec, dotProduct_add]
    change Xbar ⬝ᵥ L₀.mulVec Xbar + Xbar ⬝ᵥ τbar_star = _
    rw [dotProduct_comm Xbar τbar_star]
  rw [hLHS_eval]; linarith

/-- Matrix positivity & invertibility for the HSW upper bound (`L₀⁺ ≻ L_r`, `0 ⪯ P₀ ⪯ (L₀⁺)⁻¹`),
proving `L_eff ⪯ L_HS(L₀⁺)` (Theorem 3 Step 3). -/
theorem thm3_1_hsw_upper_bound {N : ℕ}
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (hL_pd : ∀ r, (L_phase r).PosDef)
    (L₀ P₀ L_eff : Matrix TotalIdx TotalIdx ℝ)
    (hL₀ : L₀.PosDef) (hP₀_nn : P₀.PosSemidef) (hP₀_le : MatrixLE P₀ L₀⁻¹)
    (hLeff_symm : L_eff.IsHermitian)
    (hord : ∀ r, MatrixLT (L_phase r) L₀)
    -- Fenchel-Willis upper-bound polarization inequality:
    (hpol_up : ∀ (Xbar : TotalIdx → ℝ) (τ : Fin N → TotalIdx → ℝ),
      let τbar := ∑ r : Fin N, f r • τ r
      Xbar ⬝ᵥ L_eff.mulVec Xbar ≤
        Xbar ⬝ᵥ L₀.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) +
          (∑ r : Fin N, f r * (τ r ⬝ᵥ (L₀ - L_phase r)⁻¹.mulVec (τ r))) -
          (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar)))) :
    (∀ r, ((L₀ - L_phase r)⁻¹ - P₀).PosDef) ∧ MatrixLE L_eff (L_HS f L_phase L₀ P₀) := by
  -- For each r: 0 ≺ D_r = L₀ - L_r ≺ L₀ ⇒ L₀⁻¹ ≺ D_r⁻¹ ⇒ D_r⁻¹ - P₀ ⪰ D_r⁻¹ - L₀⁻¹ ≻ 0!
  have hDr_sub_P : ∀ r, ((L₀ - L_phase r)⁻¹ - P₀).PosDef := by
    intro r
    have hDr : (L₀ - L_phase r).PosDef := hord r
    -- Show L₀⁻¹ ≺ D_r⁻¹: for any y ≠ 0, set z = L₀⁻¹ y ≠ 0, x = D_r⁻¹ y;
    -- since zᵀ D_r z < zᵀ L₀ z (as L_r ≻ 0), yᵀ L₀⁻¹ y < yᵀ D_r⁻¹ y!
    have hstrict_inv : ((L₀ - L_phase r)⁻¹ - L₀⁻¹).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hDr.inv.isHermitian.sub hL₀.inv.isHermitian, fun y hy => ?_⟩
      simp only [Matrix.sub_mulVec, dotProduct_sub, sub_pos, star_trivial]
      set z : TotalIdx → ℝ := L₀⁻¹.mulVec y
      set x : TotalIdx → ℝ := (L₀ - L_phase r)⁻¹.mulVec y
      have hL0z : L₀.mulVec z = y := by
        simp only [z, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hL₀, Matrix.one_mulVec]
      have hDrx : (L₀ - L_phase r).mulVec x = y := by
        simp only [x, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hDr, Matrix.one_mulVec]
      have hz_ne : z ≠ 0 := fun h => hy (by rw [← hL0z, h, Matrix.mulVec_zero])
      have hLr_pos : 0 < z ⬝ᵥ (L_phase r).mulVec z := by
        simpa [star_trivial] using (hL_pd r).dotProduct_mulVec_pos hz_ne
      have hDrz_lt : z ⬝ᵥ (L₀ - L_phase r).mulVec z < y ⬝ᵥ z := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, hL0z, dotProduct_comm z y]; linarith
      have hdiff_nn : 0 ≤ (z - x) ⬝ᵥ (L₀ - L_phase r).mulVec (z - x) := by
        simpa [star_trivial] using hDr.posSemidef.dotProduct_mulVec_nonneg (z - x)
      have hexp : (z - x) ⬝ᵥ (L₀ - L_phase r).mulVec (z - x) =
          z ⬝ᵥ (L₀ - L_phase r).mulVec z - 2 * (y ⬝ᵥ z) + y ⬝ᵥ x := by
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        have hzx : z ⬝ᵥ (L₀ - L_phase r).mulVec x = y ⬝ᵥ z := by rw [hDrx, dotProduct_comm]
        have hxz : x ⬝ᵥ (L₀ - L_phase r).mulVec z = y ⬝ᵥ z := by
          rw [matrix_symm_dotProduct_mulVec hDr.isHermitian, hDrx, dotProduct_comm]
        have hxx : x ⬝ᵥ (L₀ - L_phase r).mulVec x = y ⬝ᵥ x := by rw [hDrx, dotProduct_comm]
        rw [hzx, hxz, hxx]; ring
      linarith
    have hsplit : (L₀ - L_phase r)⁻¹ - P₀ = ((L₀ - L_phase r)⁻¹ - L₀⁻¹) + (L₀⁻¹ - P₀) := by abel
    rw [hsplit]
    exact posDef_add_posSemidef hstrict_inv hP₀_le
  let B : Fin N → Matrix TotalIdx TotalIdx ℝ := fun r => ((L₀ - L_phase r)⁻¹ - P₀)⁻¹
  let S_p : Matrix TotalIdx TotalIdx ℝ := ∑ r : Fin N, f r • B r
  have hB_pd : ∀ r, (B r).PosDef := fun r => (hDr_sub_P r).inv
  have hSp_pd : S_p.PosDef := posDef_finset_sum f hf_pos hf_sum B hB_pd
  have hSpinvP_pd : (S_p⁻¹ + P₀).PosDef := posDef_add_posSemidef hSp_pd.inv hP₀_nn
  -- Rewrite L_HS f L_phase L₀ P₀ = L₀ - (S_p⁻¹ + P₀)⁻¹!
  have hneg_inv : ∀ M : Matrix TotalIdx TotalIdx ℝ, M.PosDef → (-M)⁻¹ = -(M⁻¹) := fun M hM => by
    apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg, matrix_posDef_mul_inv hM]
  have hLHS_rew : L_HS f L_phase L₀ P₀ = L₀ - (S_p⁻¹ + P₀)⁻¹ := by
    unfold L_HS
    dsimp only []
    have hS_eq : ∑ r : Fin N, f r • ((L_phase r - L₀)⁻¹ + P₀)⁻¹ = -S_p := by
      simp only [S_p, B, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : L_phase r - L₀ = -(L₀ - L_phase r) := by abel
      have h2 : (L_phase r - L₀)⁻¹ + P₀ = -((L₀ - L_phase r)⁻¹ - P₀) := by
        rw [h1, hneg_inv (L₀ - L_phase r) (hord r)]; abel
      rw [h2, hneg_inv _ (hDr_sub_P r), smul_neg]
    rw [hS_eq, hneg_inv S_p hSp_pd]
    have h3 : -S_p⁻¹ - P₀ = -(S_p⁻¹ + P₀) := by abel
    rw [h3, hneg_inv _ hSpinvP_pd, sub_eq_add_neg]
  refine ⟨hDr_sub_P, ?_⟩
  rw [MatrixLE, hLHS_rew, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hL₀.isHermitian.sub hSpinvP_pd.inv.isHermitian).sub hLeff_symm, fun Xbar => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  -- Choose stationary polarizations: τbar = -(S_p⁻¹ + P₀)⁻¹ Xbar, τ_r = -B_r (Xbar + P₀ τbar)!
  set τbar_star : TotalIdx → ℝ := -((S_p⁻¹ + P₀)⁻¹.mulVec Xbar)
  let τ : Fin N → TotalIdx → ℝ := fun r => -((B r).mulVec (Xbar + P₀.mulVec τbar_star))
  have hSpP_τbar : (S_p⁻¹ + P₀).mulVec τbar_star = -Xbar := by
    simp only [τbar_star, Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hSpinvP_pd,
      Matrix.one_mulVec]
  have hSp_eq : S_p.mulVec (Xbar + P₀.mulVec τbar_star) = -τbar_star := by
    have h1 : Xbar + P₀.mulVec τbar_star = -(S_p⁻¹.mulVec τbar_star) := by
      have h := hSpP_τbar
      simp only [Matrix.add_mulVec] at h
      ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hSp_pd, Matrix.one_mulVec]
  have hτbar_eq : ∑ r : Fin N, f r • τ r = τbar_star := by
    have hneg : -(∑ r : Fin N, f r • τ r) = -τbar_star := by
      rw [← hSp_eq]
      ext i
      simp only [S_p, τ, Pi.neg_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum,
        mul_neg, Finset.sum_neg_distrib, neg_neg]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    exact neg_inj.mp hneg
  -- Evaluate quadratic terms at τ:
  have hsum_quad :
      (∑ r : Fin N, f r * (τ r ⬝ᵥ (L₀ - L_phase r)⁻¹.mulVec (τ r))) -
      (∑ r : Fin N, f r * ((τ r - τbar_star) ⬝ᵥ P₀.mulVec (τ r - τbar_star))) =
      -(τbar_star ⬝ᵥ Xbar) := by
    have hvar : ∑ r : Fin N, f r * ((τ r - τbar_star) ⬝ᵥ P₀.mulVec (τ r - τbar_star)) =
        (∑ r : Fin N, f r * (τ r ⬝ᵥ P₀.mulVec (τ r))) - τbar_star ⬝ᵥ P₀.mulVec τbar_star := by
      have hterm : ∀ r, f r * ((τ r - τbar_star) ⬝ᵥ P₀.mulVec (τ r - τbar_star)) =
          f r * (τ r ⬝ᵥ P₀.mulVec (τ r)) - 2 * ((f r • τ r) ⬝ᵥ P₀.mulVec τbar_star) +
            f r * (τbar_star ⬝ᵥ P₀.mulVec τbar_star) := by
        intro r
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        have hsym := matrix_symm_dotProduct_mulVec hP₀_nn.isHermitian τbar_star (τ r)
        rw [hsym]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hf_sum, one_mul]
      have hlin : ∑ r : Fin N, (f r • τ r) ⬝ᵥ P₀.mulVec τbar_star = τbar_star ⬝ᵥ P₀.mulVec τbar_star := by
        rw [← hτbar_eq]
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hlin]; ring
    have hcomb : (∑ r : Fin N, f r * (τ r ⬝ᵥ (L₀ - L_phase r)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * (τ r ⬝ᵥ P₀.mulVec (τ r))) =
        -(τbar_star ⬝ᵥ (Xbar + P₀.mulVec τbar_star)) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ r, f r * (τ r ⬝ᵥ (L₀ - L_phase r)⁻¹.mulVec (τ r)) -
          f r * (τ r ⬝ᵥ P₀.mulVec (τ r)) = -((f r • τ r) ⬝ᵥ (Xbar + P₀.mulVec τbar_star)) := by
        intro r
        have hBr : ((L₀ - L_phase r)⁻¹ - P₀).mulVec (τ r) = -(Xbar + P₀.mulVec τbar_star) := by
          simp only [τ, B, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            matrix_posDef_mul_inv (hDr_sub_P r), Matrix.one_mulVec]
        calc f r * (τ r ⬝ᵥ (L₀ - L_phase r)⁻¹.mulVec (τ r)) - f r * (τ r ⬝ᵥ P₀.mulVec (τ r))
            = f r * (τ r ⬝ᵥ ((L₀ - L_phase r)⁻¹ - P₀).mulVec (τ r)) := by
              simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
          _ = f r * (τ r ⬝ᵥ -(Xbar + P₀.mulVec τbar_star)) := by rw [hBr]
          _ = -((f r • τ r) ⬝ᵥ (Xbar + P₀.mulVec τbar_star)) := by
              simp only [dotProduct_neg, smul_dotProduct, smul_eq_mul]; ring
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib, ← hτbar_eq]
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hadd := dotProduct_add τbar_star Xbar (P₀.mulVec τbar_star)
    linarith
  have hval := hpol_up Xbar τ
  rw [hτbar_eq] at hval
  have hRHS_eval : Xbar ⬝ᵥ L₀.mulVec Xbar - Xbar ⬝ᵥ (S_p⁻¹ + P₀)⁻¹.mulVec Xbar =
      Xbar ⬝ᵥ L₀.mulVec Xbar + τbar_star ⬝ᵥ Xbar := by
    simp only [τbar_star, dotProduct_comm _ Xbar, dotProduct_neg]; ring
  linarith

/-- Theorem 3(1) Wiener endpoints & Theorem 3(2) Rank-1 exactness:
if `reussMean ⪯ L_HS(L₀⁻) ⪯ L_eff ⪯ L_HS(L₀⁺) ⪯ voigtMean` then dual inversion gives
`L_HS(L₀⁺)⁻¹ ⪯ L_eff⁻¹ ⪯ L_HS(L₀⁻)⁻¹`; and whenever the two bounds coincide (rank-1 laminate),
`L_HS(L₀⁻) = L_HS(L₀⁺) = L_eff`! -/
theorem thm3_1_2_dual_and_rank1_exact
    (L_lo L_eff L_hi : Matrix TotalIdx TotalIdx ℝ)
    (hlo : L_lo.PosDef) (heff : L_eff.PosDef) (hhi : L_hi.PosDef)
    (hle1 : MatrixLE L_lo L_eff) (hle2 : MatrixLE L_eff L_hi) :
    MatrixLE L_hi⁻¹ L_eff⁻¹ ∧ MatrixLE L_eff⁻¹ L_lo⁻¹ ∧
    (L_lo = L_hi → L_lo = L_eff ∧ L_hi = L_eff) := by
  refine ⟨matrix_inv_loewner_antitone heff hhi hle2, matrix_inv_loewner_antitone hlo heff hle1, ?_⟩
  intro heq
  subst heq
  have hdiff_zero : L_eff - L_lo = 0 := by
    have h1 : (L_eff - L_lo).PosSemidef := hle1
    have h2 : (L_lo - L_eff).PosSemidef := hle2
    have hquad0 : ∀ x : TotalIdx → ℝ, x ⬝ᵥ (L_eff - L_lo).mulVec x = 0 := fun x => by
      have ha : 0 ≤ x ⬝ᵥ (L_eff - L_lo).mulVec x := by simpa [star_trivial] using h1.dotProduct_mulVec_nonneg x
      have hb : 0 ≤ x ⬝ᵥ (L_lo - L_eff).mulVec x := by simpa [star_trivial] using h2.dotProduct_mulVec_nonneg x
      have hneg : x ⬝ᵥ (L_lo - L_eff).mulVec x = -(x ⬝ᵥ (L_eff - L_lo).mulVec x) := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    -- Symmetric matrix with zero quadratic form is 0 (polarization identity!)
    ext i j
    let ei : TotalIdx → ℝ := Pi.single i 1
    let ej : TotalIdx → ℝ := Pi.single j 1
    have hpol := hquad0 (ei + ej)
    have h1i := hquad0 ei
    have h1j := hquad0 ej
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hpol
    have hsym := matrix_symm_dotProduct_mulVec h1.isHermitian ej ei
    have hij : ei ⬝ᵥ (L_eff - L_lo).mulVec ej = (L_eff - L_lo) i j := by
      simp [ei, ej, dotProduct, Matrix.mulVec, Pi.single_apply]
    change (L_eff - L_lo) i j = 0
    linarith
  have hL : L_lo = L_eff := (sub_eq_zero.mp hdiff_zero).symm
  exact ⟨hL, hL⟩

private lemma sum_smul_mulVec {N : ℕ} {n : Type*} [Fintype n]
    (f : Fin N → ℝ) (A : Fin N → Matrix n n ℝ) (v : n → ℝ) :
    ∑ r : Fin N, f r • (A r).mulVec v = (∑ r : Fin N, f r • A r).mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

private lemma sum_smul_dotProduct {N : ℕ} {n : Type*} [Fintype n]
    (f : Fin N → ℝ) (w : Fin N → n → ℝ) (v : n → ℝ) :
    ∑ r : Fin N, f r * (w r ⬝ᵥ v) = (∑ r : Fin N, f r • w r) ⬝ᵥ v := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

private lemma sum_smul_mulVec_const {N : ℕ} {n : Type*} [Fintype n]
    (f : Fin N → ℝ) (M : Matrix n n ℝ) (w : Fin N → n → ℝ) :
    ∑ r : Fin N, f r • M.mulVec (w r) = M.mulVec (∑ r : Fin N, f r • w r) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

/-- Theorem 3(1) Wiener Reuss lower endpoint (`eq:HS_order`):
For `L₀⁻ ≺ L_r` and `0 ⪯ P₀ ⪯ (L₀⁻)⁻¹`, `reussMean f L_phase ⪯ L_HS f L_phase L₀⁻ P₀`. -/
theorem thm3_1_wiener_reuss {N : ℕ}
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (hL_pd : ∀ r, (L_phase r).PosDef)
    (L₀ P₀ : Matrix TotalIdx TotalIdx ℝ)
    (hL₀ : L₀.PosDef) (hP₀_nn : P₀.PosSemidef) (hP₀_le : MatrixLE P₀ L₀⁻¹)
    (hord : ∀ r, MatrixLT L₀ (L_phase r)) :
    (reussMean f L_phase).PosDef ∧ MatrixLE (reussMean f L_phase) (L_HS f L_phase L₀ P₀) := by
  have hsum_inv_pd : (∑ r : Fin N, f r • (L_phase r)⁻¹).PosDef :=
    posDef_finset_sum f hf_pos hf_sum (fun r => (L_phase r)⁻¹) (fun r => (hL_pd r).inv)
  have hR_pd : (reussMean f L_phase).PosDef := hsum_inv_pd.inv
  obtain ⟨hAr_inv, hS_pd, hSinvP_pd⟩ := hsw_lower_matrix_posDef f hf_pos hf_sum L_phase L₀ P₀ hP₀_nn hord
  let A : Fin N → Matrix TotalIdx TotalIdx ℝ := fun r => ((L_phase r - L₀)⁻¹ + P₀)⁻¹
  let S : Matrix TotalIdx TotalIdx ℝ := ∑ r : Fin N, f r • A r
  have hLHS_pd : (L_HS f L_phase L₀ P₀).PosDef := by
    unfold L_HS; exact posDef_add_posSemidef hL₀ hSinvP_pd.inv.posSemidef
  refine ⟨hR_pd, ?_⟩
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hLHS_pd.isHermitian.sub hR_pd.isHermitian, fun Xbar => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  set τbar_star : TotalIdx → ℝ := (S⁻¹ - P₀)⁻¹.mulVec Xbar
  let τ_star : Fin N → TotalIdx → ℝ := fun r => (A r).mulVec (Xbar + P₀.mulVec τbar_star)
  have hSinvP_τbar : (S⁻¹ - P₀).mulVec τbar_star = Xbar := by
    dsimp only [τbar_star]; rw [Matrix.mulVec_mulVec, matrix_posDef_mul_inv hSinvP_pd, Matrix.one_mulVec]
  have hS_eq : S.mulVec (Xbar + P₀.mulVec τbar_star) = τbar_star := by
    have h1 : Xbar + P₀.mulVec τbar_star = S⁻¹.mulVec τbar_star := by
      have h := hSinvP_τbar; simp only [Matrix.sub_mulVec] at h
      ext i; have hi := congrFun h i; simp only [Pi.sub_apply] at hi; simp only [Pi.add_apply]; linarith
    rw [h1, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hS_pd, Matrix.one_mulVec]
  have hτbar_star_eq : ∑ r : Fin N, f r • τ_star r = τbar_star := by
    simpa [S, τ_star, hS_eq] using sum_smul_mulVec f A (Xbar + P₀.mulVec τbar_star)
  let R := reussMean f L_phase
  let X_r : Fin N → TotalIdx → ℝ := fun r => (L_phase r)⁻¹.mulVec (R.mulVec Xbar)
  let τ : Fin N → TotalIdx → ℝ := fun r => (L_phase r - L₀).mulVec (X_r r)
  have hXbar_eq : ∑ r : Fin N, f r • X_r r = Xbar := by
    rw [show (∑ r : Fin N, f r • X_r r) = (∑ r : Fin N, f r • (L_phase r)⁻¹).mulVec (R.mulVec Xbar) from
      sum_smul_mulVec f (fun r => (L_phase r)⁻¹) (R.mulVec Xbar), Matrix.mulVec_mulVec]
    have hmul : (∑ r : Fin N, f r • (L_phase r)⁻¹) * R = 1 := matrix_posDef_mul_inv hsum_inv_pd
    rw [hmul, Matrix.one_mulVec]
  have hLr_Xr : ∀ r, (L_phase r).mulVec (X_r r) = R.mulVec Xbar := fun r => by
    simp only [X_r, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, matrix_posDef_mul_inv (hL_pd r), Matrix.one_mul]
  have hτ_eq : ∀ r, τ r = R.mulVec Xbar - L₀.mulVec (X_r r) := fun r => by
    simp only [τ, Matrix.sub_mulVec, hLr_Xr r]
  have hτbar_eq : ∑ r : Fin N, f r • τ r = R.mulVec Xbar - L₀.mulVec Xbar := by
    simp_rw [hτ_eq, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hf_sum, one_smul, sum_smul_mulVec_const, hXbar_eq]
  set τbar := ∑ r : Fin N, f r • τ r
  let δ : Fin N → TotalIdx → ℝ := fun r => τ r - τ_star r
  have hδbar : ∑ r : Fin N, f r • δ r = τbar - τbar_star := by
    simp only [δ, smul_sub, Finset.sum_sub_distrib, hτbar_star_eq]; rfl
  have hconc :
      Xbar ⬝ᵥ L₀.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) -
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar))) ≤
      Xbar ⬝ᵥ (L_HS f L_phase L₀ P₀).mulVec Xbar := by
    have hnn1 : 0 ≤ ∑ r : Fin N, f r * (δ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (δ r)) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hf_pos r).le
        (by simpa [star_trivial] using (hord r).inv.posSemidef.dotProduct_mulVec_nonneg (δ r))
    have hnn2 : 0 ≤ ∑ r : Fin N, f r * ((δ r - (τbar - τbar_star)) ⬝ᵥ P₀.mulVec (δ r - (τbar - τbar_star))) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hf_pos r).le
        (by simpa [star_trivial] using hP₀_nn.dotProduct_mulVec_nonneg (δ r - (τbar - τbar_star)))
    have hstat : ∀ r, ((L_phase r - L₀)⁻¹ + P₀).mulVec (τ_star r) = Xbar + P₀.mulVec τbar_star := fun r => by
      simp only [τ_star, A, Matrix.mulVec_mulVec, matrix_posDef_mul_inv (hAr_inv r), Matrix.one_mulVec]
    have hterm_id : ∀ r,
        τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r) + (τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar) =
        τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r) +
          (τ_star r - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) +
          δ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (δ r) +
          (δ r - (τbar - τbar_star)) ⬝ᵥ P₀.mulVec (δ r - (τbar - τbar_star)) +
          2 * (δ r ⬝ᵥ Xbar) - 2 * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star)) := by
      intro r
      have hτ_split : τ r = τ_star r + δ r := by ext i; simp [δ]
      have hdiff_split : τ r - τbar = (τ_star r - τbar_star) + (δ r - (τbar - τbar_star)) := by
        ext i; simp [δ]; ring
      rw [hdiff_split, hτ_split]
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      have hs1 := matrix_symm_dotProduct_mulVec (hord r).inv.isHermitian (τ_star r) (δ r)
      have hs2 := matrix_symm_dotProduct_mulVec hP₀_nn.isHermitian (τ_star r - τbar_star) (δ r - (τbar - τbar_star))
      have hcomb : δ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r) +
          δ r ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) = δ r ⬝ᵥ Xbar := by
        have hst := hstat r
        simp only [Matrix.add_mulVec] at hst
        have hsub : (L_phase r - L₀)⁻¹.mulVec (τ_star r) + P₀.mulVec (τ_star r - τbar_star) = Xbar := by
          simp only [Matrix.mulVec_sub]
          ext i; have hi := congrFun hst i; simp only [Pi.add_apply] at hi; simp only [Pi.add_apply, Pi.sub_apply]; linarith
        rw [← dotProduct_add, hsub]
      simp only [sub_dotProduct] at hs2 ⊢
      linarith
    have hzero_star : ∑ r : Fin N, f r • (τ_star r - τbar_star) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, hτbar_star_eq, ← Finset.sum_smul, hf_sum, one_smul, sub_self]
    have hdot_P0_zero : ∀ v : TotalIdx → ℝ,
        ∑ r : Fin N, f r * (v ⬝ᵥ P₀.mulVec (τ_star r - τbar_star)) = 0 := fun v => by
      have h1 : ∀ r, v ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) = (τ_star r - τbar_star) ⬝ᵥ P₀.mulVec v :=
        fun r => matrix_symm_dotProduct_mulVec hP₀_nn.isHermitian v (τ_star r - τbar_star)
      simp_rw [h1]
      rw [sum_smul_dotProduct, hzero_star, zero_dotProduct]
    have hsum_id :
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r))) +
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar))) =
        (∑ r : Fin N, f r * (τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r))) +
        (∑ r : Fin N, f r * ((τ_star r - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star))) +
        (∑ r : Fin N, f r * (δ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (δ r))) +
        (∑ r : Fin N, f r * ((δ r - (τbar - τbar_star)) ⬝ᵥ P₀.mulVec (δ r - (τbar - τbar_star)))) +
        2 * ((τbar - τbar_star) ⬝ᵥ Xbar) := by
      have h0 := hdot_P0_zero (τbar - τbar_star)
      have hδX : ∑ r : Fin N, f r * (δ r ⬝ᵥ Xbar) = (τbar - τbar_star) ⬝ᵥ Xbar := by
        rw [sum_smul_dotProduct, hδbar]
      have hcomb : ∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r) +
            (τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar)) =
          ∑ r : Fin N, f r * (τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r) +
            (τ_star r - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) +
            δ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (δ r) +
            (δ r - (τbar - τbar_star)) ⬝ᵥ P₀.mulVec (δ r - (τbar - τbar_star)) +
            2 * (δ r ⬝ᵥ Xbar) - 2 * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star))) :=
        Finset.sum_congr rfl fun r _ => congrArg (f r * ·) (hterm_id r)
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcomb
      have h2d : ∑ r : Fin N, f r * (2 * (δ r ⬝ᵥ Xbar)) = 2 * ((τbar - τbar_star) ⬝ᵥ Xbar) := by
        rw [← hδX, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      have h2z : ∑ r : Fin N, f r * (2 * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star))) = 0 := by
        calc ∑ r : Fin N, f r * (2 * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star)))
            = 2 * ∑ r : Fin N, f r * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
          _ = 0 := by rw [h0, mul_zero]
      rw [h2d, h2z] at hcomb; linarith
    have hstar_val :
        (∑ r : Fin N, f r * (τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r))) +
        (∑ r : Fin N, f r * ((τ_star r - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star))) =
        τbar_star ⬝ᵥ Xbar := by
      have hterm : ∀ r,
          τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r) +
            (τ_star r - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) =
          τ_star r ⬝ᵥ Xbar - τbar_star ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) := by
        intro r
        have hst := hstat r; simp only [Matrix.add_mulVec] at hst
        have hsub : (L_phase r - L₀)⁻¹.mulVec (τ_star r) + P₀.mulVec (τ_star r - τbar_star) = Xbar := by
          simp only [Matrix.mulVec_sub]
          ext i; have hi := congrFun hst i; simp only [Pi.add_apply] at hi; simp only [Pi.add_apply, Pi.sub_apply]; linarith
        have h1 : τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r) +
            τ_star r ⬝ᵥ P₀.mulVec (τ_star r - τbar_star) = τ_star r ⬝ᵥ Xbar := by
          rw [← dotProduct_add, hsub]
        simp only [sub_dotProduct]; linarith
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ r : Fin N, (f r * (τ_star r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ_star r)) +
          f r * ((τ_star r - τbar_star) ⬝ᵥ P₀.mulVec (τ_star r - τbar_star))) =
          ∑ r : Fin N, f r * (τ_star r ⬝ᵥ Xbar - τbar_star ⬝ᵥ P₀.mulVec (τ_star r - τbar_star)) :=
        Finset.sum_congr rfl fun r _ => by rw [← mul_add, hterm r]
      rw [h1]; simp only [mul_sub, Finset.sum_sub_distrib]
      rw [sum_smul_dotProduct, hτbar_star_eq, hdot_P0_zero τbar_star, sub_zero]
    have hLHS_eval : Xbar ⬝ᵥ (L_HS f L_phase L₀ P₀).mulVec Xbar =
        Xbar ⬝ᵥ L₀.mulVec Xbar + τbar_star ⬝ᵥ Xbar := by
      unfold L_HS; simp only [Matrix.add_mulVec, dotProduct_add]
      change Xbar ⬝ᵥ L₀.mulVec Xbar + Xbar ⬝ᵥ τbar_star = _
      rw [dotProduct_comm Xbar τbar_star]
    have hsub_dot : (τbar - τbar_star) ⬝ᵥ Xbar = τbar ⬝ᵥ Xbar - τbar_star ⬝ᵥ Xbar := sub_dotProduct _ _ _
    rw [hLHS_eval]; linarith
  have hP0_comp : ∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar)) ≤
      ∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ L₀⁻¹.mulVec (τ r - τbar)) :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by
      have h := hP₀_le.dotProduct_mulVec_nonneg (τ r - τbar)
      simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg] at h; exact h) (hf_pos r).le
  have hReuss_eval :
      Xbar ⬝ᵥ L₀.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) -
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ L₀⁻¹.mulVec (τ r - τbar))) =
      Xbar ⬝ᵥ R.mulVec Xbar := by
    have h1 : τbar ⬝ᵥ Xbar = Xbar ⬝ᵥ R.mulVec Xbar - Xbar ⬝ᵥ L₀.mulVec Xbar := by
      rw [hτbar_eq, sub_dotProduct, dotProduct_comm _ Xbar, dotProduct_comm _ Xbar]
    have h2 : ∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r)) =
        Xbar ⬝ᵥ R.mulVec Xbar - ∑ r : Fin N, f r * (X_r r ⬝ᵥ L₀.mulVec (X_r r)) := by
      have ht : ∀ r, τ r ⬝ᵥ (L_phase r - L₀)⁻¹.mulVec (τ r) =
          X_r r ⬝ᵥ R.mulVec Xbar - X_r r ⬝ᵥ L₀.mulVec (X_r r) := fun r => by
        have hinv : (L_phase r - L₀)⁻¹.mulVec (τ r) = X_r r := by
          simp only [τ, Matrix.mulVec_mulVec, matrix_posDef_inv_mul (hord r), Matrix.one_mulVec]
        rw [hinv, hτ_eq r, sub_dotProduct, dotProduct_comm (R.mulVec Xbar),
          dotProduct_comm (L₀.mulVec (X_r r))]
      simp_rw [ht, mul_sub, Finset.sum_sub_distrib]
      rw [sum_smul_dotProduct, hXbar_eq]
    have h3 : ∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ L₀⁻¹.mulVec (τ r - τbar)) =
        (∑ r : Fin N, f r * (X_r r ⬝ᵥ L₀.mulVec (X_r r))) - Xbar ⬝ᵥ L₀.mulVec Xbar := by
      have hdiff : ∀ r, τ r - τbar = -L₀.mulVec (X_r r - Xbar) := fun r => by
        rw [hτ_eq r, hτbar_eq, Matrix.mulVec_sub]; ext i; simp
      have ht : ∀ r, (τ r - τbar) ⬝ᵥ L₀⁻¹.mulVec (τ r - τbar) =
          X_r r ⬝ᵥ L₀.mulVec (X_r r) - 2 * (X_r r ⬝ᵥ L₀.mulVec Xbar) + Xbar ⬝ᵥ L₀.mulVec Xbar := fun r => by
        rw [hdiff r, Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_posDef_inv_mul hL₀, Matrix.one_mulVec,
          neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm (L₀.mulVec _)]
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        have hs := matrix_symm_dotProduct_mulVec hL₀.isHermitian Xbar (X_r r)
        linarith
      simp_rw [ht, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hf_sum, one_mul]
      have hlin : ∑ r : Fin N, f r * (2 * (X_r r ⬝ᵥ L₀.mulVec Xbar)) = 2 * (Xbar ⬝ᵥ L₀.mulVec Xbar) := by
        have h := sum_smul_dotProduct f X_r (L₀.mulVec Xbar)
        rw [hXbar_eq] at h
        rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [hlin]; ring
    linarith
  linarith

/-- Theorem 3(1) Wiener Voigt upper endpoint (`eq:HS_order`):
For `L_r ≺ L₀⁺` and `0 ⪯ P₀ ⪯ (L₀⁺)⁻¹`, `L_HS f L_phase L₀⁺ P₀ ⪯ voigtMean f L_phase`. -/
theorem thm3_1_wiener_voigt {N : ℕ}
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (hL_pd : ∀ r, (L_phase r).PosDef)
    (L₀ P₀ : Matrix TotalIdx TotalIdx ℝ)
    (hL₀ : L₀.PosDef) (hP₀_nn : P₀.PosSemidef) (hP₀_le : MatrixLE P₀ L₀⁻¹)
    (hord : ∀ r, MatrixLT (L_phase r) L₀) :
    (voigtMean f L_phase).PosDef ∧ MatrixLE (L_HS f L_phase L₀ P₀) (voigtMean f L_phase) := by
  have hV_pd : (voigtMean f L_phase).PosDef := posDef_finset_sum f hf_pos hf_sum L_phase hL_pd
  let D : Fin N → Matrix TotalIdx TotalIdx ℝ := fun r => L₀ - L_phase r
  have hD_pd : ∀ r, (D r).PosDef := hord
  have hDr_sub_P_pd : ∀ r, ((D r)⁻¹ - P₀).PosDef := fun r => by
    have hD_lt_L0 : MatrixLT (D r) L₀ := by
      rw [MatrixLT]; convert hL_pd r using 1; ext i j; simp [D]
    have hL0inv_lt_Dinv : MatrixLT L₀⁻¹ (D r)⁻¹ := by
      rw [MatrixLT, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨(hD_pd r).inv.isHermitian.sub hL₀.inv.isHermitian, fun y hy => ?_⟩
      simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_pos]
      set x := L₀⁻¹.mulVec y; set z := (D r)⁻¹.mulVec y
      have hx : L₀.mulVec x = y := by dsimp [x]; rw [Matrix.mulVec_mulVec, matrix_posDef_mul_inv hL₀, Matrix.one_mulVec]
      have hz : (D r).mulVec z = y := by dsimp [z]; rw [Matrix.mulVec_mulVec, matrix_posDef_mul_inv (hD_pd r), Matrix.one_mulVec]
      have hx_ne : x ≠ 0 := fun h => hy (by rw [← hx, h, Matrix.mulVec_zero])
      have h1 : 0 < x ⬝ᵥ (L₀ - D r).mulVec x := by simpa [star_trivial] using hD_lt_L0.dotProduct_mulVec_pos hx_ne
      have h2 : 0 ≤ (x - z) ⬝ᵥ (D r).mulVec (x - z) := by simpa [star_trivial] using (hD_pd r).posSemidef.dotProduct_mulVec_nonneg (x - z)
      have hexp : (x - z) ⬝ᵥ (D r).mulVec (x - z) = x ⬝ᵥ (D r).mulVec x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ z := by
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        rw [hz, matrix_symm_dotProduct_mulVec (hD_pd r).isHermitian z x, hz, dotProduct_comm z y]; ring
      have hxy : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm x y
      have hxx : x ⬝ᵥ L₀.mulVec x = y ⬝ᵥ x := by rw [hx, dotProduct_comm]
      simp only [Matrix.sub_mulVec, dotProduct_sub] at h1
      linarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hD_pd r).inv.isHermitian.sub hP₀_nn.isHermitian, fun y hy => ?_⟩
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_pos]
    have h1 : y ⬝ᵥ L₀⁻¹.mulVec y < y ⬝ᵥ (D r)⁻¹.mulVec y := by
      have h := hL0inv_lt_Dinv.dotProduct_mulVec_pos hy; simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_pos] at h; exact h
    have h2 : y ⬝ᵥ P₀.mulVec y ≤ y ⬝ᵥ L₀⁻¹.mulVec y := by
      have h := hP₀_le.dotProduct_mulVec_nonneg y; simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg] at h; exact h
    linarith
  let B : Fin N → Matrix TotalIdx TotalIdx ℝ := fun r => ((D r)⁻¹ - P₀)⁻¹
  let S_p : Matrix TotalIdx TotalIdx ℝ := ∑ r : Fin N, f r • B r
  have hSp_pd : S_p.PosDef := posDef_finset_sum f hf_pos hf_sum B fun r => (hDr_sub_P_pd r).inv
  have hSpinv_add_P_pd : (S_p⁻¹ + P₀).PosDef := posDef_add_posSemidef hSp_pd.inv hP₀_nn
  have hneg_inv : ∀ M : Matrix TotalIdx TotalIdx ℝ, M.PosDef → (-M)⁻¹ = -(M⁻¹) := fun M hM => by
    apply Matrix.inv_eq_right_inv; rw [neg_mul_neg, matrix_posDef_mul_inv hM]
  have hLHS_eq : L_HS f L_phase L₀ P₀ = L₀ - (S_p⁻¹ + P₀)⁻¹ := by
    unfold L_HS
    dsimp only []
    have hS_eq : ∑ r : Fin N, f r • ((L_phase r - L₀)⁻¹ + P₀)⁻¹ = -S_p := by
      simp only [S_p, B, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : L_phase r - L₀ = -(D r) := by ext i j; simp [D]
      have h2 : (L_phase r - L₀)⁻¹ + P₀ = -((D r)⁻¹ - P₀) := by
        rw [h1, hneg_inv (D r) (hD_pd r)]; abel
      rw [h2, hneg_inv _ (hDr_sub_P_pd r), smul_neg]
    rw [hS_eq, hneg_inv S_p hSp_pd]
    have hsub : -S_p⁻¹ - P₀ = -(S_p⁻¹ + P₀) := by abel
    rw [hsub, hneg_inv _ hSpinv_add_P_pd, sub_eq_add_neg]
  refine ⟨hV_pd, ?_⟩
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hV_pd.isHermitian.sub (by rw [hLHS_eq]; exact hL₀.isHermitian.sub hSpinv_add_P_pd.inv.isHermitian), fun Xbar => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial, hLHS_eq]
  set τbar_star : TotalIdx → ℝ := -((S_p⁻¹ + P₀)⁻¹.mulVec Xbar)
  let τ_star : Fin N → TotalIdx → ℝ := fun r => -(B r).mulVec (Xbar + P₀.mulVec τbar_star)
  have hSpP_τbar : (S_p⁻¹ + P₀).mulVec τbar_star = -Xbar := by
    dsimp only [τbar_star]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hSpinv_add_P_pd, Matrix.one_mulVec]
  have hSp_eq : S_p.mulVec (Xbar + P₀.mulVec τbar_star) = -τbar_star := by
    have h1 : Xbar + P₀.mulVec τbar_star = -(S_p⁻¹.mulVec τbar_star) := by
      have h := hSpP_τbar; simp only [Matrix.add_mulVec] at h
      ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.neg_apply] at hi; simp only [Pi.add_apply, Pi.neg_apply]; linarith
    rw [h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hSp_pd, Matrix.one_mulVec]
  have hτbar_star_eq : ∑ r : Fin N, f r • τ_star r = τbar_star := by
    have h1 : ∑ r : Fin N, f r • τ_star r = -(∑ r : Fin N, f r • (B r).mulVec (Xbar + P₀.mulVec τbar_star)) := by
      simp only [τ_star, smul_neg, Finset.sum_neg_distrib]
    rw [h1, sum_smul_mulVec f B (Xbar + P₀.mulVec τbar_star)]
    change -(S_p.mulVec (Xbar + P₀.mulVec τbar_star)) = τbar_star
    rw [hSp_eq, neg_neg]
  let τ : Fin N → TotalIdx → ℝ := fun r => -((D r).mulVec Xbar)
  set τbar := ∑ r : Fin N, f r • τ r
  have hτbar_eq : τbar = (voigtMean f L_phase).mulVec Xbar - L₀.mulVec Xbar := by
    have h1 : ∀ r, τ r = (L_phase r).mulVec Xbar - L₀.mulVec Xbar := fun r => by
      simp only [τ, D, Matrix.sub_mulVec, neg_sub]
    simp only [τbar]
    simp_rw [h1, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hf_sum, one_smul, sum_smul_mulVec]
    rfl
  let δ : Fin N → TotalIdx → ℝ := fun r => τ r - τ_star r
  have hδbar : ∑ r : Fin N, f r • δ r = τbar - τbar_star := by
    simp only [δ, smul_sub, Finset.sum_sub_distrib, hτbar_star_eq]; rfl
  have hnn1 : 0 ≤ ∑ r : Fin N, f r * (δ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (δ r)) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hf_pos r).le
      (by simpa [star_trivial] using (hDr_sub_P_pd r).posSemidef.dotProduct_mulVec_nonneg (δ r))
  have hnn2 : 0 ≤ (τbar - τbar_star) ⬝ᵥ P₀.mulVec (τbar - τbar_star) := by
    simpa [star_trivial] using hP₀_nn.dotProduct_mulVec_nonneg (τbar - τbar_star)
  have hstat : ∀ r, ((D r)⁻¹ - P₀).mulVec (τ_star r) = -(Xbar + P₀.mulVec τbar_star) := fun r => by
    simp only [τ_star, B, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      matrix_posDef_mul_inv (hDr_sub_P_pd r), Matrix.one_mulVec]
  have hconv :
      Xbar ⬝ᵥ L₀.mulVec Xbar - Xbar ⬝ᵥ (S_p⁻¹ + P₀)⁻¹.mulVec Xbar ≤
      Xbar ⬝ᵥ L₀.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) +
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (D r)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar))) := by
    have hvar_id : ∀ (w : Fin N → TotalIdx → ℝ),
        let wbar := ∑ r : Fin N, f r • w r
        ∑ r : Fin N, f r * ((w r - wbar) ⬝ᵥ P₀.mulVec (w r - wbar)) =
          (∑ r : Fin N, f r * (w r ⬝ᵥ P₀.mulVec (w r))) - wbar ⬝ᵥ P₀.mulVec wbar := fun w => by
      intro wbar
      have ht : ∀ r, f r * ((w r - wbar) ⬝ᵥ P₀.mulVec (w r - wbar)) =
          f r * (w r ⬝ᵥ P₀.mulVec (w r)) - 2 * (f r * (w r ⬝ᵥ P₀.mulVec wbar)) +
            f r * (wbar ⬝ᵥ P₀.mulVec wbar) := fun r => by
        simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        rw [matrix_symm_dotProduct_mulVec hP₀_nn.isHermitian wbar (w r)]; ring
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hf_sum, one_mul,
        sum_smul_dotProduct]
      ring
    have hv1 := hvar_id τ
    have hv2 := hvar_id τ_star
    simp only [hτbar_star_eq] at hv2
    have hdiff_quad :
        (∑ r : Fin N, f r * (τ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ r))) + τbar ⬝ᵥ P₀.mulVec τbar -
        ((∑ r : Fin N, f r * (τ_star r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ_star r))) + τbar_star ⬝ᵥ P₀.mulVec τbar_star) =
        (∑ r : Fin N, f r * (δ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (δ r))) +
        (τbar - τbar_star) ⬝ᵥ P₀.mulVec (τbar - τbar_star) - 2 * ((τbar - τbar_star) ⬝ᵥ Xbar) := by
      have ht : ∀ r, τ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ r) - τ_star r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ_star r) =
          δ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (δ r) - 2 * (δ r ⬝ᵥ Xbar) - 2 * (δ r ⬝ᵥ P₀.mulVec τbar_star) := fun r => by
        have hs : τ r = τ_star r + δ r := by ext i; simp [δ]
        rw [hs]; simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [matrix_symm_dotProduct_mulVec (hDr_sub_P_pd r).isHermitian (τ_star r) (δ r), hstat r]
        simp only [neg_add, dotProduct_sub, dotProduct_neg, dotProduct_add]; ring
      have hsum_t : (∑ r : Fin N, f r * (τ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ r))) -
          (∑ r : Fin N, f r * (τ_star r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ_star r))) =
          (∑ r : Fin N, f r * (δ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (δ r))) -
          2 * ((τbar - τbar_star) ⬝ᵥ Xbar) - 2 * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec τbar_star) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∑ r : Fin N, (f r * (τ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ r)) -
              f r * (τ_star r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ_star r))) =
            ∑ r : Fin N, f r * (δ r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (δ r) -
              2 * (δ r ⬝ᵥ Xbar) - 2 * (δ r ⬝ᵥ P₀.mulVec τbar_star)) :=
          Finset.sum_congr rfl fun r _ => by rw [← mul_sub, ht r]
        rw [h1]; simp only [mul_sub, Finset.sum_sub_distrib]
        have hlin : ∀ v : TotalIdx → ℝ, ∑ r : Fin N, f r * (2 * (δ r ⬝ᵥ v)) = 2 * ((τbar - τbar_star) ⬝ᵥ v) := fun v => by
          have h := sum_smul_dotProduct f δ v
          rw [hδbar] at h
          rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [hlin Xbar, hlin (P₀.mulVec τbar_star)]
      have hPbar : τbar ⬝ᵥ P₀.mulVec τbar - τbar_star ⬝ᵥ P₀.mulVec τbar_star =
          (τbar - τbar_star) ⬝ᵥ P₀.mulVec (τbar - τbar_star) + 2 * ((τbar - τbar_star) ⬝ᵥ P₀.mulVec τbar_star) := by
        have hs : τbar = τbar_star + (τbar - τbar_star) := by ext i; simp
        conv_lhs => rw [hs]
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [matrix_symm_dotProduct_mulVec hP₀_nn.isHermitian τbar_star (τbar - τbar_star)]; ring
      linarith
    have hstar_val : (∑ r : Fin N, f r * (τ_star r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ_star r))) +
        τbar_star ⬝ᵥ P₀.mulVec τbar_star = -(τbar_star ⬝ᵥ Xbar) := by
      have ht : ∀ r, f r * (τ_star r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (τ_star r)) =
          -(f r * (τ_star r ⬝ᵥ Xbar)) - f r * (τ_star r ⬝ᵥ P₀.mulVec τbar_star) := fun r => by
        rw [hstat r, dotProduct_neg, dotProduct_add]; ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [sum_smul_dotProduct, sum_smul_dotProduct, hτbar_star_eq]; ring
    have hsplit_sub : ∀ (w : Fin N → TotalIdx → ℝ),
        ∑ r : Fin N, f r * (w r ⬝ᵥ ((D r)⁻¹ - P₀).mulVec (w r)) =
        (∑ r : Fin N, f r * (w r ⬝ᵥ (D r)⁻¹.mulVec (w r))) -
        (∑ r : Fin N, f r * (w r ⬝ᵥ P₀.mulVec (w r))) := fun w => by
      simp_rw [Matrix.sub_mulVec, dotProduct_sub, mul_sub, Finset.sum_sub_distrib]
    have hs1 := hsplit_sub τ
    have hsub_dot : (τbar - τbar_star) ⬝ᵥ Xbar = τbar ⬝ᵥ Xbar - τbar_star ⬝ᵥ Xbar := sub_dotProduct _ _ _
    have hneg_eval : -(Xbar ⬝ᵥ (S_p⁻¹ + P₀)⁻¹.mulVec Xbar) = τbar_star ⬝ᵥ Xbar := by
      simp only [τbar_star, dotProduct_comm _ Xbar, dotProduct_neg]
    linarith
  have hP0_nn_sum : 0 ≤ ∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀.mulVec (τ r - τbar)) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hf_pos r).le
      (by simpa [star_trivial] using hP₀_nn.dotProduct_mulVec_nonneg (τ r - τbar))
  have hD_eval : ∑ r : Fin N, f r * (τ r ⬝ᵥ (D r)⁻¹.mulVec (τ r)) =
      Xbar ⬝ᵥ L₀.mulVec Xbar - Xbar ⬝ᵥ (voigtMean f L_phase).mulVec Xbar := by
    have ht : ∀ r, τ r ⬝ᵥ (D r)⁻¹.mulVec (τ r) = Xbar ⬝ᵥ L₀.mulVec Xbar - Xbar ⬝ᵥ (L_phase r).mulVec Xbar := fun r => by
      have hinv : (D r)⁻¹.mulVec (τ r) = -Xbar := by
        simp only [τ, Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_posDef_inv_mul (hD_pd r), Matrix.one_mulVec]
      rw [hinv, dotProduct_neg, dotProduct_comm _ Xbar]
      simp only [τ, D, Matrix.sub_mulVec, dotProduct_neg, neg_neg, dotProduct_sub]
    simp_rw [ht, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hf_sum, one_mul]
    congr 1
    have hlin : ∑ r : Fin N, f r * (Xbar ⬝ᵥ (L_phase r).mulVec Xbar) =
        ∑ r : Fin N, f r * ((L_phase r).mulVec Xbar ⬝ᵥ Xbar) :=
      Finset.sum_congr rfl fun r _ => by rw [dotProduct_comm]
    rw [hlin, sum_smul_dotProduct, sum_smul_mulVec, dotProduct_comm]; rfl
  have hτbar_X : τbar ⬝ᵥ Xbar = Xbar ⬝ᵥ (voigtMean f L_phase).mulVec Xbar - Xbar ⬝ᵥ L₀.mulVec Xbar := by
    rw [hτbar_eq, sub_dotProduct, dotProduct_comm _ Xbar, dotProduct_comm _ Xbar]
  linarith

end HSWCore

/-! ## Section 2: Theorem 3(3) — Parasitic-Shunting Refinement -/

section Theorem3Part3

variable {H_mech H_EM : Type*}
  [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
  [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]

/-- Theorem 3(3)(i) & (ii): Single-port and operator-norm parasitic-shunting refinement.
Under electromagnetic leakage ratios `δ_e, δ_m ≥ 0` on the complementary phases for a port pair
`(u, v)`, replacing `k_p ↦ k̃_p = k_p / √(1 + δ_e)` and `k_m ↦ k̃_m = k_m / √(1 + δ_m)`
yields the tighter directional bound `|uᵀ α_eff v| / √((uᵀ κ_eff u)(vᵀ μ_eff v)) ≤ k_ME^*(k̃_p, k̃_m) ≤ k_ME^*(k_p, k_m)`
(strictly tighter whenever `k_p k_m > 0` and `δ_e + δ_m > 0`). -/
theorem thm3_3_parasitic_shunting (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    (hvar :
      letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
      let P_BC := S.V_BC.starProjection
      ∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
        let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
        ∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
          quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2)
    {δ_e δ_m : ℝ} (hδe : 0 ≤ δ_e) (hδm : 0 ≤ δ_m)
    (u v : Fin 3 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    -- Minimizer (E_m, H_m) for the normalized sign-flipped problem (u_hat, -v_hat) obeying leakage bounds:
    (h_leak :
      letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
      let P_BC := S.V_BC.starProjection
      ∀ (u_hat v_hat : EuclideanSpace ℝ (Fin 3)),
        (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1 →
        (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1 →
        0 < (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ) →
        (∃ c₁ : ℝ, c₁ > 0 ∧ (u_hat : Fin 3 → ℝ) = c₁ • u) →
        (∃ c₂ : ℝ, c₂ ≠ 0 ∧ (v_hat : Fin 3 → ℝ) = c₂ • v) →
        ∃ (E_m H_m : H_EM),
          E_m - S.ι_EM u_hat ∈ S.G_EM ∧ H_m - S.ι_EM (-v_hat) ∈ S.G_EM ∧
          ⟪E_m, S.κ_σ E_m⟫ + ⟪H_m, S.μ_σ H_m⟫ - ‖P_BC (S.aField E_m + S.bField H_m)‖ ^ 2 =
            2 * (1 - (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) ∧
          δ_e * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖S.aField E_m‖ ^ 2) ≤
            ⟪E_m - S.χ_p_EM E_m, S.κ_ε (E_m - S.χ_p_EM E_m)⟫ ∧
          δ_m * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖S.bField H_m‖ ^ 2) ≤
            ⟪H_m - S.χ_m_EM H_m, S.μ_ε (H_m - S.χ_m_EM H_m)⟫) :
    let kt_p := S.kp / Real.sqrt (1 + δ_e)
    let kt_m := S.km / Real.sqrt (1 + δ_m)
    |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) ≤
      kMEStar kt_p kt_m ∧
    kMEStar kt_p kt_m ≤ kMEStar S.kp S.km ∧
    (0 < S.kp * S.km → 0 < δ_e + δ_m → kMEStar kt_p kt_m < kMEStar S.kp S.km) := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  set P_BC := S.V_BC.starProjection
  intro kt_p kt_m
  have h1de : 1 ≤ 1 + δ_e := by linarith
  have h1dm : 1 ≤ 1 + δ_m := by linarith
  have hsq_de : 1 ≤ Real.sqrt (1 + δ_e) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + δ_e) := Real.sqrt_le_sqrt h1de
  have hsq_dm : 1 ≤ Real.sqrt (1 + δ_m) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + δ_m) := Real.sqrt_le_sqrt h1dm
  have hktp_nn : 0 ≤ kt_p := div_nonneg S.hkp_nonneg (by linarith)
  have hktm_nn : 0 ≤ kt_m := div_nonneg S.hkm_nonneg (by linarith)
  have hktp_le : kt_p ≤ S.kp := div_le_self S.hkp_nonneg hsq_de
  have hktm_le : kt_m ≤ S.km := div_le_self S.hkm_nonneg hsq_dm
  have hktp_lt : kt_p < 1 := lt_of_le_of_lt hktp_le S.hkp_lt
  have hktm_lt : kt_m < 1 := lt_of_le_of_lt hktm_le S.hkm_lt
  -- Comparison kMEStar kt_p kt_m ≤ kMEStar kp km (and strict when kp km > 0 and δ_e + δ_m > 0)
  have hmono : kMEStar kt_p kt_m ≤ kMEStar S.kp S.km := by
    by_cases hkp0 : S.kp = 0
    · have hkt0 : kt_p = 0 := by simp [kt_p, hkp0]
      simp [kMEStar, hkp0, hkt0]
    · by_cases hkm0 : S.km = 0
      · have hkt0 : kt_m = 0 := by simp [kt_m, hkm0]
        simp [kMEStar, hkm0, hkt0]
      · have hkp_pos : 0 < S.kp := lt_of_le_of_ne S.hkp_nonneg (Ne.symm hkp0)
        have hkm_pos : 0 < S.km := lt_of_le_of_ne S.hkm_nonneg (Ne.symm hkm0)
        have hktp_pos : 0 < kt_p := div_pos hkp_pos (by linarith)
        have hktm_pos : 0 < kt_m := div_pos hkm_pos (by linarith)
        have h1 : kMEStar kt_p kt_m ≤ kMEStar S.kp kt_m := by
          rcases lt_or_eq_of_le hktp_le with hlt | heq
          · exact (kMEStar_strictMono_left hktp_pos hlt S.hkp_lt hktm_pos hktm_lt).le
          · rw [heq]
        have h2 : kMEStar S.kp kt_m ≤ kMEStar S.kp S.km := by
          rcases lt_or_eq_of_le hktm_le with hlt | heq
          · exact (kMEStar_strictMono_right hkp_pos S.hkp_lt hktm_pos hlt S.hkm_lt).le
          · rw [heq]
        exact le_trans h1 h2
  have hstrict : 0 < S.kp * S.km → 0 < δ_e + δ_m → kMEStar kt_p kt_m < kMEStar S.kp S.km := by
    intro hkpm hδsum
    have hkp0 : 0 < S.kp := by nlinarith [S.hkp_nonneg, S.hkm_nonneg]
    have hkm0 : 0 < S.km := by nlinarith [S.hkp_nonneg, S.hkm_nonneg]
    have hktp_pos : 0 < kt_p := div_pos hkp0 (by linarith)
    have hktm_pos : 0 < kt_m := div_pos hkm0 (by linarith)
    by_cases hde_pos : 0 < δ_e
    · have hgt : 1 < Real.sqrt (1 + δ_e) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + δ_e) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hlt_p : kt_p < S.kp := div_lt_self hkp0 hgt
      have h1 : kMEStar kt_p kt_m < kMEStar S.kp kt_m :=
        kMEStar_strictMono_left hktp_pos hlt_p S.hkp_lt hktm_pos hktm_lt
      have h2 : kMEStar S.kp kt_m ≤ kMEStar S.kp S.km := by
        rcases lt_or_eq_of_le hktm_le with hlt | heq
        · exact (kMEStar_strictMono_right hkp0 S.hkp_lt hktm_pos hlt S.hkm_lt).le
        · rw [heq]
      exact lt_of_lt_of_le h1 h2
    · have hdm_pos : 0 < δ_m := by linarith
      have hgt : 1 < Real.sqrt (1 + δ_m) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + δ_m) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hlt_m : kt_m < S.km := div_lt_self hkm0 hgt
      have h1 : kMEStar kt_p kt_m ≤ kMEStar S.kp kt_m := by
        rcases lt_or_eq_of_le hktp_le with hlt | heq
        · exact (kMEStar_strictMono_left hktp_pos hlt S.hkp_lt hktm_pos hktm_lt).le
        · rw [heq]
      have h2 : kMEStar S.kp kt_m < kMEStar S.kp S.km :=
        kMEStar_strictMono_right hkp0 S.hkp_lt hktm_pos hlt_m S.hkm_lt
      exact lt_of_le_of_lt h1 h2
  -- Main directional bound
  have hku : 0 < u ⬝ᵥ κ_eff.mulVec u := by simpa [star_trivial] using hκ_pd.dotProduct_mulVec_pos hu
  have hmv : 0 < v ⬝ᵥ μ_eff.mulVec v := by simpa [star_trivial] using hμ_pd.dotProduct_mulVec_pos hv
  have hden : 0 < Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) :=
    Real.sqrt_pos.mpr (mul_pos hku hmv)
  refine ⟨?_, hmono, hstrict⟩
  by_cases hα0 : u ⬝ᵥ α_eff.mulVec v = 0
  · rw [hα0, abs_zero, zero_div]; exact kMEStar_nonneg hktp_nn hktp_lt hktm_nn hktm_lt
  · set sgn : ℝ := if 0 < u ⬝ᵥ α_eff.mulVec v then 1 else -1
    have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
    have hsgn_ne : sgn ≠ 0 := by simp only [sgn]; split_ifs <;> norm_num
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
    obtain ⟨E_m, H_m, hEm_mem, hHm_mem, hQm_eq, hleak_e, hleak_m⟩ :=
      h_leak u_hat v_hat hu1 hv1 hρ_pos
        ⟨1 / Real.sqrt (u ⬝ᵥ κ_eff.mulVec u), div_pos one_pos (Real.sqrt_pos.mpr hku), rfl⟩
        ⟨sgn / Real.sqrt (v ⬝ᵥ μ_eff.mulVec v), div_ne_zero hsgn_ne (Real.sqrt_pos.mpr hmv).ne', rfl⟩
    have hnegHm : (-H_m) - S.ι_EM v_hat ∈ S.G_EM := by
      have : (-H_m) - S.ι_EM v_hat = -(H_m - S.ι_EM (-v_hat)) := by rw [map_neg]; abel
      rw [this]; exact S.G_EM.neg_mem hHm_mem
    have htrial := hvar u_hat v_hat E_m (-H_m) hEm_mem hnegHm
    have hQp_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
        2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) +
        (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 2 * (1 + ρ) := by
      rw [hu1, hv1]; ring
    rw [hQp_val] at htrial
    set a_m := S.aField E_m
    set b_m := S.bField H_m
    set γ := ⟪a_m, P_BC b_m⟫
    have hb_neg : S.bField (-H_m) = -b_m := by simp only [MEContinuumSystem.bField, map_neg]; rfl
    have hμ_neg : ⟪-H_m, S.μ_σ (-H_m)⟫ = ⟪H_m, S.μ_σ H_m⟫ := by simp
    have hP_symm : ∀ x y : H_mech, ⟪P_BC x, y⟫ = ⟪x, P_BC y⟫ := fun x y => by
      have hx := S.V_BC.starProjection_inner_eq_zero x _ (S.V_BC.starProjection_apply_mem y)
      have hy : ⟪P_BC x, y - P_BC y⟫ = 0 := by
        rw [real_inner_comm]; exact S.V_BC.starProjection_inner_eq_zero y _ (S.V_BC.starProjection_apply_mem x)
      rw [inner_sub_left] at hx; rw [inner_sub_right] at hy; linarith
    have hP_diff : ‖P_BC (a_m + b_m)‖ ^ 2 - ‖P_BC (a_m - b_m)‖ ^ 2 = 4 * γ := by
      rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
      have hcross : ⟪P_BC a_m, P_BC b_m⟫ = γ := by rw [hP_symm, Submodule.starProjection_eq_self_iff.mpr (S.V_BC.starProjection_apply_mem _)]
      linarith
    have hγ_ge : ρ ≤ γ := by
      rw [hb_neg, hμ_neg, ← sub_eq_add_neg] at htrial
      linarith
    have hγ_pos : 0 < γ := lt_of_lt_of_le hρ_pos hγ_ge
    obtain ⟨ha_sq, hb_sq, hdetP, hdetU⟩ := orth_proj_gram_ineq S.V_BC (S.aField_orth_bField E_m H_m)
    have ha_pos : 0 < ‖a_m‖ ^ 2 := by
      by_contra h0
      have ha0 : a_m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      have : γ = 0 := by simp [γ, ha0]
      linarith
    have hb_pos : 0 < ‖b_m‖ ^ 2 := by
      by_contra h0
      have hb0 : b_m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      have : γ = 0 := by simp [γ, hb0]
      linarith
    have hkp_pos : 0 < S.kp := by
      have h := S.hkp_bound E_m
      by_contra h0
      have h0' : S.kp = 0 := le_antisymm (not_lt.mp h0) S.hkp_nonneg
      rw [h0', zero_pow two_ne_zero, zero_mul] at h
      exact absurd h (not_le.mpr ha_pos)
    have hkm_pos : 0 < S.km := by
      have h := S.hkm_bound H_m
      by_contra h0
      have h0' : S.km = 0 := le_antisymm (not_lt.mp h0) S.hkm_nonneg
      rw [h0', zero_pow two_ne_zero, zero_mul] at h
      exact absurd h (not_le.mpr hb_pos)
    have hktp_pos : 0 < kt_p := div_pos hkp_pos (by linarith)
    have hktm_pos : 0 < kt_m := div_pos hkm_pos (by linarith)
    have hktp_sq : kt_p ^ 2 = S.kp ^ 2 / (1 + δ_e) := by
      simp only [kt_p, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + δ_e)]
    have hktm_sq : kt_m ^ 2 = S.km ^ 2 / (1 + δ_m) := by
      simp only [kt_m, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + δ_m)]
    -- Use leakage bounds to boost energy lower bounds to ‖a_m‖² / kt_p² and ‖b_m‖² / kt_m²!
    obtain ⟨hκs, _⟩ := S.κ_σ_phase_split E_m
    obtain ⟨hμs, _⟩ := S.μ_σ_phase_split H_m
    have hκ_low : ‖a_m‖ ^ 2 / kt_p ^ 2 ≤ ⟪E_m, S.κ_σ E_m⟫ := by
      have hkp_b : ‖a_m‖ ^ 2 ≤ S.kp ^ 2 * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖a_m‖ ^ 2) := S.hkp_bound E_m
      have h1 : ‖a_m‖ ^ 2 / S.kp ^ 2 ≤ ⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖a_m‖ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hkp_pos)).mpr (by linarith)
      have h2 : (1 + δ_e) * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖a_m‖ ^ 2) ≤ ⟪E_m, S.κ_σ E_m⟫ := by
        linarith
      have h3 : (1 + δ_e) * (‖a_m‖ ^ 2 / S.kp ^ 2) = ‖a_m‖ ^ 2 / kt_p ^ 2 := by
        rw [hktp_sq]; field_simp [hkp_pos.ne', (by linarith : 1 + δ_e ≠ 0)]
      have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + δ_e)
      linarith
    have hμ_low : ‖b_m‖ ^ 2 / kt_m ^ 2 ≤ ⟪H_m, S.μ_σ H_m⟫ := by
      have hkm_b : ‖b_m‖ ^ 2 ≤ S.km ^ 2 * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖b_m‖ ^ 2) := S.hkm_bound H_m
      have h1 : ‖b_m‖ ^ 2 / S.km ^ 2 ≤ ⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖b_m‖ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hkm_pos)).mpr (by linarith)
      have h2 : (1 + δ_m) * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖b_m‖ ^ 2) ≤ ⟪H_m, S.μ_σ H_m⟫ := by
        linarith
      have h3 : (1 + δ_m) * (‖b_m‖ ^ 2 / S.km ^ 2) = ‖b_m‖ ^ 2 / kt_m ^ 2 := by
        rw [hktm_sq]; field_simp [hkm_pos.ne', (by linarith : 1 + δ_m ≠ 0)]
      have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + δ_m)
      linarith
    have hP_exp : ‖P_BC (a_m + b_m)‖ ^ 2 = ‖P_BC a_m‖ ^ 2 + ‖P_BC b_m‖ ^ 2 + 2 * γ := by
      rw [map_add, norm_add_sq_real]
      have hcross : ⟪P_BC a_m, P_BC b_m⟫ = γ := by rw [hP_symm, Submodule.starProjection_eq_self_iff.mpr (S.V_BC.starProjection_apply_mem _)]
      linarith
    have hQ_ineq : (‖P_BC a_m‖ ^ 2 + ‖a_m - P_BC a_m‖ ^ 2) / kt_p ^ 2 + 0 +
        (‖P_BC b_m‖ ^ 2 + ‖b_m - P_BC b_m‖ ^ 2) / kt_m ^ 2 + 0 -
        ‖P_BC a_m‖ ^ 2 - ‖P_BC b_m‖ ^ 2 - 2 * γ ≤ 2 * (1 - ρ) := by
      rw [← ha_sq, ← hb_sq]; linarith
    have hρ_le := (gram_amgm_ceiling_with_slack hktp_pos hktp_lt hktm_pos hktm_lt
      hρ_pos hγ_ge (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      le_rfl le_rfl hdetP hdetU hQ_ineq).1
    rwa [← hρ_eq]

/-- Theorem 3(3)(ii): Operator-norm parasitic-shunting refinement.
If the complementary-phase leakage bounds `(δ_e, δ_m)` hold for all nonzero port pairs
`(u, v)`, then `kMEEff κ_eff α_eff μ_eff ≤ kMEStar kt_p kt_m ≤ kMEStar S.kp S.km`. -/
theorem thm3_3_ii_operator_norm_refinement (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    (hvar :
      letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
      let P_BC := S.V_BC.starProjection
      ∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
        let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
        ∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
          quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2)
    {δ_e δ_m : ℝ} (hδe : 0 ≤ δ_e) (hδm : 0 ≤ δ_m)
    (h_leak_all :
      letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
      let P_BC := S.V_BC.starProjection
      ∀ (u v : Fin 3 → ℝ), u ≠ 0 → v ≠ 0 →
      ∀ (u_hat v_hat : EuclideanSpace ℝ (Fin 3)),
        (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1 →
        (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1 →
        0 < (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ) →
        (∃ c₁ : ℝ, c₁ > 0 ∧ (u_hat : Fin 3 → ℝ) = c₁ • u) →
        (∃ c₂ : ℝ, c₂ ≠ 0 ∧ (v_hat : Fin 3 → ℝ) = c₂ • v) →
        ∃ (E_m H_m : H_EM),
          E_m - S.ι_EM u_hat ∈ S.G_EM ∧ H_m - S.ι_EM (-v_hat) ∈ S.G_EM ∧
          ⟪E_m, S.κ_σ E_m⟫ + ⟪H_m, S.μ_σ H_m⟫ - ‖P_BC (S.aField E_m + S.bField H_m)‖ ^ 2 =
            2 * (1 - (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) ∧
          δ_e * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖S.aField E_m‖ ^ 2) ≤
            ⟪E_m - S.χ_p_EM E_m, S.κ_ε (E_m - S.χ_p_EM E_m)⟫ ∧
          δ_m * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖S.bField H_m‖ ^ 2) ≤
            ⟪H_m - S.χ_m_EM H_m, S.μ_ε (H_m - S.χ_m_EM H_m)⟫) :
    let kt_p := S.kp / Real.sqrt (1 + δ_e)
    let kt_m := S.km / Real.sqrt (1 + δ_m)
    kMEEff κ_eff α_eff μ_eff ≤ kMEStar kt_p kt_m ∧
    kMEStar kt_p kt_m ≤ kMEStar S.kp S.km := by
  intro kt_p kt_m
  have h1 : ∀ u v : Fin 3 → ℝ, u ≠ 0 → v ≠ 0 →
      |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) ≤
        kMEStar kt_p kt_m := fun u v hu hv =>
    (thm3_3_parasitic_shunting S κ_eff α_eff μ_eff hκ_pd hμ_pd hvar hδe hδm u v hu hv (h_leak_all u v hu hv)).1
  have hmono : kMEStar kt_p kt_m ≤ kMEStar S.kp S.km :=
    (thm3_3_parasitic_shunting S κ_eff α_eff μ_eff hκ_pd hμ_pd hvar hδe hδm
      (Pi.single 0 1) (Pi.single 0 1) (by intro h; have := congrFun h 0; simp at this)
      (by intro h; have := congrFun h 0; simp at this)
      (h_leak_all _ _ (by intro h; have := congrFun h 0; simp at this)
        (by intro h; have := congrFun h 0; simp at this))).2.1
  refine ⟨?_, hmono⟩
  unfold kMEEff
  refine csSup_le ?_ ?_
  · refine ⟨_, Pi.single 0 1, Pi.single 0 1, ?_, ?_, rfl⟩
    · intro h; have := congrFun h 0; simp at this
    · intro h; have := congrFun h 0; simp at this
  · rintro r ⟨u, v, hu, hv, rfl⟩
    exact h1 u v hu hv

end Theorem3Part3

end MultiferroicCeiling
