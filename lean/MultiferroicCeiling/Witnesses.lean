-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import MultiferroicCeiling.Lemma0
public import MultiferroicCeiling.Theorem1
public import MultiferroicCeiling.Theorem2
public import MultiferroicCeiling.Theorem3
public import MultiferroicCeiling.Theorem4
public import MultiferroicCeiling.Theorem5
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concrete Compiled Non-Vacuous Witnesses

Provides explicit, non-trivial, non-zero compiled witnesses for every foundation structure
defined in `MultiferroicCeiling.Defs`:
1. `witness_localConstitutiveData` — nonzero piezoelectric local tensor (`e ≠ 0`, `kp = 3/4`).
2. `witness_dualHomogSystem` — Hilbert-space homogenization system with `L = 2 • id`.
3. `witness_blockPortOperator` — coupled 2x2 SPD port operator with `portCoupling K ≥ 1/2 > 0`.
4. `witness_MEContinuumSystem` — genuine 2-phase strain-coupled composite (`kp = km = 3/4`,
   disjoint active phases, nonzero `e_adj (ι_EM e₀) ≠ 0` and `q_adj (ι_EM e₀) ≠ 0`).
5. `witness_finiteBodySystem` — finite 2-phase body in vacuum (`ε₀ = μ₀ = vol = 1`, `kt_p = kt_m = 3/4`).
6. `witness_causalSpectralMeasure` — Dirac spectral measure at `ω = 1` with rank-1 PSD matrix
   density and nonzero static coupling `α_0 0 0 = 2 ≠ 0`.
7. `witness_singleFreqViscoelastic` — 2-phase complex viscoelastic resonator with `Q_mp = Q_mm = 4`,
   `kp_ω = km_ω = 1/2`, and nonzero orthogonal active forcings `a_tilde, b_tilde`.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix MeasureTheory

private lemma hprod_fst {α β : Type*} (a : α) (b : β) : (WithLp.toLp 2 (a, b)).fst = a := rfl
private lemma hprod_snd {α β : Type*} (a : α) (b : β) : (WithLp.toLp 2 (a, b)).snd = b := rfl

private lemma r_inner (a b : ℝ) : ⟪a, b⟫ = a * b := mul_comm b a

private lemma hprodC_norm_sq (p : HProd ℂ ℂ) : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
  have h1 : RCLike.re (inner ℂ p p) = ‖p‖ ^ 2 := inner_self_eq_norm_sq p
  have h2 : RCLike.re (inner ℂ p.fst p.fst) = ‖p.fst‖ ^ 2 := inner_self_eq_norm_sq p.fst
  have h3 : RCLike.re (inner ℂ p.snd p.snd) = ‖p.snd‖ ^ 2 := inner_self_eq_norm_sq p.snd
  rw [← h1, WithLp.prod_inner_apply, map_add]
  change RCLike.re (inner ℂ p.fst p.fst) + RCLike.re (inner ℂ p.snd p.snd) = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
  rw [h2, h3]

/-! ## 1. Non-Trivial `LocalConstitutiveData` Witness (`e ≠ 0`) -/

/-- Piezoelectric stress matrix with single nonzero entry `e_{0,0} = 1`. -/
def witnessE : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

lemma witnessE_ne_zero : witnessE ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [witnessE] at this

/-- Non-trivial pointwise `LocalConstitutiveData` with `C = I_6`, `κ_ε = μ_ε = I_3`,
`e = witnessE ≠ 0`, `q = 0`, `kp = 3/4`, `km = 0`. -/
noncomputable def witness_localConstitutiveData : LocalConstitutiveData where
  C := 1
  κ_ε := 1
  μ_ε := 1
  e := witnessE
  q := 0
  c_min := 1
  c_max := 1
  κ_min := 1
  κ_max := 1
  μ_min := 1
  μ_max := 1
  kp := 3 / 4
  km := 0
  hc_pos := by norm_num
  hc_le := le_rfl
  hκ_pos := by norm_num
  hκ_le := le_rfl
  hμ_pos := by norm_num
  hμ_le := le_rfl
  hkp_nonneg := by norm_num
  hkp_lt := by norm_num
  hkm_nonneg := le_rfl
  hkm_lt := by norm_num
  hC_symm := Matrix.isHermitian_one
  hκ_symm := Matrix.isHermitian_one
  hμ_symm := Matrix.isHermitian_one
  hC_lower := by rw [MatrixLE, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  hC_upper := by rw [MatrixLE, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  hκ_lower := by rw [MatrixLE, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  hκ_upper := by rw [MatrixLE, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  hμ_lower := by rw [MatrixLE, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  hμ_upper := by rw [MatrixLE, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  h_disjoint := by simp
  hkp_bound := by
    rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hinv1 : (1 : Matrix (Fin 6) (Fin 6) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    have heet : witnessE * (1 : Matrix (Fin 6) (Fin 6) ℝ)⁻¹ * witnessEᵀ =
        Matrix.of fun i j : Fin 3 => if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
      rw [hinv1, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [witnessE, Matrix.mul_apply, Fin.sum_univ_succ]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, heet]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · rw [heet, star_trivial]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
      have h0 : x ⬝ᵥ (Matrix.of fun i j : Fin 3 => if i = 0 ∧ j = 0 then (1 : ℝ) else 0).mulVec x =
          (x 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      have hx : x ⬝ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        simp [dotProduct, Fin.sum_univ_three]; ring
      rw [h0, hx]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  hkm_bound := by
    rw [MatrixLE]
    simp only [zero_pow two_ne_zero, sub_zero, one_smul, Matrix.zero_mul, add_zero, sub_self]
    exact Matrix.PosSemidef.zero

/-! ## 2. Non-Trivial `DualHomogSystem` Witness -/

/-- Non-trivial `DualHomogSystem` on `EuclideanSpace ℝ TotalIdx` with `L = 2 • id`. -/
noncomputable def witness_dualHomogSystem : DualHomogSystem (EuclideanSpace ℝ TotalIdx) where
  ι₀ := ContinuousLinearMap.id ℝ _
  E₀ := ⊥
  S₀ := ⊥
  L := (2 : ℝ) • ContinuousLinearMap.id ℝ _
  ℓ_min := 2
  ℓ_max := 2
  hℓ_pos := by norm_num
  hℓ_le := le_rfl
  hι_isom := fun _ _ => rfl
  hE_closed := Submodule.isClosed_of_finiteDimensional ⊥
  hS_closed := Submodule.isClosed_of_finiteDimensional ⊥
  hE_orth_const := fun _ e he => by
    have he0 : e = 0 := by simpa using he
    rw [he0, inner_zero_right]
  hS_orth_const := fun _ s hs => by
    have hs0 : s = 0 := by simpa using hs
    rw [hs0, inner_zero_right]
  hES_orth := fun e he _ _ => by
    have he0 : e = 0 := by simpa using he
    rw [he0, inner_zero_left]
  h_decomp := fun v => ⟨v, 0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
  hL_symm := fun x y => by simp [inner_smul_left, inner_smul_right]
  hL_lower := fun x => by
    change 2 * ‖x‖ ^ 2 ≤ ⟪(2 : ℝ) • x, x⟫
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  hL_upper := fun x => by
    change ⟪(2 : ℝ) • x, x⟫ ≤ 2 * ‖x‖ ^ 2
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]

/-! ## 3. Non-Trivial `BlockPortOperator` Witness (`ρ(K) ≥ 1/2 > 0`) -/

/-- Coupled 2x2 SPD operator `K (x, y) = (2x + y, x + 2y)` on `HProd ℝ ℝ`. -/
noncomputable def witness_blockPortOp_map : HProd ℝ ℝ →L[ℝ] HProd ℝ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (2 * p.fst + p.snd, p.fst + 2 * p.snd)
      map_add' := fun p q => hprod_ext (by simp [hprod_fst]; ring) (by simp [hprod_snd]; ring)
      map_smul' := fun r p => hprod_ext (by simp [hprod_fst]; ring) (by simp [hprod_snd]; ring) }
    3 (fun p => by
      change ‖WithLp.toLp 2 (2 * p.fst + p.snd, p.fst + 2 * p.snd)‖ ≤ 3 * ‖p‖
      have hsq : ‖WithLp.toLp 2 (2 * p.fst + p.snd, p.fst + 2 * p.snd)‖ ^ 2 ≤ (3 * ‖p‖) ^ 2 := by
        rw [hprod_norm_sq, mul_pow, hprod_norm_sq]
        simp only [hprod_fst, hprod_snd, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (p.fst - p.snd)]
      nlinarith [norm_nonneg (WithLp.toLp 2 (2 * p.fst + p.snd, p.fst + 2 * p.snd)), norm_nonneg p])

noncomputable def witness_blockPortOperator : BlockPortOperator ℝ ℝ where
  K := witness_blockPortOp_map
  c_min := 1
  hc_pos := by norm_num
  hK_symm := fun p q => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [witness_blockPortOp_map, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, r_inner]
    change (2 * p.fst + p.snd) * q.fst + (p.fst + 2 * p.snd) * q.snd =
      p.fst * (2 * q.fst + q.snd) + p.snd * (q.fst + 2 * q.snd)
    ring
  hK_coercive := fun p => by
    rw [one_mul, hprod_norm_sq, WithLp.prod_inner_apply]
    simp only [witness_blockPortOp_map, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, r_inner, Real.norm_eq_abs, sq_abs]
    change p.fst ^ 2 + p.snd ^ 2 ≤ (2 * p.fst + p.snd) * p.fst + (p.fst + 2 * p.snd) * p.snd
    nlinarith [sq_nonneg (p.fst + p.snd)]

lemma witness_blockPortOperator_coupling_pos :
    (1 / 2 : ℝ) ≤ portCoupling witness_blockPortOperator.K := by
  have hmem : (1 / 2 : ℝ) ∈ { r : ℝ | ∃ (x₁ : ℝ) (x₂ : ℝ), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (x₁, (0 : ℝ)), witness_blockPortOperator.K (WithLp.toLp 2 ((0 : ℝ), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : ℝ)), witness_blockPortOperator.K (WithLp.toLp 2 (x₁, (0 : ℝ)))⟫ *
          ⟪WithLp.toLp 2 ((0 : ℝ), x₂), witness_blockPortOperator.K (WithLp.toLp 2 ((0 : ℝ), x₂))⟫) } := by
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    simp only [witness_blockPortOperator, witness_blockPortOp_map, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply, WithLp.ofLp_toLp, r_inner]
    change (1 / 2 : ℝ) = |1 * (2 * 0 + 1) + 0 * (0 + 2 * 1)| /
      Real.sqrt ((1 * (2 * 1 + 0) + 0 * (1 + 2 * 0)) * (0 * (2 * 0 + 1) + 1 * (0 + 2 * 1)))
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hbdd : BddAbove { r : ℝ | ∃ (x₁ : ℝ) (x₂ : ℝ), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (x₁, (0 : ℝ)), witness_blockPortOperator.K (WithLp.toLp 2 ((0 : ℝ), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : ℝ)), witness_blockPortOperator.K (WithLp.toLp 2 (x₁, (0 : ℝ)))⟫ *
          ⟪WithLp.toLp 2 ((0 : ℝ), x₂), witness_blockPortOperator.K (WithLp.toLp 2 ((0 : ℝ), x₂))⟫) } := by
    refine ⟨1, ?_⟩
    rintro r ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    simp only [witness_blockPortOperator, witness_blockPortOp_map, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply, WithLp.ofLp_toLp, r_inner]
    change |x₁ * (2 * 0 + x₂) + 0 * (0 + 2 * x₂)| /
      Real.sqrt ((x₁ * (2 * x₁ + 0) + 0 * (x₁ + 2 * 0)) * (0 * (2 * 0 + x₂) + x₂ * (0 + 2 * x₂))) ≤ 1
    rw [show x₁ * (2 * 0 + x₂) + 0 * (0 + 2 * x₂) = x₁ * x₂ by ring,
      show (x₁ * (2 * x₁ + 0) + 0 * (x₁ + 2 * 0)) * (0 * (2 * 0 + x₂) + x₂ * (0 + 2 * x₂)) =
        (2 * x₁ * x₂) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hden : 0 < 2 * |x₁| * |x₂| := by positivity
    rw [div_le_one hden]
    nlinarith [abs_pos.mpr hx₁, abs_pos.mpr hx₂]
  exact le_csSup hbdd hmem

/-! ## 4. Shared 2-Phase Helpers on `HProd ℝ ℝ` and `HProd ℝ³ ℝ³` -/

noncomputable def projFstR : HProd ℝ ℝ →L[ℝ] HProd ℝ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (p.fst, (0 : ℝ))
      map_add' := fun _ _ => hprod_ext (by simp [hprod_fst]) (by simp [hprod_snd])
      map_smul' := fun _ _ => hprod_ext (by simp [hprod_fst]) (by simp [hprod_snd]) }
    1 (fun p => by
      change ‖WithLp.toLp 2 (p.fst, (0 : ℝ))‖ ≤ 1 * ‖p‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (p.fst, (0 : ℝ))‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]; simp [hprod_fst, hprod_snd]; exact sq_nonneg p.snd
      nlinarith [norm_nonneg (WithLp.toLp 2 (p.fst, (0 : ℝ))), norm_nonneg p])

noncomputable def projSndR : HProd ℝ ℝ →L[ℝ] HProd ℝ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ((0 : ℝ), p.snd)
      map_add' := fun _ _ => hprod_ext (by simp [hprod_fst]) (by simp [hprod_snd])
      map_smul' := fun _ _ => hprod_ext (by simp [hprod_fst]) (by simp [hprod_snd]) }
    1 (fun p => by
      change ‖WithLp.toLp 2 ((0 : ℝ), p.snd)‖ ≤ 1 * ‖p‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((0 : ℝ), p.snd)‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]; simp [hprod_fst, hprod_snd]; exact sq_nonneg p.fst
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), p.snd)), norm_nonneg p])

noncomputable def projFstE3 :
    HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (p.fst, (0 : EuclideanSpace ℝ (Fin 3)))
      map_add' := fun _ _ => hprod_ext rfl (add_zero _).symm
      map_smul' := fun _ _ => hprod_ext rfl (smul_zero _).symm }
    1 (fun p => by
      change ‖WithLp.toLp 2 (p.fst, (0 : EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 * ‖p‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (p.fst, (0 : EuclideanSpace ℝ (Fin 3)))‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]; simp [hprod_fst, hprod_snd]
      nlinarith [norm_nonneg (WithLp.toLp 2 (p.fst, (0 : EuclideanSpace ℝ (Fin 3)))), norm_nonneg p])

noncomputable def projSndE3 :
    HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), p.snd)
      map_add' := fun _ _ => hprod_ext (add_zero _).symm rfl
      map_smul' := fun _ _ => hprod_ext (smul_zero _).symm rfl }
    1 (fun p => by
      change ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), p.snd)‖ ≤ 1 * ‖p‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), p.snd)‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]; simp [hprod_fst, hprod_snd]
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), p.snd)), norm_nonneg p])

noncomputable def witness_e0 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

lemma witness_e0_norm : ‖witness_e0‖ = 1 := by
  simp [witness_e0]

noncomputable def witness_ιEM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  let c_s : ℝ := 1 / Real.sqrt 2
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (c_s • u, c_s • u)
      map_add' := fun _ _ => hprod_ext (smul_add _ _ _) (smul_add _ _ _)
      map_smul' := fun _ _ => hprod_ext (smul_comm _ _ _) (smul_comm _ _ _) }
    1 (fun u => by
      change ‖WithLp.toLp 2 (c_s • u, c_s • u)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (c_s • u, c_s • u)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [hprod_norm_sq]
        simp only [hprod_fst, hprod_snd, norm_smul, mul_pow,
          Real.norm_of_nonneg (by positivity : 0 ≤ c_s)]
        have hc2 : c_s ^ 2 = 1 / 2 := by simp [c_s, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hc2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 (c_s • u, c_s • u)), norm_nonneg u])

noncomputable def witness_eOp :
    HProd ℝ ℝ →L[ℝ] HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun σ => WithLp.toLp 2 (σ.fst • witness_e0, (0 : EuclideanSpace ℝ (Fin 3)))
      map_add' := fun _ _ => hprod_ext (add_smul _ _ _) (add_zero _).symm
      map_smul' := fun _ _ => hprod_ext (mul_smul _ _ _) (smul_zero _).symm }
    1 (fun σ => by
      change ‖WithLp.toLp 2 (σ.fst • witness_e0, (0 : EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 * ‖σ‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (σ.fst • witness_e0, (0 : EuclideanSpace ℝ (Fin 3)))‖ ^ 2 ≤ ‖σ‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]
        simp [norm_smul, witness_e0_norm]
        exact sq_nonneg σ.snd
      nlinarith [norm_nonneg (WithLp.toLp 2 (σ.fst • witness_e0, (0 : EuclideanSpace ℝ (Fin 3)))), norm_nonneg σ])

noncomputable def witness_eAdj :
    HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) →L[ℝ] HProd ℝ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun E => WithLp.toLp 2 (⟪witness_e0, E.fst⟫, (0 : ℝ))
      map_add' := fun _ _ => hprod_ext (inner_add_right _ _ _) (add_zero _).symm
      map_smul' := fun _ _ => hprod_ext (inner_smul_right _ _ _) (smul_zero _).symm }
    1 (fun E => by
      change ‖WithLp.toLp 2 (⟪witness_e0, E.fst⟫, (0 : ℝ))‖ ≤ 1 * ‖E‖
      rw [one_mul]
      have hcs : |⟪witness_e0, E.fst⟫| ≤ ‖E.fst‖ := by
        have h := abs_real_inner_le_norm witness_e0 E.fst
        rwa [witness_e0_norm, one_mul] at h
      have hsq : ‖WithLp.toLp 2 (⟪witness_e0, E.fst⟫, (0 : ℝ))‖ ^ 2 ≤ ‖E‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]
        simp only [hprod_fst, hprod_snd, norm_zero, zero_pow two_ne_zero, add_zero,
          Real.norm_eq_abs]
        nlinarith [abs_nonneg ⟪witness_e0, E.fst⟫, norm_nonneg E.fst, sq_nonneg ‖E.snd‖]
      nlinarith [norm_nonneg (WithLp.toLp 2 (⟪witness_e0, E.fst⟫, (0 : ℝ))), norm_nonneg E])

noncomputable def witness_qOp :
    HProd ℝ ℝ →L[ℝ] HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun σ => WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), σ.snd • witness_e0)
      map_add' := fun _ _ => hprod_ext (add_zero _).symm (add_smul _ _ _)
      map_smul' := fun _ _ => hprod_ext (smul_zero _).symm (mul_smul _ _ _) }
    1 (fun σ => by
      change ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), σ.snd • witness_e0)‖ ≤ 1 * ‖σ‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), σ.snd • witness_e0)‖ ^ 2 ≤ ‖σ‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]
        simp [norm_smul, witness_e0_norm]
        exact sq_nonneg σ.fst
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), σ.snd • witness_e0)), norm_nonneg σ])

noncomputable def witness_qAdj :
    HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) →L[ℝ] HProd ℝ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H => WithLp.toLp 2 ((0 : ℝ), ⟪witness_e0, H.snd⟫)
      map_add' := fun _ _ => hprod_ext (add_zero _).symm (inner_add_right _ _ _)
      map_smul' := fun _ _ => hprod_ext (smul_zero _).symm (inner_smul_right _ _ _) }
    1 (fun H => by
      change ‖WithLp.toLp 2 ((0 : ℝ), ⟪witness_e0, H.snd⟫)‖ ≤ 1 * ‖H‖
      rw [one_mul]
      have hcs : |⟪witness_e0, H.snd⟫| ≤ ‖H.snd‖ := by
        have h := abs_real_inner_le_norm witness_e0 H.snd
        rwa [witness_e0_norm, one_mul] at h
      have hsq : ‖WithLp.toLp 2 ((0 : ℝ), ⟪witness_e0, H.snd⟫)‖ ^ 2 ≤ ‖H‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]
        simp only [hprod_fst, hprod_snd, norm_zero, zero_pow two_ne_zero, zero_add,
          Real.norm_eq_abs]
        nlinarith [abs_nonneg ⟪witness_e0, H.snd⟫, norm_nonneg H.snd, sq_nonneg ‖H.fst‖]
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), ⟪witness_e0, H.snd⟫)), norm_nonneg H])

/-! ## 5. Non-Trivial 2-Phase `MEContinuumSystem` Witness (`kp = km = 3/4`, disjoint active phases) -/

/-- Non-trivial 2-phase `MEContinuumSystem` with `H_mech = HProd ℝ ℝ`,
`H_EM = HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))`,
`E_BC = span{(1, 1)}`, `kp = km = 3/4`, and nonzero orthogonal active couplings. -/
noncomputable def witness_MEContinuumSystem :
    MEContinuumSystem (HProd ℝ ℝ) (HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) where
  ι_EM := witness_ιEM
  G_EM := ⊥
  E_BC := Submodule.span ℝ {WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))}
  s_half := ContinuousLinearEquiv.refl ℝ (HProd ℝ ℝ)
  χ_p := projFstR
  χ_m := projSndR
  χ_p_EM := projFstE3
  χ_m_EM := projSndE3
  e := witness_eOp
  e_adj := witness_eAdj
  q := witness_qOp
  q_adj := witness_qAdj
  κ_ε := ContinuousLinearMap.id ℝ _
  μ_ε := ContinuousLinearMap.id ℝ _
  s_min := 1
  κ_min := 1
  μ_min := 1
  kp := 3 / 4
  km := 3 / 4
  hs_pos := by norm_num
  hκ_pos := by norm_num
  hμ_pos := by norm_num
  hkp_nonneg := by norm_num
  hkp_lt := by norm_num
  hkm_nonneg := by norm_num
  hkm_lt := by norm_num
  hι_isom := fun u v => by
    rw [WithLp.prod_inner_apply]
    change ⟪(1 / Real.sqrt 2 : ℝ) • u, (1 / Real.sqrt 2 : ℝ) • v⟫ +
      ⟪(1 / Real.sqrt 2 : ℝ) • u, (1 / Real.sqrt 2 : ℝ) • v⟫ = ⟪u, v⟫
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hc2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    calc (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2) * ⟪u, v⟫) +
          (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * ⟪u, v⟫)
        = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * ⟪u, v⟫ := by ring
      _ = ⟪u, v⟫ := by rw [hc2]; ring
  hG_closed := Submodule.isClosed_of_finiteDimensional ⊥
  hG_orth_const := fun _ g hg => by
    have hg0 : g = 0 := by simpa using hg
    rw [hg0, inner_zero_right]
  hE_closed := Submodule.isClosed_of_finiteDimensional _
  hs_symm := fun _ _ => rfl
  hs_coercive := fun x => by change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫; rw [one_mul, real_inner_self_eq_norm_sq]
  hχp_symm := fun x y => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [projFstR, hprod_fst, hprod_snd]
  hχp_idem := fun _ => hprod_ext (by simp [projFstR, hprod_fst]) (by simp [projFstR, hprod_snd])
  hχm_symm := fun x y => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [projSndR, hprod_fst, hprod_snd]
  hχm_idem := fun _ => hprod_ext (by simp [projSndR, hprod_fst]) (by simp [projSndR, hprod_snd])
  hχ_disjoint := fun _ => hprod_ext (by simp [projFstR, projSndR, hprod_fst]) (by simp [projFstR, projSndR, hprod_snd])
  hχp_comm_s := fun _ => rfl
  hχm_comm_s := fun _ => rfl
  hχpEM_symm := fun x y => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [projFstE3, hprod_fst, hprod_snd]
  hχpEM_idem := fun _ => hprod_ext (by simp [projFstE3, hprod_fst]) (by simp [projFstE3, hprod_snd])
  hχmEM_symm := fun x y => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [projSndE3, hprod_fst, hprod_snd]
  hχmEM_idem := fun _ => hprod_ext (by simp [projSndE3, hprod_fst]) (by simp [projSndE3, hprod_snd])
  hχEM_disjoint := fun _ => hprod_ext (by simp [projFstE3, projSndE3, hprod_fst]) (by simp [projFstE3, projSndE3, hprod_snd])
  he_adj := fun σ E => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪σ.fst • witness_e0, E.fst⟫ + ⟪(0 : EuclideanSpace ℝ (Fin 3)), E.snd⟫ =
      ⟪σ.fst, ⟪witness_e0, E.fst⟫⟫ + ⟪σ.snd, (0 : ℝ)⟫
    simp only [inner_smul_left, RCLike.conj_to_real, inner_zero_left, inner_zero_right, add_zero, r_inner]
  hq_adj := fun σ H => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(0 : EuclideanSpace ℝ (Fin 3)), H.fst⟫ + ⟪σ.snd • witness_e0, H.snd⟫ =
      ⟪σ.fst, (0 : ℝ)⟫ + ⟪σ.snd, ⟪witness_e0, H.snd⟫⟫
    simp only [inner_smul_left, RCLike.conj_to_real, inner_zero_left, inner_zero_right, zero_add, add_zero, r_inner]
  he_supp_out := fun _ => hprod_ext (by simp [projFstR, witness_eAdj, hprod_fst]) (by simp [projFstR, witness_eAdj, hprod_snd])
  he_supp_in := fun _ => hprod_ext (by simp [projFstE3, witness_eAdj, hprod_fst]) (by simp [projFstE3, witness_eAdj, hprod_snd])
  hq_supp_out := fun _ => hprod_ext (by simp [projSndR, witness_qAdj, hprod_fst]) (by simp [projSndR, witness_qAdj, hprod_snd])
  hq_supp_in := fun _ => hprod_ext (by simp [projSndE3, witness_qAdj, hprod_fst]) (by simp [projSndE3, witness_qAdj, hprod_snd])
  hκε_symm := fun _ _ => rfl
  hκε_coercive := fun x => by change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫; rw [one_mul, real_inner_self_eq_norm_sq]
  hκε_comm_p := fun _ => rfl
  hμε_symm := fun _ _ => rfl
  hμε_coercive := fun x => by change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫; rw [one_mul, real_inner_self_eq_norm_sq]
  hμε_comm_m := fun _ => rfl
  hkp_bound := fun E => by
    have hcs : |⟪witness_e0, E.fst⟫| ≤ ‖E.fst‖ := by
      have h := abs_real_inner_le_norm witness_e0 E.fst; rwa [witness_e0_norm, one_mul] at h
    have hnorm : ‖(ContinuousLinearEquiv.refl ℝ (HProd ℝ ℝ)) (witness_eAdj E)‖ ^ 2 = ⟪witness_e0, E.fst⟫ ^ 2 := by
      rw [ContinuousLinearEquiv.refl_apply, hprod_norm_sq]
      simp [witness_eAdj, hprod_fst, hprod_snd, Real.norm_eq_abs, sq_abs]
    have hE_norm : ⟪projFstE3 E, (ContinuousLinearMap.id ℝ _) (projFstE3 E)⟫ = ‖E.fst‖ ^ 2 := by
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hprod_norm_sq]
      simp [projFstE3, hprod_fst, hprod_snd]
    rw [hnorm, hE_norm]
    have hsq : ⟪witness_e0, E.fst⟫ ^ 2 ≤ ‖E.fst‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪witness_e0, E.fst⟫, norm_nonneg E.fst, sq_abs ⟪witness_e0, E.fst⟫]
    nlinarith [sq_nonneg ⟪witness_e0, E.fst⟫, sq_nonneg ‖E.fst‖]
  hkm_bound := fun H => by
    have hcs : |⟪witness_e0, H.snd⟫| ≤ ‖H.snd‖ := by
      have h := abs_real_inner_le_norm witness_e0 H.snd; rwa [witness_e0_norm, one_mul] at h
    have hnorm : ‖(ContinuousLinearEquiv.refl ℝ (HProd ℝ ℝ)) (witness_qAdj H)‖ ^ 2 = ⟪witness_e0, H.snd⟫ ^ 2 := by
      rw [ContinuousLinearEquiv.refl_apply, hprod_norm_sq]
      simp [witness_qAdj, hprod_fst, hprod_snd, Real.norm_eq_abs, sq_abs]
    have hH_norm : ⟪projSndE3 H, (ContinuousLinearMap.id ℝ _) (projSndE3 H)⟫ = ‖H.snd‖ ^ 2 := by
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hprod_norm_sq]
      simp [projSndE3, hprod_fst, hprod_snd]
    rw [hnorm, hH_norm]
    have hsq : ⟪witness_e0, H.snd⟫ ^ 2 ≤ ‖H.snd‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪witness_e0, H.snd⟫, norm_nonneg H.snd, sq_abs ⟪witness_e0, H.snd⟫]
    nlinarith [sq_nonneg ⟪witness_e0, H.snd⟫, sq_nonneg ‖H.snd‖]

/-! ## 6. Non-Trivial 2-Phase `FiniteBodySystem` Witness (`ε₀ = μ₀ = vol = 1`, `kt_p = kt_m = 3/4`) -/

noncomputable def witness_finiteBodySystem :
    FiniteBodySystem (HProd ℝ ℝ)
      (HProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) where
  ι_body := witness_ιEM
  grad_body := witness_ιEM
  S_free := Submodule.span ℝ {WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ))}
  s_half := ContinuousLinearEquiv.refl ℝ (HProd ℝ ℝ)
  χ_p := projFstR
  χ_m := projSndR
  χ_p_body := projFstE3
  χ_m_body := projSndE3
  e := witness_eOp
  e_adj := witness_eAdj
  q := witness_qOp
  q_adj := witness_qAdj
  Δκ_ε := ContinuousLinearMap.id ℝ _
  Δμ_ε := ContinuousLinearMap.id ℝ _
  ε₀ := 1
  μ₀ := 1
  vol := 1
  s_min := 1
  kt_p := 3 / 4
  kt_m := 3 / 4
  hε₀_pos := by norm_num
  hμ₀_pos := by norm_num
  hvol_pos := by norm_num
  hs_pos := by norm_num
  hktp_nonneg := by norm_num
  hktp_lt := by norm_num
  hktm_nonneg := by norm_num
  hktm_lt := by norm_num
  hι_norm := fun u v => by
    rw [one_mul]; exact witness_MEContinuumSystem.hι_isom u v
  hS_closed := Submodule.isClosed_of_finiteDimensional _
  hs_symm := fun _ _ => rfl
  hs_coercive := fun x => by change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫; rw [one_mul, real_inner_self_eq_norm_sq]
  hχp_symm := witness_MEContinuumSystem.hχp_symm
  hχp_idem := witness_MEContinuumSystem.hχp_idem
  hχm_symm := witness_MEContinuumSystem.hχm_symm
  hχm_idem := witness_MEContinuumSystem.hχm_idem
  hχ_disjoint := witness_MEContinuumSystem.hχ_disjoint
  hχp_comm_s := fun _ => rfl
  hχm_comm_s := fun _ => rfl
  hχpB_symm := witness_MEContinuumSystem.hχpEM_symm
  hχpB_idem := witness_MEContinuumSystem.hχpEM_idem
  hχmB_symm := witness_MEContinuumSystem.hχmEM_symm
  hχmB_idem := witness_MEContinuumSystem.hχmEM_idem
  hχB_disjoint := witness_MEContinuumSystem.hχEM_disjoint
  he_adj := witness_MEContinuumSystem.he_adj
  hq_adj := witness_MEContinuumSystem.hq_adj
  he_supp_out := witness_MEContinuumSystem.he_supp_out
  he_supp_in := witness_MEContinuumSystem.he_supp_in
  hq_supp_out := witness_MEContinuumSystem.hq_supp_out
  hq_supp_in := witness_MEContinuumSystem.hq_supp_in
  hΔκε_symm := fun _ _ => rfl
  hΔκε_psd := fun _ => real_inner_self_nonneg
  hΔκε_comm_p := fun _ => rfl
  hΔμε_symm := fun _ _ => rfl
  hΔμε_psd := fun _ => real_inner_self_nonneg
  hΔμε_comm_m := fun _ => rfl
  hktp_bound := fun E => by
    have hcs : |⟪witness_e0, E.fst⟫| ≤ ‖E.fst‖ := by
      have h := abs_real_inner_le_norm witness_e0 E.fst; rwa [witness_e0_norm, one_mul] at h
    have hnorm : ‖(ContinuousLinearEquiv.refl ℝ (HProd ℝ ℝ)) (witness_eAdj E)‖ ^ 2 = ⟪witness_e0, E.fst⟫ ^ 2 := by
      rw [ContinuousLinearEquiv.refl_apply, hprod_norm_sq]
      simp [witness_eAdj, hprod_fst, hprod_snd, Real.norm_eq_abs, sq_abs]
    have hE_norm : ⟪projFstE3 E, (ContinuousLinearMap.id ℝ _) (projFstE3 E)⟫ = ‖E.fst‖ ^ 2 := by
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hprod_norm_sq]
      simp [projFstE3, hprod_fst, hprod_snd]
    rw [hnorm, hE_norm]
    have hsq : ⟪witness_e0, E.fst⟫ ^ 2 ≤ ‖E.fst‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪witness_e0, E.fst⟫, norm_nonneg E.fst, sq_abs ⟪witness_e0, E.fst⟫]
    nlinarith [sq_nonneg ⟪witness_e0, E.fst⟫, sq_nonneg ‖E.fst‖]
  hktm_bound := fun H => by
    have hcs : |⟪witness_e0, H.snd⟫| ≤ ‖H.snd‖ := by
      have h := abs_real_inner_le_norm witness_e0 H.snd; rwa [witness_e0_norm, one_mul] at h
    have hnorm : ‖(ContinuousLinearEquiv.refl ℝ (HProd ℝ ℝ)) (witness_qAdj H)‖ ^ 2 = ⟪witness_e0, H.snd⟫ ^ 2 := by
      rw [ContinuousLinearEquiv.refl_apply, hprod_norm_sq]
      simp [witness_qAdj, hprod_fst, hprod_snd, Real.norm_eq_abs, sq_abs]
    have hH_norm : ⟪projSndE3 H, (ContinuousLinearMap.id ℝ _) (projSndE3 H)⟫ = ‖H.snd‖ ^ 2 := by
      rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hprod_norm_sq]
      simp [projSndE3, hprod_fst, hprod_snd]
    rw [hnorm, hH_norm]
    have hsq : ⟪witness_e0, H.snd⟫ ^ 2 ≤ ‖H.snd‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪witness_e0, H.snd⟫, norm_nonneg H.snd, sq_abs ⟪witness_e0, H.snd⟫]
    nlinarith [sq_nonneg ⟪witness_e0, H.snd⟫, sq_nonneg ‖H.snd‖]

/-! ## 7. Non-Trivial `CausalSpectralMeasure` Witness (Dirac Mass at `ω = 1`, `α_0 0 0 = 2 ≠ 0`) -/

/-- Rank-1 symmetric PSD matrix `v vᵀ` for `v = (1, 0, 0, 1, 0, 0)` giving nonzero ME block. -/
def witnessRank1W : Matrix EMIdx EMIdx ℝ :=
  Matrix.of fun i j =>
    (if i = Sum.inl 0 ∨ i = Sum.inr 0 then (1 : ℝ) else 0) *
    (if j = Sum.inl 0 ∨ j = Sum.inr 0 then (1 : ℝ) else 0)

lemma witnessRank1W_psd : witnessRank1W.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, witnessRank1W, Matrix.of_apply]; ring
  · rw [star_trivial]
    have h : x ⬝ᵥ witnessRank1W.mulVec x = (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, witnessRank1W, Fintype.sum_sum_type, Fin.sum_univ_three]
      ring
    rw [h]; exact sq_nonneg _

/-- Non-trivial `CausalSpectralMeasure` with `τ = Measure.dirac 1`, `W(ω) = witnessRank1W`,
`κ_0 = 2 e₀₀ + I`, `κ_micro = I`, `α_0 = 2 e₀₀ ≠ 0`, `μ_0 = 2 e₀₀ + I`, `μ_micro = I`. -/
noncomputable def witness_causalSpectralMeasure : CausalSpectralMeasure where
  τ := MeasureTheory.Measure.dirac (1 : ℝ)
  W := fun _ => witnessRank1W
  hτ_support := by
    rw [MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic]
    simp
  hW_psd := fun _ => witnessRank1W_psd
  κ_0 := (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of fun i j => if i = 0 ∧ j = 0 then 2 else 0
  α_0 := Matrix.of fun i j => if i = 0 ∧ j = 0 then 2 else 0
  μ_0 := (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of fun i j => if i = 0 ∧ j = 0 then 2 else 0
  κ_micro := 1
  μ_micro := 1
  hκ0_psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [star_trivial]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  hμ0_psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [star_trivial]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  hW_int := fun i j => by
    have hdir : (MeasureTheory.Measure.dirac (1 : ℝ)).restrict (Set.Ioi 0) =
        MeasureTheory.Measure.dirac (1 : ℝ) := by
      rw [MeasureTheory.Measure.restrict_eq_self_of_ae_mem]
      simp [MeasureTheory.ae_dirac_iff measurableSet_Ioi]
    rw [hdir]
    exact MeasureTheory.integrable_dirac eNorm_lt_top
  h_moment_ee := fun u => by
    have hdir : (MeasureTheory.Measure.dirac (1 : ℝ)).restrict (Set.Ioi 0) =
        MeasureTheory.Measure.dirac (1 : ℝ) := by
      rw [MeasureTheory.Measure.restrict_eq_self_of_ae_mem]
      simp [MeasureTheory.ae_dirac_iff measurableSet_Ioi]
    rw [hdir, MeasureTheory.integral_dirac]
    simp [dotProduct, Matrix.mulVec, witnessRank1W, Fintype.sum_sum_type, Fin.sum_univ_three]
    ring
  h_moment_mm := fun v => by
    have hdir : (MeasureTheory.Measure.dirac (1 : ℝ)).restrict (Set.Ioi 0) =
        MeasureTheory.Measure.dirac (1 : ℝ) := by
      rw [MeasureTheory.Measure.restrict_eq_self_of_ae_mem]
      simp [MeasureTheory.ae_dirac_iff measurableSet_Ioi]
    rw [hdir, MeasureTheory.integral_dirac]
    simp [dotProduct, Matrix.mulVec, witnessRank1W, Fintype.sum_sum_type, Fin.sum_univ_three]
    ring
  h_moment_em := fun u v => by
    have hdir : (MeasureTheory.Measure.dirac (1 : ℝ)).restrict (Set.Ioi 0) =
        MeasureTheory.Measure.dirac (1 : ℝ) := by
      rw [MeasureTheory.Measure.restrict_eq_self_of_ae_mem]
      simp [MeasureTheory.ae_dirac_iff measurableSet_Ioi]
    rw [hdir, MeasureTheory.integral_dirac]
    simp [dotProduct, Matrix.mulVec, witnessRank1W, Fintype.sum_sum_type, Fin.sum_univ_three]
    ring

/-! ## 8. Non-Trivial `SingleFreqViscoelastic` Witness on `HProd ℂ ℂ` (`Q_mp = Q_mm = 4`) -/

noncomputable def projFstC : HProd ℂ ℂ →L[ℂ] HProd ℂ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (p.fst, (0 : ℂ))
      map_add' := fun _ _ => hprod_ext (by simp [hprod_fst]) (by simp [hprod_snd])
      map_smul' := fun _ _ => hprod_ext (by simp [hprod_fst]) (by simp [hprod_snd]) }
    1 (fun p => by
      change ‖WithLp.toLp 2 (p.fst, (0 : ℂ))‖ ≤ 1 * ‖p‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (p.fst, (0 : ℂ))‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [hprodC_norm_sq, hprodC_norm_sq]; simp [hprod_fst, hprod_snd]
      nlinarith [norm_nonneg (WithLp.toLp 2 (p.fst, (0 : ℂ))), norm_nonneg p])

noncomputable def projSndC : HProd ℂ ℂ →L[ℂ] HProd ℂ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ((0 : ℂ), p.snd)
      map_add' := fun _ _ => hprod_ext (add_zero _).symm rfl
      map_smul' := fun _ _ => hprod_ext (smul_zero _).symm rfl }
    1 (fun p => by
      change ‖WithLp.toLp 2 ((0 : ℂ), p.snd)‖ ≤ 1 * ‖p‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((0 : ℂ), p.snd)‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [hprodC_norm_sq, hprodC_norm_sq]; simp [hprod_fst, hprod_snd]
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℂ), p.snd)), norm_nonneg p])

noncomputable def witness_C'half : HProd ℂ ℂ ≃L[ℂ] HProd ℂ ℂ where
  toFun := fun x => (2 : ℂ) • x
  invFun := fun x => (2 : ℂ)⁻¹ • x
  map_add' := fun x y => smul_add (2 : ℂ) x y
  map_smul' := fun c x => smul_comm (2 : ℂ) c x
  left_inv := fun x => by dsimp only; rw [smul_smul]; norm_num
  right_inv := fun x => by dsimp only; rw [smul_smul]; norm_num
  continuous_toFun := continuous_const_smul (2 : ℂ)
  continuous_invFun := continuous_const_smul (2 : ℂ)⁻¹

/-- Non-trivial 2-phase complex viscoelastic system on `HProd ℂ ℂ` with `Q_mp = Q_mm = 4`,
`kp_ω = km_ω = 1/2`, `C'_half = 2 I`, `C''_half = I`, and nonzero orthogonal forcings. -/
noncomputable def witness_singleFreqViscoelastic :
    SingleFreqViscoelastic (HProd ℂ ℂ) where
  W := ⊤
  hW_closed := isClosed_univ
  A_tilde := ContinuousLinearMap.id ℂ _
  hA_selfAdjoint := fun _ _ => rfl
  C'_half := witness_C'half
  C''_half := ContinuousLinearEquiv.refl ℂ (HProd ℂ ℂ)
  hC'_symm := fun x y => by
    change inner ℂ ((2 : ℂ) • x) y = inner ℂ x ((2 : ℂ) • y)
    rw [inner_smul_left, inner_smul_right]
    simp only [map_ofNat]
  hC''_symm := fun _ _ => rfl
  χ_p := projFstC
  χ_m := projSndC
  hχp_symm := fun x y => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [projFstC, hprod_fst, hprod_snd]
  hχm_symm := fun x y => by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [projSndC, hprod_fst, hprod_snd]
  hχ_disjoint := fun _ => hprod_ext (by simp [projFstC, projSndC, hprod_fst]) (by simp [projFstC, projSndC, hprod_snd])
  hχp_comm_C' := fun _ => hprod_ext (by simp [projFstC, witness_C'half, hprod_fst]) (by simp [projFstC, witness_C'half, hprod_snd])
  hχm_comm_C' := fun _ => hprod_ext (by simp [projSndC, witness_C'half, hprod_fst]) (by simp [projSndC, witness_C'half, hprod_snd])
  hχp_comm_C'' := fun _ => rfl
  hχm_comm_C'' := fun _ => rfl
  κ_micro := 1
  μ_micro := 1
  hκ_psd := Matrix.PosSemidef.one
  hμ_psd := Matrix.PosSemidef.one
  σ_e := fun u => WithLp.toLp 2 ((u 0 : ℂ), (0 : ℂ))
  σ_m := fun v => WithLp.toLp 2 ((0 : ℂ), (v 0 : ℂ))
  hσe_supp := fun _ => hprod_ext (by simp [projFstC, hprod_fst]) (by simp [projFstC, hprod_snd])
  hσm_supp := fun _ => hprod_ext (by simp [projSndC, hprod_fst]) (by simp [projSndC, hprod_snd])
  Q_mp := 4
  Q_mm := 4
  kp_ω := 1 / 2
  km_ω := 1 / 2
  hQmp_pos := by norm_num
  hQmm_pos := by norm_num
  hkp_nonneg := by norm_num
  hkp_lt := by norm_num
  hkm_nonneg := by norm_num
  hkm_lt := by norm_num
  hQmp_bound := fun x => by
    change (4 : ℝ)⁻¹ * ‖(2 : ℂ) • projFstC x‖ ^ 2 ≤ ‖projFstC x‖ ^ 2
    rw [norm_smul, Complex.norm_ofNat, mul_pow]; linarith
  hQmm_bound := fun x => by
    change (4 : ℝ)⁻¹ * ‖(2 : ℂ) • projSndC x‖ ^ 2 ≤ ‖projSndC x‖ ^ 2
    rw [norm_smul, Complex.norm_ofNat, mul_pow]; linarith
  hkp_ω_bound := fun u => by
    change ‖(2 : ℂ)⁻¹ • WithLp.toLp 2 ((u 0 : ℂ), (0 : ℂ))‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2)) * (u ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec u)
    rw [norm_smul, norm_inv, Complex.norm_ofNat, mul_pow, hprodC_norm_sq, Matrix.one_mulVec]
    simp [hprod_fst, hprod_snd, Complex.norm_real, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  hkm_ω_bound := fun v => by
    change ‖(2 : ℂ)⁻¹ • WithLp.toLp 2 ((0 : ℂ), (v 0 : ℂ))‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2)) * (v ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v)
    rw [norm_smul, norm_inv, Complex.norm_ofNat, mul_pow, hprodC_norm_sq, Matrix.one_mulVec]
    simp [hprod_fst, hprod_snd, Complex.norm_real, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-! ## 9. Non-Vacuity / Non-Zero Active Coupling Lemmas -/

lemma witness_MEContinuumSystem_aField_ne_zero :
    witness_MEContinuumSystem.e_adj (witness_MEContinuumSystem.ι_EM witness_e0) ≠ 0 := by
  intro h
  have h0 : ⟪witness_e0, (1 / Real.sqrt 2 : ℝ) • witness_e0⟫ = 0 := by
    have := congrArg WithLp.fst h
    simpa [witness_MEContinuumSystem, witness_eAdj, witness_ιEM, hprod_fst] using this
  rw [inner_smul_right, real_inner_self_eq_norm_sq, witness_e0_norm, one_pow, mul_one] at h0
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

lemma witness_MEContinuumSystem_bField_ne_zero :
    witness_MEContinuumSystem.q_adj (witness_MEContinuumSystem.ι_EM witness_e0) ≠ 0 := by
  intro h
  have h1 : ⟪witness_e0, (1 / Real.sqrt 2 : ℝ) • witness_e0⟫ = 0 := by
    have := congrArg WithLp.snd h
    simpa [witness_MEContinuumSystem, witness_qAdj, witness_ιEM, hprod_snd] using this
  rw [inner_smul_right, real_inner_self_eq_norm_sq, witness_e0_norm, one_pow, mul_one] at h1
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

lemma witness_causalSpectralMeasure_alpha_ne_zero :
    witness_causalSpectralMeasure.α_0 ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [witness_causalSpectralMeasure] at h0

lemma witness_singleFreqViscoelastic_active_ne_zero :
    witness_singleFreqViscoelastic.a_tilde (fun i => if i = 0 then 1 else 0) ≠ 0 ∧
    witness_singleFreqViscoelastic.b_tilde (fun i => if i = 0 then 1 else 0) ≠ 0 := by
  constructor
  · intro h
    have h0 := congrArg WithLp.fst h
    simp [SingleFreqViscoelastic.a_tilde, witness_singleFreqViscoelastic, hprod_fst] at h0
  · intro h
    have h1 := congrArg WithLp.snd h
    simp [SingleFreqViscoelastic.b_tilde, witness_singleFreqViscoelastic, hprod_snd] at h1

lemma witness_finiteBodySystem_active_ne_zero :
    witness_finiteBodySystem.e_adj (witness_finiteBodySystem.ι_body witness_e0) ≠ 0 ∧
    witness_finiteBodySystem.q_adj (witness_finiteBodySystem.ι_body witness_e0) ≠ 0 := by
  constructor
  · intro h
    have h0 : ⟪witness_e0, (1 / Real.sqrt 2 : ℝ) • witness_e0⟫ = 0 := by
      have := congrArg WithLp.fst h
      simpa [witness_finiteBodySystem, witness_eAdj, witness_ιEM, hprod_fst] using this
    rw [inner_smul_right, real_inner_self_eq_norm_sq, witness_e0_norm, one_pow, mul_one] at h0
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  · intro h
    have h1 : ⟪witness_e0, (1 / Real.sqrt 2 : ℝ) • witness_e0⟫ = 0 := by
      have := congrArg WithLp.snd h
      simpa [witness_finiteBodySystem, witness_qAdj, witness_ιEM, hprod_snd] using this
    rw [inner_smul_right, real_inner_self_eq_norm_sq, witness_e0_norm, one_pow, mul_one] at h1
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith

end MultiferroicCeiling
