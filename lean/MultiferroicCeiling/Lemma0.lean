-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Master Lemma 0: Partial-Legendre Duality, Elastic-Schur Projection, and Port Contraction

Proves all three parts of Master Lemma 0 (`lem:master`) from the paper:
- Part (a): Pointwise 12x12 partial-Legendre SPD matrices `L` and `M = L⁻¹` and
  Hilbert-space complementary homogenization duality `M_eff = L_eff⁻¹`.
- Part (b): Exact dual--primal elastic-Schur orthogonal projection identity (`eq:schur_proj`)
  and complementary reduced primal minimum principle (`eq:mixed_primal`).
- Part (c): Block-diagonal port-compression contraction `ρ(V* K V) ≤ ρ(K)`,
  inversion invariance `ρ(K⁻¹) = ρ(K)`, and Schur-complement contraction `ρ((V* K⁻¹ V)⁻¹) ≤ ρ(K)`.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix

/-! ## Section 1: Core Hilbert-Space Lax-Milgram, Variational Minimization, and Loewner Inversion -/

section HilbertCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma isHermitian_smul_one {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) :
    (r • (1 : Matrix n n ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]

lemma matrix_symm_dotProduct_mulVec {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u v : n → ℝ) :
    u ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec u := by
  have hAT : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  calc u ⬝ᵥ A.mulVec v = (u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec u A v
    _ = (Aᵀ.mulVec u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (A.mulVec u) ⬝ᵥ v := by rw [hAT]
    _ = v ⬝ᵥ A.mulVec u := dotProduct_comm _ _

lemma matrix_posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma matrix_posDef_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

/-- Boundedness of a symmetric coercive operator gives a `ContinuousLinearEquiv` via Lax-Milgram. -/
noncomputable def symmetricCoerciveEquiv (A : H →L[ℝ] H) (c : ℝ) (hc : 0 < c)
    (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hA_coerc : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) : H ≃L[ℝ] H :=
  let B : H →L[ℝ] H →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ) A (ContinuousLinearMap.id ℝ H)
  have hB_coerc : IsCoercive B := by
    refine ⟨c, hc, fun x => ?_⟩
    simpa [B, pow_two, mul_assoc] using hA_coerc x
  hB_coerc.continuousLinearEquivOfBilin

lemma symmetricCoerciveEquiv_apply (A : H →L[ℝ] H) (c : ℝ) (hc : 0 < c)
    (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hA_coerc : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) (x : H) :
    symmetricCoerciveEquiv A c hc hA_symm hA_coerc x = A x := by
  let B : H →L[ℝ] H →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ) A (ContinuousLinearMap.id ℝ H)
  have hB_coerc : IsCoercive B := ⟨c, hc, fun u => by simpa [B, pow_two, mul_assoc] using hA_coerc u⟩
  apply ext_inner_right ℝ
  intro y
  change ⟪hB_coerc.continuousLinearEquivOfBilin x, y⟫ = ⟪A x, y⟫
  rw [hB_coerc.continuousLinearEquivOfBilin_apply]
  rfl

lemma symmetricCoerciveEquiv_symm_symm (A : H →L[ℝ] H) (c : ℝ) (hc : 0 < c)
    (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hA_coerc : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) :
    let e := symmetricCoerciveEquiv A c hc hA_symm hA_coerc
    ∀ x y : H, ⟪e.symm x, y⟫ = ⟪x, e.symm y⟫ := by
  intro e x y
  have hx : A (e.symm x) = x := by
    rw [← symmetricCoerciveEquiv_apply A c hc hA_symm hA_coerc]; exact e.apply_symm_apply x
  have hy : A (e.symm y) = y := by
    rw [← symmetricCoerciveEquiv_apply A c hc hA_symm hA_coerc]; exact e.apply_symm_apply y
  calc ⟪e.symm x, y⟫ = ⟪e.symm x, A (e.symm y)⟫ := by rw [hy]
    _ = ⟪A (e.symm x), e.symm y⟫ := (hA_symm (e.symm x) (e.symm y)).symm
    _ = ⟪x, e.symm y⟫ := by rw [hx]

lemma symmetricCoerciveEquiv_symm_coercive (A : H →L[ℝ] H) (c : ℝ) (hc : 0 < c)
    (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hA_coerc : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) :
    let e := symmetricCoerciveEquiv A c hc hA_symm hA_coerc
    ∃ c' > 0, ∀ y : H, c' * ‖y‖ ^ 2 ≤ ⟪e.symm y, y⟫ := by
  intro e
  have hA_pos : 0 < ‖A‖ + 1 := by positivity
  refine ⟨c / (‖A‖ + 1) ^ 2, by positivity, fun y => ?_⟩
  have hy : A (e.symm y) = y := by
    rw [← symmetricCoerciveEquiv_apply A c hc hA_symm hA_coerc]; exact e.apply_symm_apply y
  have hnorm : ‖y‖ ≤ (‖A‖ + 1) * ‖e.symm y‖ := by
    calc ‖y‖ = ‖A (e.symm y)‖ := by rw [hy]
      _ ≤ ‖A‖ * ‖e.symm y‖ := A.le_opNorm (e.symm y)
      _ ≤ (‖A‖ + 1) * ‖e.symm y‖ := by
        nlinarith [norm_nonneg (e.symm y)]
  have hsq : ‖y‖ ^ 2 ≤ (‖A‖ + 1) ^ 2 * ‖e.symm y‖ ^ 2 := by
    have h1 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith [mul_nonneg hA_pos.le (norm_nonneg (e.symm y))]
  have hc_le : c * ‖e.symm y‖ ^ 2 ≤ ⟪e.symm y, y⟫ := by
    calc c * ‖e.symm y‖ ^ 2 ≤ ⟪A (e.symm y), e.symm y⟫ := hA_coerc (e.symm y)
      _ = ⟪y, e.symm y⟫ := by rw [hy]
      _ = ⟪e.symm y, y⟫ := real_inner_comm _ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Variational minimization of `u ↦ ⟪A (x₀ + u), x₀ + u⟫` over a closed subspace `U`:
unique minimizer `u* ∈ U` characterized by the Euler-Lagrange orthogonality
`∀ w ∈ U, ⟪A (x₀ + u*), w⟫ = 0`. -/
theorem quadratic_min_unique (A : H →L[ℝ] H) (c : ℝ) (hc : 0 < c)
    (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hA_coerc : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫)
    (U : Submodule ℝ H) (hU : IsClosed (U : Set H)) (x₀ : H) :
    ∃! u : U, ∀ w : U, ⟪A (x₀ + (u : H)), (w : H)⟫ = 0 := by
  haveI : CompleteSpace U := hU.completeSpace_coe
  let ι : U →L[ℝ] H := U.subtypeL
  let B : U →L[ℝ] U →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ) (A.comp ι) ι
  have hB_coerc : IsCoercive B := by
    refine ⟨c, hc, fun u => ?_⟩
    simpa [B, ι, pow_two, mul_assoc] using hA_coerc (u : H)
  let rhs : U →L[ℝ] ℝ := (innerSL ℝ (-A x₀)).comp ι
  let f : U := (InnerProductSpace.toDual ℝ U).symm rhs
  let u₀ : U := (hB_coerc.continuousLinearEquivOfBilin).symm f
  refine ⟨u₀, ?_, ?_⟩
  · intro w
    have h1 : B u₀ w = ⟪f, w⟫ := by
      have := hB_coerc.continuousLinearEquivOfBilin_apply u₀ w
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      exact this.symm
    have h2 : ⟪f, w⟫ = -⟪A x₀, (w : H)⟫ := by
      change (InnerProductSpace.toDual ℝ U) f w = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp [rhs, ι]
    have h3 : ⟪A (u₀ : H), (w : H)⟫ = -⟪A x₀, (w : H)⟫ := by
      simpa [B, ι] using h1.trans h2
    rw [map_add, inner_add_left, h3]
    ring
  · intro u hu
    have hdiff : ∀ w : U, ⟪A ((u : H) - (u₀ : H)), (w : H)⟫ = 0 := by
      intro w
      have h1 := hu w
      have h2 : ⟪A (x₀ + (u₀ : H)), (w : H)⟫ = 0 := by
        have h1' : B u₀ w = ⟪f, w⟫ := by
          have := hB_coerc.continuousLinearEquivOfBilin_apply u₀ w
          rw [ContinuousLinearEquiv.apply_symm_apply] at this
          exact this.symm
        have h2' : ⟪f, w⟫ = -⟪A x₀, (w : H)⟫ := by
          change (InnerProductSpace.toDual ℝ U) f w = _
          rw [LinearIsometryEquiv.apply_symm_apply]
          simp [rhs, ι]
        have h3' : ⟪A (u₀ : H), (w : H)⟫ = -⟪A x₀, (w : H)⟫ := by
          simpa [B, ι] using h1'.trans h2'
        rw [map_add, inner_add_left, h3']; ring
      have : (u : H) - (u₀ : H) = (x₀ + (u : H)) - (x₀ + (u₀ : H)) := by abel
      rw [this, map_sub, inner_sub_left, h1, h2, sub_zero]
    have hzero := hdiff (u - u₀)
    have hco := hA_coerc ((u : H) - (u₀ : H))
    rw [show ((u - u₀ : U) : H) = (u : H) - (u₀ : H) from rfl] at hzero
    rw [hzero] at hco
    have hnorm0 : ‖(u : H) - (u₀ : H)‖ = 0 := by
      have hsq0 : ‖(u : H) - (u₀ : H)‖ ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))

/-- Optimality identity: if `u* ∈ U` solves the Euler-Lagrange equation, then for all `u ∈ U`,
`⟪A (x₀ + u), x₀ + u⟫ = ⟪A (x₀ + u*), x₀ + u*⟫ + ⟪A (u - u*), u - u*⟫ ≥ ⟪A (x₀ + u*), x₀ + u*⟫`. -/
lemma quadratic_min_expansion (A : H →L[ℝ] H)
    (hA_symm : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (U : Submodule ℝ H) (x₀ : H) (u_star u : U)
    (hEL : ∀ w : U, ⟪A (x₀ + (u_star : H)), (w : H)⟫ = 0) :
    ⟪A (x₀ + (u : H)), x₀ + (u : H)⟫ =
      ⟪A (x₀ + (u_star : H)), x₀ + (u_star : H)⟫ +
        ⟪A ((u : H) - (u_star : H)), (u : H) - (u_star : H)⟫ := by
  set s : H := x₀ + (u_star : H)
  set d : H := (u : H) - (u_star : H)
  have hd_mem : d ∈ U := U.sub_mem u.2 u_star.2
  have hsplit : x₀ + (u : H) = s + d := by simp [s, d]
  have hcross1 : ⟪A s, d⟫ = 0 := hEL ⟨d, hd_mem⟩
  have hcross2 : ⟪A d, s⟫ = 0 := by
    rw [hA_symm, real_inner_comm]
    exact hcross1
  rw [hsplit, map_add, inner_add_left, inner_add_right (A s) s d, inner_add_right (A d) s d,
    hcross1, hcross2]
  ring

/-- Inverse Loewner antimonotonicity for bounded symmetric uniformly coercive Hilbert operators:
`P ⪯ Q ⇒ Q⁻¹ ⪯ P⁻¹`. -/
theorem inv_loewner_antitone (P Q : H →L[ℝ] H) (P_inv Q_inv : H →L[ℝ] H)
    (hP_symm : ∀ x y : H, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hP_psd : ∀ x : H, 0 ≤ ⟪P x, x⟫)
    (hP_inv : ∀ y : H, P (P_inv y) = y)
    (hQ_inv : ∀ y : H, Q (Q_inv y) = y)
    (hPQ : ∀ x : H, ⟪P x, x⟫ ≤ ⟪Q x, x⟫) :
    ∀ y : H, ⟪Q_inv y, y⟫ ≤ ⟪P_inv y, y⟫ := by
  intro y
  set x : H := Q_inv y
  set z : H := P_inv y
  have hQx : Q x = y := hQ_inv y
  have hPz : P z = y := hP_inv y
  have hdiff_psd : 0 ≤ ⟪P (x - z), x - z⟫ := hP_psd (x - z)
  have hexp : ⟪P (x - z), x - z⟫ = ⟪P x, x⟫ - 2 * ⟪x, y⟫ + ⟪z, y⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    have h1 : ⟪P x, z⟫ = ⟪x, y⟫ := by rw [hP_symm, hPz]
    have h2 : ⟪P z, x⟫ = ⟪x, y⟫ := by rw [hPz, real_inner_comm]
    have h3 : ⟪P z, z⟫ = ⟪z, y⟫ := by rw [hPz, real_inner_comm]
    rw [h1, h2, h3]; ring
  have hQeq : ⟪Q x, x⟫ = ⟪x, y⟫ := by rw [hQx, real_inner_comm]
  have hle : ⟪P x, x⟫ ≤ ⟪x, y⟫ := hQeq ▸ hPQ x
  linarith

/-- Inverse Loewner antimonotonicity for SPD matrices: `0 ≺ A ⪯ B ⇒ B⁻¹ ⪯ A⁻¹`. -/
theorem matrix_inv_loewner_antitone {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : MatrixLE A B) :
    MatrixLE B⁻¹ A⁻¹ := by
  have hA_inv : A⁻¹.IsHermitian := hA.inv.isHermitian
  have hB_inv : B⁻¹.IsHermitian := hB.inv.isHermitian
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA_inv.sub hB_inv, fun y => ?_⟩
  simp only [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
  set x : n → ℝ := B⁻¹.mulVec y
  set z : n → ℝ := A⁻¹.mulVec y
  have hBx : B.mulVec x = y := by
    simp only [x, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hB, Matrix.one_mulVec]
  have hAz : A.mulVec z = y := by
    simp only [z, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hA, Matrix.one_mulVec]
  have hAB_x : x ⬝ᵥ A.mulVec x ≤ x ⬝ᵥ B.mulVec x := by
    have h := hAB.dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at h
    linarith
  have hA_diff : 0 ≤ (x - z) ⬝ᵥ A.mulVec (x - z) := by
    simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (x - z)
  have hexp : (x - z) ⬝ᵥ A.mulVec (x - z) = x ⬝ᵥ A.mulVec x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ z := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    have hxz : x ⬝ᵥ A.mulVec z = x ⬝ᵥ y := by rw [hAz]
    have hzx : z ⬝ᵥ A.mulVec x = x ⬝ᵥ y := by rw [matrix_symm_dotProduct_mulVec hA.isHermitian, hAz]
    have hzz : z ⬝ᵥ A.mulVec z = y ⬝ᵥ z := by rw [hAz, dotProduct_comm]
    rw [hxz, hzx, hzz]; ring
  have hxy : x ⬝ᵥ B.mulVec x = y ⬝ᵥ x := by rw [hBx, dotProduct_comm]
  have hxy' : x ⬝ᵥ y = y ⬝ᵥ x := dotProduct_comm _ _
  linarith

/-- SPD matrix inverse perturbation lower bound (used in Theorem 2(c)(ii)):
for `A ≻ 0`, `ε ≥ 0`, and `M_sq ≥ 0` with `∀ y, ‖A⁻¹ y‖² ≤ M_sq ‖y‖²`,
`(A + ε I)⁻¹ ⪰ A⁻¹ - (ε * M_sq) • 1`. -/
theorem matrix_posDef_inv_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {ε M_sq : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ y : n → ℝ, (A⁻¹.mulVec y) ⬝ᵥ (A⁻¹.mulVec y) ≤ M_sq * (y ⬝ᵥ y)) :
    let B := A + ε • (1 : Matrix n n ℝ)
    B.PosDef ∧ MatrixLE (A⁻¹ - (ε * M_sq) • (1 : Matrix n n ℝ)) B⁻¹ := by
  intro B
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian.add (isHermitian_smul_one ε), fun x hx => ?_⟩
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, star_trivial]
    have h1 : 0 < x ⬝ᵥ A.mulVec x := by simpa [star_trivial] using hA.dotProduct_mulVec_pos hx
    have h2 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    nlinarith
  refine ⟨hB, ?_⟩
  rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hB.inv.isHermitian.sub (hA.inv.isHermitian.sub (isHermitian_smul_one _)), fun y => ?_⟩
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial]
  set x : n → ℝ := B⁻¹.mulVec y
  set z : n → ℝ := A⁻¹.mulVec y
  have hBx : B.mulVec x = y := by
    simp only [x, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hB, Matrix.one_mulVec]
  have hAz : A.mulVec z = y := by
    simp only [z, Matrix.mulVec_mulVec, matrix_posDef_mul_inv hA, Matrix.one_mulVec]
  have hB_diff : 0 ≤ (z - x) ⬝ᵥ B.mulVec (z - x) := by
    simpa [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (z - x)
  have hBz : z ⬝ᵥ B.mulVec z = y ⬝ᵥ z + ε * (z ⬝ᵥ z) := by
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hAz, dotProduct_comm z y]
  have hexp : (z - x) ⬝ᵥ B.mulVec (z - x) = z ⬝ᵥ B.mulVec z - 2 * (y ⬝ᵥ z) + y ⬝ᵥ x := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    have hzx : z ⬝ᵥ B.mulVec x = y ⬝ᵥ z := by rw [hBx, dotProduct_comm]
    have hxz : x ⬝ᵥ B.mulVec z = y ⬝ᵥ z := by rw [matrix_symm_dotProduct_mulVec hB.isHermitian, hBx, dotProduct_comm]
    have hxx : x ⬝ᵥ B.mulVec x = y ⬝ᵥ x := by rw [hBx, dotProduct_comm]
    rw [hzx, hxz, hxx]; ring
  have hMz := hM y
  nlinarith

end HilbertCore

/-! ## Section 2: Master Lemma 0(a) — Pointwise 12x12 Partial-Legendre Tensors & Homogenization Duality -/

section Lemma0a

lemma LocalConstitutiveData.C_posDef (D : LocalConstitutiveData) : D.C.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨D.hC_symm, fun x hx => ?_⟩
  rw [star_trivial]
  have hlow := D.hC_lower.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial] at hlow
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith [D.hc_pos]

lemma LocalConstitutiveData.κ_ε_posDef (D : LocalConstitutiveData) : D.κ_ε.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨D.hκ_symm, fun x hx => ?_⟩
  rw [star_trivial]
  have hlow := D.hκ_lower.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial] at hlow
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith [D.hκ_pos]

lemma LocalConstitutiveData.μ_ε_posDef (D : LocalConstitutiveData) : D.μ_ε.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨D.hμ_symm, fun x hx => ?_⟩
  rw [star_trivial]
  have hlow := D.hμ_lower.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial] at hlow
  have hx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith [D.hμ_pos]

lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ) :
    Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Completing the square for the 12x12 internal-energy quadratic form `Xᵀ L X`:
`Xᵀ L X = εᵀ C ε + (D - e ε)ᵀ (κ^ε)⁻¹ (D - e ε) + (B - q ε)ᵀ (μ^ε)⁻¹ (B - q ε)`. -/
lemma LocalConstitutiveData.L_quadForm_eq (D : LocalConstitutiveData)
    (ε : Fin 6 → ℝ) (Dv Bv : Fin 3 → ℝ) :
    let X : TotalIdx → ℝ := Sum.elim ε (Sum.elim Dv Bv)
    X ⬝ᵥ D.L.mulVec X =
      ε ⬝ᵥ D.C.mulVec ε +
        (Dv - D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec (Dv - D.e.mulVec ε) +
        (Bv - D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec (Bv - D.q.mulVec ε) := by
  intro X
  have hκi_symm : (D.κ_ε⁻¹)ᵀ = D.κ_ε⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using D.κ_ε_posDef.inv.isHermitian
  have hμi_symm : (D.μ_ε⁻¹)ᵀ = D.μ_ε⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using D.μ_ε_posDef.inv.isHermitian
  have h1 : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ D.κ_ε⁻¹.mulVec v = v ⬝ᵥ D.κ_ε⁻¹.mulVec u :=
    matrix_symm_dotProduct_mulVec D.κ_ε_posDef.inv.isHermitian
  have h2 : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ D.μ_ε⁻¹.mulVec v = v ⬝ᵥ D.μ_ε⁻¹.mulVec u :=
    matrix_symm_dotProduct_mulVec D.μ_ε_posDef.inv.isHermitian
  have hL_vec : D.L.mulVec X =
      Sum.elim
        (D.C.mulVec ε + D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec (D.e.mulVec ε)) +
          D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec (D.q.mulVec ε)) -
          D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec Dv) - D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec Bv))
        (Sum.elim
          (-(D.κ_ε⁻¹.mulVec (D.e.mulVec ε)) + D.κ_ε⁻¹.mulVec Dv)
          (-(D.μ_ε⁻¹.mulVec (D.q.mulVec ε)) + D.μ_ε⁻¹.mulVec Bv)) := by
    have hL12_mul : D.L_12.mulVec (Sum.elim Dv Bv) =
        -(D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec Dv)) - D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec Bv) := by
      ext i
      simp only [LocalConstitutiveData.L_12, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
        Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.sub_apply, Pi.neg_apply]
      have hA : ∑ x : Fin 3, (D.eᵀ * D.κ_ε⁻¹) i x * Dv x =
          (D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec Dv)) i := by
        rw [Matrix.mulVec_mulVec]; rfl
      have hB : ∑ x : Fin 3, (D.qᵀ * D.μ_ε⁻¹) i x * Bv x =
          (D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec Bv)) i := by
        rw [Matrix.mulVec_mulVec]; rfl
      change -(∑ x : Fin 3, (D.eᵀ * D.κ_ε⁻¹) i x * Dv x) +
          -(∑ x : Fin 3, (D.qᵀ * D.μ_ε⁻¹) i x * Bv x) =
        -(D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec Dv)) i - (D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec Bv)) i
      rw [hA, hB]; ring
    have hL21_mul : D.L_12ᵀ.mulVec ε =
        Sum.elim (-(D.κ_ε⁻¹.mulVec (D.e.mulVec ε))) (-(D.μ_ε⁻¹.mulVec (D.q.mulVec ε))) := by
      ext i
      rcases i with i | i
      · simp only [Sum.elim_inl, Pi.neg_apply]
        have h : (D.L_12ᵀ.mulVec ε) (Sum.inl i) = (-(D.κ_ε⁻¹ * D.e)).mulVec ε i := by
          simp only [LocalConstitutiveData.L_12, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.fromCols_apply_inl, Matrix.neg_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmul : (D.eᵀ * D.κ_ε⁻¹) j i = (D.κ_ε⁻¹ * D.e) i j := by
            have ht := congrFun (congrFun (show (D.eᵀ * D.κ_ε⁻¹)ᵀ = D.κ_ε⁻¹ * D.e by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose, hκi_symm]) i) j
            simpa [Matrix.transpose_apply] using ht
          rw [hmul]
        rw [h, Matrix.neg_mulVec, Matrix.mulVec_mulVec]; rfl
      · simp only [Sum.elim_inr, Pi.neg_apply]
        have h : (D.L_12ᵀ.mulVec ε) (Sum.inr i) = (-(D.μ_ε⁻¹ * D.q)).mulVec ε i := by
          simp only [LocalConstitutiveData.L_12, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.fromCols_apply_inr, Matrix.neg_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmul : (D.qᵀ * D.μ_ε⁻¹) j i = (D.μ_ε⁻¹ * D.q) i j := by
            have ht := congrFun (congrFun (show (D.qᵀ * D.μ_ε⁻¹)ᵀ = D.μ_ε⁻¹ * D.q by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose, hμi_symm]) i) j
            simpa [Matrix.transpose_apply] using ht
          rw [hmul]
        rw [h, Matrix.neg_mulVec, Matrix.mulVec_mulVec]; rfl
    have hL22_mul : D.L_22.mulVec (Sum.elim Dv Bv) =
        Sum.elim (D.κ_ε⁻¹.mulVec Dv) (D.μ_ε⁻¹.mulVec Bv) := by
      simp [LocalConstitutiveData.L_22, Matrix.fromBlocks_mulVec]
    have hCDB_mul : D.C_DB.mulVec ε =
        D.C.mulVec ε + D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec (D.e.mulVec ε)) +
          D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec (D.q.mulVec ε)) := by
      simp only [LocalConstitutiveData.C_DB, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    simp only [X, LocalConstitutiveData.L, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, hCDB_mul, hL12_mul, hL21_mul, hL22_mul]
    ext i
    rcases i with i | (i | i)
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply]
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply]
  rw [hL_vec, sum_elim_dotProduct, sum_elim_dotProduct]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, Matrix.mulVec_sub, sub_dotProduct]
  have he1 : ε ⬝ᵥ D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec (D.e.mulVec ε)) =
      (D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec (D.e.mulVec ε) := by
    calc ε ⬝ᵥ D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec (D.e.mulVec ε))
        = (ε ᵥ* D.eᵀ) ⬝ᵥ D.κ_ε⁻¹.mulVec (D.e.mulVec ε) := Matrix.dotProduct_mulVec _ _ _
      _ = (D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec (D.e.mulVec ε) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hq1 : ε ⬝ᵥ D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec (D.q.mulVec ε)) =
      (D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec (D.q.mulVec ε) := by
    calc ε ⬝ᵥ D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec (D.q.mulVec ε))
        = (ε ᵥ* D.qᵀ) ⬝ᵥ D.μ_ε⁻¹.mulVec (D.q.mulVec ε) := Matrix.dotProduct_mulVec _ _ _
      _ = (D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec (D.q.mulVec ε) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have he2 : ε ⬝ᵥ D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec Dv) = (D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec Dv := by
    calc ε ⬝ᵥ D.eᵀ.mulVec (D.κ_ε⁻¹.mulVec Dv)
        = (ε ᵥ* D.eᵀ) ⬝ᵥ D.κ_ε⁻¹.mulVec Dv := Matrix.dotProduct_mulVec _ _ _
      _ = (D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec Dv := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hq2 : ε ⬝ᵥ D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec Bv) = (D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec Bv := by
    calc ε ⬝ᵥ D.qᵀ.mulVec (D.μ_ε⁻¹.mulVec Bv)
        = (ε ᵥ* D.qᵀ) ⬝ᵥ D.μ_ε⁻¹.mulVec Bv := Matrix.dotProduct_mulVec _ _ _
      _ = (D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec Bv := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have he3 : Dv ⬝ᵥ D.κ_ε⁻¹.mulVec (D.e.mulVec ε) = (D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec Dv :=
    h1 Dv (D.e.mulVec ε)
  have hq3 : Bv ⬝ᵥ D.μ_ε⁻¹.mulVec (D.q.mulVec ε) = (D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec Bv :=
    h2 Bv (D.q.mulVec ε)
  linarith

/-- Opaque-inverse algebraic block multiplication identity `L * M = 1` (avoids kernel unfolding
of `Matrix.inv` / `adjugate` on 6x6 and 12x12 matrices). -/
private lemma pointwise_LM_mul_eq_one
    (C C_inv : Matrix (Fin 6) (Fin 6) ℝ)
    (κ κ_inv μ μ_inv : Matrix (Fin 3) (Fin 3) ℝ)
    (e q : Matrix (Fin 3) (Fin 6) ℝ)
    (hC_inv : C * C_inv = 1) (hκ_inv' : κ_inv * κ = 1) (hμ_inv' : μ_inv * μ = 1)
    (hCiT : C_invᵀ = C_inv) (hκiT : κ_invᵀ = κ_inv) (hμiT : μ_invᵀ = μ_inv)
    (h_disj : e * C_inv * qᵀ = 0) (h_disj' : q * C_inv * eᵀ = 0) :
    let d := e * C_inv
    let q_m := q * C_inv
    let κ_σ := κ + e * C_inv * eᵀ
    let μ_σ := μ + q * C_inv * qᵀ
    let C_DB := C + eᵀ * κ_inv * e + qᵀ * μ_inv * q
    let L_12 : Matrix (Fin 6) EMIdx ℝ := Matrix.fromCols (-(eᵀ * κ_inv)) (-(qᵀ * μ_inv))
    let L_22 : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks κ_inv 0 0 μ_inv
    let M_12 : Matrix (Fin 6) EMIdx ℝ := Matrix.fromCols dᵀ q_mᵀ
    let M_22 : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks κ_σ 0 0 μ_σ
    Matrix.fromBlocks C_DB L_12 L_12ᵀ L_22 * Matrix.fromBlocks C_inv M_12 M_12ᵀ M_22 = 1 := by
  intro d q_m κ_σ μ_σ C_DB L_12 L_22 M_12 M_22
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · simp only [C_DB, L_12, M_12, d, q_m,
      Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.transpose_transpose,
      Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hC_inv]
    abel
  · ext i j
    rcases j with j | j
    · have h1 : C * (C_inv * eᵀ) = eᵀ := by rw [← Matrix.mul_assoc, hC_inv, Matrix.one_mul]
      have h3 : q * (C_inv * eᵀ) = 0 := by simpa [Matrix.mul_assoc] using h_disj'
      have h5 : eᵀ * (κ_inv * κ) = eᵀ := by rw [hκ_inv', Matrix.mul_one]
      have hblock : C_DB * dᵀ + (-(eᵀ * κ_inv)) * κ_σ = 0 := by
        simp only [C_DB, d, κ_σ, Matrix.transpose_mul, hCiT, Matrix.add_mul, Matrix.mul_add,
          Matrix.neg_mul, Matrix.mul_assoc, h1, h3, Matrix.mul_zero, add_zero, h5]
        abel
      simpa [L_12, M_12, M_22, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hblock i) j
    · have h1 : C * (C_inv * qᵀ) = qᵀ := by rw [← Matrix.mul_assoc, hC_inv, Matrix.one_mul]
      have h3 : e * (C_inv * qᵀ) = 0 := by simpa [Matrix.mul_assoc] using h_disj
      have h5 : qᵀ * (μ_inv * μ) = qᵀ := by rw [hμ_inv', Matrix.mul_one]
      have hblock : C_DB * q_mᵀ + (-(qᵀ * μ_inv)) * μ_σ = 0 := by
        simp only [C_DB, q_m, μ_σ, Matrix.transpose_mul, hCiT, Matrix.add_mul, Matrix.mul_add,
          Matrix.neg_mul, Matrix.mul_assoc, h1, h3, Matrix.mul_zero, add_zero, h5]
        abel
      simpa [L_12, M_12, M_22, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hblock i) j
  · ext i j
    rcases i with i | i
    · have hblock : (-(eᵀ * κ_inv))ᵀ * C_inv + κ_inv * d = 0 := by
        simp only [d, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
          hκiT, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      convert congrFun (congrFun hblock i) j using 1
      · simp only [L_12, L_22, M_12, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      · rfl
    · have hblock : (-(qᵀ * μ_inv))ᵀ * C_inv + μ_inv * q_m = 0 := by
        simp only [q_m, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
          hμiT, Matrix.neg_mul, Matrix.mul_assoc]
        abel
      convert congrFun (congrFun hblock i) j using 1
      · simp only [L_12, L_22, M_12, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      · rfl
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hblock : (-(eᵀ * κ_inv))ᵀ * dᵀ + κ_inv * κ_σ = 1 := by
        simp only [d, κ_σ, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
          hκiT, hCiT, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc, hκ_inv']
        abel
      convert congrFun (congrFun hblock i) j using 1
      · simp only [L_12, L_22, M_12, M_22, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
      · simp [Matrix.one_apply]
    · have hblock : (-(eᵀ * κ_inv))ᵀ * q_mᵀ = 0 := by
        have h3 : e * (C_inv * qᵀ) = 0 := by simpa [Matrix.mul_assoc] using h_disj
        simp only [q_m, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
          hκiT, hCiT, Matrix.neg_mul, Matrix.mul_assoc, h3, Matrix.mul_zero, neg_zero]
      convert congrFun (congrFun hblock i) j using 1
      · simp only [L_12, L_22, M_12, M_22, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
      · simp [Matrix.one_apply]
    · have hblock : (-(qᵀ * μ_inv))ᵀ * dᵀ = 0 := by
        have h3 : q * (C_inv * eᵀ) = 0 := by simpa [Matrix.mul_assoc] using h_disj'
        simp only [d, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
          hμiT, hCiT, Matrix.neg_mul, Matrix.mul_assoc, h3, Matrix.mul_zero, neg_zero]
      convert congrFun (congrFun hblock i) j using 1
      · simp only [L_12, L_22, M_12, M_22, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
      · simp [Matrix.one_apply]
    · have hblock : (-(qᵀ * μ_inv))ᵀ * q_mᵀ + μ_inv * μ_σ = 1 := by
        simp only [q_m, μ_σ, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
          hμiT, hCiT, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc, hμ_inv']
        abel
      convert congrFun (congrFun hblock i) j using 1
      · simp only [L_12, L_22, M_12, M_22, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
      · simp [Matrix.one_apply]

/-- Master Lemma 0(a) (pointwise part): `L` and `M` are symmetric, mutual inverses `L * M = 1`,
both strictly SPD, and `L` satisfies uniform two-sided ellipticity `ℓ₋ I ⪯ L ⪯ ℓ₊ I`. -/
theorem lem0_a_pointwise_LM (D : LocalConstitutiveData) :
    D.L.IsHermitian ∧ D.M.IsHermitian ∧ D.L * D.M = 1 ∧ D.M * D.L = 1 ∧
      D.L.PosDef ∧ D.M.PosDef ∧
      ∃ ℓ_min ℓ_max : ℝ, 0 < ℓ_min ∧ ℓ_min ≤ ℓ_max ∧
        MatrixLE (ℓ_min • (1 : Matrix TotalIdx TotalIdx ℝ)) D.L ∧
        MatrixLE D.L (ℓ_max • (1 : Matrix TotalIdx TotalIdx ℝ)) := by
  have hC := D.C_posDef
  have hκ := D.κ_ε_posDef
  have hμ := D.μ_ε_posDef
  have hC_inv : D.C * D.C⁻¹ = 1 := matrix_posDef_mul_inv hC
  have hC_inv' : D.C⁻¹ * D.C = 1 := matrix_posDef_inv_mul hC
  have hκ_inv : D.κ_ε * D.κ_ε⁻¹ = 1 := matrix_posDef_mul_inv hκ
  have hκ_inv' : D.κ_ε⁻¹ * D.κ_ε = 1 := matrix_posDef_inv_mul hκ
  have hμ_inv : D.μ_ε * D.μ_ε⁻¹ = 1 := matrix_posDef_mul_inv hμ
  have hμ_inv' : D.μ_ε⁻¹ * D.μ_ε = 1 := matrix_posDef_inv_mul hμ
  have hCT : D.Cᵀ = D.C := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hCiT : (D.C⁻¹)ᵀ = D.C⁻¹ := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.inv.isHermitian
  have hsT : D.sᵀ = D.s := hCiT
  have hκiT : (D.κ_ε⁻¹)ᵀ = D.κ_ε⁻¹ := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hκ.inv.isHermitian
  have hμiT : (D.μ_ε⁻¹)ᵀ = D.μ_ε⁻¹ := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hμ.inv.isHermitian
  have h_disj' : D.q * D.C⁻¹ * D.eᵀ = 0 := by
    have h := congrArg Matrix.transpose D.h_disjoint
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hCiT,
      Matrix.mul_assoc] at h
    simpa [Matrix.mul_assoc] using h
  -- Symmetry of L and M
  have hL_symm : D.L.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [LocalConstitutiveData.L, Matrix.fromBlocks_transpose, Matrix.transpose_transpose]
    congr 1
    · simp only [LocalConstitutiveData.C_DB, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCT, hκiT, hμiT, Matrix.mul_assoc]
    · simp only [LocalConstitutiveData.L_22, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        hκiT, hμiT]
  have hM_symm : D.M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hM22T : D.M_22ᵀ = D.M_22 := by
      have hκT : D.κ_εᵀ = D.κ_ε := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hκ.isHermitian
      have hμT : D.μ_εᵀ = D.μ_ε := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hμ.isHermitian
      simp only [LocalConstitutiveData.M_22, LocalConstitutiveData.κ_σ, LocalConstitutiveData.μ_σ,
        Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_transpose, hsT, hκT, hμT, Matrix.mul_assoc]
    simp only [LocalConstitutiveData.M, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
      hsT, hM22T]
  -- Direct block multiplication L * M = 1 via opaque-inverse helper
  have hLM : D.L * D.M = 1 :=
    pointwise_LM_mul_eq_one D.C D.C⁻¹ D.κ_ε D.κ_ε⁻¹ D.μ_ε D.μ_ε⁻¹ D.e D.q
      hC_inv hκ_inv' hμ_inv' hCiT hκiT hμiT D.h_disjoint h_disj'
  -- Positive definiteness of L from completing the square
  have hL_pd : D.L.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hL_symm, fun X hX => ?_⟩
    set ε : Fin 6 → ℝ := X ∘ Sum.inl
    set Dv : Fin 3 → ℝ := (X ∘ Sum.inr) ∘ Sum.inl
    set Bv : Fin 3 → ℝ := (X ∘ Sum.inr) ∘ Sum.inr
    have hXeq : X = Sum.elim ε (Sum.elim Dv Bv) := by
      ext i; rcases i with i | (i | i) <;> rfl
    rw [hXeq, star_trivial, D.L_quadForm_eq ε Dv Bv]
    have h1 : 0 ≤ ε ⬝ᵥ D.C.mulVec ε := by simpa [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg ε
    have h2 : 0 ≤ (Dv - D.e.mulVec ε) ⬝ᵥ D.κ_ε⁻¹.mulVec (Dv - D.e.mulVec ε) := by
      simpa [star_trivial] using hκ.inv.posSemidef.dotProduct_mulVec_nonneg (Dv - D.e.mulVec ε)
    have h3 : 0 ≤ (Bv - D.q.mulVec ε) ⬝ᵥ D.μ_ε⁻¹.mulVec (Bv - D.q.mulVec ε) := by
      simpa [star_trivial] using hμ.inv.posSemidef.dotProduct_mulVec_nonneg (Bv - D.q.mulVec ε)
    by_cases hε : ε ≠ 0
    · have h1' : 0 < ε ⬝ᵥ D.C.mulVec ε := by simpa [star_trivial] using hC.dotProduct_mulVec_pos hε
      linarith
    · rw [not_ne_iff] at hε
      rw [hε, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero, sub_zero,
        dotProduct_zero, zero_add]
      have h2_0 : 0 ≤ Dv ⬝ᵥ D.κ_ε⁻¹.mulVec Dv := by
        simpa [star_trivial] using hκ.inv.posSemidef.dotProduct_mulVec_nonneg Dv
      have h3_0 : 0 ≤ Bv ⬝ᵥ D.μ_ε⁻¹.mulVec Bv := by
        simpa [star_trivial] using hμ.inv.posSemidef.dotProduct_mulVec_nonneg Bv
      by_cases hD : Dv ≠ 0
      · have h2' : 0 < Dv ⬝ᵥ D.κ_ε⁻¹.mulVec Dv := by simpa [star_trivial] using hκ.inv.dotProduct_mulVec_pos hD
        linarith
      · rw [not_ne_iff] at hD
        have hB : Bv ≠ 0 := by
          intro hB0
          apply hX
          rw [hXeq, hε, hD, hB0]
          ext i; rcases i with i | (i | i) <;> rfl
        have h3' : 0 < Bv ⬝ᵥ D.μ_ε⁻¹.mulVec Bv := by simpa [star_trivial] using hμ.inv.dotProduct_mulVec_pos hB
        linarith
  have hMeq : D.M = D.L⁻¹ := by
    calc D.M = 1 * D.M := (Matrix.one_mul _).symm
      _ = (D.L⁻¹ * D.L) * D.M := by rw [matrix_posDef_inv_mul hL_pd]
      _ = D.L⁻¹ * (D.L * D.M) := Matrix.mul_assoc _ _ _
      _ = D.L⁻¹ := by rw [hLM, Matrix.mul_one]
  have hML : D.M * D.L = 1 := by rw [hMeq]; exact matrix_posDef_inv_mul hL_pd
  have hM_pd : D.M.PosDef := by rw [hMeq]; exact hL_pd.inv
  -- Uniform two-sided ellipticity bounds ℓ_min I ⪯ L ⪯ ℓ_max I
  have hbounds : ∃ ℓ_min ℓ_max : ℝ, 0 < ℓ_min ∧ ℓ_min ≤ ℓ_max ∧
      MatrixLE (ℓ_min • (1 : Matrix TotalIdx TotalIdx ℝ)) D.L ∧
      MatrixLE D.L (ℓ_max • (1 : Matrix TotalIdx TotalIdx ℝ)) := by
    let ev := hL_symm.eigenvalues
    have hev_pos : ∀ i : TotalIdx, 0 < ev i := fun i => hL_pd.eigenvalues_pos i
    let ℓ_min : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty ev
    let ℓ_max : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty ev
    have hℓ_pos : 0 < ℓ_min := (Finset.lt_inf'_iff _).mpr fun i _ => hev_pos i
    have hℓ_le : ℓ_min ≤ ℓ_max :=
      le_trans (Finset.inf'_le ev (Finset.mem_univ (Sum.inl 0)))
        (Finset.le_sup' ev (Finset.mem_univ (Sum.inl 0)))
    let U : Matrix TotalIdx TotalIdx ℝ := (hL_symm.eigenvectorUnitary : Matrix TotalIdx TotalIdx ℝ)
    have hU_orth : U * Uᵀ = 1 := by
      have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hL_symm.eigenvectorUnitary.2
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hL_eq : D.L = U * Matrix.diagonal ev * Uᵀ := by
      have h := hL_symm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
      simpa [U, ev] using h
    have hquad_fn : ∀ x : TotalIdx → ℝ,
        let y := Uᵀ.mulVec x
        y ⬝ᵥ y = x ⬝ᵥ x ∧ x ⬝ᵥ D.L.mulVec x = ∑ i : TotalIdx, ev i * (y i) ^ 2 := by
      intro x y
      constructor
      · calc y ⬝ᵥ y = (Uᵀ.mulVec x) ⬝ᵥ (Uᵀ.mulVec x) := rfl
          _ = (x ᵥ* U) ⬝ᵥ (Uᵀ.mulVec x) := by rw [← Matrix.mulVec_transpose]
          _ = x ⬝ᵥ U.mulVec (Uᵀ.mulVec x) := (Matrix.dotProduct_mulVec x U _).symm
          _ = x ⬝ᵥ (U * Uᵀ).mulVec x := by rw [Matrix.mulVec_mulVec]
          _ = x ⬝ᵥ x := by rw [hU_orth, Matrix.one_mulVec]
      · calc x ⬝ᵥ D.L.mulVec x = x ⬝ᵥ (U * Matrix.diagonal ev * Uᵀ).mulVec x := by rw [hL_eq]
          _ = x ⬝ᵥ (U * (Matrix.diagonal ev * Uᵀ)).mulVec x := by rw [Matrix.mul_assoc]
          _ = x ⬝ᵥ U.mulVec ((Matrix.diagonal ev).mulVec (Uᵀ.mulVec x)) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal ev).mulVec y := Matrix.dotProduct_mulVec x U _
          _ = y ⬝ᵥ (Matrix.diagonal ev).mulVec y := by rw [← Matrix.mulVec_transpose]
          _ = ∑ i : TotalIdx, y i * (ev i * y i) := by
              simp [dotProduct, Matrix.mulVec_diagonal]
          _ = ∑ i : TotalIdx, ev i * (y i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨ℓ_min, ℓ_max, hℓ_pos, hℓ_le, ?_, ?_⟩
    · rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hL_symm.sub (isHermitian_smul_one _), fun x => ?_⟩
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg]
      rcases hquad_fn x with ⟨hnorm, hquad⟩
      rw [hquad, ← hnorm]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ℓ_min ≤ ev i := Finset.inf'_le ev (Finset.mem_univ i)
      nlinarith [sq_nonneg ((Uᵀ.mulVec x) i)]
    · rw [MatrixLE, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(isHermitian_smul_one _).sub hL_symm, fun x => ?_⟩
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg]
      rcases hquad_fn x with ⟨hnorm, hquad⟩
      rw [hquad, ← hnorm]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ev i ≤ ℓ_max := Finset.le_sup' ev (Finset.mem_univ i)
      nlinarith [sq_nonneg ((Uᵀ.mulVec x) i)]
  exact ⟨hL_symm, hM_symm, hLM, hML, hL_pd, hM_pd, hbounds⟩

/-- Master Lemma 0(a) (homogenization duality part): For any `DualHomogSystem H`,
there exist unique symmetric SPD effective matrices `L_eff, M_eff : Matrix TotalIdx TotalIdx ℝ`
attaining the complementary primal and dual minimum principles with `M_eff = L_eff⁻¹`. -/
theorem lem0_a_homog_duality {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : DualHomogSystem H) :
    let L_eq := symmetricCoerciveEquiv S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower
    let M_op : H →L[ℝ] H := L_eq.symm.toContinuousLinearMap
    ∃ L_eff M_eff : Matrix TotalIdx TotalIdx ℝ,
      L_eff.PosDef ∧ M_eff.PosDef ∧ L_eff * M_eff = 1 ∧ M_eff * L_eff = 1 ∧
      (∀ Xbar : EuclideanSpace ℝ TotalIdx,
        ∃! Xtilde : S.E₀,
          (∀ w : S.E₀, ⟪S.L (S.ι₀ Xbar + (Xtilde : H)), (w : H)⟫ = 0) ∧
          (∀ w : S.E₀, (Xbar : TotalIdx → ℝ) ⬝ᵥ L_eff.mulVec (Xbar : TotalIdx → ℝ) ≤
            ⟪S.L (S.ι₀ Xbar + (w : H)), S.ι₀ Xbar + (w : H)⟫) ∧
          ⟪S.L (S.ι₀ Xbar + (Xtilde : H)), S.ι₀ Xbar + (Xtilde : H)⟫ =
            (Xbar : TotalIdx → ℝ) ⬝ᵥ L_eff.mulVec (Xbar : TotalIdx → ℝ)) ∧
      (∀ Ybar : EuclideanSpace ℝ TotalIdx,
        ∃! Ytilde : S.S₀,
          (∀ w : S.S₀, ⟪M_op (S.ι₀ Ybar + (Ytilde : H)), (w : H)⟫ = 0) ∧
          (∀ w : S.S₀, (Ybar : TotalIdx → ℝ) ⬝ᵥ M_eff.mulVec (Ybar : TotalIdx → ℝ) ≤
            ⟪M_op (S.ι₀ Ybar + (w : H)), S.ι₀ Ybar + (w : H)⟫) ∧
          ⟪M_op (S.ι₀ Ybar + (Ytilde : H)), S.ι₀ Ybar + (Ytilde : H)⟫ =
            (Ybar : TotalIdx → ℝ) ⬝ᵥ M_eff.mulVec (Ybar : TotalIdx → ℝ)) := by
  intro L_eq M_op
  have hL_eq_app : ∀ x, L_eq x = S.L x :=
    symmetricCoerciveEquiv_apply S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower
  have hM_symm : ∀ x y, ⟪M_op x, y⟫ = ⟪x, M_op y⟫ :=
    symmetricCoerciveEquiv_symm_symm S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower
  obtain ⟨m_min, hm_pos, hM_coerc⟩ :=
    symmetricCoerciveEquiv_symm_coercive S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower
  have hM_coerc' : ∀ x, m_min * ‖x‖ ^ 2 ≤ ⟪M_op x, x⟫ := fun x => hM_coerc x
  -- Define primal minimizer map Xbar ↦ Xtilde(Xbar) ∈ E₀
  have hP_uniq : ∀ Xbar : EuclideanSpace ℝ TotalIdx,
      ∃! u : S.E₀, ∀ w : S.E₀, ⟪S.L (S.ι₀ Xbar + (u : H)), (w : H)⟫ = 0 :=
    fun Xbar => quadratic_min_unique S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower S.E₀ S.hE_closed (S.ι₀ Xbar)
  let Xtilde : EuclideanSpace ℝ TotalIdx → S.E₀ := fun Xbar => Classical.choose (hP_uniq Xbar)
  have hXtilde_EL : ∀ Xbar (w : S.E₀), ⟪S.L (S.ι₀ Xbar + (Xtilde Xbar : H)), (w : H)⟫ = 0 :=
    fun Xbar => (Classical.choose_spec (hP_uniq Xbar)).1
  have hXtilde_uniq : ∀ Xbar (u : S.E₀),
      (∀ w : S.E₀, ⟪S.L (S.ι₀ Xbar + (u : H)), (w : H)⟫ = 0) → u = Xtilde Xbar :=
    fun Xbar u hu => (Classical.choose_spec (hP_uniq Xbar)).2 u hu
  -- Define dual minimizer map Ybar ↦ Ytilde(Ybar) ∈ S₀
  have hD_uniq : ∀ Ybar : EuclideanSpace ℝ TotalIdx,
      ∃! u : S.S₀, ∀ w : S.S₀, ⟪M_op (S.ι₀ Ybar + (u : H)), (w : H)⟫ = 0 :=
    fun Ybar => quadratic_min_unique M_op m_min hm_pos hM_symm hM_coerc' S.S₀ S.hS_closed (S.ι₀ Ybar)
  let Ytilde : EuclideanSpace ℝ TotalIdx → S.S₀ := fun Ybar => Classical.choose (hD_uniq Ybar)
  have hYtilde_EL : ∀ Ybar (w : S.S₀), ⟪M_op (S.ι₀ Ybar + (Ytilde Ybar : H)), (w : H)⟫ = 0 :=
    fun Ybar => (Classical.choose_spec (hD_uniq Ybar)).1
  have hYtilde_uniq : ∀ Ybar (u : S.S₀),
      (∀ w : S.S₀, ⟪M_op (S.ι₀ Ybar + (u : H)), (w : H)⟫ = 0) → u = Ytilde Ybar :=
    fun Ybar u hu => (Classical.choose_spec (hD_uniq Ybar)).2 u hu
  -- Total field X(Xbar) = ι₀ Xbar + Xtilde Xbar, and its image Y = L(X) has mean L_eff Xbar
  let Xtot : EuclideanSpace ℝ TotalIdx → H := fun Xbar => S.ι₀ Xbar + (Xtilde Xbar : H)
  let Ytot : EuclideanSpace ℝ TotalIdx → H := fun Ybar => S.ι₀ Ybar + (Ytilde Ybar : H)
  -- Linearity of Xtilde and Ytilde
  have hXtilde_add : ∀ a b, Xtilde (a + b) = Xtilde a + Xtilde b := by
    intro a b
    symm; apply hXtilde_uniq (a + b); intro w
    have hsplit : S.ι₀ (a + b) + ((Xtilde a + Xtilde b : S.E₀) : H) = Xtot a + Xtot b := by
      simp [Xtot, map_add]; abel
    rw [hsplit, map_add, inner_add_left, hXtilde_EL a w, hXtilde_EL b w, add_zero]
  have hXtilde_smul : ∀ (r : ℝ) a, Xtilde (r • a) = r • Xtilde a := by
    intro r a
    symm; apply hXtilde_uniq (r • a); intro w
    have hsplit : S.ι₀ (r • a) + ((r • Xtilde a : S.E₀) : H) = r • Xtot a := by
      simp [Xtot, map_smul, smul_add]
    rw [hsplit, map_smul, inner_smul_left, hXtilde_EL a w, mul_zero]
  have hYtilde_add : ∀ a b, Ytilde (a + b) = Ytilde a + Ytilde b := by
    intro a b
    symm; apply hYtilde_uniq (a + b); intro w
    have hsplit : S.ι₀ (a + b) + ((Ytilde a + Ytilde b : S.S₀) : H) = Ytot a + Ytot b := by
      simp [Ytot, map_add]; abel
    rw [hsplit, map_add, inner_add_left, hYtilde_EL a w, hYtilde_EL b w, add_zero]
  have hYtilde_smul : ∀ (r : ℝ) a, Ytilde (r • a) = r • Ytilde a := by
    intro r a
    symm; apply hYtilde_uniq (r • a); intro w
    have hsplit : S.ι₀ (r • a) + ((r • Ytilde a : S.S₀) : H) = r • Ytot a := by
      simp [Ytot, map_smul, smul_add]
    rw [hsplit, map_smul, inner_smul_left, hYtilde_EL a w, mul_zero]
  -- Standard basis of EuclideanSpace ℝ TotalIdx
  let e_b : TotalIdx → EuclideanSpace ℝ TotalIdx := fun i => EuclideanSpace.single i 1
  have he_b_apply : ∀ (i j : TotalIdx), e_b i j = if j = i then 1 else 0 := by
    intro i j
    change Pi.single (M := fun _ : TotalIdx => ℝ) i (1 : ℝ) j = if j = i then 1 else 0
    simp [Pi.single_apply]
  have hdot_eq : ∀ (x y : EuclideanSpace ℝ TotalIdx), ⟪x, y⟫ = (x : TotalIdx → ℝ) ⬝ᵥ (y : TotalIdx → ℝ) := by
    intro x y
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  -- Define L_eff and M_eff entrywise via the Euler-Lagrange bilinear forms
  let L_eff : Matrix TotalIdx TotalIdx ℝ := Matrix.of fun i j => ⟪S.ι₀ (e_b i), S.L (Xtot (e_b j))⟫
  let M_eff : Matrix TotalIdx TotalIdx ℝ := Matrix.of fun i j => ⟪S.ι₀ (e_b i), M_op (Ytot (e_b j))⟫
  -- Helper: expand any x : EuclideanSpace ℝ TotalIdx in the basis e_b
  have hexpand : ∀ x : EuclideanSpace ℝ TotalIdx, x = ∑ i : TotalIdx, x i • e_b i := by
    intro x
    ext j
    have hsum : (∑ i : TotalIdx, x i • e_b i) j = ∑ i : TotalIdx, (x i • e_b i) j := by
      have h := congrFun (map_sum (WithLp.linearEquiv 2 ℝ (TotalIdx → ℝ)) (fun i => x i • e_b i) Finset.univ) j
      simpa [Finset.sum_apply] using h
    rw [hsum]
    simp [he_b_apply]
  have hXtot_lin : ∀ x : EuclideanSpace ℝ TotalIdx, Xtot x = ∑ j : TotalIdx, x j • Xtot (e_b j) := by
    intro x
    have hX_add : ∀ a b, Xtot (a + b) = Xtot a + Xtot b := by
      intro a b; simp [Xtot, map_add, hXtilde_add]; abel
    have hX_smul : ∀ (r : ℝ) a, Xtot (r • a) = r • Xtot a := by
      intro r a; simp [Xtot, map_smul, hXtilde_smul, smul_add]
    have hX_zero : Xtot 0 = 0 := by
      have := hX_smul 0 0; simpa using this
    conv_lhs => rw [hexpand x]
    induction (Finset.univ : Finset TotalIdx) using Finset.cons_induction with
    | empty => simp [hX_zero]
    | cons a s ha ih => simp only [Finset.sum_cons, hX_add, hX_smul, ih]
  have hYtot_lin : ∀ y : EuclideanSpace ℝ TotalIdx, Ytot y = ∑ j : TotalIdx, y j • Ytot (e_b j) := by
    intro y
    have hY_add : ∀ a b, Ytot (a + b) = Ytot a + Ytot b := by
      intro a b; simp [Ytot, map_add, hYtilde_add]; abel
    have hY_smul : ∀ (r : ℝ) a, Ytot (r • a) = r • Ytot a := by
      intro r a; simp [Ytot, map_smul, hYtilde_smul, smul_add]
    have hY_zero : Ytot 0 = 0 := by
      have := hY_smul 0 0; simpa using this
    conv_lhs => rw [hexpand y]
    induction (Finset.univ : Finset TotalIdx) using Finset.cons_induction with
    | empty => simp [hY_zero]
    | cons a s ha ih => simp only [Finset.sum_cons, hY_add, hY_smul, ih]
  -- Bilinear form identities
  have hLeff_bilin : ∀ u v : EuclideanSpace ℝ TotalIdx,
      (u : TotalIdx → ℝ) ⬝ᵥ L_eff.mulVec (v : TotalIdx → ℝ) = ⟪S.ι₀ u, S.L (Xtot v)⟫ := by
    intro u v
    conv_rhs => rw [hexpand u, hXtot_lin v]
    simp only [map_sum, map_smul, dotProduct, Matrix.mulVec, L_eff, Matrix.of_apply, Finset.mul_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hMeff_bilin : ∀ u v : EuclideanSpace ℝ TotalIdx,
      (u : TotalIdx → ℝ) ⬝ᵥ M_eff.mulVec (v : TotalIdx → ℝ) = ⟪S.ι₀ u, M_op (Ytot v)⟫ := by
    intro u v
    conv_rhs => rw [hexpand u, hYtot_lin v]
    simp only [map_sum, map_smul, dotProduct, Matrix.mulVec, M_eff, Matrix.of_apply, Finset.mul_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  -- Energy equals bilinear form
  have hLeff_energy : ∀ u v : EuclideanSpace ℝ TotalIdx,
      ⟪S.ι₀ u, S.L (Xtot v)⟫ = ⟪Xtot u, S.L (Xtot v)⟫ := by
    intro u v
    have h0 : ⟪(Xtilde u : H), S.L (Xtot v)⟫ = 0 := by
      rw [real_inner_comm]; exact hXtilde_EL v (Xtilde u)
    change ⟪S.ι₀ u, S.L (Xtot v)⟫ = ⟪S.ι₀ u + (Xtilde u : H), S.L (Xtot v)⟫
    rw [inner_add_left, h0, add_zero]
  have hMeff_energy : ∀ u v : EuclideanSpace ℝ TotalIdx,
      ⟪S.ι₀ u, M_op (Ytot v)⟫ = ⟪Ytot u, M_op (Ytot v)⟫ := by
    intro u v
    have h0 : ⟪(Ytilde u : H), M_op (Ytot v)⟫ = 0 := by
      rw [real_inner_comm]; exact hYtilde_EL v (Ytilde u)
    change ⟪S.ι₀ u, M_op (Ytot v)⟫ = ⟪S.ι₀ u + (Ytilde u : H), M_op (Ytot v)⟫
    rw [inner_add_left, h0, add_zero]
  -- Symmetry and PosDef of L_eff and M_eff
  have hLeff_symm : L_eff.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, L_eff, Matrix.of_apply]
    rw [hLeff_energy (e_b j) (e_b i), hLeff_energy (e_b i) (e_b j), real_inner_comm, S.hL_symm]
  have hMeff_symm : M_eff.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, M_eff, Matrix.of_apply]
    rw [hMeff_energy (e_b j) (e_b i), hMeff_energy (e_b i) (e_b j), real_inner_comm, hM_symm]
  have hLeff_pd : L_eff.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hLeff_symm, fun x hx => ?_⟩
    let u : EuclideanSpace ℝ TotalIdx := WithLp.toLp 2 x
    rw [star_trivial, show x = (u : TotalIdx → ℝ) from rfl, hLeff_bilin u u, hLeff_energy u u,
      real_inner_comm]
    have hnorm_ge : ‖u‖ ^ 2 ≤ ‖Xtot u‖ ^ 2 := by
      have horth : ⟪S.ι₀ u, (Xtilde u : H)⟫ = 0 := S.hE_orth_const u _ (Xtilde u).2
      have hpyth : ‖Xtot u‖ ^ 2 = ‖S.ι₀ u‖ ^ 2 + ‖(Xtilde u : H)‖ ^ 2 := by
        simp only [Xtot, norm_add_sq_real, horth, mul_zero, add_zero]
      have hι : ‖S.ι₀ u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, S.hι_isom]
      nlinarith [sq_nonneg ‖(Xtilde u : H)‖]
    have hu_pos : 0 < ‖u‖ ^ 2 := by
      have hu_ne : u ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
      exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    nlinarith [S.hL_lower (Xtot u), S.hℓ_pos]
  have hMeff_pd : M_eff.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hMeff_symm, fun y hy => ?_⟩
    let v : EuclideanSpace ℝ TotalIdx := WithLp.toLp 2 y
    rw [star_trivial, show y = (v : TotalIdx → ℝ) from rfl, hMeff_bilin v v, hMeff_energy v v,
      real_inner_comm]
    have hnorm_ge : ‖v‖ ^ 2 ≤ ‖Ytot v‖ ^ 2 := by
      have horth : ⟪S.ι₀ v, (Ytilde v : H)⟫ = 0 := S.hS_orth_const v _ (Ytilde v).2
      have hpyth : ‖Ytot v‖ ^ 2 = ‖S.ι₀ v‖ ^ 2 + ‖(Ytilde v : H)‖ ^ 2 := by
        simp only [Ytot, norm_add_sq_real, horth, mul_zero, add_zero]
      have hι : ‖S.ι₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, S.hι_isom]
      nlinarith [sq_nonneg ‖(Ytilde v : H)‖]
    have hv_pos : 0 < ‖v‖ ^ 2 := by
      have hv_ne : v ≠ 0 := fun h => hy (congrArg WithLp.ofLp h)
      exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    nlinarith [hM_coerc' (Ytot v)]
  -- Complementary duality M_eff * L_eff = 1
  -- Key step: for any Xbar, decompose S.L (Xtot Xbar) = ι₀ c + e + s; EL forces e = 0,
  -- inner product with ι₀ u forces c = L_eff Xbar, and M_op (S.L (Xtot Xbar)) = Xtot Xbar is
  -- orthogonal to S₀, so s = Ytilde c and M_eff c = Xbar!
  have hML_eff : M_eff * L_eff = 1 := by
    ext i j
    -- Apply to basis vector e_b j
    let Xbar : EuclideanSpace ℝ TotalIdx := e_b j
    obtain ⟨c, e, s, he, hs, hdec⟩ := S.h_decomp (S.L (Xtot Xbar))
    -- Show e = 0 via Euler-Lagrange
    have he0 : e = 0 := by
      have h0 : ⟪S.L (Xtot Xbar), e⟫ = 0 := hXtilde_EL Xbar ⟨e, he⟩
      have h1 : ⟪S.ι₀ c, e⟫ = 0 := S.hE_orth_const c e he
      have h2 : ⟪s, e⟫ = 0 := by rw [real_inner_comm]; exact S.hES_orth e he s hs
      rw [hdec, inner_add_left, inner_add_left, h1, h2, zero_add, add_zero] at h0
      exact inner_self_eq_zero.mp h0
    have hL_eq_cs : S.L (Xtot Xbar) = S.ι₀ c + s := by rw [hdec, he0, add_zero]
    -- Show c = L_eff.mulVec Xbar
    have hc_eq : (c : TotalIdx → ℝ) = L_eff.mulVec (Xbar : TotalIdx → ℝ) := by
      ext k
      have h1 : ⟪S.ι₀ (e_b k), S.L (Xtot Xbar)⟫ = ⟪S.ι₀ (e_b k), S.ι₀ c + s⟫ := by rw [hL_eq_cs]
      rw [inner_add_right, S.hS_orth_const (e_b k) s hs, add_zero, S.hι_isom, hdot_eq] at h1
      have h2 : (e_b k : TotalIdx → ℝ) ⬝ᵥ (c : TotalIdx → ℝ) = c k := by
        simp [dotProduct, he_b_apply]
      rw [h2] at h1
      have h3 : ⟪S.ι₀ (e_b k), S.L (Xtot Xbar)⟫ = (L_eff.mulVec (Xbar : TotalIdx → ℝ)) k := by
        rw [← hLeff_bilin (e_b k) Xbar]
        simp [dotProduct, he_b_apply]
      exact h1.symm.trans h3
    -- Show s = Ytilde c by checking EL for M_op (ι₀ c + s) = M_op (S.L (Xtot Xbar)) = Xtot Xbar
    have hML_cancel : M_op (S.ι₀ c + s) = Xtot Xbar := by
      rw [← hL_eq_cs, ← hL_eq_app]
      exact L_eq.symm_apply_apply (Xtot Xbar)
    have hs_eq : (⟨s, hs⟩ : S.S₀) = Ytilde c := by
      apply hYtilde_uniq c ⟨s, hs⟩
      intro w
      rw [hML_cancel]
      simp only [Xtot, inner_add_left, real_inner_comm (S.ι₀ Xbar) (w : H),
        S.hS_orth_const Xbar _ w.2, S.hES_orth _ (Xtilde Xbar).2 _ w.2, add_zero]
    have hYtot_c : Ytot c = S.ι₀ c + s := by
      simp only [Ytot, ← hs_eq]
    calc (M_eff * L_eff) i j
        = (M_eff.mulVec (L_eff.mulVec (Xbar : TotalIdx → ℝ))) i := by
          rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Xbar, he_b_apply]
      _ = (M_eff.mulVec (c : TotalIdx → ℝ)) i := by rw [← hc_eq]
      _ = (e_b i : TotalIdx → ℝ) ⬝ᵥ M_eff.mulVec (c : TotalIdx → ℝ) := by
          simp [dotProduct, he_b_apply]
      _ = ⟪S.ι₀ (e_b i), M_op (Ytot c)⟫ := hMeff_bilin (e_b i) c
      _ = ⟪S.ι₀ (e_b i), Xtot Xbar⟫ := by rw [hYtot_c, hML_cancel]
      _ = ⟪S.ι₀ (e_b i), S.ι₀ Xbar⟫ := by
          simp only [Xtot, inner_add_right, S.hE_orth_const (e_b i) _ (Xtilde Xbar).2, add_zero]
      _ = ⟪e_b i, e_b j⟫ := S.hι_isom (e_b i) (e_b j)
      _ = (1 : Matrix TotalIdx TotalIdx ℝ) i j := by
          rw [hdot_eq]; simp [dotProduct, he_b_apply, Matrix.one_apply, eq_comm]
  have hLM_eff : L_eff * M_eff = 1 := by
    have hMeq : M_eff = L_eff⁻¹ := by
      calc M_eff = M_eff * 1 := (Matrix.mul_one _).symm
        _ = M_eff * (L_eff * L_eff⁻¹) := by rw [matrix_posDef_mul_inv hLeff_pd]
        _ = (M_eff * L_eff) * L_eff⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = L_eff⁻¹ := by rw [hML_eff, Matrix.one_mul]
    rw [hMeq]; exact matrix_posDef_mul_inv hLeff_pd
  refine ⟨L_eff, M_eff, hLeff_pd, hMeff_pd, hLM_eff, hML_eff, ?_, ?_⟩
  · intro Xbar
    refine ⟨Xtilde Xbar, ⟨hXtilde_EL Xbar, ?_, ?_⟩, fun u hu => hXtilde_uniq Xbar u hu.1⟩
    · intro w
      rw [hLeff_bilin Xbar Xbar, hLeff_energy Xbar Xbar, real_inner_comm]
      have hexp := quadratic_min_expansion S.L S.hL_symm S.E₀ (S.ι₀ Xbar) (Xtilde Xbar) w (hXtilde_EL Xbar)
      have hpsd : 0 ≤ ⟪S.L ((w : H) - (Xtilde Xbar : H)), (w : H) - (Xtilde Xbar : H)⟫ := by
        nlinarith [S.hL_lower ((w : H) - (Xtilde Xbar : H)), S.hℓ_pos, sq_nonneg ‖(w : H) - (Xtilde Xbar : H)‖]
      linarith
    · rw [hLeff_bilin Xbar Xbar, hLeff_energy Xbar Xbar, real_inner_comm]
  · intro Ybar
    refine ⟨Ytilde Ybar, ⟨hYtilde_EL Ybar, ?_, ?_⟩, fun u hu => hYtilde_uniq Ybar u hu.1⟩
    · intro w
      rw [hMeff_bilin Ybar Ybar, hMeff_energy Ybar Ybar, real_inner_comm]
      have hexp := quadratic_min_expansion M_op hM_symm S.S₀ (S.ι₀ Ybar) (Ytilde Ybar) w (hYtilde_EL Ybar)
      have hpsd : 0 ≤ ⟪M_op ((w : H) - (Ytilde Ybar : H)), (w : H) - (Ytilde Ybar : H)⟫ := by
        nlinarith [hM_coerc' ((w : H) - (Ytilde Ybar : H)), hm_pos, sq_nonneg ‖(w : H) - (Ytilde Ybar : H)‖]
      linarith
    · rw [hMeff_bilin Ybar Ybar, hMeff_energy Ybar Ybar, real_inner_comm]

end Lemma0a

/-! ## Section 3: Master Lemma 0(b) — Elastic-Schur Orthogonal Projection Identity -/

section Lemma0b

variable {H_mech H_EM : Type*}
  [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
  [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]

lemma MEContinuumSystem.aField_orth_bField (S : MEContinuumSystem H_mech H_EM)
    (E H : H_EM) : ⟪S.aField E, S.bField H⟫ = 0 := by
  simp only [MEContinuumSystem.aField, MEContinuumSystem.bField]
  rw [← S.he_supp_out E, ← S.hq_supp_out H, ← S.hχp_comm_s, ← S.hχm_comm_s,
    S.hχp_symm, S.hχ_disjoint, inner_zero_right]

lemma MEContinuumSystem.V_BC_isClosed (S : MEContinuumSystem H_mech H_EM) :
    IsClosed (S.V_BC : Set H_mech) := by
  have hS_closed : IsClosed (S.S_BC : Set H_mech) := S.E_BC.isClosed_orthogonal
  have hset : (S.V_BC : Set H_mech) = S.s_half.symm ⁻¹' (S.S_BC : Set H_mech) := by
    ext x
    simp only [MEContinuumSystem.V_BC, SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨S.s_half.symm x, hx, S.s_half.apply_symm_apply x⟩
  rw [hset]
  exact hS_closed.preimage S.s_half.symm.continuous

lemma MEContinuumSystem.W_BC_isClosed (S : MEContinuumSystem H_mech H_EM) :
    IsClosed (S.W_BC : Set H_mech) := by
  have hset : (S.W_BC : Set H_mech) = S.s_half ⁻¹' (S.E_BC : Set H_mech) := by
    ext x
    simp only [MEContinuumSystem.W_BC, MEContinuumSystem.C_half, SetLike.mem_coe,
      Submodule.mem_map, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨S.s_half x, hx, S.s_half.symm_apply_apply x⟩
  rw [hset]
  exact S.hE_closed.preimage S.s_half.continuous

/-- Exact orthogonal complement identity: `V_BCᗮ = (s^{1/2} S_BC)ᗮ = C^{1/2} E_BC = W_BC`. -/
lemma MEContinuumSystem.V_BC_orthogonal_eq_W_BC (S : MEContinuumSystem H_mech H_EM) :
    S.V_BCᗮ = S.W_BC := by
  haveI : CompleteSpace S.E_BC := S.hE_closed.completeSpace_coe
  ext w
  simp only [Submodule.mem_orthogonal, MEContinuumSystem.V_BC, MEContinuumSystem.W_BC,
    MEContinuumSystem.C_half, Submodule.mem_map]
  constructor
  · intro hw
    have hsw_orth : S.s_half w ∈ S.S_BCᗮ := by
      rw [Submodule.mem_orthogonal]
      intro σ hσ
      rw [← S.hs_symm]
      exact hw (S.s_half σ) ⟨σ, hσ, rfl⟩
    have hsw_mem : S.s_half w ∈ S.E_BC := by
      rwa [MEContinuumSystem.S_BC, Submodule.orthogonal_orthogonal] at hsw_orth
    exact ⟨S.s_half w, hsw_mem, S.s_half.symm_apply_apply w⟩
  · rintro ⟨e, he, rfl⟩ u ⟨σ, hσ, rfl⟩
    change ⟪S.s_half σ, S.s_half.symm e⟫ = 0
    rw [S.hs_symm, S.s_half.apply_symm_apply, real_inner_comm]
    exact hσ e he

/-- Exact dual--primal elastic-Schur identity for fixed `(E, H)` (Lemma 0(b), Step 3). -/
theorem MEContinuumSystem.elastic_schur_pointwise (S : MEContinuumSystem H_mech H_EM)
    (E H : H_EM) :
    letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
    letI : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
    let P_BC := S.V_BC.starProjection
    let Q_BC := S.W_BC.starProjection
    (∀ σ ∈ S.S_BC,
      ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 ≤ S.dualEnergy3 σ E H) ∧
    (∃ σ_opt ∈ S.S_BC,
      S.dualEnergy3 σ_opt E H = ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2) ∧
    (⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 =
      ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2) := by
  letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  letI : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
  intro P_BC Q_BC
  set v : H_mech := S.aField E + S.bField H
  have hdual_rewrite : ∀ σ : H_mech,
      S.dualEnergy3 σ E H =
        ‖S.s_half σ + v‖ ^ 2 - ‖v‖ ^ 2 + ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ := by
    intro σ
    change ⟪σ, S.s_half (S.s_half σ)⟫ +
        2 * ⟪σ, S.s_half (S.s_half (S.e_adj E)) + S.s_half (S.s_half (S.q_adj H))⟫ +
        ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ = _
    have h1 : ⟪σ, S.s_half (S.s_half σ)⟫ = ‖S.s_half σ‖ ^ 2 := by
      rw [← S.hs_symm, real_inner_self_eq_norm_sq]
    have h2 : ⟪σ, S.s_half (S.s_half (S.e_adj E)) + S.s_half (S.s_half (S.q_adj H))⟫ =
        ⟪S.s_half σ, v⟫ := by
      change ⟪σ, S.s_half (S.s_half (S.e_adj E)) + S.s_half (S.s_half (S.q_adj H))⟫ =
        ⟪S.s_half σ, S.s_half (S.e_adj E) + S.s_half (S.q_adj H)⟫
      rw [inner_add_right, inner_add_right, ← S.hs_symm σ (S.s_half (S.e_adj E)),
        ← S.hs_symm σ (S.s_half (S.q_adj H))]
    rw [h1, h2, norm_add_sq_real]
    ring
  have hP_proj : ∀ τ ∈ S.V_BC,
      ‖τ + v‖ ^ 2 - ‖v‖ ^ 2 = ‖τ + P_BC v‖ ^ 2 - ‖P_BC v‖ ^ 2 := by
    intro τ hτ
    have horth1 : ⟪τ, v - P_BC v⟫ = 0 := by
      rw [real_inner_comm]
      exact S.V_BC.starProjection_inner_eq_zero v τ hτ
    have horth2 : ⟪P_BC v, v - P_BC v⟫ = 0 := by
      rw [real_inner_comm]
      exact S.V_BC.starProjection_inner_eq_zero v (P_BC v) (S.V_BC.starProjection_apply_mem v)
    have hv_split : v = P_BC v + (v - P_BC v) := by abel
    have hτv_split : τ + v = (τ + P_BC v) + (v - P_BC v) := by abel
    have hnorm1 : ‖τ + v‖ ^ 2 = ‖τ + P_BC v‖ ^ 2 + ‖v - P_BC v‖ ^ 2 := by
      rw [hτv_split, norm_add_sq_real, inner_add_left, horth1, horth2, add_zero, mul_zero, add_zero]
    have hnorm2 : ‖v‖ ^ 2 = ‖P_BC v‖ ^ 2 + ‖v - P_BC v‖ ^ 2 := by
      conv_lhs => rw [hv_split]
      rw [norm_add_sq_real, horth2, mul_zero, add_zero]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    have hτ : S.s_half σ ∈ S.V_BC := ⟨σ, hσ, rfl⟩
    rw [hdual_rewrite σ, hP_proj (S.s_half σ) hτ]
    nlinarith [sq_nonneg ‖S.s_half σ + P_BC v‖]
  · have hPmem : P_BC v ∈ S.V_BC := S.V_BC.starProjection_apply_mem v
    rcases hPmem with ⟨σ₀, hσ₀, hσ₀_eq⟩
    change S.s_half σ₀ = P_BC v at hσ₀_eq
    refine ⟨-σ₀, S.S_BC.neg_mem hσ₀, ?_⟩
    have hτ : S.s_half (-σ₀) ∈ S.V_BC := ⟨-σ₀, S.S_BC.neg_mem hσ₀, rfl⟩
    rw [hdual_rewrite (-σ₀), hP_proj (S.s_half (-σ₀)) hτ, map_neg, hσ₀_eq, neg_add_cancel,
      norm_zero, zero_pow two_ne_zero]
    ring
  · have hQ_eq : Q_BC v = v - P_BC v := by
      have hW_eq : S.W_BC = S.V_BCᗮ := S.V_BC_orthogonal_eq_W_BC.symm
      have h1 : Q_BC v = S.V_BCᗮ.starProjection v := by
        simp only [Q_BC, hW_eq]
      rw [h1, Submodule.starProjection_orthogonal_val]
    have hpyth : ‖v‖ ^ 2 - ‖P_BC v‖ ^ 2 = ‖Q_BC v‖ ^ 2 := by
      have horth : ⟪P_BC v, v - P_BC v⟫ = 0 := by
        rw [real_inner_comm]
        exact S.V_BC.starProjection_inner_eq_zero v (P_BC v) (S.V_BC.starProjection_apply_mem v)
      have hv_split : v = P_BC v + (v - P_BC v) := by abel
      have hnorm : ‖v‖ ^ 2 = ‖P_BC v‖ ^ 2 + ‖v - P_BC v‖ ^ 2 := by
        conv_lhs => rw [hv_split]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      rw [hQ_eq]; linarith
    have hab : ‖v‖ ^ 2 = ‖S.aField E‖ ^ 2 + ‖S.bField H‖ ^ 2 := by
      simp only [v, norm_add_sq_real, S.aField_orth_bField E H, mul_zero, add_zero]
    have hκ_id : ⟪E, S.κ_σ E⟫ - ‖S.aField E‖ ^ 2 = ⟪E, S.κ_ε E⟫ := by
      change ⟪E, S.κ_ε E + S.e (S.s_half (S.s_half (S.e_adj E)))⟫ - ‖S.s_half (S.e_adj E)‖ ^ 2 =
        ⟪E, S.κ_ε E⟫
      rw [inner_add_right]
      have h1 : ⟪E, S.e (S.s_half (S.s_half (S.e_adj E)))⟫ = ‖S.s_half (S.e_adj E)‖ ^ 2 := by
        rw [real_inner_comm, S.he_adj, S.hs_symm, real_inner_self_eq_norm_sq]
      linarith
    have hμ_id : ⟪H, S.μ_σ H⟫ - ‖S.bField H‖ ^ 2 = ⟪H, S.μ_ε H⟫ := by
      change ⟪H, S.μ_ε H + S.q (S.s_half (S.s_half (S.q_adj H)))⟫ - ‖S.s_half (S.q_adj H)‖ ^ 2 =
        ⟪H, S.μ_ε H⟫
      rw [inner_add_right]
      have h1 : ⟪H, S.q (S.s_half (S.s_half (S.q_adj H)))⟫ = ‖S.s_half (S.q_adj H)‖ ^ 2 := by
        rw [real_inner_comm, S.hq_adj, S.hs_symm, real_inner_self_eq_norm_sq]
      linarith
    linarith

end Lemma0b

/-! ## Section 4: Master Lemma 0(c) — Block-Diagonal Port-Compression Contraction -/

section Lemma0c

variable {X₁ X₂ : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]

lemma hprod_norm_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : HProd E F) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  rfl

lemma hprod_ext {E F : Type*} {p q : HProd E F} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Sign-flip unitary involution `J (x₁, x₂) = (x₁, -x₂)` on `HProd X₁ X₂`. -/
noncomputable def signFlipH : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (p.fst, -p.snd)
      map_add' := fun _ _ => hprod_ext rfl (neg_add _ _)
      map_smul' := fun _ _ => hprod_ext rfl (smul_neg _ _).symm }
    1 (fun p => by
      rw [one_mul]
      change ‖WithLp.toLp 2 (p.fst, -p.snd)‖ ≤ ‖p‖
      have hsq : ‖WithLp.toLp 2 (p.fst, -p.snd)‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]
        change ‖p.fst‖ ^ 2 + ‖-p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
        rw [norm_neg]
      nlinarith [norm_nonneg (WithLp.toLp 2 (p.fst, -p.snd)), norm_nonneg p])

lemma signFlipH_invol (p : HProd X₁ X₂) : signFlipH (signFlipH p) = p :=
  hprod_ext rfl (neg_neg p.snd)

lemma signFlipH_symm (p q : HProd X₁ X₂) : ⟪signFlipH p, q⟫ = ⟪p, signFlipH q⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪p.fst, q.fst⟫ + ⟪-p.snd, q.snd⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, -q.snd⟫
  rw [inner_neg_left, inner_neg_right]

lemma BlockPortOperator.diag_pos (B : BlockPortOperator X₁ X₂) :
    (∀ x₁ : X₁, x₁ ≠ 0 → 0 < ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫) ∧
    (∀ x₂ : X₂, x₂ ≠ 0 → 0 < ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) := by
  constructor
  · intro x₁ hx₁
    have hne : WithLp.toLp 2 (x₁, (0 : X₂)) ≠ 0 := fun h => hx₁ (congrArg (fun p => (WithLp.ofLp p).1) h)
    have hco := B.hK_coercive (WithLp.toLp 2 (x₁, (0 : X₂)))
    rw [real_inner_comm]
    nlinarith [B.hc_pos, sq_pos_of_pos (norm_pos_iff.mpr hne)]
  · intro x₂ hx₂
    have hne : WithLp.toLp 2 ((0 : X₁), x₂) ≠ 0 := fun h => hx₂ (congrArg (fun p => (WithLp.ofLp p).2) h)
    have hco := B.hK_coercive (WithLp.toLp 2 ((0 : X₁), x₂))
    rw [real_inner_comm]
    nlinarith [B.hc_pos, sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- Characterization of `ρ(K) ≤ r` via the bilinear Cauchy-Schwarz bound and via the
sign-flip Loewner inequality `(1 - r) K ⪯ (1 + r) J K J`. -/
lemma BlockPortOperator.portCoupling_le_iff_loewner (B : BlockPortOperator X₁ X₂)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∀ (x₁ : X₁) (x₂ : X₂),
      |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| ≤
        r * Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫)) ↔
    (∀ p : HProd X₁ X₂, (1 - r) * ⟪B.K p, p⟫ ≤ (1 + r) * ⟪B.K (signFlipH p), signFlipH p⟫) := by
  have hexpand : ∀ (x₁ : X₁) (x₂ : X₂),
      let p : HProd X₁ X₂ := WithLp.toLp 2 (x₁, x₂)
      let p₁ : HProd X₁ X₂ := WithLp.toLp 2 (x₁, (0 : X₂))
      let p₂ : HProd X₁ X₂ := WithLp.toLp 2 ((0 : X₁), x₂)
      ⟪B.K p, p⟫ = ⟪p₁, B.K p₁⟫ + ⟪p₂, B.K p₂⟫ + 2 * ⟪p₁, B.K p₂⟫ ∧
      ⟪B.K (signFlipH p), signFlipH p⟫ = ⟪p₁, B.K p₁⟫ + ⟪p₂, B.K p₂⟫ - 2 * ⟪p₁, B.K p₂⟫ := by
    intro x₁ x₂ p p₁ p₂
    have hp : p = p₁ + p₂ := hprod_ext (by simp [p, p₁, p₂]) (by simp [p, p₁, p₂])
    have hJp : signFlipH p = p₁ - p₂ := hprod_ext (by simp [signFlipH, p, p₁, p₂]) (by simp [signFlipH, p, p₁, p₂])
    have h12 : ⟪B.K p₁, p₂⟫ = ⟪p₁, B.K p₂⟫ := B.hK_symm p₁ p₂
    have h21 : ⟪B.K p₂, p₁⟫ = ⟪p₁, B.K p₂⟫ := real_inner_comm _ _
    have h11 : ⟪B.K p₁, p₁⟫ = ⟪p₁, B.K p₁⟫ := real_inner_comm _ _
    have h22 : ⟪B.K p₂, p₂⟫ = ⟪p₂, B.K p₂⟫ := real_inner_comm _ _
    constructor
    · rw [hp, map_add, inner_add_left, inner_add_right, inner_add_right, h11, h12, h21, h22]; ring
    · rw [hJp, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]; ring
  constructor
  · intro hcs p
    rcases hexpand p.fst p.snd with ⟨h1, h2⟩
    set a := ⟪WithLp.toLp 2 (p.fst, (0 : X₂)), B.K (WithLp.toLp 2 (p.fst, (0 : X₂)))⟫
    set b := ⟪WithLp.toLp 2 ((0 : X₁), p.snd), B.K (WithLp.toLp 2 ((0 : X₁), p.snd))⟫
    set c := ⟪WithLp.toLp 2 (p.fst, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), p.snd))⟫
    have ha : 0 ≤ a := by
      dsimp only [a]; rw [real_inner_comm]; nlinarith [B.hK_coercive (WithLp.toLp 2 (p.fst, (0 : X₂))), B.hc_pos, sq_nonneg ‖WithLp.toLp 2 (p.fst, (0 : X₂))‖]
    have hb : 0 ≤ b := by
      dsimp only [b]; rw [real_inner_comm]; nlinarith [B.hK_coercive (WithLp.toLp 2 ((0 : X₁), p.snd)), B.hc_pos, sq_nonneg ‖WithLp.toLp 2 ((0 : X₁), p.snd)‖]
    have hamgm : 2 * Real.sqrt (a * b) ≤ a + b := by
      have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
      have : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
        rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]; ring
      linarith
    have hc_le : c ≤ r * Real.sqrt (a * b) := le_trans (le_abs_self c) (hcs p.fst p.snd)
    have hpeq : WithLp.toLp 2 (p.fst, p.snd) = p := hprod_ext rfl rfl
    rw [hpeq] at h1 h2
    rw [h1, h2]
    nlinarith
  · intro hloew x₁ x₂
    set a := ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫
    set b := ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫
    set c := ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫
    have htest : ∀ (t : ℝ) (s : ℝ), s = 1 ∨ s = -1 →
        2 * (t * s * c) ≤ r * (t ^ 2 * a + b) := by
      intro t s hs
      have h := hloew (WithLp.toLp 2 (t • x₁, s • x₂))
      rcases hexpand (t • x₁) (s • x₂) with ⟨h1, h2⟩
      rw [h1, h2] at h
      have hp1 : WithLp.toLp 2 (t • x₁, (0 : X₂)) = t • WithLp.toLp 2 (x₁, (0 : X₂)) :=
        hprod_ext rfl (by simp)
      have hp2 : WithLp.toLp 2 ((0 : X₁), s • x₂) = s • WithLp.toLp 2 ((0 : X₁), x₂) :=
        hprod_ext (by simp) rfl
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      simp only [hp1, hp2, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h
      have ha' : t * (t * a) = t ^ 2 * a := by ring
      have hb' : s * (s * b) = b := by linear_combination b * hs2
      have hc' : s * (t * c) = t * s * c := by ring
      change (1 - r) * (t * (t * a) + s * (s * b) + 2 * (s * (t * c))) ≤
        (1 + r) * (t * (t * a) + s * (s * b) - 2 * (s * (t * c))) at h
      rw [ha', hb', hc'] at h
      linarith
    have ha : 0 ≤ a := by
      dsimp only [a]; rw [real_inner_comm]; nlinarith [B.hK_coercive (WithLp.toLp 2 (x₁, (0 : X₂))), B.hc_pos, sq_nonneg ‖WithLp.toLp 2 (x₁, (0 : X₂))‖]
    have hb : 0 ≤ b := by
      dsimp only [b]; rw [real_inner_comm]; nlinarith [B.hK_coercive (WithLp.toLp 2 ((0 : X₁), x₂)), B.hc_pos, sq_nonneg ‖WithLp.toLp 2 ((0 : X₁), x₂)‖]
    by_cases ha0 : a = 0
    · have hx1 : x₁ = 0 := by
        by_contra hne
        exact (B.diag_pos.1 x₁ hne).ne' ha0
      simp [c, hx1, ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hb0 : b = 0
      · have hx2 : x₂ = 0 := by
          by_contra hne
          exact (B.diag_pos.2 x₂ hne).ne' hb0
        have hz : WithLp.toLp 2 ((0 : X₁), (0 : X₂)) = 0 := hprod_ext rfl rfl
        have hc0 : c = 0 := by dsimp only [c]; rw [hx2, hz, map_zero, inner_zero_right]
        rw [hc0, hb0]; simp
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        set t : ℝ := Real.sqrt (b / a)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
        have ht2 : t ^ 2 * a = b := by
          rw [Real.sq_sqrt (div_nonneg hb ha), div_mul_cancel₀ _ ha0]
        have hpos_c := htest t 1 (Or.inl rfl)
        have hneg_c := htest t (-1) (Or.inr rfl)
        rw [ht2] at hpos_c hneg_c
        have habs : 2 * t * |c| ≤ 2 * r * b := by
          have h2t : 0 < 2 * t := by linarith
          have hrew : 2 * t * |c| = |(2 * t) * c| := by
            rw [abs_mul (2 * t) c, abs_of_pos h2t]
          rw [hrew, abs_le]
          constructor <;> linarith
        have ht_sqrt : t * Real.sqrt (a * b) = b := by
          calc t * Real.sqrt (a * b) = Real.sqrt (b / a) * (Real.sqrt a * Real.sqrt b) := by
                rw [Real.sqrt_mul ha]
            _ = (Real.sqrt b / Real.sqrt a) * (Real.sqrt a * Real.sqrt b) := by
                rw [Real.sqrt_div hb]
            _ = Real.sqrt b * Real.sqrt b := by
                field_simp [Real.sqrt_ne_zero'.mpr ha_pos]
            _ = b := Real.mul_self_sqrt hb
        nlinarith

/-- Master Lemma 0(c) Part (2): Inversion invariance `ρ(K⁻¹) = ρ(K)` for every bounded
symmetric uniformly coercive block operator `K` on `X₁ ⊕ X₂`. -/
theorem lem0_c_inversion_invariance [Nontrivial X₁] [Nontrivial X₂]
    (B : BlockPortOperator X₁ X₂) :
    let K_eq := symmetricCoerciveEquiv B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
    portCoupling K_eq.symm.toContinuousLinearMap = portCoupling B.K := by
  intro K_eq
  have hK_app : ∀ x, K_eq x = B.K x :=
    symmetricCoerciveEquiv_apply B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
  have hKinv_symm : ∀ x y, ⟪K_eq.symm.toContinuousLinearMap x, y⟫ = ⟪x, K_eq.symm.toContinuousLinearMap y⟫ :=
    symmetricCoerciveEquiv_symm_symm B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
  obtain ⟨c', hc'_pos, hKinv_coerc⟩ :=
    symmetricCoerciveEquiv_symm_coercive B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
  let Binv : BlockPortOperator X₁ X₂ :=
    { K := K_eq.symm.toContinuousLinearMap
      c_min := c'
      hc_pos := hc'_pos
      hK_symm := hKinv_symm
      hK_coercive := fun x => hKinv_coerc x }
  -- Show ρ(Binv.K) ≤ r ↔ ρ(B.K) ≤ r for all r ∈ [0, 1)
  have hiff : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ((∀ (x₁ : X₁) (x₂ : X₂),
          |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| ≤
            r * Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
              ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫)) ↔
       (∀ (x₁ : X₁) (x₂ : X₂),
          |⟪WithLp.toLp 2 (x₁, (0 : X₂)), Binv.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| ≤
            r * Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), Binv.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
              ⟪WithLp.toLp 2 ((0 : X₁), x₂), Binv.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫))) := by
    intro r hr0 hr1
    rw [B.portCoupling_le_iff_loewner hr0 hr1, Binv.portCoupling_le_iff_loewner hr0 hr1]
    have h1mr : 0 < 1 - r := by linarith
    have h1pr : 0 < 1 + r := by linarith
    constructor
    · intro hloew y
      -- Apply inv_loewner_antitone to P = (1 - r) • K and Q = (1 + r) • (J K J)
      let P : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ := (1 - r) • B.K
      let Q : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ :=
        (1 + r) • ((signFlipH.comp B.K).comp signFlipH)
      let P_inv : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ := (1 - r)⁻¹ • Binv.K
      let Q_inv : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ :=
        (1 + r)⁻¹ • ((signFlipH.comp Binv.K).comp signFlipH)
      have hP_symm : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫ := fun u v => by
        simp [P, inner_smul_left, inner_smul_right, B.hK_symm]
      have hP_psd : ∀ u, 0 ≤ ⟪P u, u⟫ := fun u => by
        change 0 ≤ ⟪(1 - r) • B.K u, u⟫
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_nonneg h1mr.le (by nlinarith [B.hK_coercive u, B.hc_pos, sq_nonneg ‖u‖])
      have hP_inv_eq : ∀ u, P (P_inv u) = u := fun u => by
        change (1 - r) • B.K ((1 - r)⁻¹ • K_eq.symm u) = u
        rw [map_smul, smul_smul, mul_inv_cancel₀ h1mr.ne', one_smul, ← hK_app]
        exact K_eq.apply_symm_apply u
      have hQ_inv_eq : ∀ u, Q (Q_inv u) = u := fun u => by
        change (1 + r) • signFlipH (B.K (signFlipH ((1 + r)⁻¹ • signFlipH (K_eq.symm (signFlipH u))))) = u
        rw [map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ h1pr.ne', one_smul,
          signFlipH_invol, ← hK_app, K_eq.apply_symm_apply, signFlipH_invol]
      have hPQ : ∀ u, ⟪P u, u⟫ ≤ ⟪Q u, u⟫ := fun u => by
        change ⟪(1 - r) • B.K u, u⟫ ≤ ⟪(1 + r) • signFlipH (B.K (signFlipH u)), u⟫
        rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, signFlipH_symm]
        exact hloew u
      have hanti := inv_loewner_antitone P Q P_inv Q_inv hP_symm hP_psd hP_inv_eq hQ_inv_eq hPQ (signFlipH y)
      change ⟪(1 + r)⁻¹ • signFlipH (Binv.K (signFlipH (signFlipH y))), signFlipH y⟫ ≤
        ⟪(1 - r)⁻¹ • Binv.K (signFlipH y), signFlipH y⟫ at hanti
      rw [signFlipH_invol, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, signFlipH_symm, signFlipH_invol] at hanti
      have hmul : (1 - r) * (1 + r) > 0 := mul_pos h1mr h1pr
      have hstep := mul_le_mul_of_nonneg_left hanti hmul.le
      have hL : (1 - r) * (1 + r) * ((1 + r)⁻¹ * ⟪Binv.K y, y⟫) = (1 - r) * ⟪Binv.K y, y⟫ := by
        field_simp [h1pr.ne']
      have hR : (1 - r) * (1 + r) * ((1 - r)⁻¹ * ⟪Binv.K (signFlipH y), signFlipH y⟫) =
          (1 + r) * ⟪Binv.K (signFlipH y), signFlipH y⟫ := by
        field_simp [h1mr.ne']
      rw [hL, hR] at hstep
      exact hstep
    · intro hloew x
      let P : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ := (1 - r) • Binv.K
      let Q : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ :=
        (1 + r) • ((signFlipH.comp Binv.K).comp signFlipH)
      let P_inv : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ := (1 - r)⁻¹ • B.K
      let Q_inv : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂ :=
        (1 + r)⁻¹ • ((signFlipH.comp B.K).comp signFlipH)
      have hP_symm : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫ := fun u v => by
        simp [P, inner_smul_left, inner_smul_right, Binv.hK_symm]
      have hP_psd : ∀ u, 0 ≤ ⟪P u, u⟫ := fun u => by
        change 0 ≤ ⟪(1 - r) • Binv.K u, u⟫
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_nonneg h1mr.le (by nlinarith [Binv.hK_coercive u, Binv.hc_pos, sq_nonneg ‖u‖])
      have hP_inv_eq : ∀ u, P (P_inv u) = u := fun u => by
        change (1 - r) • K_eq.symm ((1 - r)⁻¹ • B.K u) = u
        rw [map_smul, smul_smul, mul_inv_cancel₀ h1mr.ne', one_smul, ← hK_app]
        exact K_eq.symm_apply_apply u
      have hQ_inv_eq : ∀ u, Q (Q_inv u) = u := fun u => by
        change (1 + r) • signFlipH (K_eq.symm (signFlipH ((1 + r)⁻¹ • signFlipH (B.K (signFlipH u))))) = u
        rw [map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ h1pr.ne', one_smul,
          signFlipH_invol, ← hK_app, K_eq.symm_apply_apply, signFlipH_invol]
      have hPQ : ∀ u, ⟪P u, u⟫ ≤ ⟪Q u, u⟫ := fun u => by
        change ⟪(1 - r) • Binv.K u, u⟫ ≤ ⟪(1 + r) • signFlipH (Binv.K (signFlipH u)), u⟫
        rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, signFlipH_symm]
        exact hloew u
      have hanti := inv_loewner_antitone P Q P_inv Q_inv hP_symm hP_psd hP_inv_eq hQ_inv_eq hPQ (signFlipH x)
      change ⟪(1 + r)⁻¹ • signFlipH (B.K (signFlipH (signFlipH x))), signFlipH x⟫ ≤
        ⟪(1 - r)⁻¹ • B.K (signFlipH x), signFlipH x⟫ at hanti
      rw [signFlipH_invol, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, signFlipH_symm, signFlipH_invol] at hanti
      have hmul : (1 - r) * (1 + r) > 0 := mul_pos h1mr h1pr
      have hstep := mul_le_mul_of_nonneg_left hanti hmul.le
      have hL : (1 - r) * (1 + r) * ((1 + r)⁻¹ * ⟪B.K x, x⟫) = (1 - r) * ⟪B.K x, x⟫ := by
        field_simp [h1pr.ne']
      have hR : (1 - r) * (1 + r) * ((1 - r)⁻¹ * ⟪B.K (signFlipH x), signFlipH x⟫) =
          (1 + r) * ⟪B.K (signFlipH x), signFlipH x⟫ := by
        field_simp [h1mr.ne']
      rw [hL, hR] at hstep
      exact hstep
  -- Both portCoupling sets are nonempty and bounded strictly below 1!
  have hlt1 : ∀ (B₀ : BlockPortOperator X₁ X₂),
      ∃ r₀ < 1, 0 ≤ r₀ ∧ ∀ (x₁ : X₁) (x₂ : X₂),
        |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| ≤
          r₀ * Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
            ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) := by
    intro B₀
    let M : ℝ := ‖B₀.K‖ + B₀.c_min + 1
    have hM_pos : 0 < M := by linarith [norm_nonneg B₀.K, B₀.hc_pos]
    have hratio : 0 < B₀.c_min / M ∧ B₀.c_min / M < 1 := by
      constructor
      · exact div_pos B₀.hc_pos hM_pos
      · rw [div_lt_one hM_pos]; linarith [norm_nonneg B₀.K]
    let r₀ : ℝ := 1 - B₀.c_min / M
    have hr0_nonneg : 0 ≤ r₀ := by linarith [hratio.2]
    have hr0_lt1 : r₀ < 1 := by linarith [hratio.1]
    refine ⟨r₀, hr0_lt1, hr0_nonneg, ?_⟩
    rw [B₀.portCoupling_le_iff_loewner hr0_nonneg hr0_lt1]
    intro p
    have hlow : B₀.c_min * ‖p‖ ^ 2 ≤ ⟪B₀.K (signFlipH p), signFlipH p⟫ := by
      have hnorm : ‖signFlipH p‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [hprod_norm_sq, hprod_norm_sq]
        change ‖p.fst‖ ^ 2 + ‖-p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
        rw [norm_neg]
      simpa [hnorm] using B₀.hK_coercive (signFlipH p)
    have hup : ⟪B₀.K p, p⟫ ≤ M * ‖p‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm (B₀.K p) p
      have hle : ⟪B₀.K p, p⟫ ≤ ‖B₀.K p‖ * ‖p‖ := le_trans (le_abs_self _) hcs
      have hop := B₀.K.le_opNorm p
      have : ‖B₀.K p‖ * ‖p‖ ≤ ‖B₀.K‖ * ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
      nlinarith [B₀.hc_pos, sq_nonneg ‖p‖]
    have h1mr : 1 - r₀ = B₀.c_min / M := by ring
    have h1pr : 1 + r₀ ≥ 1 := by linarith
    have hstep1 : (1 - r₀) * ⟪B₀.K p, p⟫ ≤ B₀.c_min * ‖p‖ ^ 2 := by
      rw [h1mr, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      nlinarith [B₀.hc_pos]
    have h0le : 0 ≤ ⟪B₀.K (signFlipH p), signFlipH p⟫ := by
      nlinarith [B₀.hc_pos, sq_nonneg ‖p‖]
    nlinarith
  -- Deduce equality of sSup from equivalence of upper bounds r ∈ [0, 1)
  have hnonempty : ∀ (B₀ : BlockPortOperator X₁ X₂),
      { r : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
        r = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
          Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
            ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) }.Nonempty := by
    intro B₀
    obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X₁)
    obtain ⟨x₂, hx₂⟩ := exists_ne (0 : X₂)
    exact ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩
  have hle_iff_sSup : ∀ (B₀ : BlockPortOperator X₁ X₂) (r : ℝ), 0 ≤ r →
      (portCoupling B₀.K ≤ r ↔
        ∀ (x₁ : X₁) (x₂ : X₂),
          |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| ≤
            r * Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
              ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫)) := by
    intro B₀ r hr0
    obtain ⟨r₀, hr0_lt1, _, hr0_ub⟩ := hlt1 B₀
    have hbdd : BddAbove { s : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
        s = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
          Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
            ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) } := by
      refine ⟨r₀, ?_⟩
      rintro s ⟨x₁, x₂, hx₁, hx₂, rfl⟩
      have hpos : 0 < Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) :=
        Real.sqrt_pos.mpr (mul_pos (B₀.diag_pos.1 x₁ hx₁) (B₀.diag_pos.2 x₂ hx₂))
      rw [div_le_iff₀ hpos]; exact hr0_ub x₁ x₂
    constructor
    · intro hle x₁ x₂
      by_cases hx₁ : x₁ = 0
      · subst hx₁; simp [show WithLp.toLp 2 ((0 : X₁), (0 : X₂)) = 0 from rfl]
      · by_cases hx₂ : x₂ = 0
        · subst hx₂; simp [show WithLp.toLp 2 ((0 : X₁), (0 : X₂)) = 0 from rfl]
        · have hpos : 0 < Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
              ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) :=
            Real.sqrt_pos.mpr (mul_pos (B₀.diag_pos.1 x₁ hx₁) (B₀.diag_pos.2 x₂ hx₂))
          have hmem : |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
              Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
                ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) ≤ portCoupling B₀.K :=
            le_csSup hbdd ⟨x₁, x₂, hx₁, hx₂, rfl⟩
          exact (div_le_iff₀ hpos).mp (le_trans hmem hle)
    · intro hall
      apply csSup_le (hnonempty B₀)
      rintro s ⟨x₁, x₂, hx₁, hx₂, rfl⟩
      have hpos : 0 < Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) :=
        Real.sqrt_pos.mpr (mul_pos (B₀.diag_pos.1 x₁ hx₁) (B₀.diag_pos.2 x₂ hx₂))
      rw [div_le_iff₀ hpos]; exact hall x₁ x₂
  -- Show both portCouplings lie in [0, 1)
  have hrange : ∀ (B₀ : BlockPortOperator X₁ X₂), 0 ≤ portCoupling B₀.K ∧ portCoupling B₀.K < 1 := by
    intro B₀
    obtain ⟨r₀, hr0_lt1, hr0_nonneg, hr0_ub⟩ := hlt1 B₀
    have hle : portCoupling B₀.K ≤ r₀ := (hle_iff_sSup B₀ r₀ hr0_nonneg).mpr hr0_ub
    obtain ⟨s, hs⟩ := hnonempty B₀
    rcases hs with ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    have hs_nonneg : 0 ≤ |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) := by positivity
    have hbdd : BddAbove { s : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
        s = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
          Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
            ⟪WithLp.toLp 2 ((0 : X₁), x₂), B₀.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) } := by
      refine ⟨r₀, ?_⟩
      rintro t ⟨u₁, u₂, hu₁, hu₂, rfl⟩
      have hpos : 0 < Real.sqrt (⟪WithLp.toLp 2 (u₁, (0 : X₂)), B₀.K (WithLp.toLp 2 (u₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), u₂), B₀.K (WithLp.toLp 2 ((0 : X₁), u₂))⟫) :=
        Real.sqrt_pos.mpr (mul_pos (B₀.diag_pos.1 u₁ hu₁) (B₀.diag_pos.2 u₂ hu₂))
      rw [div_le_iff₀ hpos]; exact hr0_ub u₁ u₂
    exact ⟨le_trans hs_nonneg (le_csSup hbdd ⟨x₁, x₂, hx₁, hx₂, rfl⟩), lt_of_le_of_lt hle hr0_lt1⟩
  have h1 := hrange B
  have h2 := hrange Binv
  apply le_antisymm
  · rw [hle_iff_sSup Binv (portCoupling B.K) h1.1, ← hiff (portCoupling B.K) h1.1 h1.2,
      ← hle_iff_sSup B (portCoupling B.K) h1.1]
  · rw [hle_iff_sSup B (portCoupling Binv.K) h2.1, hiff (portCoupling Binv.K) h2.1 h2.2,
      ← hle_iff_sSup Binv (portCoupling Binv.K) h2.1]

/-- Master Lemma 0(c) Part (1): Block-diagonal port compression `ρ(V* K V) ≤ ρ(K)`,
with equality whenever `V₁, V₂` are surjective (hence invertible). -/
theorem lem0_c_compression {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [Nontrivial Y₁] [Nontrivial Y₂]
    (B : BlockPortOperator X₁ X₂)
    (V₁ : Y₁ →L[ℝ] X₁) (V₂ : Y₂ →L[ℝ] X₂)
    (hV₁_inj : Function.Injective V₁) (hV₂_inj : Function.Injective V₂) :
    let V : HProd Y₁ Y₂ →L[ℝ] HProd X₁ X₂ :=
      LinearMap.mkContinuous
        { toFun := fun p => WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)
          map_add' := fun _ _ => hprod_ext (map_add _ _ _) (map_add _ _ _)
          map_smul' := fun _ _ => hprod_ext (map_smul _ _ _) (map_smul _ _ _) }
        (max ‖V₁‖ ‖V₂‖) (fun p => by
          have hM : 0 ≤ max ‖V₁‖ ‖V₂‖ := le_trans (norm_nonneg V₁) (le_max_left ‖V₁‖ ‖V₂‖)
          have h1 : ‖V₁ p.fst‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖p.fst‖ ^ 2 := by
            have h1' : ‖V₁ p.fst‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖p.fst‖ :=
              le_trans (V₁.le_opNorm p.fst) (mul_le_mul_of_nonneg_right (le_max_left ‖V₁‖ ‖V₂‖) (norm_nonneg p.fst))
            nlinarith [norm_nonneg (V₁ p.fst), mul_nonneg hM (norm_nonneg p.fst)]
          have h2 : ‖V₂ p.snd‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖p.snd‖ ^ 2 := by
            have h2' : ‖V₂ p.snd‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖p.snd‖ :=
              le_trans (V₂.le_opNorm p.snd) (mul_le_mul_of_nonneg_right (le_max_right ‖V₁‖ ‖V₂‖) (norm_nonneg p.snd))
            nlinarith [norm_nonneg (V₂ p.snd), mul_nonneg hM (norm_nonneg p.snd)]
          have hsq : ‖WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖ * ‖p‖) ^ 2 := by
            rw [hprod_norm_sq, mul_pow, hprod_norm_sq]
            change ‖V₁ p.fst‖ ^ 2 + ‖V₂ p.snd‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2)
            linarith
          change ‖WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖p‖
          nlinarith [norm_nonneg (WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)), mul_nonneg hM (norm_nonneg p)])
    let KV : HProd Y₁ Y₂ →L[ℝ] HProd Y₁ Y₂ :=
      (ContinuousLinearMap.adjoint V).comp (B.K.comp V)
    portCoupling KV ≤ portCoupling B.K ∧
      (Function.Surjective V₁ → Function.Surjective V₂ → portCoupling KV = portCoupling B.K) := by
  intro V KV
  have hKV_inner : ∀ p q : HProd Y₁ Y₂, ⟪p, KV q⟫ = ⟪V p, B.K (V q)⟫ := by
    intro p q
    simp only [KV, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_right V p (B.K (V q))
  have hbdd : BddAbove { r : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) } := by
    refine ⟨1, ?_⟩
    rintro r ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    have ha := B.diag_pos.1 x₁ hx₁
    have hb := B.diag_pos.2 x₂ hx₂
    have hpos : 0 < Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
        ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) :=
      Real.sqrt_pos.mpr (mul_pos ha hb)
    rw [div_le_iff₀ hpos, one_mul]
    -- Elementary Cauchy-Schwarz for PSD quadratic form ⟪p, K p⟫ ≥ 0
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ +
        2 * t * ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫ +
        ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫ := by
      intro t
      let p : HProd X₁ X₂ := t • WithLp.toLp 2 (x₁, (0 : X₂)) + WithLp.toLp 2 ((0 : X₁), x₂)
      have h0 : 0 ≤ ⟪B.K p, p⟫ := by nlinarith [B.hK_coercive p, B.hc_pos, sq_nonneg ‖p‖]
      simp only [p, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at h0
      have h12 : ⟪B.K (WithLp.toLp 2 (x₁, (0 : X₂))), WithLp.toLp 2 ((0 : X₁), x₂)⟫ =
          ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫ := B.hK_symm _ _
      have h21 : ⟪B.K (WithLp.toLp 2 ((0 : X₁), x₂)), WithLp.toLp 2 (x₁, (0 : X₂))⟫ =
          ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫ := real_inner_comm _ _
      have h11 : ⟪B.K (WithLp.toLp 2 (x₁, (0 : X₂))), WithLp.toLp 2 (x₁, (0 : X₂))⟫ =
          ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ := real_inner_comm _ _
      have h22 : ⟪B.K (WithLp.toLp 2 ((0 : X₁), x₂)), WithLp.toLp 2 ((0 : X₁), x₂)⟫ =
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫ := real_inner_comm _ _
      rw [h11, h12, h21, h22] at h0; linarith
    set a := ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫
    set b := ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫
    set c := ⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫
    have hdisc : c ^ 2 ≤ a * b := by
      have := hquad (-c / a)
      have hne : a ≠ 0 := ha.ne'
      have hmul := mul_nonneg ha.le this
      have hid : a * ((-c / a) ^ 2 * a + 2 * (-c / a) * c + b) = a * b - c ^ 2 := by
        field_simp [hne]; ring
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  have hsub : { r : ℝ | ∃ (y₁ : Y₁) (y₂ : Y₂), y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (y₁, (0 : Y₂)), KV (WithLp.toLp 2 ((0 : Y₁), y₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (y₁, (0 : Y₂)), KV (WithLp.toLp 2 (y₁, (0 : Y₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : Y₁), y₂), KV (WithLp.toLp 2 ((0 : Y₁), y₂))⟫) } ⊆
      { r : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) } := by
    rintro r ⟨y₁, y₂, hy₁, hy₂, rfl⟩
    refine ⟨V₁ y₁, V₂ y₂, ?_, ?_, ?_⟩
    · intro h; exact hy₁ (hV₁_inj (by simpa using h))
    · intro h; exact hy₂ (hV₂_inj (by simpa using h))
    · rw [hKV_inner, hKV_inner, hKV_inner]
      have hV1 : V (WithLp.toLp 2 (y₁, (0 : Y₂))) = WithLp.toLp 2 (V₁ y₁, (0 : X₂)) :=
        hprod_ext rfl (map_zero V₂)
      have hV2 : V (WithLp.toLp 2 ((0 : Y₁), y₂)) = WithLp.toLp 2 ((0 : X₁), V₂ y₂) :=
        hprod_ext (map_zero V₁) rfl
      rw [hV1, hV2]
  have hne : { r : ℝ | ∃ (y₁ : Y₁) (y₂ : Y₂), y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (y₁, (0 : Y₂)), KV (WithLp.toLp 2 ((0 : Y₁), y₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (y₁, (0 : Y₂)), KV (WithLp.toLp 2 (y₁, (0 : Y₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : Y₁), y₂), KV (WithLp.toLp 2 ((0 : Y₁), y₂))⟫) }.Nonempty := by
    obtain ⟨y₁, hy₁⟩ := exists_ne (0 : Y₁)
    obtain ⟨y₂, hy₂⟩ := exists_ne (0 : Y₂)
    exact ⟨_, y₁, y₂, hy₁, hy₂, rfl⟩
  refine ⟨csSup_le_csSup hbdd hne hsub, ?_⟩
  intro hsurj₁ hsurj₂
  apply le_antisymm (csSup_le_csSup hbdd hne hsub)
  have hsup : { r : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) } ⊆
      { r : ℝ | ∃ (y₁ : Y₁) (y₂ : Y₂), y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (y₁, (0 : Y₂)), KV (WithLp.toLp 2 ((0 : Y₁), y₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (y₁, (0 : Y₂)), KV (WithLp.toLp 2 (y₁, (0 : Y₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : Y₁), y₂), KV (WithLp.toLp 2 ((0 : Y₁), y₂))⟫) } := by
    rintro r ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    obtain ⟨y₁, rfl⟩ := hsurj₁ x₁
    obtain ⟨y₂, rfl⟩ := hsurj₂ x₂
    refine ⟨y₁, y₂, fun h => hx₁ (by simp [h]), fun h => hx₂ (by simp [h]), ?_⟩
    rw [hKV_inner, hKV_inner, hKV_inner]
    have hV1 : V (WithLp.toLp 2 (y₁, (0 : Y₂))) = WithLp.toLp 2 (V₁ y₁, (0 : X₂)) :=
      hprod_ext rfl (map_zero V₂)
    have hV2 : V (WithLp.toLp 2 ((0 : Y₁), y₂)) = WithLp.toLp 2 ((0 : X₁), V₂ y₂) :=
      hprod_ext (map_zero V₁) rfl
    rw [hV1, hV2]
  have hneX : { r : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
      r = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
        Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), B.K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
          ⟪WithLp.toLp 2 ((0 : X₁), x₂), B.K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) }.Nonempty := by
    obtain ⟨y₁, hy₁⟩ := exists_ne (0 : Y₁)
    obtain ⟨y₂, hy₂⟩ := exists_ne (0 : Y₂)
    exact ⟨_, V₁ y₁, V₂ y₂, fun h => hy₁ (hV₁_inj (by simpa using h)),
      fun h => hy₂ (hV₂_inj (by simpa using h)), rfl⟩
  exact csSup_le_csSup (hbdd.mono hsub) hneX hsup

/-- Master Lemma 0(c) Part (3): Compressed Schur-complement contraction
`ρ((V* K⁻¹ V)⁻¹) ≤ ρ(K)` for injective bounded linear `V₁, V₂` with closed ranges
(equivalently bounded below `c_v ‖y‖ ≤ ‖V_i y‖`). -/
theorem lem0_c_schur_contraction {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [Nontrivial X₁] [Nontrivial X₂] [Nontrivial Y₁] [Nontrivial Y₂]
    (B : BlockPortOperator X₁ X₂)
    (V₁ : Y₁ →L[ℝ] X₁) (V₂ : Y₂ →L[ℝ] X₂)
    (c_v : ℝ) (hcv_pos : 0 < c_v)
    (hV₁_low : ∀ y₁ : Y₁, c_v * ‖y₁‖ ≤ ‖V₁ y₁‖)
    (hV₂_low : ∀ y₂ : Y₂, c_v * ‖y₂‖ ≤ ‖V₂ y₂‖) :
    let K_eq := symmetricCoerciveEquiv B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
    let V : HProd Y₁ Y₂ →L[ℝ] HProd X₁ X₂ :=
      LinearMap.mkContinuous
        { toFun := fun p => WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)
          map_add' := fun _ _ => hprod_ext (map_add _ _ _) (map_add _ _ _)
          map_smul' := fun _ _ => hprod_ext (map_smul _ _ _) (map_smul _ _ _) }
        (max ‖V₁‖ ‖V₂‖) (fun p => by
          have hM : 0 ≤ max ‖V₁‖ ‖V₂‖ := le_trans (norm_nonneg V₁) (le_max_left ‖V₁‖ ‖V₂‖)
          have h1 : ‖V₁ p.fst‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖p.fst‖ ^ 2 := by
            have h1' : ‖V₁ p.fst‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖p.fst‖ :=
              le_trans (V₁.le_opNorm p.fst) (mul_le_mul_of_nonneg_right (le_max_left ‖V₁‖ ‖V₂‖) (norm_nonneg p.fst))
            nlinarith [norm_nonneg (V₁ p.fst), mul_nonneg hM (norm_nonneg p.fst)]
          have h2 : ‖V₂ p.snd‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * ‖p.snd‖ ^ 2 := by
            have h2' : ‖V₂ p.snd‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖p.snd‖ :=
              le_trans (V₂.le_opNorm p.snd) (mul_le_mul_of_nonneg_right (le_max_right ‖V₁‖ ‖V₂‖) (norm_nonneg p.snd))
            nlinarith [norm_nonneg (V₂ p.snd), mul_nonneg hM (norm_nonneg p.snd)]
          have hsq : ‖WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖ * ‖p‖) ^ 2 := by
            rw [hprod_norm_sq, mul_pow, hprod_norm_sq]
            change ‖V₁ p.fst‖ ^ 2 + ‖V₂ p.snd‖ ^ 2 ≤ (max ‖V₁‖ ‖V₂‖) ^ 2 * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2)
            linarith
          change ‖WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)‖ ≤ max ‖V₁‖ ‖V₂‖ * ‖p‖
          nlinarith [norm_nonneg (WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)), mul_nonneg hM (norm_nonneg p)])
    let KinvV : HProd Y₁ Y₂ →L[ℝ] HProd Y₁ Y₂ :=
      (ContinuousLinearMap.adjoint V).comp (K_eq.symm.toContinuousLinearMap.comp V)
    ∃ B_sub : BlockPortOperator Y₁ Y₂, B_sub.K = KinvV ∧
      let Keff_eq := symmetricCoerciveEquiv B_sub.K B_sub.c_min B_sub.hc_pos B_sub.hK_symm B_sub.hK_coercive
      portCoupling Keff_eq.symm.toContinuousLinearMap ≤ portCoupling B.K := by
  intro K_eq V KinvV
  have hKinv_symm := symmetricCoerciveEquiv_symm_symm B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
  obtain ⟨c', hc'_pos, hKinv_coerc⟩ :=
    symmetricCoerciveEquiv_symm_coercive B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
  let Binv : BlockPortOperator X₁ X₂ :=
    { K := K_eq.symm.toContinuousLinearMap
      c_min := c'
      hc_pos := hc'_pos
      hK_symm := hKinv_symm
      hK_coercive := fun x => hKinv_coerc x }
  have hV_low : ∀ p : HProd Y₁ Y₂, c_v ^ 2 * ‖p‖ ^ 2 ≤ ‖V p‖ ^ 2 := by
    intro p
    have h1 := hV₁_low p.fst
    have h2 := hV₂_low p.snd
    have h1sq : c_v ^ 2 * ‖p.fst‖ ^ 2 ≤ ‖V₁ p.fst‖ ^ 2 := by
      have : (c_v * ‖p.fst‖) ^ 2 ≤ ‖V₁ p.fst‖ ^ 2 := by
        nlinarith [mul_nonneg hcv_pos.le (norm_nonneg p.fst), norm_nonneg (V₁ p.fst)]
      linarith [mul_pow c_v ‖p.fst‖ 2]
    have h2sq : c_v ^ 2 * ‖p.snd‖ ^ 2 ≤ ‖V₂ p.snd‖ ^ 2 := by
      have : (c_v * ‖p.snd‖) ^ 2 ≤ ‖V₂ p.snd‖ ^ 2 := by
        nlinarith [mul_nonneg hcv_pos.le (norm_nonneg p.snd), norm_nonneg (V₂ p.snd)]
      linarith [mul_pow c_v ‖p.snd‖ 2]
    have hp_sq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := hprod_norm_sq p
    have hVp_sq : ‖V p‖ ^ 2 = ‖V₁ p.fst‖ ^ 2 + ‖V₂ p.snd‖ ^ 2 := hprod_norm_sq (V p)
    rw [hp_sq, hVp_sq]; linarith
  let B_sub : BlockPortOperator Y₁ Y₂ :=
    { K := KinvV
      c_min := c' * c_v ^ 2
      hc_pos := mul_pos hc'_pos (sq_pos_of_pos hcv_pos)
      hK_symm := fun p q => by
        simp only [KinvV, ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
        exact hKinv_symm (V p) (V q)
      hK_coercive := fun p => by
        simp only [KinvV, ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_left]
        calc c' * c_v ^ 2 * ‖p‖ ^ 2 = c' * (c_v ^ 2 * ‖p‖ ^ 2) := by ring
          _ ≤ c' * ‖V p‖ ^ 2 := mul_le_mul_of_nonneg_left (hV_low p) hc'_pos.le
          _ ≤ ⟪Binv.K (V p), V p⟫ := Binv.hK_coercive (V p) }
  refine ⟨B_sub, rfl, ?_⟩
  intro Keff_eq
  have hV₁_inj : Function.Injective V₁ := by
    intro a b hab
    have h0 : V₁ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hlow := hV₁_low (a - b)
    rw [h0, norm_zero] at hlow
    have : ‖a - b‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hV₂_inj : Function.Injective V₂ := by
    intro a b hab
    have h0 : V₂ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hlow := hV₂_low (a - b)
    rw [h0, norm_zero] at hlow
    have : ‖a - b‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  calc portCoupling Keff_eq.symm.toContinuousLinearMap
      = portCoupling B_sub.K := lem0_c_inversion_invariance B_sub
    _ ≤ portCoupling Binv.K := (lem0_c_compression Binv V₁ V₂ hV₁_inj hV₂_inj).1
    _ = portCoupling B.K := lem0_c_inversion_invariance B

end Lemma0c

end MultiferroicCeiling
