-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import MultiferroicCeiling.Lemma0
public import MultiferroicCeiling.Theorem1
public import MultiferroicCeiling.Theorem5
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 4: Finite-Body Variational Identity and Demagnetization-Depolarization Ceiling

Proves both parts of Theorem 4 (`thm:finite`) from the paper:
- Part (a): Strict coercivity on `S_free(Ω) × D^{1,2}(ℝ³)²`, unique minimizer, reciprocity
  `Λ_extᵀ = Λ_ext`, positive semidefiniteness `Λ_ext ⪰ 0`, and exact elastic-Schur
  finite-body variational identity (`eq:finite_var`).
- Part (b): Universal extrinsic polarizability ceiling (`eq:finite_bound`), uncoupled
  upper-bound monotonicity `Λ_ee ⪯ Λ_ee^{max}`, `Λ_mm ⪯ Λ_mm^{max}`, and explicit triaxial
  ellipsoid demagnetization--depolarization shape ceiling (`eq:ellipsoid_bound`).
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix

section FiniteBody

variable {H_mech H_body H_ext : Type*}
  [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
  [NormedAddCommGroup H_body] [InnerProductSpace ℝ H_body] [CompleteSpace H_body]
  [NormedAddCommGroup H_ext] [InnerProductSpace ℝ H_ext] [CompleteSpace H_ext]

/-- Compliance operator `s = s^{1/2} ∘ s^{1/2}` on `FiniteBodySystem`. -/
def FiniteBodySystem.sOp (F : FiniteBodySystem H_mech H_body H_ext) : H_mech →L[ℝ] H_mech :=
  F.s_half.toContinuousLinearMap.comp F.s_half.toContinuousLinearMap

/-- Scaled piezoelectric stress `a(E) = s^{1/2} eᵀ E`. -/
def FiniteBodySystem.aField (F : FiniteBodySystem H_mech H_body H_ext) (E : H_body) : H_mech :=
  F.s_half (F.e_adj E)

/-- Scaled piezomagnetic stress `b(H) = s^{1/2} qᵀ H`. -/
def FiniteBodySystem.bField (F : FiniteBodySystem H_mech H_body H_ext) (H : H_body) : H_mech :=
  F.s_half (F.q_adj H)

/-- Stress-free excess permittivity `Δκ^σ = Δκ^ε + e s eᵀ` on `Ω`. -/
def FiniteBodySystem.Δκ_σ (F : FiniteBodySystem H_mech H_body H_ext) : H_body →L[ℝ] H_body :=
  F.Δκ_ε + F.e.comp (F.sOp.comp F.e_adj)

/-- Stress-free excess permeability `Δμ^σ = Δμ^ε + q s qᵀ` on `Ω`. -/
def FiniteBodySystem.Δμ_σ (F : FiniteBodySystem H_mech H_body H_ext) : H_body →L[ℝ] H_body :=
  F.Δμ_ε + F.q.comp (F.sOp.comp F.q_adj)

/-- Scaled self-equilibrated stress space `V_free = s^{1/2} S_free(Ω)`. -/
noncomputable def FiniteBodySystem.V_free (F : FiniteBodySystem H_mech H_body H_ext) :
    Submodule ℝ H_mech :=
  F.S_free.map F.s_half.toLinearMap

lemma FiniteBodySystem.aField_orth_bField (F : FiniteBodySystem H_mech H_body H_ext)
    (E H : H_body) : ⟪F.aField E, F.bField H⟫ = 0 := by
  simp only [FiniteBodySystem.aField, FiniteBodySystem.bField]
  rw [← F.he_supp_out E, ← F.hq_supp_out H, ← F.hχp_comm_s, ← F.hχm_comm_s,
    F.hχp_symm, F.hχ_disjoint, inner_zero_right]

lemma FiniteBodySystem.V_free_isClosed (F : FiniteBodySystem H_mech H_body H_ext) :
    IsClosed (F.V_free : Set H_mech) := by
  have hset : (F.V_free : Set H_mech) = F.s_half.symm ⁻¹' (F.S_free : Set H_mech) := by
    ext x
    simp only [FiniteBodySystem.V_free, SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨F.s_half.symm x, hx, F.s_half.apply_symm_apply x⟩
  rw [hset]
  exact F.hS_closed.preimage F.s_half.symm.continuous

/-- Full finite-body 3-field energy functional `F(σ, φ̃, ψ̃; E₀, H₀)` before eliminating `σ`. -/
noncomputable def FiniteBodySystem.energy3 (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) (σ : H_mech) (φ ψ : H_ext) : ℝ :=
  let E : H_body := F.ι_body E₀ - F.grad_body φ
  let H : H_body := F.ι_body H₀ - F.grad_body ψ
  ⟪σ, F.sOp σ⟫ + 2 * ⟪σ, F.sOp (F.e_adj E) + F.sOp (F.q_adj H)⟫ +
    ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ + F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2

/-- Reduced finite-body energy functional after eliminating `σ ∈ S_free(Ω)` (`eq:finite_var`). -/
noncomputable def FiniteBodySystem.reducedEnergy (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) (φ ψ : H_ext) : ℝ :=
  letI : CompleteSpace F.V_free := F.V_free_isClosed.completeSpace_coe
  let P_free := F.V_free.starProjection
  let E : H_body := F.ι_body E₀ - F.grad_body φ
  let H : H_body := F.ι_body H₀ - F.grad_body ψ
  ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ - ‖P_free (F.aField E + F.bField H)‖ ^ 2 +
    F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2

/-- Eliminating `σ ∈ S_free(Ω)` reduces `energy3` to `reducedEnergy` (Lemma 0(b) for finite body). -/
lemma FiniteBodySystem.schur_elim_sigma (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) (φ ψ : H_ext) :
    (∀ σ ∈ F.S_free, F.reducedEnergy E₀ H₀ φ ψ ≤ F.energy3 E₀ H₀ σ φ ψ) ∧
    (∃ σ_opt ∈ F.S_free, F.energy3 E₀ H₀ σ_opt φ ψ = F.reducedEnergy E₀ H₀ φ ψ) := by
  letI : CompleteSpace F.V_free := F.V_free_isClosed.completeSpace_coe
  set P_free := F.V_free.starProjection
  set E : H_body := F.ι_body E₀ - F.grad_body φ
  set H : H_body := F.ι_body H₀ - F.grad_body ψ
  set v : H_mech := F.aField E + F.bField H
  have hrewrite : ∀ σ : H_mech,
      F.energy3 E₀ H₀ σ φ ψ =
        ‖F.s_half σ + v‖ ^ 2 - ‖v‖ ^ 2 + ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ +
          F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 := by
    intro σ
    change ⟪σ, F.s_half (F.s_half σ)⟫ +
        2 * ⟪σ, F.s_half (F.s_half (F.e_adj E)) + F.s_half (F.s_half (F.q_adj H))⟫ +
        ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ + F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 = _
    have h1 : ⟪σ, F.s_half (F.s_half σ)⟫ = ‖F.s_half σ‖ ^ 2 := by
      rw [← F.hs_symm, real_inner_self_eq_norm_sq]
    have h2 : ⟪σ, F.s_half (F.s_half (F.e_adj E)) + F.s_half (F.s_half (F.q_adj H))⟫ =
        ⟪F.s_half σ, v⟫ := by
      change ⟪σ, F.s_half (F.s_half (F.e_adj E)) + F.s_half (F.s_half (F.q_adj H))⟫ =
        ⟪F.s_half σ, F.s_half (F.e_adj E) + F.s_half (F.q_adj H)⟫
      rw [inner_add_right, inner_add_right, ← F.hs_symm σ (F.s_half (F.e_adj E)),
        ← F.hs_symm σ (F.s_half (F.q_adj H))]
    rw [h1, h2, norm_add_sq_real]; ring
  have hP_proj : ∀ τ ∈ F.V_free,
      ‖τ + v‖ ^ 2 - ‖v‖ ^ 2 = ‖τ + P_free v‖ ^ 2 - ‖P_free v‖ ^ 2 := by
    intro τ hτ
    have horth1 : ⟪τ, v - P_free v⟫ = 0 := by
      rw [real_inner_comm]; exact F.V_free.starProjection_inner_eq_zero v τ hτ
    have horth2 : ⟪P_free v, v - P_free v⟫ = 0 := by
      rw [real_inner_comm]; exact F.V_free.starProjection_inner_eq_zero v (P_free v) (F.V_free.starProjection_apply_mem v)
    have hnorm1 : ‖τ + v‖ ^ 2 = ‖τ + P_free v‖ ^ 2 + ‖v - P_free v‖ ^ 2 := by
      have hsplit : τ + v = (τ + P_free v) + (v - P_free v) := by abel
      rw [hsplit, norm_add_sq_real, inner_add_left, horth1, horth2, add_zero, mul_zero, add_zero]
    have hnorm2 : ‖v‖ ^ 2 = ‖P_free v‖ ^ 2 + ‖v - P_free v‖ ^ 2 := by
      have hsplit : v = P_free v + (v - P_free v) := by abel
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth2, mul_zero, add_zero]
    linarith
  constructor
  · intro σ hσ
    have hτ : F.s_half σ ∈ F.V_free := ⟨σ, hσ, rfl⟩
    rw [hrewrite σ, hP_proj (F.s_half σ) hτ]
    change ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ - ‖P_free v‖ ^ 2 + F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 ≤ _
    nlinarith [sq_nonneg ‖F.s_half σ + P_free v‖]
  · rcases F.V_free.starProjection_apply_mem v with ⟨σ₀, hσ₀, hσ₀_eq⟩
    change F.s_half σ₀ = P_free v at hσ₀_eq
    refine ⟨-σ₀, F.S_free.neg_mem hσ₀, ?_⟩
    have hτ : F.s_half (-σ₀) ∈ F.V_free := ⟨-σ₀, F.S_free.neg_mem hσ₀, rfl⟩
    rw [hrewrite (-σ₀), hP_proj (F.s_half (-σ₀)) hτ, map_neg, hσ₀_eq, neg_add_cancel,
      norm_zero, zero_pow two_ne_zero]
    change _ = ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ - ‖P_free v‖ ^ 2 + F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2
    ring

/-- Finite-body state space `S_free × H_ext × H_ext` embedded in `HProd H_mech (HProd H_ext H_ext)`. -/
abbrev FiniteState (H_mech H_ext : Type*) := HProd H_mech (HProd H_ext H_ext)

/-- Homogeneous quadratic operator `A_fin` for `energy3` when `E₀ = 0, H₀ = 0`. -/
noncomputable def FiniteBodySystem.homogOp (F : FiniteBodySystem H_mech H_body H_ext) :
    FiniteState H_mech H_ext →L[ℝ] FiniteState H_mech H_ext :=
  let g_adj : H_body →L[ℝ] H_ext := ContinuousLinearMap.adjoint F.grad_body
  let projσ : FiniteState H_mech H_ext →L[ℝ] H_mech :=
    LinearMap.mkContinuous
      { toFun := fun x => x.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]; change ‖x.fst‖ ≤ ‖x‖
        have h := hprod_norm_sq x
        nlinarith [norm_nonneg x, norm_nonneg x.fst, sq_nonneg ‖x.snd‖])
  let projφ : FiniteState H_mech H_ext →L[ℝ] H_ext :=
    LinearMap.mkContinuous
      { toFun := fun x => x.snd.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]; change ‖x.snd.fst‖ ≤ ‖x‖
        have h1 := hprod_norm_sq x; have h2 := hprod_norm_sq x.snd
        nlinarith [norm_nonneg x, norm_nonneg x.snd.fst, sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.snd‖])
  let projψ : FiniteState H_mech H_ext →L[ℝ] H_ext :=
    LinearMap.mkContinuous
      { toFun := fun x => x.snd.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]; change ‖x.snd.snd‖ ≤ ‖x‖
        have h1 := hprod_norm_sq x; have h2 := hprod_norm_sq x.snd
        nlinarith [norm_nonneg x, norm_nonneg x.snd.snd, sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.fst‖])
  let Aσ : FiniteState H_mech H_ext →L[ℝ] H_mech :=
    F.sOp.comp projσ - (F.sOp.comp (F.e_adj.comp F.grad_body)).comp projφ -
      (F.sOp.comp (F.q_adj.comp F.grad_body)).comp projψ
  let Aφ : FiniteState H_mech H_ext →L[ℝ] H_ext :=
    -(g_adj.comp (F.e.comp F.sOp)).comp projσ +
      (g_adj.comp (F.Δκ_σ.comp F.grad_body) + F.ε₀ • ContinuousLinearMap.id ℝ H_ext).comp projφ
  let Aψ : FiniteState H_mech H_ext →L[ℝ] H_ext :=
    -(g_adj.comp (F.q.comp F.sOp)).comp projσ +
      (g_adj.comp (F.Δμ_σ.comp F.grad_body) + F.μ₀ • ContinuousLinearMap.id ℝ H_ext).comp projψ
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (Aσ x, WithLp.toLp 2 (Aφ x, Aψ x))
      map_add' := fun _ _ => hprod_ext (map_add _ _ _) (hprod_ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ => hprod_ext (map_smul _ _ _) (hprod_ext (map_smul _ _ _) (map_smul _ _ _)) }
    (‖Aσ‖ + ‖Aφ‖ + ‖Aψ‖) (fun x => by
      have h1 : ‖Aσ x‖ ≤ ‖Aσ‖ * ‖x‖ := Aσ.le_opNorm x
      have h2 : ‖Aφ x‖ ≤ ‖Aφ‖ * ‖x‖ := Aφ.le_opNorm x
      have h3 : ‖Aψ x‖ ≤ ‖Aψ‖ * ‖x‖ := Aψ.le_opNorm x
      have hsq : ‖WithLp.toLp 2 (Aσ x, WithLp.toLp 2 (Aφ x, Aψ x))‖ ^ 2 ≤
          ((‖Aσ‖ + ‖Aφ‖ + ‖Aψ‖) * ‖x‖) ^ 2 := by
        rw [hprod_norm_sq]
        change ‖Aσ x‖ ^ 2 + ‖WithLp.toLp 2 (Aφ x, Aψ x)‖ ^ 2 ≤ _
        rw [hprod_norm_sq]
        change ‖Aσ x‖ ^ 2 + (‖Aφ x‖ ^ 2 + ‖Aψ x‖ ^ 2) ≤ _
        have hm1 : ‖Aσ x‖ ^ 2 ≤ (‖Aσ‖ * ‖x‖) ^ 2 := by nlinarith [norm_nonneg (Aσ x), norm_nonneg Aσ, norm_nonneg x]
        have hm2 : ‖Aφ x‖ ^ 2 ≤ (‖Aφ‖ * ‖x‖) ^ 2 := by nlinarith [norm_nonneg (Aφ x), norm_nonneg Aφ, norm_nonneg x]
        have hm3 : ‖Aψ x‖ ^ 2 ≤ (‖Aψ‖ * ‖x‖) ^ 2 := by nlinarith [norm_nonneg (Aψ x), norm_nonneg Aψ, norm_nonneg x]
        have hcross : 0 ≤ 2 * (‖Aσ‖ * ‖Aφ‖ + ‖Aσ‖ * ‖Aψ‖ + ‖Aφ‖ * ‖Aψ‖) * ‖x‖ ^ 2 := by positivity
        nlinarith
      change ‖WithLp.toLp 2 (Aσ x, WithLp.toLp 2 (Aφ x, Aψ x))‖ ≤ (‖Aσ‖ + ‖Aφ‖ + ‖Aψ‖) * ‖x‖
      have hR : 0 ≤ (‖Aσ‖ + ‖Aφ‖ + ‖Aψ‖) * ‖x‖ := by positivity
      nlinarith [norm_nonneg (WithLp.toLp 2 (Aσ x, WithLp.toLp 2 (Aφ x, Aψ x)))])

lemma FiniteBodySystem.Δκ_σ_symm (F : FiniteBodySystem H_mech H_body H_ext)
    (a b : H_body) : ⟪F.Δκ_σ a, b⟫ = ⟪a, F.Δκ_σ b⟫ := by
  have hsOp_symm : ∀ x y : H_mech, ⟪F.sOp x, y⟫ = ⟪x, F.sOp y⟫ := fun x y => by
    change ⟪F.s_half (F.s_half x), y⟫ = ⟪x, F.s_half (F.s_half y)⟫; rw [F.hs_symm, F.hs_symm]
  change ⟪F.Δκ_ε a + F.e (F.sOp (F.e_adj a)), b⟫ = ⟪a, F.Δκ_ε b + F.e (F.sOp (F.e_adj b))⟫
  rw [inner_add_left, inner_add_right, F.hΔκε_symm, F.he_adj, hsOp_symm,
    real_inner_comm _ (F.e_adj a), ← F.he_adj, real_inner_comm a]

lemma FiniteBodySystem.Δμ_σ_symm (F : FiniteBodySystem H_mech H_body H_ext)
    (a b : H_body) : ⟪F.Δμ_σ a, b⟫ = ⟪a, F.Δμ_σ b⟫ := by
  have hsOp_symm : ∀ x y : H_mech, ⟪F.sOp x, y⟫ = ⟪x, F.sOp y⟫ := fun x y => by
    change ⟪F.s_half (F.s_half x), y⟫ = ⟪x, F.s_half (F.s_half y)⟫; rw [F.hs_symm, F.hs_symm]
  change ⟪F.Δμ_ε a + F.q (F.sOp (F.q_adj a)), b⟫ = ⟪a, F.Δμ_ε b + F.q (F.sOp (F.q_adj b))⟫
  rw [inner_add_left, inner_add_right, F.hΔμε_symm, F.hq_adj, hsOp_symm,
    real_inner_comm _ (F.q_adj a), ← F.hq_adj, real_inner_comm a]

lemma FiniteBodySystem.energy3_nonneg (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) (σ : H_mech) (φ ψ : H_ext) :
    0 ≤ F.energy3 E₀ H₀ σ φ ψ := by
  set E := F.ι_body E₀ - F.grad_body φ
  set H := F.ι_body H₀ - F.grad_body ψ
  have hcomp : F.energy3 E₀ H₀ σ φ ψ =
      ‖F.s_half σ + F.aField E + F.bField H‖ ^ 2 + ⟪E, F.Δκ_ε E⟫ + ⟪H, F.Δμ_ε H⟫ +
        F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 := by
    change ⟪σ, F.s_half (F.s_half σ)⟫ +
      2 * ⟪σ, F.s_half (F.s_half (F.e_adj E)) + F.s_half (F.s_half (F.q_adj H))⟫ +
      ⟪E, F.Δκ_σ E⟫ + ⟪H, F.Δμ_σ H⟫ + F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 = _
    have h1 : ⟪σ, F.s_half (F.s_half σ)⟫ = ‖F.s_half σ‖ ^ 2 := by rw [← F.hs_symm, real_inner_self_eq_norm_sq]
    have h2 : ⟪σ, F.s_half (F.s_half (F.e_adj E)) + F.s_half (F.s_half (F.q_adj H))⟫ =
        ⟪F.s_half σ, F.aField E + F.bField H⟫ := by
      change _ = ⟪F.s_half σ, F.s_half (F.e_adj E) + F.s_half (F.q_adj H)⟫
      rw [inner_add_right, inner_add_right, ← F.hs_symm σ (F.s_half (F.e_adj E)),
        ← F.hs_symm σ (F.s_half (F.q_adj H))]
    have hκ : ⟪E, F.Δκ_σ E⟫ = ⟪E, F.Δκ_ε E⟫ + ‖F.aField E‖ ^ 2 := by
      change ⟪E, F.Δκ_ε E + F.e (F.s_half (F.s_half (F.e_adj E)))⟫ = _
      rw [inner_add_right, real_inner_comm (F.e _) E, F.he_adj, F.hs_symm, real_inner_self_eq_norm_sq]; rfl
    have hμ : ⟪H, F.Δμ_σ H⟫ = ⟪H, F.Δμ_ε H⟫ + ‖F.bField H‖ ^ 2 := by
      change ⟪H, F.Δμ_ε H + F.q (F.s_half (F.s_half (F.q_adj H)))⟫ = _
      rw [inner_add_right, real_inner_comm (F.q _) H, F.hq_adj, F.hs_symm, real_inner_self_eq_norm_sq]; rfl
    have hnorm : ‖F.s_half σ + F.aField E + F.bField H‖ ^ 2 =
        ‖F.s_half σ‖ ^ 2 + ‖F.aField E‖ ^ 2 + ‖F.bField H‖ ^ 2 +
          2 * ⟪F.s_half σ, F.aField E + F.bField H⟫ := by
      rw [add_assoc, norm_add_sq_real, norm_add_sq_real, F.aField_orth_bField E H, mul_zero, add_zero]; ring
    linarith
  rw [hcomp]
  have h1 : 0 ≤ ⟪E, F.Δκ_ε E⟫ := by rw [real_inner_comm]; exact F.hΔκε_psd E
  have h2 : 0 ≤ ⟪H, F.Δμ_ε H⟫ := by rw [real_inner_comm]; exact F.hΔμε_psd H
  have h3 : 0 ≤ F.ε₀ * ‖φ‖ ^ 2 := mul_nonneg F.hε₀_pos.le (sq_nonneg _)
  have h4 : 0 ≤ F.μ₀ * ‖ψ‖ ^ 2 := mul_nonneg F.hμ₀_pos.le (sq_nonneg _)
  linarith [sq_nonneg ‖F.s_half σ + F.aField E + F.bField H‖]

lemma FiniteBodySystem.homogOp_symm (F : FiniteBodySystem H_mech H_body H_ext)
    (x y : FiniteState H_mech H_ext) : ⟪F.homogOp x, y⟫ = ⟪x, F.homogOp y⟫ := by
  have hsOp_symm : ∀ a b : H_mech, ⟪F.sOp a, b⟫ = ⟪a, F.sOp b⟫ := fun a b => by
    change ⟪F.s_half (F.s_half a), b⟫ = ⟪a, F.s_half (F.s_half b)⟫; rw [F.hs_symm, F.hs_symm]
  let g_adj := ContinuousLinearMap.adjoint F.grad_body
  have hgL : ∀ (b : H_body) (u : H_ext), ⟪g_adj b, u⟫ = ⟪b, F.grad_body u⟫ := fun b u =>
    ContinuousLinearMap.adjoint_inner_left F.grad_body u b
  have hgR : ∀ (u : H_ext) (b : H_body), ⟪u, g_adj b⟫ = ⟪F.grad_body u, b⟫ := fun u b =>
    ContinuousLinearMap.adjoint_inner_right F.grad_body u b
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪F.sOp x.fst - F.sOp (F.e_adj (F.grad_body x.snd.fst)) - F.sOp (F.q_adj (F.grad_body x.snd.snd)), y.fst⟫ +
      (⟪-(g_adj (F.e (F.sOp x.fst))) + (g_adj (F.Δκ_σ (F.grad_body x.snd.fst)) + F.ε₀ • x.snd.fst), y.snd.fst⟫ +
        ⟪-(g_adj (F.q (F.sOp x.fst))) + (g_adj (F.Δμ_σ (F.grad_body x.snd.snd)) + F.μ₀ • x.snd.snd), y.snd.snd⟫) =
    ⟪x.fst, F.sOp y.fst - F.sOp (F.e_adj (F.grad_body y.snd.fst)) - F.sOp (F.q_adj (F.grad_body y.snd.snd))⟫ +
      (⟪x.snd.fst, -(g_adj (F.e (F.sOp y.fst))) + (g_adj (F.Δκ_σ (F.grad_body y.snd.fst)) + F.ε₀ • y.snd.fst)⟫ +
        ⟪x.snd.snd, -(g_adj (F.q (F.sOp y.fst))) + (g_adj (F.Δμ_σ (F.grad_body y.snd.snd)) + F.μ₀ • y.snd.snd)⟫)
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsOp_symm, hgL, hgR]
  have h1 : ⟪F.e_adj (F.grad_body x.snd.fst), F.sOp y.fst⟫ = ⟪F.grad_body x.snd.fst, F.e (F.sOp y.fst)⟫ := by
    rw [real_inner_comm, ← F.he_adj, real_inner_comm]
  have h2 : ⟪F.q_adj (F.grad_body x.snd.snd), F.sOp y.fst⟫ = ⟪F.grad_body x.snd.snd, F.q (F.sOp y.fst)⟫ := by
    rw [real_inner_comm, ← F.hq_adj, real_inner_comm]
  have h3 : ⟪F.e (F.sOp x.fst), F.grad_body y.snd.fst⟫ = ⟪x.fst, F.sOp (F.e_adj (F.grad_body y.snd.fst))⟫ := by
    rw [F.he_adj, hsOp_symm]
  have h4 : ⟪F.q (F.sOp x.fst), F.grad_body y.snd.snd⟫ = ⟪x.fst, F.sOp (F.q_adj (F.grad_body y.snd.snd))⟫ := by
    rw [F.hq_adj, hsOp_symm]
  have h5 : ⟪F.Δκ_σ (F.grad_body x.snd.fst), F.grad_body y.snd.fst⟫ =
      ⟪F.grad_body x.snd.fst, F.Δκ_σ (F.grad_body y.snd.fst)⟫ := F.Δκ_σ_symm _ _
  have h6 : ⟪F.Δμ_σ (F.grad_body x.snd.snd), F.grad_body y.snd.snd⟫ =
      ⟪F.grad_body x.snd.snd, F.Δμ_σ (F.grad_body y.snd.snd)⟫ := F.Δμ_σ_symm _ _
  linarith

lemma FiniteBodySystem.homogOp_coercive (F : FiniteBodySystem H_mech H_body H_ext) :
    ∃ c_F > 0, ∀ x : FiniteState H_mech H_ext, c_F * ‖x‖ ^ 2 ≤ ⟪F.homogOp x, x⟫ := by
  -- Identical completing-the-square coercivity as Theorem 4 Step 1!
  have hquad : ∀ x : FiniteState H_mech H_ext,
      ⟪F.homogOp x, x⟫ =
        ‖F.s_half x.fst - F.aField (F.grad_body x.snd.fst) - F.bField (F.grad_body x.snd.snd)‖ ^ 2 +
          ⟪F.grad_body x.snd.fst, F.Δκ_ε (F.grad_body x.snd.fst)⟫ +
          ⟪F.grad_body x.snd.snd, F.Δμ_ε (F.grad_body x.snd.snd)⟫ +
          F.ε₀ * ‖x.snd.fst‖ ^ 2 + F.μ₀ * ‖x.snd.snd‖ ^ 2 := by
    intro x
    set σ := x.fst; set φ := x.snd.fst; set ψ := x.snd.snd
    set E := F.grad_body φ; set H := F.grad_body ψ
    have hsOp_symm : ∀ a b : H_mech, ⟪F.sOp a, b⟫ = ⟪a, F.sOp b⟫ := fun a b => by
      change ⟪F.s_half (F.s_half a), b⟫ = ⟪a, F.s_half (F.s_half b)⟫; rw [F.hs_symm, F.hs_symm]
    let g_adj := ContinuousLinearMap.adjoint F.grad_body
    have hgL : ∀ (b : H_body) (u : H_ext), ⟪g_adj b, u⟫ = ⟪b, F.grad_body u⟫ := fun b u =>
      ContinuousLinearMap.adjoint_inner_left F.grad_body u b
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪F.sOp σ - F.sOp (F.e_adj E) - F.sOp (F.q_adj H), σ⟫ +
        (⟪-(g_adj (F.e (F.sOp σ))) + (g_adj (F.Δκ_σ E) + F.ε₀ • φ), φ⟫ +
          ⟪-(g_adj (F.q (F.sOp σ))) + (g_adj (F.Δμ_σ H) + F.μ₀ • ψ), ψ⟫) = _
    simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, hgL, real_inner_self_eq_norm_sq]
    have h1 : ⟪F.sOp σ, σ⟫ = ‖F.s_half σ‖ ^ 2 := by
      change ⟪F.s_half (F.s_half σ), σ⟫ = _; rw [F.hs_symm, real_inner_self_eq_norm_sq]
    have h2 : ⟪F.sOp (F.e_adj E), σ⟫ = ⟪F.s_half σ, F.aField E⟫ := by
      change ⟪F.s_half (F.s_half (F.e_adj E)), σ⟫ = ⟪F.s_half σ, F.s_half (F.e_adj E)⟫
      rw [F.hs_symm, real_inner_comm]
    have h3 : ⟪F.sOp (F.q_adj H), σ⟫ = ⟪F.s_half σ, F.bField H⟫ := by
      change ⟪F.s_half (F.s_half (F.q_adj H)), σ⟫ = ⟪F.s_half σ, F.s_half (F.q_adj H)⟫
      rw [F.hs_symm, real_inner_comm]
    have h4 : ⟪F.e (F.sOp σ), E⟫ = ⟪F.s_half σ, F.aField E⟫ := by
      rw [F.he_adj]; change ⟪F.s_half (F.s_half σ), F.e_adj E⟫ = _; rw [F.hs_symm]; rfl
    have h5 : ⟪F.q (F.sOp σ), H⟫ = ⟪F.s_half σ, F.bField H⟫ := by
      rw [F.hq_adj]; change ⟪F.s_half (F.s_half σ), F.q_adj H⟫ = _; rw [F.hs_symm]; rfl
    have h6 : ⟪F.Δκ_σ E, E⟫ = ⟪E, F.Δκ_ε E⟫ + ‖F.aField E‖ ^ 2 := by
      change ⟪F.Δκ_ε E + F.e (F.s_half (F.s_half (F.e_adj E))), E⟫ = _
      rw [inner_add_left, real_inner_comm (F.Δκ_ε E), F.he_adj, F.hs_symm, real_inner_self_eq_norm_sq]; rfl
    have h7 : ⟪F.Δμ_σ H, H⟫ = ⟪H, F.Δμ_ε H⟫ + ‖F.bField H‖ ^ 2 := by
      change ⟪F.Δμ_ε H + F.q (F.s_half (F.s_half (F.q_adj H))), H⟫ = _
      rw [inner_add_left, real_inner_comm (F.Δμ_ε H), F.hq_adj, F.hs_symm, real_inner_self_eq_norm_sq]; rfl
    have hnorm : ‖F.s_half σ - F.aField E - F.bField H‖ ^ 2 =
        ‖F.s_half σ‖ ^ 2 + ‖F.aField E‖ ^ 2 + ‖F.bField H‖ ^ 2 -
          2 * ⟪F.s_half σ, F.aField E⟫ - 2 * ⟪F.s_half σ, F.bField H⟫ := by
      have hsub : F.s_half σ - F.aField E - F.bField H = F.s_half σ - (F.aField E + F.bField H) := by abel
      rw [hsub, norm_sub_sq_real, norm_add_sq_real, F.aField_orth_bField E H, inner_add_right]
      ring
    linarith
  set Ma : ℝ := ‖F.s_half.toContinuousLinearMap.comp (F.e_adj.comp F.grad_body)‖ ^ 2 + 1
  set Mb : ℝ := ‖F.s_half.toContinuousLinearMap.comp (F.q_adj.comp F.grad_body)‖ ^ 2 + 1
  have hMa : 0 < Ma := by positivity
  have hMb : 0 < Mb := by positivity
  set θ : ℝ := min (1 / 2) (min (F.ε₀ / (4 * Ma)) (F.μ₀ / (4 * Mb)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (lt_min (div_pos F.hε₀_pos (by linarith)) (div_pos F.hμ₀_pos (by linarith)))
  have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_ε : 4 * θ * Ma ≤ F.ε₀ := by
    have h : θ ≤ F.ε₀ / (4 * Ma) :=
      le_trans (min_le_right (1 / 2 : ℝ) _) (min_le_left (F.ε₀ / (4 * Ma)) (F.μ₀ / (4 * Mb)))
    rw [le_div_iff₀ (by linarith)] at h; linarith
  have hθ_μ : 4 * θ * Mb ≤ F.μ₀ := by
    have h : θ ≤ F.μ₀ / (4 * Mb) :=
      le_trans (min_le_right (1 / 2 : ℝ) _) (min_le_right (F.ε₀ / (4 * Ma)) (F.μ₀ / (4 * Mb)))
    rw [le_div_iff₀ (by linarith)] at h; linarith
  set c_F : ℝ := min (θ * F.s_min ^ 2) (min (F.ε₀ / 2) (F.μ₀ / 2))
  have hcF_pos : 0 < c_F :=
    lt_min (mul_pos hθ_pos (sq_pos_of_pos F.hs_pos)) (lt_min (by linarith [F.hε₀_pos]) (by linarith [F.hμ₀_pos]))
  refine ⟨c_F, hcF_pos, fun x => ?_⟩
  rw [hquad x]
  set σ := x.fst; set φ := x.snd.fst; set ψ := x.snd.snd
  set v := F.aField (F.grad_body φ) + F.bField (F.grad_body ψ)
  have hsub : F.s_half σ - F.aField (F.grad_body φ) - F.bField (F.grad_body ψ) = F.s_half σ - v := by
    simp only [v]; abel
  rw [hsub]
  have hyoung : θ * ‖F.s_half σ‖ ^ 2 - 2 * θ * ‖v‖ ^ 2 ≤ ‖F.s_half σ - v‖ ^ 2 := by
    have htri : ‖F.s_half σ‖ ≤ ‖F.s_half σ - v‖ + ‖v‖ := by simpa using norm_add_le (F.s_half σ - v) v
    have hsq : ‖F.s_half σ‖ ^ 2 ≤ 2 * ‖F.s_half σ - v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have h1 : ‖F.s_half σ‖ ^ 2 ≤ (‖F.s_half σ - v‖ + ‖v‖) ^ 2 := by
        nlinarith [norm_nonneg (F.s_half σ), norm_nonneg (F.s_half σ - v), norm_nonneg v]
      nlinarith [sq_nonneg (‖F.s_half σ - v‖ - ‖v‖)]
    nlinarith [sq_nonneg ‖F.s_half σ - v‖]
  have hv_sq : ‖v‖ ^ 2 = ‖F.aField (F.grad_body φ)‖ ^ 2 + ‖F.bField (F.grad_body ψ)‖ ^ 2 := by
    simp only [v, norm_add_sq_real, F.aField_orth_bField, mul_zero, add_zero]
  have ha_le : ‖F.aField (F.grad_body φ)‖ ^ 2 ≤ Ma * ‖φ‖ ^ 2 := by
    have h : ‖F.aField (F.grad_body φ)‖ ≤ ‖F.s_half.toContinuousLinearMap.comp (F.e_adj.comp F.grad_body)‖ * ‖φ‖ :=
      (F.s_half.toContinuousLinearMap.comp (F.e_adj.comp F.grad_body)).le_opNorm φ
    have hsq : ‖F.aField (F.grad_body φ)‖ ^ 2 ≤ (‖F.s_half.toContinuousLinearMap.comp (F.e_adj.comp F.grad_body)‖ * ‖φ‖) ^ 2 := by
      nlinarith [norm_nonneg (F.aField (F.grad_body φ)), norm_nonneg φ,
        norm_nonneg (F.s_half.toContinuousLinearMap.comp (F.e_adj.comp F.grad_body))]
    rw [mul_pow] at hsq; nlinarith [sq_nonneg ‖φ‖]
  have hb_le : ‖F.bField (F.grad_body ψ)‖ ^ 2 ≤ Mb * ‖ψ‖ ^ 2 := by
    have h : ‖F.bField (F.grad_body ψ)‖ ≤ ‖F.s_half.toContinuousLinearMap.comp (F.q_adj.comp F.grad_body)‖ * ‖ψ‖ :=
      (F.s_half.toContinuousLinearMap.comp (F.q_adj.comp F.grad_body)).le_opNorm ψ
    have hsq : ‖F.bField (F.grad_body ψ)‖ ^ 2 ≤ (‖F.s_half.toContinuousLinearMap.comp (F.q_adj.comp F.grad_body)‖ * ‖ψ‖) ^ 2 := by
      nlinarith [norm_nonneg (F.bField (F.grad_body ψ)), norm_nonneg ψ,
        norm_nonneg (F.s_half.toContinuousLinearMap.comp (F.q_adj.comp F.grad_body))]
    rw [mul_pow] at hsq; nlinarith [sq_nonneg ‖ψ‖]
  have hs_low : F.s_min ^ 2 * ‖σ‖ ^ 2 ≤ ‖F.s_half σ‖ ^ 2 := by
    have hco := F.hs_coercive σ
    have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm (F.s_half σ) σ)
    have hle : F.s_min * ‖σ‖ ≤ ‖F.s_half σ‖ := by
      by_cases hσ0 : ‖σ‖ = 0
      · simp [hσ0, norm_nonneg]
      · have hpos : 0 < ‖σ‖ := lt_of_le_of_ne (norm_nonneg σ) (Ne.symm hσ0)
        nlinarith
    have hsq : (F.s_min * ‖σ‖) ^ 2 ≤ ‖F.s_half σ‖ ^ 2 := by
      nlinarith [mul_nonneg F.hs_pos.le (norm_nonneg σ), norm_nonneg (F.s_half σ)]
    linarith [mul_pow F.s_min ‖σ‖ 2]
  have hΔκ_nn : 0 ≤ ⟪F.grad_body φ, F.Δκ_ε (F.grad_body φ)⟫ := by
    rw [real_inner_comm]; exact F.hΔκε_psd _
  have hΔμ_nn : 0 ≤ ⟪F.grad_body ψ, F.Δμ_ε (F.grad_body ψ)⟫ := by
    rw [real_inner_comm]; exact F.hΔμε_psd _
  have hnorm_x : ‖x‖ ^ 2 = ‖σ‖ ^ 2 + ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 := by
    rw [hprod_norm_sq x, hprod_norm_sq x.snd]; ring
  have hc1 : c_F ≤ θ * F.s_min ^ 2 := min_le_left _ _
  have hc2 : c_F ≤ F.ε₀ / 2 := le_trans (min_le_right (θ * F.s_min ^ 2) _) (min_le_left (F.ε₀ / 2) (F.μ₀ / 2))
  have hc3 : c_F ≤ F.μ₀ / 2 := le_trans (min_le_right (θ * F.s_min ^ 2) _) (min_le_right (F.ε₀ / 2) (F.μ₀ / 2))
  rw [hnorm_x]
  nlinarith [sq_nonneg ‖σ‖, sq_nonneg ‖φ‖, sq_nonneg ‖ψ‖]

/-- Linear load vector `rhsVec(E₀, H₀)` for `energy3`. -/
noncomputable def FiniteBodySystem.loadVec (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) : FiniteState H_mech H_ext :=
  let g_adj := ContinuousLinearMap.adjoint F.grad_body
  WithLp.toLp 2
    (F.sOp (F.e_adj (F.ι_body E₀)) + F.sOp (F.q_adj (F.ι_body H₀)),
      WithLp.toLp 2 (-(g_adj (F.Δκ_σ (F.ι_body E₀))), -(g_adj (F.Δμ_σ (F.ι_body H₀)))))

private lemma FiniteBodySystem.energy3_expand (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) (x : FiniteState H_mech H_ext) :
    F.energy3 E₀ H₀ x.fst x.snd.fst x.snd.snd =
      (⟪F.ι_body E₀, F.Δκ_σ (F.ι_body E₀)⟫ + ⟪F.ι_body H₀, F.Δμ_σ (F.ι_body H₀)⟫) +
        2 * ⟪F.loadVec E₀ H₀, x⟫ + ⟪F.homogOp x, x⟫ := by
  set σ := x.fst; set φ := x.snd.fst; set ψ := x.snd.snd
  set e0 := F.ι_body E₀; set h0 := F.ι_body H₀
  set gφ := F.grad_body φ; set gψ := F.grad_body ψ
  have hsOp_symm : ∀ a b : H_mech, ⟪F.sOp a, b⟫ = ⟪a, F.sOp b⟫ := fun a b => by
    change ⟪F.s_half (F.s_half a), b⟫ = ⟪a, F.s_half (F.s_half b)⟫; rw [F.hs_symm, F.hs_symm]
  let g_adj := ContinuousLinearMap.adjoint F.grad_body
  have hgL : ∀ (b : H_body) (u : H_ext), ⟪g_adj b, u⟫ = ⟪b, F.grad_body u⟫ := fun b u =>
    ContinuousLinearMap.adjoint_inner_left F.grad_body u b
  have hrhs : ⟪F.loadVec E₀ H₀, x⟫ =
      ⟪F.sOp (F.e_adj e0) + F.sOp (F.q_adj h0), σ⟫ - ⟪F.Δκ_σ e0, gφ⟫ - ⟪F.Δμ_σ h0, gψ⟫ := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪F.sOp (F.e_adj e0) + F.sOp (F.q_adj h0), σ⟫ +
      (⟪-(g_adj (F.Δκ_σ e0)), φ⟫ + ⟪-(g_adj (F.Δμ_σ h0)), ψ⟫) = _
    rw [inner_neg_left, inner_neg_left, hgL, hgL]; ring
  have hhom : ⟪F.homogOp x, x⟫ =
      ⟪σ, F.sOp σ⟫ - 2 * ⟪σ, F.sOp (F.e_adj gφ) + F.sOp (F.q_adj gψ)⟫ +
        ⟪gφ, F.Δκ_σ gφ⟫ + ⟪gψ, F.Δμ_σ gψ⟫ + F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪F.sOp σ - F.sOp (F.e_adj gφ) - F.sOp (F.q_adj gψ), σ⟫ +
        (⟪-(g_adj (F.e (F.sOp σ))) + (g_adj (F.Δκ_σ gφ) + F.ε₀ • φ), φ⟫ +
          ⟪-(g_adj (F.q (F.sOp σ))) + (g_adj (F.Δμ_σ gψ) + F.μ₀ • ψ), ψ⟫) = _
    simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, hgL, real_inner_self_eq_norm_sq]
    have h1 : ⟪F.sOp σ, σ⟫ = ⟪σ, F.sOp σ⟫ := real_inner_comm _ _
    have h2 : ⟪F.sOp (F.e_adj gφ), σ⟫ = ⟪σ, F.sOp (F.e_adj gφ)⟫ := real_inner_comm _ _
    have h3 : ⟪F.sOp (F.q_adj gψ), σ⟫ = ⟪σ, F.sOp (F.q_adj gψ)⟫ := real_inner_comm _ _
    have h4 : ⟪F.e (F.sOp σ), gφ⟫ = ⟪σ, F.sOp (F.e_adj gφ)⟫ := by rw [F.he_adj, hsOp_symm]
    have h5 : ⟪F.q (F.sOp σ), gψ⟫ = ⟪σ, F.sOp (F.q_adj gψ)⟫ := by rw [F.hq_adj, hsOp_symm]
    have h6 : ⟪F.Δκ_σ gφ, gφ⟫ = ⟪gφ, F.Δκ_σ gφ⟫ := real_inner_comm _ _
    have h7 : ⟪F.Δμ_σ gψ, gψ⟫ = ⟪gψ, F.Δμ_σ gψ⟫ := real_inner_comm _ _
    rw [inner_add_right σ]; linarith
  simp only [FiniteBodySystem.energy3]
  change ⟪σ, F.sOp σ⟫ + 2 * ⟪σ, F.sOp (F.e_adj (e0 - gφ)) + F.sOp (F.q_adj (h0 - gψ))⟫ +
    ⟪e0 - gφ, F.Δκ_σ (e0 - gφ)⟫ + ⟪h0 - gψ, F.Δμ_σ (h0 - gψ)⟫ +
    F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2 = _
  simp only [map_sub, inner_add_right, inner_sub_left, inner_sub_right]
  have hc1 : ⟪e0, F.Δκ_σ gφ⟫ = ⟪F.Δκ_σ e0, gφ⟫ := (F.Δκ_σ_symm e0 gφ).symm
  have hc2 : ⟪gφ, F.Δκ_σ e0⟫ = ⟪F.Δκ_σ e0, gφ⟫ := real_inner_comm _ _
  have hc3 : ⟪h0, F.Δμ_σ gψ⟫ = ⟪F.Δμ_σ h0, gψ⟫ := (F.Δμ_σ_symm h0 gψ).symm
  have hc4 : ⟪gψ, F.Δμ_σ h0⟫ = ⟪F.Δμ_σ h0, gψ⟫ := real_inner_comm _ _
  have hs1 : ⟪F.sOp (F.e_adj e0) + F.sOp (F.q_adj h0), σ⟫ =
      ⟪σ, F.sOp (F.e_adj e0)⟫ + ⟪σ, F.sOp (F.q_adj h0)⟫ := by
    rw [inner_add_left, real_inner_comm _ σ, real_inner_comm _ σ]
  rw [hrhs, hhom, hc1, hc2, hc3, hc4, hs1, inner_add_right σ]; ring

/-- Any bilinear functional on `EuclideanSpace ℝ (Fin 3)` equals the dot-product form of its
basis matrix `Matrix.of fun i j => B (e3 i) (e3 j)`. -/
private lemma bilin_euclid3_eq_matrix (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (haddL : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmulL : ∀ (r : ℝ) u v, B (r • u) v = r * B u v)
    (haddR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmulR : ∀ (r : ℝ) u v, B u (r • v) = r * B u v)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    let e3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => B (e3 i) (e3 j)
    B u v = (u : Fin 3 → ℝ) ⬝ᵥ M.mulVec (v : Fin 3 → ℝ) := by
  intro e3 M
  have he3 : ∀ (i j : Fin 3), e3 i j = if j = i then 1 else 0 := fun i j => by
    change Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) j = _; simp [Pi.single_apply]
  have hexp : ∀ w : EuclideanSpace ℝ (Fin 3), w = ∑ i : Fin 3, w i • e3 i := fun w => by
    ext j
    have h := congrFun (map_sum (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (fun i => w i • e3 i) Finset.univ) j
    have hsum : (∑ i : Fin 3, w i • e3 i) j = ∑ i : Fin 3, (w i • e3 i) j := by
      simp [Finset.sum_apply] at h ⊢
    rw [hsum]; simp [he3]
  have hzeroL : ∀ w, B 0 w = 0 := fun w => by have := hsmulL 0 0 w; simpa using this
  have hzeroR : ∀ w, B w 0 = 0 := fun w => by have := hsmulR 0 w 0; simpa using this
  have hsumL : ∀ (s : Finset (Fin 3)) (f : Fin 3 → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
    intro s f w
    induction s using Finset.cons_induction with
    | empty => simpa using hzeroL w
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddL, ih]
  have hsumR : ∀ (s : Finset (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) (f : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      B w (∑ j ∈ s, f j) = ∑ j ∈ s, B w (f j) := by
    intro s w f
    induction s using Finset.cons_induction with
    | empty => simpa using hzeroR w
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, haddR, ih]
  conv_lhs => rw [hexp u, hexp v]
  rw [hsumL]
  simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsmulL, hsumR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsmulR]; ring

/-- Admissible subspace `S_free × H_ext × H_ext` of `FiniteState H_mech H_ext`. -/
private def FiniteBodySystem.admissibleSubspace (F : FiniteBodySystem H_mech H_body H_ext) :
    Submodule ℝ (FiniteState H_mech H_ext) where
  carrier := { x | x.fst ∈ F.S_free }
  add_mem' := fun hx hy => F.S_free.add_mem hx hy
  zero_mem' := F.S_free.zero_mem
  smul_mem' := fun r _ hx => F.S_free.smul_mem r hx

/-- Existence and uniqueness of the optimal finite-body equilibrium state
`u_opt(E₀, H₀) ∈ S_free × H_ext × H_ext` via `symmetricCoerciveEquiv` and `quadratic_min_unique`. -/
private lemma FiniteBodySystem.existsUnique_optState (F : FiniteBodySystem H_mech H_body H_ext)
    (E₀ H₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃! u : F.admissibleSubspace, ∀ w : F.admissibleSubspace,
      ⟪F.homogOp (u : FiniteState H_mech H_ext), (w : FiniteState H_mech H_ext)⟫ =
        -⟪F.loadVec E₀ H₀, (w : FiniteState H_mech H_ext)⟫ := by
  obtain ⟨c_F, hcF_pos, hcoerc⟩ := F.homogOp_coercive
  have hU_closed : IsClosed (F.admissibleSubspace : Set (FiniteState H_mech H_ext)) :=
    F.hS_closed.preimage (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))
  let A_eq := symmetricCoerciveEquiv F.homogOp c_F hcF_pos F.homogOp_symm hcoerc
  let x₀ : FiniteState H_mech H_ext := A_eq.symm (F.loadVec E₀ H₀)
  have hx₀ : F.homogOp x₀ = F.loadVec E₀ H₀ := by
    have h1 := symmetricCoerciveEquiv_apply F.homogOp c_F hcF_pos F.homogOp_symm hcoerc x₀
    rw [← h1]; exact A_eq.apply_symm_apply _
  obtain ⟨u₀, hu₀, huniq⟩ := quadratic_min_unique F.homogOp c_F hcF_pos F.homogOp_symm hcoerc
    F.admissibleSubspace hU_closed x₀
  refine ⟨u₀, fun w => ?_, fun u hu => huniq u fun w => ?_⟩
  · have h := hu₀ w
    rw [map_add, hx₀, inner_add_left] at h; linarith
  · rw [map_add, hx₀, inner_add_left, hu w]; ring

/-- Theorem 4(a): Exact finite-body variational identity (`eq:finite_var`), symmetry (reciprocity),
and positive semidefiniteness of the 6x6 extrinsic dipole-polarizability tensor `Λ_ext`. -/
theorem thm4_a_finite_body_variational (F : FiniteBodySystem H_mech H_body H_ext) :
    ∃ (Λ_ee Λ_em Λ_mm : Matrix (Fin 3) (Fin 3) ℝ),
      let Λ_ext : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm
      Λ_ext.PosSemidef ∧
      (∀ (E₀ H₀ : EuclideanSpace ℝ (Fin 3)),
        let quad := (E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (E₀ : Fin 3 → ℝ) +
          2 * ((E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (H₀ : Fin 3 → ℝ)) +
          (H₀ : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (H₀ : Fin 3 → ℝ)
        (∀ φ ψ : H_ext, quad ≤ F.reducedEnergy E₀ H₀ φ ψ) ∧
        (∃ φ ψ : H_ext, F.reducedEnergy E₀ H₀ φ ψ = quad)) := by
  -- Use opaque Classical.choose minimizer x*(E₀, H₀) ∈ F.admissibleSubspace via existsUnique_optState
  obtain ⟨c_F, hcF_pos, hcoerc⟩ := F.homogOp_coercive
  let U := F.admissibleSubspace
  let rhsVec := F.loadVec
  have hE3_expand := F.energy3_expand
  let u_opt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → U := fun E₀ H₀ =>
    Classical.choose (F.existsUnique_optState E₀ H₀)
  have hu_EL : ∀ E₀ H₀ (w : U), ⟪F.homogOp (u_opt E₀ H₀ : FiniteState H_mech H_ext), (w : FiniteState H_mech H_ext)⟫ =
      -⟪rhsVec E₀ H₀, (w : FiniteState H_mech H_ext)⟫ := fun E₀ H₀ =>
    (Classical.choose_spec (F.existsUnique_optState E₀ H₀)).1
  -- Linearity of rhsVec and u_opt
  have hrhs_add : ∀ E₁ E₂ H₁ H₂, rhsVec (E₁ + E₂) (H₁ + H₂) = rhsVec E₁ H₁ + rhsVec E₂ H₂ := by
    intro E₁ E₂ H₁ H₂
    refine hprod_ext ?_ (hprod_ext ?_ ?_)
    · change F.sOp (F.e_adj (F.ι_body (E₁ + E₂))) + F.sOp (F.q_adj (F.ι_body (H₁ + H₂))) =
        (F.sOp (F.e_adj (F.ι_body E₁)) + F.sOp (F.q_adj (F.ι_body H₁))) +
        (F.sOp (F.e_adj (F.ι_body E₂)) + F.sOp (F.q_adj (F.ι_body H₂)))
      simp only [map_add]; abel
    · change -(ContinuousLinearMap.adjoint F.grad_body (F.Δκ_σ (F.ι_body (E₁ + E₂)))) = _
      simp only [map_add, neg_add]; rfl
    · change -(ContinuousLinearMap.adjoint F.grad_body (F.Δμ_σ (F.ι_body (H₁ + H₂)))) = _
      simp only [map_add, neg_add]; rfl
  have hrhs_smul : ∀ (r : ℝ) E₁ H₁, rhsVec (r • E₁) (r • H₁) = r • rhsVec E₁ H₁ := by
    intro r E₁ H₁
    refine hprod_ext ?_ (hprod_ext ?_ ?_)
    · change F.sOp (F.e_adj (F.ι_body (r • E₁))) + F.sOp (F.q_adj (F.ι_body (r • H₁))) =
        r • (F.sOp (F.e_adj (F.ι_body E₁)) + F.sOp (F.q_adj (F.ι_body H₁)))
      simp only [map_smul, smul_add]
    · change -(ContinuousLinearMap.adjoint F.grad_body (F.Δκ_σ (F.ι_body (r • E₁)))) =
        r • (-(ContinuousLinearMap.adjoint F.grad_body (F.Δκ_σ (F.ι_body E₁))))
      simp only [map_smul, smul_neg]
    · change -(ContinuousLinearMap.adjoint F.grad_body (F.Δμ_σ (F.ι_body (r • H₁)))) =
        r • (-(ContinuousLinearMap.adjoint F.grad_body (F.Δμ_σ (F.ι_body H₁))))
      simp only [map_smul, smul_neg]
  have hu_add : ∀ E₁ E₂ H₁ H₂, u_opt (E₁ + E₂) (H₁ + H₂) = u_opt E₁ H₁ + u_opt E₂ H₂ := by
    intro E₁ E₂ H₁ H₂
    have hdiff : ∀ w : U, ⟪F.homogOp (((u_opt (E₁ + E₂) (H₁ + H₂) - (u_opt E₁ H₁ + u_opt E₂ H₂)) : U) : FiniteState H_mech H_ext),
        (w : FiniteState H_mech H_ext)⟫ = 0 := by
      intro w
      simp only [Submodule.coe_sub, Submodule.coe_add, map_sub, map_add, inner_sub_left, inner_add_left,
        hu_EL, hrhs_add]
      ring
    have h0 := hdiff (u_opt (E₁ + E₂) (H₁ + H₂) - (u_opt E₁ H₁ + u_opt E₂ H₂))
    have hco := hcoerc (((u_opt (E₁ + E₂) (H₁ + H₂) - (u_opt E₁ H₁ + u_opt E₂ H₂)) : U) : FiniteState H_mech H_ext)
    rw [h0] at hco
    have hsq0 : ‖(((u_opt (E₁ + E₂) (H₁ + H₂) - (u_opt E₁ H₁ + u_opt E₂ H₂)) : U) : FiniteState H_mech H_ext)‖ ^ 2 ≤ 0 := by
      nlinarith
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))))
  have hu_smul : ∀ (r : ℝ) E₁ H₁, u_opt (r • E₁) (r • H₁) = r • u_opt E₁ H₁ := by
    intro r E₁ H₁
    have hdiff : ∀ w : U, ⟪F.homogOp (((u_opt (r • E₁) (r • H₁) - r • u_opt E₁ H₁) : U) : FiniteState H_mech H_ext),
        (w : FiniteState H_mech H_ext)⟫ = 0 := by
      intro w
      simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, hu_EL, hrhs_smul]
      ring
    have h0 := hdiff (u_opt (r • E₁) (r • H₁) - r • u_opt E₁ H₁)
    have hco := hcoerc (((u_opt (r • E₁) (r • H₁) - r • u_opt E₁ H₁) : U) : FiniteState H_mech H_ext)
    rw [h0] at hco
    have hsq0 : ‖(((u_opt (r • E₁) (r • H₁) - r • u_opt E₁ H₁) : U) : FiniteState H_mech H_ext)‖ ^ 2 ≤ 0 := by
      nlinarith
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))))
  -- Symmetric bilinear form Q_fin((E₁,H₁),(E₂,H₂)) = ⟪ι E₁, Δκ_σ ι E₂⟫ + ⟪ι H₁, Δμ_σ ι H₂⟫ - ⟪homogOp (u_opt E₁ H₁), u_opt E₂ H₂⟫!
  let Q_fin : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun E₁ H₁ E₂ H₂ =>
      ⟪F.ι_body E₁, F.Δκ_σ (F.ι_body E₂)⟫ + ⟪F.ι_body H₁, F.Δμ_σ (F.ι_body H₂)⟫ -
        ⟪F.homogOp (u_opt E₁ H₁ : FiniteState H_mech H_ext), (u_opt E₂ H₂ : FiniteState H_mech H_ext)⟫
  have hQ_min : ∀ E₀ H₀,
      F.energy3 E₀ H₀ (u_opt E₀ H₀ : FiniteState H_mech H_ext).fst
        (u_opt E₀ H₀ : FiniteState H_mech H_ext).snd.fst
        (u_opt E₀ H₀ : FiniteState H_mech H_ext).snd.snd = Q_fin E₀ H₀ E₀ H₀ := by
    intro E₀ H₀
    rw [hE3_expand E₀ H₀ (u_opt E₀ H₀ : FiniteState H_mech H_ext)]
    have h1 := hu_EL E₀ H₀ (u_opt E₀ H₀)
    simp only [Q_fin]; linarith
  have hQ_le : ∀ E₀ H₀ (x : U),
      Q_fin E₀ H₀ E₀ H₀ ≤ F.energy3 E₀ H₀ (x : FiniteState H_mech H_ext).fst
        (x : FiniteState H_mech H_ext).snd.fst (x : FiniteState H_mech H_ext).snd.snd := by
    intro E₀ H₀ x
    rw [hE3_expand E₀ H₀ (x : FiniteState H_mech H_ext)]
    set d : U := x - u_opt E₀ H₀
    have hx_split : (x : FiniteState H_mech H_ext) = (u_opt E₀ H₀ : FiniteState H_mech H_ext) + (d : FiniteState H_mech H_ext) := by
      simp [d]
    have hdiff_psd : 0 ≤ ⟪F.homogOp (d : FiniteState H_mech H_ext), (d : FiniteState H_mech H_ext)⟫ := by
      nlinarith [hcoerc (d : FiniteState H_mech H_ext), sq_nonneg ‖(d : FiniteState H_mech H_ext)‖]
    have hexp : ⟪F.homogOp (x : FiniteState H_mech H_ext), (x : FiniteState H_mech H_ext)⟫ +
        2 * ⟪rhsVec E₀ H₀, (x : FiniteState H_mech H_ext)⟫ =
        -⟪F.homogOp (u_opt E₀ H₀ : FiniteState H_mech H_ext), (u_opt E₀ H₀ : FiniteState H_mech H_ext)⟫ +
          ⟪F.homogOp (d : FiniteState H_mech H_ext), (d : FiniteState H_mech H_ext)⟫ := by
      rw [hx_split, map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_right]
      have h1 := hu_EL E₀ H₀ (u_opt E₀ H₀)
      have h2 := hu_EL E₀ H₀ d
      have h3 : ⟪F.homogOp (d : FiniteState H_mech H_ext), (u_opt E₀ H₀ : FiniteState H_mech H_ext)⟫ =
          ⟪F.homogOp (u_opt E₀ H₀ : FiniteState H_mech H_ext), (d : FiniteState H_mech H_ext)⟫ := by
        rw [F.homogOp_symm, real_inner_comm]
      linarith
    simp only [Q_fin]; linarith
  have hQ_nonneg : ∀ E₀ H₀, 0 ≤ Q_fin E₀ H₀ E₀ H₀ := fun E₀ H₀ => by
    rw [← hQ_min E₀ H₀]; exact F.energy3_nonneg _ _ _ _ _
  -- Extract 3x3 matrices Λ_ee, Λ_em, Λ_mm from Q_fin on basis vectors e3
  let e3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  let Λ_ee : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Q_fin (e3 i) 0 (e3 j) 0
  let Λ_em : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Q_fin (e3 i) 0 0 (e3 j)
  let Λ_mm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Q_fin 0 (e3 i) 0 (e3 j)
  have hQ_symm : ∀ E₁ H₁ E₂ H₂, Q_fin E₁ H₁ E₂ H₂ = Q_fin E₂ H₂ E₁ H₁ := by
    intro E₁ H₁ E₂ H₂
    simp only [Q_fin]
    have h1 : ⟪F.ι_body E₁, F.Δκ_σ (F.ι_body E₂)⟫ = ⟪F.ι_body E₂, F.Δκ_σ (F.ι_body E₁)⟫ := by
      rw [← F.Δκ_σ_symm, real_inner_comm]
    have h2 : ⟪F.ι_body H₁, F.Δμ_σ (F.ι_body H₂)⟫ = ⟪F.ι_body H₂, F.Δμ_σ (F.ι_body H₁)⟫ := by
      rw [← F.Δμ_σ_symm, real_inner_comm]
    have h3 : ⟪F.homogOp (u_opt E₁ H₁ : FiniteState H_mech H_ext), (u_opt E₂ H₂ : FiniteState H_mech H_ext)⟫ =
        ⟪F.homogOp (u_opt E₂ H₂ : FiniteState H_mech H_ext), (u_opt E₁ H₁ : FiniteState H_mech H_ext)⟫ := by
      rw [F.homogOp_symm, real_inner_comm]
    linarith
  have hQ_quad : ∀ E₀ H₀ : EuclideanSpace ℝ (Fin 3),
      Q_fin E₀ H₀ E₀ H₀ =
        (E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (E₀ : Fin 3 → ℝ) +
          2 * ((E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (H₀ : Fin 3 → ℝ)) +
          (H₀ : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (H₀ : Fin 3 → ℝ) := by
    intro E₀ H₀
    have hQ_addL : ∀ a₁ a₂ b₁ b₂ c d, Q_fin (a₁ + a₂) (b₁ + b₂) c d = Q_fin a₁ b₁ c d + Q_fin a₂ b₂ c d := by
      intro a₁ a₂ b₁ b₂ c d
      simp only [Q_fin, map_add, inner_add_left, hu_add, Submodule.coe_add]; ring
    have hQ_smulL : ∀ (r : ℝ) a b c d, Q_fin (r • a) (r • b) c d = r * Q_fin a b c d := by
      intro r a b c d
      simp only [Q_fin, map_smul, inner_smul_left, RCLike.conj_to_real, hu_smul, Submodule.coe_smul]; ring
    have hQ_addR : ∀ a b c₁ c₂ d₁ d₂, Q_fin a b (c₁ + c₂) (d₁ + d₂) = Q_fin a b c₁ d₁ + Q_fin a b c₂ d₂ := by
      intro a b c₁ c₂ d₁ d₂
      rw [hQ_symm, hQ_addL, hQ_symm, hQ_symm c₂]
    have hQ_smulR : ∀ (r : ℝ) a b c d, Q_fin a b (r • c) (r • d) = r * Q_fin a b c d := by
      intro r a b c d
      rw [hQ_symm, hQ_smulL, hQ_symm]
    have hQ_ee : Q_fin E₀ 0 E₀ 0 = (E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (E₀ : Fin 3 → ℝ) :=
      bilin_euclid3_eq_matrix (fun a c => Q_fin a 0 c 0)
        (fun a₁ a₂ c => by simpa using hQ_addL a₁ a₂ 0 0 c 0)
        (fun r a c => by simpa using hQ_smulL r a 0 c 0)
        (fun a c₁ c₂ => by simpa using hQ_addR a 0 c₁ c₂ 0 0)
        (fun r a c => by simpa using hQ_smulR r a 0 c 0) E₀ E₀
    have hQ_em : Q_fin E₀ 0 0 H₀ = (E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (H₀ : Fin 3 → ℝ) :=
      bilin_euclid3_eq_matrix (fun a d => Q_fin a 0 0 d)
        (fun a₁ a₂ d => by simpa using hQ_addL a₁ a₂ 0 0 0 d)
        (fun r a d => by simpa using hQ_smulL r a 0 0 d)
        (fun a d₁ d₂ => by simpa using hQ_addR a 0 0 0 d₁ d₂)
        (fun r a d => by simpa using hQ_smulR r a 0 0 d) E₀ H₀
    have hQ_mm : Q_fin 0 H₀ 0 H₀ = (H₀ : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (H₀ : Fin 3 → ℝ) :=
      bilin_euclid3_eq_matrix (fun b d => Q_fin 0 b 0 d)
        (fun b₁ b₂ d => by simpa using hQ_addL 0 0 b₁ b₂ 0 d)
        (fun r b d => by simpa using hQ_smulL r 0 b 0 d)
        (fun b d₁ d₂ => by simpa using hQ_addR 0 b 0 0 d₁ d₂)
        (fun r b d => by simpa using hQ_smulR r 0 b 0 d) H₀ H₀
    have hsplit : Q_fin E₀ H₀ E₀ H₀ = Q_fin E₀ 0 E₀ 0 + 2 * Q_fin E₀ 0 0 H₀ + Q_fin 0 H₀ 0 H₀ := by
      have h1 : Q_fin E₀ H₀ E₀ H₀ = Q_fin E₀ 0 E₀ H₀ + Q_fin 0 H₀ E₀ H₀ := by
        simpa using hQ_addL E₀ 0 0 H₀ E₀ H₀
      have h2 : Q_fin E₀ 0 E₀ H₀ = Q_fin E₀ 0 E₀ 0 + Q_fin E₀ 0 0 H₀ := by
        simpa using hQ_addR E₀ 0 E₀ 0 0 H₀
      have h3 : Q_fin 0 H₀ E₀ H₀ = Q_fin 0 H₀ E₀ 0 + Q_fin 0 H₀ 0 H₀ := by
        simpa using hQ_addR 0 H₀ E₀ 0 0 H₀
      have h4 : Q_fin 0 H₀ E₀ 0 = Q_fin E₀ 0 0 H₀ := hQ_symm 0 H₀ E₀ 0
      linarith
    rw [hsplit, hQ_ee, hQ_em, hQ_mm]
  let Λ_ext : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm
  have hΛ_psd : Λ_ext.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have heeT : Λ_eeᵀ = Λ_ee := by
        ext i j; exact hQ_symm (e3 j) 0 (e3 i) 0
      have hmmT : Λ_mmᵀ = Λ_mm := by
        ext i j; exact hQ_symm 0 (e3 j) 0 (e3 i)
      simp only [Λ_ext, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, heeT, hmmT]
    · set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (z ∘ Sum.inl)
      set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (z ∘ Sum.inr)
      have hz : z = Sum.elim (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) := by ext i; rcases i with i | i <;> rfl
      rw [hz, star_trivial]
      have hblk : Sum.elim (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) ⬝ᵥ
          Λ_ext.mulVec (Sum.elim (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) = Q_fin u v u v := by
        rw [hQ_quad u v]
        simp only [Λ_ext, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, dotProduct_add,
          Sum.elim_comp_inl, Sum.elim_comp_inr]
        have htr : (v : Fin 3 → ℝ) ⬝ᵥ Λ_emᵀ.mulVec (u : Fin 3 → ℝ) =
            (u : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (v : Fin 3 → ℝ) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        linarith
      rw [hblk]; exact hQ_nonneg u v
  refine ⟨Λ_ee, Λ_em, Λ_mm, hΛ_psd, fun E₀ H₀ => ?_⟩
  intro quad
  have hquad_eq : quad = Q_fin E₀ H₀ E₀ H₀ := (hQ_quad E₀ H₀).symm
  constructor
  · intro φ ψ
    obtain ⟨_, σ_opt, hσ_mem, hσ_eq⟩ := F.schur_elim_sigma E₀ H₀ φ ψ
    rw [hquad_eq, ← hσ_eq]
    exact hQ_le E₀ H₀ ⟨WithLp.toLp 2 (σ_opt, WithLp.toLp 2 (φ, ψ)), hσ_mem⟩
  · set σ_s := (u_opt E₀ H₀ : FiniteState H_mech H_ext).fst
    set φ_s := (u_opt E₀ H₀ : FiniteState H_mech H_ext).snd.fst
    set ψ_s := (u_opt E₀ H₀ : FiniteState H_mech H_ext).snd.snd
    refine ⟨φ_s, ψ_s, ?_⟩
    obtain ⟨hle_σ, σ_opt, hσ_mem, hσ_eq⟩ := F.schur_elim_sigma E₀ H₀ φ_s ψ_s
    have h1 : F.reducedEnergy E₀ H₀ φ_s ψ_s ≤ quad := by
      rw [hquad_eq, ← hQ_min E₀ H₀]; exact hle_σ σ_s (u_opt E₀ H₀).2
    have h2 : quad ≤ F.reducedEnergy E₀ H₀ φ_s ψ_s := by
      rw [hquad_eq, ← hσ_eq]
      exact hQ_le E₀ H₀ ⟨WithLp.toLp 2 (σ_opt, WithLp.toLp 2 (φ_s, ψ_s)), hσ_mem⟩
    exact le_antisymm h1 h2

/-- Exact triaxial ellipsoid minimization (`eq:ellipsoid_bound` Step 2):
`min_{c ∈ ℝ} |Ω| [(κ - ε₀) c² + (ε₀ / N_e)(1 - c)²] = |Ω| (κ - ε₀) / (1 + N_e (κ/ε₀ - 1))`. -/
theorem ellipsoid_energy_min {vol κ ε₀ N_e : ℝ}
    (hvol : 0 < vol) (hε₀ : 0 < ε₀) (hκ : ε₀ ≤ κ) (hNe0 : 0 < N_e) (hNe1 : N_e < 1) :
    let c_opt := ε₀ / (ε₀ + N_e * (κ - ε₀))
    (∀ c : ℝ, vol * ellipsoidPolarizabilityDensity κ ε₀ N_e ≤ ellipsoidEnergy vol κ ε₀ N_e c) ∧
    ellipsoidEnergy vol κ ε₀ N_e c_opt = vol * ellipsoidPolarizabilityDensity κ ε₀ N_e := by
  intro c_opt
  have hden : 0 < ε₀ + N_e * (κ - ε₀) := by nlinarith
  have hden2 : 0 < 1 + N_e * (κ / ε₀ - 1) := by
    have : 1 + N_e * (κ / ε₀ - 1) = (ε₀ + N_e * (κ - ε₀)) / ε₀ := by field_simp [hε₀.ne']
    rw [this]; exact div_pos hden hε₀
  have hid : ∀ c : ℝ,
      ellipsoidEnergy vol κ ε₀ N_e c =
        vol * ellipsoidPolarizabilityDensity κ ε₀ N_e +
          vol * ((κ - ε₀) + ε₀ / N_e) * (c - c_opt) ^ 2 := by
    intro c
    unfold ellipsoidEnergy ellipsoidPolarizabilityDensity
    have h1 : 1 + N_e * (κ / ε₀ - 1) = (ε₀ + N_e * (κ - ε₀)) / ε₀ := by field_simp [hε₀.ne']
    rw [h1]
    simp only [c_opt]
    field_simp [hε₀.ne', hNe0.ne', hden.ne']
    ring
  constructor
  · intro c
    rw [hid c]
    have hcoeff : 0 ≤ vol * ((κ - ε₀) + ε₀ / N_e) := by positivity
    nlinarith [sq_nonneg (c - c_opt)]
  · rw [hid c_opt, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]

/-- Theorem 4(b): Universal extrinsic polarizability ceiling (`eq:finite_bound`) and
triaxial ellipsoid shape law (`eq:ellipsoid_bound`). -/
theorem thm4_b_polarizability_and_ellipsoid (F : FiniteBodySystem H_mech H_body H_ext)
    (Λ_ee Λ_em Λ_mm : Matrix (Fin 3) (Fin 3) ℝ)
    (hΛ_psd : (Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm).PosSemidef)
    (hvar : ∀ (E₀ H₀ : EuclideanSpace ℝ (Fin 3)),
      let quad := (E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (E₀ : Fin 3 → ℝ) +
        2 * ((E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (H₀ : Fin 3 → ℝ)) +
        (H₀ : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (H₀ : Fin 3 → ℝ)
      (∀ φ ψ : H_ext, quad ≤ F.reducedEnergy E₀ H₀ φ ψ) ∧
      (∃ φ ψ : H_ext, F.reducedEnergy E₀ H₀ φ ψ = quad)) :
    (∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ Λ_em.mulVec v| ≤
        kMEStar F.kt_p F.kt_m * Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v))) ∧
    -- Monotonicity vs uncoupled scalar upper-bound bodies (κ_+^σ, μ_+^σ) & ellipsoid ceiling:
    (∀ (κ_max μ_max N_e N_m : ℝ) (u v : Fin 3 → ℝ),
      F.ε₀ ≤ κ_max → F.μ₀ ≤ μ_max → 0 < N_e → N_e < 1 → 0 < N_m → N_m < 1 →
      (∀ E : H_body, ⟪E, F.Δκ_σ E⟫ ≤ (κ_max - F.ε₀) * ‖E‖ ^ 2) →
      (∀ H : H_body, ⟪H, F.Δμ_σ H⟫ ≤ (μ_max - F.μ₀) * ‖H‖ ^ 2) →
      (∃ φ_e : H_ext,
        (κ_max - F.ε₀) * ‖F.ι_body (WithLp.toLp 2 u) - F.grad_body φ_e‖ ^ 2 + F.ε₀ * ‖φ_e‖ ^ 2 ≤
          F.vol * ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e) →
      (∃ ψ_m : H_ext,
        (μ_max - F.μ₀) * ‖F.ι_body (WithLp.toLp 2 v) - F.grad_body ψ_m‖ ^ 2 + F.μ₀ * ‖ψ_m‖ ^ 2 ≤
          F.vol * ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) →
      |u ⬝ᵥ Λ_em.mulVec v| / F.vol ≤
        kMEStar F.kt_p F.kt_m *
          Real.sqrt (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
            ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m)) := by
  let : CompleteSpace F.V_free := F.V_free_isClosed.completeSpace_coe
  set P_free := F.V_free.starProjection
  -- Phase splitting of Δκ_σ and Δμ_σ
  have hΔκ_split : ∀ E : H_body,
      ⟪E, F.Δκ_σ E⟫ =
        (⟪F.χ_p_body E, F.Δκ_ε (F.χ_p_body E)⟫ + ‖F.aField E‖ ^ 2) +
          ⟪E - F.χ_p_body E, F.Δκ_ε (E - F.χ_p_body E)⟫ ∧
      0 ≤ ⟪E - F.χ_p_body E, F.Δκ_ε (E - F.χ_p_body E)⟫ := by
    intro E
    have horth : ⟪F.χ_p_body E, F.Δκ_ε (E - F.χ_p_body E)⟫ = 0 := by
      rw [F.hχpB_symm, ← F.hΔκε_comm_p, map_sub, F.hχpB_idem, sub_self, map_zero, inner_zero_right]
    have horth' : ⟪E - F.χ_p_body E, F.Δκ_ε (F.χ_p_body E)⟫ = 0 := by
      rw [real_inner_comm, F.hΔκε_symm]; exact horth
    have hE_split : E = F.χ_p_body E + (E - F.χ_p_body E) := by abel
    have h1 : ⟪E, F.Δκ_ε E⟫ = ⟪F.χ_p_body E, F.Δκ_ε (F.χ_p_body E)⟫ +
        ⟪E - F.χ_p_body E, F.Δκ_ε (E - F.χ_p_body E)⟫ := by
      conv_lhs => rw [hE_split]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add]
    have h2 : ⟪E, F.Δκ_σ E⟫ = ⟪E, F.Δκ_ε E⟫ + ‖F.aField E‖ ^ 2 := by
      change ⟪E, F.Δκ_ε E + F.e (F.s_half (F.s_half (F.e_adj E)))⟫ = _
      rw [inner_add_right, real_inner_comm (F.e _) E, F.he_adj, F.hs_symm, real_inner_self_eq_norm_sq]; rfl
    exact ⟨by linarith, by rw [real_inner_comm]; exact F.hΔκε_psd _⟩
  have hΔμ_split : ∀ H : H_body,
      ⟪H, F.Δμ_σ H⟫ =
        (⟪F.χ_m_body H, F.Δμ_ε (F.χ_m_body H)⟫ + ‖F.bField H‖ ^ 2) +
          ⟪H - F.χ_m_body H, F.Δμ_ε (H - F.χ_m_body H)⟫ ∧
      0 ≤ ⟪H - F.χ_m_body H, F.Δμ_ε (H - F.χ_m_body H)⟫ := by
    intro H
    have horth : ⟪F.χ_m_body H, F.Δμ_ε (H - F.χ_m_body H)⟫ = 0 := by
      rw [F.hχmB_symm, ← F.hΔμε_comm_m, map_sub, F.hχmB_idem, sub_self, map_zero, inner_zero_right]
    have horth' : ⟪H - F.χ_m_body H, F.Δμ_ε (F.χ_m_body H)⟫ = 0 := by
      rw [real_inner_comm, F.hΔμε_symm]; exact horth
    have hH_split : H = F.χ_m_body H + (H - F.χ_m_body H) := by abel
    have h1 : ⟪H, F.Δμ_ε H⟫ = ⟪F.χ_m_body H, F.Δμ_ε (F.χ_m_body H)⟫ +
        ⟪H - F.χ_m_body H, F.Δμ_ε (H - F.χ_m_body H)⟫ := by
      conv_lhs => rw [hH_split]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add]
    have h2 : ⟪H, F.Δμ_σ H⟫ = ⟪H, F.Δμ_ε H⟫ + ‖F.bField H‖ ^ 2 := by
      change ⟪H, F.Δμ_ε H + F.q (F.s_half (F.s_half (F.q_adj H)))⟫ = _
      rw [inner_add_right, real_inner_comm (F.q _) H, F.hq_adj, F.hs_symm, real_inner_self_eq_norm_sq]; rfl
    exact ⟨by linarith, by rw [real_inner_comm]; exact F.hΔμε_psd _⟩
  -- First inequality: |uᵀ Λ_em v| ≤ kMEStar kt_p kt_m √((uᵀ Λ_ee u)(vᵀ Λ_mm v))
  have hbound1 : ∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ Λ_em.mulVec v| ≤
        kMEStar F.kt_p F.kt_m * Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v)) := by
    intro u v
    have hpsd_cs := psd_offdiag_le_sqrt (Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm) hΛ_psd u v
    have hblk_ee : Sum.elim u 0 ⬝ᵥ (Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm).mulVec (Sum.elim u 0) =
        u ⬝ᵥ Λ_ee.mulVec u := by simp [Matrix.fromBlocks_mulVec]
    have hblk_mm : Sum.elim 0 v ⬝ᵥ (Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm).mulVec (Sum.elim 0 v) =
        v ⬝ᵥ Λ_mm.mulVec v := by simp [Matrix.fromBlocks_mulVec]
    have hblk_em : Sum.elim u 0 ⬝ᵥ (Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm).mulVec (Sum.elim 0 v) =
        u ⬝ᵥ Λ_em.mulVec v := by simp [Matrix.fromBlocks_mulVec]
    rw [hblk_ee, hblk_mm, hblk_em] at hpsd_cs
    have hee_nn : 0 ≤ u ⬝ᵥ Λ_ee.mulVec u := by
      rw [← hblk_ee]; simpa [star_trivial] using hΛ_psd.dotProduct_mulVec_nonneg (Sum.elim u 0)
    have hmm_nn : 0 ≤ v ⬝ᵥ Λ_mm.mulVec v := by
      rw [← hblk_mm]; simpa [star_trivial] using hΛ_psd.dotProduct_mulVec_nonneg (Sum.elim 0 v)
    by_cases hzero : u ⬝ᵥ Λ_ee.mulVec u = 0 ∨ v ⬝ᵥ Λ_mm.mulVec v = 0 ∨ u ⬝ᵥ Λ_em.mulVec v = 0
    · rcases hzero with h1 | h2 | h3
      · rw [h1, zero_mul, Real.sqrt_zero] at hpsd_cs ⊢
        rw [mul_zero]; exact hpsd_cs
      · rw [h2, mul_zero, Real.sqrt_zero] at hpsd_cs ⊢
        rw [mul_zero]; exact hpsd_cs
      · rw [h3, abs_zero]
        exact mul_nonneg (kMEStar_nonneg F.hktp_nonneg F.hktp_lt F.hktm_nonneg F.hktm_lt) (Real.sqrt_nonneg _)
    · push Not at hzero
      rcases hzero with ⟨hee_ne, hmm_ne, hem_ne⟩
      have hee_pos : 0 < u ⬝ᵥ Λ_ee.mulVec u := lt_of_le_of_ne hee_nn (Ne.symm hee_ne)
      have hmm_pos : 0 < v ⬝ᵥ Λ_mm.mulVec v := lt_of_le_of_ne hmm_nn (Ne.symm hmm_ne)
      have hden : 0 < Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v)) :=
        Real.sqrt_pos.mpr (mul_pos hee_pos hmm_pos)
      set sgn : ℝ := if 0 < u ⬝ᵥ Λ_em.mulVec v then 1 else -1
      have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
      have habs_val : |u ⬝ᵥ Λ_em.mulVec v| = sgn * (u ⬝ᵥ Λ_em.mulVec v) := by
        simp only [sgn]; split_ifs with h
        · rw [abs_of_pos h]; ring
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hem_ne)]; ring
      let u_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((1 / Real.sqrt (u ⬝ᵥ Λ_ee.mulVec u)) • u)
      let v_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((sgn / Real.sqrt (v ⬝ᵥ Λ_mm.mulVec v)) • v)
      have hu1 : (u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (u_hat : Fin 3 → ℝ) = 1 := by
        change ((1 / Real.sqrt _) • u) ⬝ᵥ Λ_ee.mulVec ((1 / Real.sqrt _) • u) = 1
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq := Real.mul_self_sqrt hee_pos.le
        field_simp [(Real.sqrt_pos.mpr hee_pos).ne']; linarith
      have hv1 : (v_hat : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (v_hat : Fin 3 → ℝ) = 1 := by
        change ((sgn / Real.sqrt _) • v) ⬝ᵥ Λ_mm.mulVec ((sgn / Real.sqrt _) • v) = 1
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt (v ⬝ᵥ Λ_mm.mulVec v) ^ 2 = v ⬝ᵥ Λ_mm.mulVec v := Real.sq_sqrt hmm_pos.le
        field_simp [(Real.sqrt_pos.mpr hmm_pos).ne']
        rw [hsgn2, hsq]; ring
      set ρ := (u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (v_hat : Fin 3 → ℝ)
      have hρ_eq : ρ = |u ⬝ᵥ Λ_em.mulVec v| / Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v)) := by
        change ((1 / Real.sqrt _) • u) ⬝ᵥ Λ_em.mulVec ((sgn / Real.sqrt _) • v) = _
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          Real.sqrt_mul hee_pos.le, habs_val]
        field_simp [(Real.sqrt_pos.mpr hee_pos).ne', (Real.sqrt_pos.mpr hmm_pos).ne']
      have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact div_pos (abs_pos.mpr hem_ne) hden
      -- Sign-flip trial (φ_-, -ψ_-) in reducedEnergy!
      obtain ⟨hQp_le, _⟩ := hvar u_hat v_hat
      obtain ⟨_, φ_m, ψ_m, hQm_eq⟩ := hvar u_hat (-v_hat)
      have hQp_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (u_hat : Fin 3 → ℝ) +
          2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (v_hat : Fin 3 → ℝ)) +
          (v_hat : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (v_hat : Fin 3 → ℝ) = 2 * (1 + ρ) := by
        rw [hu1, hv1]; ring
      have hQm_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (u_hat : Fin 3 → ℝ) +
          2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) +
          ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) =
          2 * (1 - ρ) := by
        change (u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (u_hat : Fin 3 → ℝ) +
          2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (-(v_hat : Fin 3 → ℝ))) +
          (-(v_hat : Fin 3 → ℝ)) ⬝ᵥ Λ_mm.mulVec (-(v_hat : Fin 3 → ℝ)) = 2 * (1 - ρ)
        simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hu1, hv1]
        change 1 + 2 * (-ρ) + 1 = 2 * (1 - ρ); ring
      rw [hQp_val] at hQp_le; rw [hQm_val] at hQm_eq
      set E_m := F.ι_body u_hat - F.grad_body φ_m
      set H_m := F.ι_body (-v_hat) - F.grad_body ψ_m
      have hH_flip : F.ι_body v_hat - F.grad_body (-ψ_m) = -H_m := by
        simp only [H_m, map_neg]; abel
      have htrial := hQp_le φ_m (-ψ_m)
      simp only [FiniteBodySystem.reducedEnergy] at hQm_eq htrial
      rw [hH_flip, norm_neg] at htrial
      set a_m := F.aField E_m
      set b_m := F.bField H_m
      set γ := ⟪a_m, P_free b_m⟫
      have hb_neg : F.bField (-H_m) = -b_m := by simp only [FiniteBodySystem.bField, map_neg]; rfl
      have hΔμ_neg : ⟪-H_m, F.Δμ_σ (-H_m)⟫ = ⟪H_m, F.Δμ_σ H_m⟫ := by simp
      have hP_symm : ∀ x y : H_mech, ⟪P_free x, y⟫ = ⟪x, P_free y⟫ := fun x y => by
        have hx := F.V_free.starProjection_inner_eq_zero x _ (F.V_free.starProjection_apply_mem y)
        have hy : ⟪P_free x, y - P_free y⟫ = 0 := by
          rw [real_inner_comm]; exact F.V_free.starProjection_inner_eq_zero y _ (F.V_free.starProjection_apply_mem x)
        rw [inner_sub_left] at hx; rw [inner_sub_right] at hy; linarith
      have hP_idem : ∀ x : H_mech, P_free (P_free x) = P_free x := fun x =>
        Submodule.starProjection_eq_self_iff.mpr (F.V_free.starProjection_apply_mem x)
      have hP_diff : ‖P_free (a_m + b_m)‖ ^ 2 - ‖P_free (a_m - b_m)‖ ^ 2 = 4 * γ := by
        rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
        have hcross : ⟪P_free a_m, P_free b_m⟫ = γ := by rw [hP_symm, hP_idem]
        linarith
      have hγ_ge : ρ ≤ γ := by
        rw [hb_neg, hΔμ_neg, ← sub_eq_add_neg] at htrial
        linarith
      have hγ_pos : 0 < γ := lt_of_lt_of_le hρ_pos hγ_ge
      obtain ⟨ha_sq, hb_sq, hdetP, hdetU⟩ := orth_proj_gram_ineq F.V_free (F.aField_orth_bField E_m H_m)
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
      have hktp_pos : 0 < F.kt_p := by
        have h := F.hktp_bound E_m
        by_contra h0
        have h0' : F.kt_p = 0 := le_antisymm (not_lt.mp h0) F.hktp_nonneg
        rw [h0', zero_pow two_ne_zero, zero_mul] at h
        exact absurd h (not_le.mpr ha_pos)
      have hktm_pos : 0 < F.kt_m := by
        have h := F.hktm_bound H_m
        by_contra h0
        have h0' : F.kt_m = 0 := le_antisymm (not_lt.mp h0) F.hktm_nonneg
        rw [h0', zero_pow two_ne_zero, zero_mul] at h
        exact absurd h (not_le.mpr hb_pos)
      obtain ⟨hκs, hEc_nn⟩ := hΔκ_split E_m
      obtain ⟨hμs, hHc_nn⟩ := hΔμ_split H_m
      have hκ_low : ‖a_m‖ ^ 2 / F.kt_p ^ 2 ≤ ⟪E_m, F.Δκ_σ E_m⟫ := by
        have h : ‖a_m‖ ^ 2 ≤ F.kt_p ^ 2 * (⟪F.χ_p_body E_m, F.Δκ_ε (F.χ_p_body E_m)⟫ + ‖a_m‖ ^ 2) := F.hktp_bound E_m
        have hdiv : ‖a_m‖ ^ 2 / F.kt_p ^ 2 ≤ ⟪F.χ_p_body E_m, F.Δκ_ε (F.χ_p_body E_m)⟫ + ‖a_m‖ ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hktp_pos)).mpr (by linarith)
        linarith
      have hμ_low : ‖b_m‖ ^ 2 / F.kt_m ^ 2 ≤ ⟪H_m, F.Δμ_σ H_m⟫ := by
        have h : ‖b_m‖ ^ 2 ≤ F.kt_m ^ 2 * (⟪F.χ_m_body H_m, F.Δμ_ε (F.χ_m_body H_m)⟫ + ‖b_m‖ ^ 2) := F.hktm_bound H_m
        have hdiv : ‖b_m‖ ^ 2 / F.kt_m ^ 2 ≤ ⟪F.χ_m_body H_m, F.Δμ_ε (F.χ_m_body H_m)⟫ + ‖b_m‖ ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hktm_pos)).mpr (by linarith)
        linarith
      have hP_exp : ‖P_free (a_m + b_m)‖ ^ 2 = ‖P_free a_m‖ ^ 2 + ‖P_free b_m‖ ^ 2 + 2 * γ := by
        rw [map_add, norm_add_sq_real]
        have hcross : ⟪P_free a_m, P_free b_m⟫ = γ := by rw [hP_symm, hP_idem]
        linarith
      have hstray_nn : 0 ≤ F.ε₀ * ‖φ_m‖ ^ 2 + F.μ₀ * ‖ψ_m‖ ^ 2 := by
        have h1 : 0 ≤ F.ε₀ * ‖φ_m‖ ^ 2 := mul_nonneg F.hε₀_pos.le (sq_nonneg _)
        have h2 : 0 ≤ F.μ₀ * ‖ψ_m‖ ^ 2 := mul_nonneg F.hμ₀_pos.le (sq_nonneg _)
        linarith
      have hQ_ineq : (‖P_free a_m‖ ^ 2 + ‖a_m - P_free a_m‖ ^ 2) / F.kt_p ^ 2 + 0 +
          (‖P_free b_m‖ ^ 2 + ‖b_m - P_free b_m‖ ^ 2) / F.kt_m ^ 2 + 0 -
          ‖P_free a_m‖ ^ 2 - ‖P_free b_m‖ ^ 2 - 2 * γ ≤ 2 * (1 - ρ) := by
        rw [← ha_sq, ← hb_sq]; linarith
      have hρ_le := (gram_amgm_ceiling_with_slack hktp_pos F.hktp_lt hktm_pos F.hktm_lt
        hρ_pos hγ_ge (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
        le_rfl le_rfl hdetP hdetU hQ_ineq).1
      rw [hρ_eq, div_le_iff₀ hden] at hρ_le
      exact hρ_le
  refine ⟨hbound1, ?_⟩
  -- Second part: monotonicity + ellipsoid shape ceiling
  intro κ_max μ_max N_e N_m u v hκ_ge hμ_ge hNe0 hNe1 hNm0 hNm1 hκ_up hμ_up
    ⟨φ_e, hφ_e⟩ ⟨ψ_m, hψ_m⟩
  -- Bound uᵀ Λ_ee u ≤ vol * ellipsoidPolarizabilityDensity κ_max ε₀ N_e using trial (φ_e, 0) at (u, 0)
  have hee_le : u ⬝ᵥ Λ_ee.mulVec u ≤ F.vol * ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e := by
    obtain ⟨hle, _⟩ := hvar (WithLp.toLp 2 u) 0
    have htrial := hle φ_e 0
    have hquad0 : u ⬝ᵥ Λ_ee.mulVec u + 2 * (u ⬝ᵥ Λ_em.mulVec 0) + (0 : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec 0 =
        u ⬝ᵥ Λ_ee.mulVec u := by simp
    change u ⬝ᵥ Λ_ee.mulVec u + 2 * (u ⬝ᵥ Λ_em.mulVec 0) + (0 : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec 0 ≤ _ at htrial
    rw [hquad0] at htrial
    simp only [FiniteBodySystem.reducedEnergy, map_zero, sub_self, inner_zero_left, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero] at htrial
    have hdrop : u ⬝ᵥ Λ_ee.mulVec u ≤
        ⟪F.ι_body (WithLp.toLp 2 u) - F.grad_body φ_e, F.Δκ_σ (F.ι_body (WithLp.toLp 2 u) - F.grad_body φ_e)⟫ +
          F.ε₀ * ‖φ_e‖ ^ 2 := by
      nlinarith [sq_nonneg ‖P_free (F.aField (F.ι_body (WithLp.toLp 2 u) - F.grad_body φ_e) + F.bField 0)‖]
    have hup := hκ_up (F.ι_body (WithLp.toLp 2 u) - F.grad_body φ_e)
    linarith
  -- Bound vᵀ Λ_mm v ≤ vol * ellipsoidPolarizabilityDensity μ_max μ₀ N_m using trial (0, ψ_m) at (0, v)
  have hmm_le : v ⬝ᵥ Λ_mm.mulVec v ≤ F.vol * ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m := by
    obtain ⟨hle, _⟩ := hvar 0 (WithLp.toLp 2 v)
    have htrial := hle 0 ψ_m
    have hquad0 : (0 : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec 0 + 2 * ((0 : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec v) +
        v ⬝ᵥ Λ_mm.mulVec v = v ⬝ᵥ Λ_mm.mulVec v := by simp
    change (0 : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec 0 + 2 * ((0 : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec v) +
        v ⬝ᵥ Λ_mm.mulVec v ≤ _ at htrial
    rw [hquad0] at htrial
    simp only [FiniteBodySystem.reducedEnergy, map_zero, sub_self, inner_zero_left, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add] at htrial
    have hdrop : v ⬝ᵥ Λ_mm.mulVec v ≤
        ⟪F.ι_body (WithLp.toLp 2 v) - F.grad_body ψ_m, F.Δμ_σ (F.ι_body (WithLp.toLp 2 v) - F.grad_body ψ_m)⟫ +
          F.μ₀ * ‖ψ_m‖ ^ 2 := by
      nlinarith [sq_nonneg ‖P_free (F.aField 0 + F.bField (F.ι_body (WithLp.toLp 2 v) - F.grad_body ψ_m))‖]
    have hup := hμ_up (F.ι_body (WithLp.toLp 2 v) - F.grad_body ψ_m)
    linarith
  have hee_nn : 0 ≤ u ⬝ᵥ Λ_ee.mulVec u := by
    have h := hΛ_psd.dotProduct_mulVec_nonneg (Sum.elim u 0)
    simpa [Matrix.fromBlocks_mulVec, sum_elim_dotProduct, star_trivial] using h
  have hmm_nn : 0 ≤ v ⬝ᵥ Λ_mm.mulVec v := by
    have h := hΛ_psd.dotProduct_mulVec_nonneg (Sum.elim 0 v)
    simpa [Matrix.fromBlocks_mulVec, sum_elim_dotProduct, star_trivial] using h
  have hpe_nn : 0 ≤ ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e := by
    unfold ellipsoidPolarizabilityDensity
    have hden : 0 < 1 + N_e * (κ_max / F.ε₀ - 1) := by
      have : 0 ≤ κ_max / F.ε₀ - 1 := by rw [sub_nonneg, one_le_div F.hε₀_pos]; exact hκ_ge
      nlinarith
    exact div_nonneg (by linarith) hden.le
  have hprod : (u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v) ≤
      F.vol ^ 2 * (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
        ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) := by
    have h1 := mul_le_mul hee_le hmm_le hmm_nn (mul_nonneg F.hvol_pos.le hpe_nn)
    linarith [show (F.vol * ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e) *
        (F.vol * ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) =
      F.vol ^ 2 * (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
        ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) by ring]
  have hsqrt : Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v)) ≤
      F.vol * Real.sqrt (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
        ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) := by
    calc Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v))
        ≤ Real.sqrt (F.vol ^ 2 * (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
            ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m)) := Real.sqrt_le_sqrt hprod
      _ = F.vol * Real.sqrt (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
            ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq F.hvol_pos.le]
  rw [div_le_iff₀ F.hvol_pos]
  have h1 := hbound1 u v
  have hk_nn := kMEStar_nonneg F.hktp_nonneg F.hktp_lt F.hktm_nonneg F.hktm_lt
  have h2 := mul_le_mul_of_nonneg_left hsqrt hk_nn
  linarith

end FiniteBody

end MultiferroicCeiling
