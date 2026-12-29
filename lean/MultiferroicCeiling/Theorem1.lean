-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import MultiferroicCeiling.Lemma0
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 1 (Universal 3D ME Ceiling, Limiting Sharpness, Passive No-Go) & Proposition 3.1

Proves:
- Exact properties of `kMEStar(k_p, k_m)` (Theorem 1(a) algebraic properties).
- Reduced 6-port effective electromagnetic susceptibility `K_eff` for any `MEContinuumSystem`
  satisfying BOTH lines of `eq:schur_proj` (completing Master Lemma 0(b)).
- Theorem 1(a): Universal multiplicative and ratio ceiling `k_ME^{eff} ≤ k_ME^*(k_p, k_m) ≤ k_p k_m`.
- Theorem 1(b): Sharp supremum via decoupled uniaxial 3D rank-1 parallel-strain laminates at
  unique geometric-mean stiffness matching `t^*(k_p, k_m)`.
- Theorem 1(c): Passive-phase energy-conversion no-go corollary (`FoM_ME`).
- Proposition 3.1 (`prop:strict`): Strict inequality `k_ME^{eff} < k_ME^*(k_p, k_m)` at finite
  contrast whenever `k_p k_m > 0`, via the gradient cross-product null-Lagrangian obstruction.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix

/-! ## Section 1: Pure Algebra of `kMEStar` and the Gram / AM-GM Projection Core -/

lemma kMEStar_denom_pos {kp km : ℝ} (hkp0 : 0 ≤ kp) (hkp1 : kp < 1)
    (hkm0 : 0 ≤ km) (hkm1 : km < 1) :
    1 < 1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) := by
  have h1 : 0 < 1 - kp ^ 2 := by nlinarith
  have h2 : 0 < 1 - km ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) := Real.sqrt_pos.mpr (mul_pos h1 h2)
  linarith

lemma kMEStar_nonneg {kp km : ℝ} (hkp0 : 0 ≤ kp) (hkp1 : kp < 1)
    (hkm0 : 0 ≤ km) (hkm1 : km < 1) : 0 ≤ kMEStar kp km := by
  unfold kMEStar
  have hd : 0 < 1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) :=
    by linarith [kMEStar_denom_pos hkp0 hkp1 hkm0 hkm1]
  exact div_nonneg (mul_nonneg hkp0 hkm0) hd.le

lemma kMEStar_le_mul {kp km : ℝ} (hkp0 : 0 ≤ kp) (hkp1 : kp < 1)
    (hkm0 : 0 ≤ km) (hkm1 : km < 1) : kMEStar kp km ≤ kp * km := by
  unfold kMEStar
  have hd : 1 < 1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) :=
    kMEStar_denom_pos hkp0 hkp1 hkm0 hkm1
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hkp0 hkm0]

lemma kMEStar_lt_mul {kp km : ℝ} (hkp0 : 0 < kp) (hkp1 : kp < 1)
    (hkm0 : 0 < km) (hkm1 : km < 1) : kMEStar kp km < kp * km := by
  unfold kMEStar
  have hd : 1 < 1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) :=
    kMEStar_denom_pos hkp0.le hkp1 hkm0.le hkm1
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hkp0 hkm0]

lemma kMEStar_le_min {kp km : ℝ} (hkp0 : 0 ≤ kp) (hkp1 : kp < 1)
    (hkm0 : 0 ≤ km) (hkm1 : km < 1) : kMEStar kp km ≤ min kp km := by
  have hmul := kMEStar_le_mul hkp0 hkp1 hkm0 hkm1
  refine le_min ?_ ?_
  · exact le_trans hmul (by nlinarith)
  · exact le_trans hmul (by nlinarith)

lemma kMEStar_lt_min {kp km : ℝ} (hkp0 : 0 < kp) (hkp1 : kp < 1)
    (hkm0 : 0 < km) (hkm1 : km < 1) : kMEStar kp km < min kp km := by
  have hmul := kMEStar_lt_mul hkp0 hkp1 hkm0 hkm1
  refine lt_min ?_ ?_
  · exact lt_of_lt_of_le hmul (by nlinarith)
  · exact lt_of_lt_of_le hmul (by nlinarith)

lemma kMEStar_strictMono_left {kp₁ kp₂ km : ℝ}
    (h1 : 0 < kp₁) (h12 : kp₁ < kp₂) (h2 : kp₂ < 1) (hkm0 : 0 < km) (hkm1 : km < 1) :
    kMEStar kp₁ km < kMEStar kp₂ km := by
  unfold kMEStar
  have hd1 : 0 < 1 + Real.sqrt ((1 - kp₁ ^ 2) * (1 - km ^ 2)) :=
    by linarith [kMEStar_denom_pos h1.le (lt_trans h12 h2) hkm0.le hkm1]
  have hd2 : 0 < 1 + Real.sqrt ((1 - kp₂ ^ 2) * (1 - km ^ 2)) :=
    by linarith [kMEStar_denom_pos (lt_trans h1 h12).le h2 hkm0.le hkm1]
  have hsq_lt : Real.sqrt ((1 - kp₂ ^ 2) * (1 - km ^ 2)) <
      Real.sqrt ((1 - kp₁ ^ 2) * (1 - km ^ 2)) := by
    have hkp2_pos : 0 < 1 - kp₂ ^ 2 := by nlinarith
    have hkm2 : 0 < 1 - km ^ 2 := by nlinarith
    have hkp2 : kp₁ ^ 2 < kp₂ ^ 2 := by nlinarith
    exact Real.sqrt_lt_sqrt (mul_nonneg hkp2_pos.le hkm2.le) (by nlinarith)
  have hnum_lt : kp₁ * km < kp₂ * km := mul_lt_mul_of_pos_right h12 hkm0
  rw [div_lt_div_iff₀ hd1 hd2]
  have h1' : (kp₁ * km) * (1 + Real.sqrt ((1 - kp₂ ^ 2) * (1 - km ^ 2))) <
      (kp₁ * km) * (1 + Real.sqrt ((1 - kp₁ ^ 2) * (1 - km ^ 2))) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos h1 hkm0)
  have h2' : (kp₁ * km) * (1 + Real.sqrt ((1 - kp₁ ^ 2) * (1 - km ^ 2))) <
      (kp₂ * km) * (1 + Real.sqrt ((1 - kp₁ ^ 2) * (1 - km ^ 2))) :=
    mul_lt_mul_of_pos_right hnum_lt hd1
  linarith

lemma kMEStar_strictMono_right {kp km₁ km₂ : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (h1 : 0 < km₁) (h12 : km₁ < km₂) (h2 : km₂ < 1) :
    kMEStar kp km₁ < kMEStar kp km₂ := by
  have hcomm : ∀ a b, kMEStar a b = kMEStar b a := fun a b => by
    unfold kMEStar; rw [mul_comm a b, mul_comm (1 - a ^ 2) (1 - b ^ 2)]
  rw [hcomm kp km₁, hcomm kp km₂]
  exact kMEStar_strictMono_left h1 h12 h2 hkp0 hkp1

/-- Core AM-GM + 2x2 Gram inequality (Theorem 1 Step 4) with explicit slack `E_comp, H_comp ≥ 0`:
proves both `ρ ≤ kMEStar kp km` AND that equality `ρ = kMEStar kp km` forces
`E_comp = 0`, `H_comp = 0`, and `γ = ρ` (used directly in Proposition 3.1). -/
theorem gram_amgm_ceiling_with_slack {kp km ρ γ p₁ p₂ u₁ u₂ E_comp H_comp : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hρ : 0 < ρ) (hγ : ρ ≤ γ)
    (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hu1 : 0 ≤ u₁) (hu2 : 0 ≤ u₂)
    (hEc : 0 ≤ E_comp) (hHc : 0 ≤ H_comp)
    (hdetP : γ ^ 2 ≤ p₁ * p₂) (hdetU : γ ^ 2 ≤ u₁ * u₂)
    (hQ : (p₁ + u₁) / kp ^ 2 + E_comp + (p₂ + u₂) / km ^ 2 + H_comp - p₁ - p₂ - 2 * γ ≤
      2 * (1 - ρ)) :
    ρ ≤ kMEStar kp km ∧
      (ρ = kMEStar kp km → E_comp = 0 ∧ H_comp = 0 ∧ γ = ρ) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le hρ hγ
  have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
  have h1km : 0 < 1 - km ^ 2 := by nlinarith
  have hkp2 : 0 < kp ^ 2 := sq_pos_of_pos hkp0
  have hkm2 : 0 < km ^ 2 := sq_pos_of_pos hkm0
  -- AM-GM on (p₁, p₂) with weights (1/kp² - 1) and (1/km² - 1)
  have hamgm_p : 2 * Real.sqrt (p₁ * p₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km)) ≤
      p₁ * (1 / kp ^ 2 - 1) + p₂ * (1 / km ^ 2 - 1) := by
    have ha : 0 ≤ p₁ * (1 / kp ^ 2 - 1) := mul_nonneg hp1 (by rw [sub_nonneg, le_div_iff₀ hkp2]; nlinarith)
    have hb : 0 ≤ p₂ * (1 / km ^ 2 - 1) := mul_nonneg hp2 (by rw [sub_nonneg, le_div_iff₀ hkm2]; nlinarith)
    have hsq : 0 ≤ (Real.sqrt (p₁ * (1 / kp ^ 2 - 1)) - Real.sqrt (p₂ * (1 / km ^ 2 - 1))) ^ 2 :=
      sq_nonneg _
    have hexp : (Real.sqrt (p₁ * (1 / kp ^ 2 - 1)) - Real.sqrt (p₂ * (1 / km ^ 2 - 1))) ^ 2 =
        p₁ * (1 / kp ^ 2 - 1) + p₂ * (1 / km ^ 2 - 1) -
          2 * Real.sqrt (p₁ * (1 / kp ^ 2 - 1) * (p₂ * (1 / km ^ 2 - 1))) := by
      rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]; ring
    have hprod : p₁ * (1 / kp ^ 2 - 1) * (p₂ * (1 / km ^ 2 - 1)) =
        (p₁ * p₂) * (((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km) ^ 2) := by
      field_simp [hkp0.ne', hkm0.ne']
    have hsqrt_eq : Real.sqrt (p₁ * (1 / kp ^ 2 - 1) * (p₂ * (1 / km ^ 2 - 1))) =
        Real.sqrt (p₁ * p₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km)) := by
      rw [hprod, Real.sqrt_mul (mul_nonneg hp1 hp2), Real.sqrt_div (mul_nonneg h1kp.le h1km.le),
        Real.sqrt_sq (mul_pos hkp0 hkm0).le]
    have hmul_assoc : 2 * Real.sqrt (p₁ * p₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km)) =
        2 * (Real.sqrt (p₁ * p₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km))) := by ring
    linarith
  -- AM-GM on (u₁, u₂) with weights 1/kp² and 1/km²
  have hamgm_u : 2 * Real.sqrt (u₁ * u₂) / (kp * km) ≤ u₁ / kp ^ 2 + u₂ / km ^ 2 := by
    have ha : 0 ≤ u₁ / kp ^ 2 := div_nonneg hu1 hkp2.le
    have hb : 0 ≤ u₂ / km ^ 2 := div_nonneg hu2 hkm2.le
    have hsq : 0 ≤ (Real.sqrt (u₁ / kp ^ 2) - Real.sqrt (u₂ / km ^ 2)) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (u₁ / kp ^ 2) - Real.sqrt (u₂ / km ^ 2)) ^ 2 =
        u₁ / kp ^ 2 + u₂ / km ^ 2 - 2 * Real.sqrt ((u₁ / kp ^ 2) * (u₂ / km ^ 2)) := by
      rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]; ring
    have hprod : (u₁ / kp ^ 2) * (u₂ / km ^ 2) = (u₁ * u₂) / (kp * km) ^ 2 := by
      field_simp [hkp0.ne', hkm0.ne']
    have hsqrt_eq : Real.sqrt ((u₁ / kp ^ 2) * (u₂ / km ^ 2)) =
        Real.sqrt (u₁ * u₂) / (kp * km) := by
      rw [hprod, Real.sqrt_div (mul_nonneg hu1 hu2), Real.sqrt_sq (mul_pos hkp0 hkm0).le]
    have hmul_div : 2 * (Real.sqrt (u₁ * u₂) / (kp * km)) = 2 * Real.sqrt (u₁ * u₂) / (kp * km) := by ring
    linarith
  have hγ_p : γ ≤ Real.sqrt (p₁ * p₂) := by
    rw [← Real.sqrt_sq hγ_pos.le]; exact Real.sqrt_le_sqrt hdetP
  have hγ_u : γ ≤ Real.sqrt (u₁ * u₂) := by
    rw [← Real.sqrt_sq hγ_pos.le]; exact Real.sqrt_le_sqrt hdetU
  -- Combine into the key inequality
  set C : ℝ := (1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))) / (kp * km) - 1
  have hC_pos : 0 < C := by
    have hd := kMEStar_denom_pos hkp0.le hkp1 hkm0.le hkm1
    have hmul_lt : kp * km < 1 := by nlinarith
    have : 1 < (1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))) / (kp * km) := by
      rw [one_lt_div (mul_pos hkp0 hkm0)]; linarith
    linarith
  have hrewrite : (p₁ + u₁) / kp ^ 2 + (p₂ + u₂) / km ^ 2 - p₁ - p₂ =
      (p₁ * (1 / kp ^ 2 - 1) + p₂ * (1 / km ^ 2 - 1)) + (u₁ / kp ^ 2 + u₂ / km ^ 2) := by
    field_simp [hkp0.ne', hkm0.ne']; ring
  have hstep1 : 2 * γ * C ≤
      (p₁ + u₁) / kp ^ 2 + (p₂ + u₂) / km ^ 2 - p₁ - p₂ - 2 * γ := by
    have hrad_nonneg : 0 ≤ Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km) := by positivity
    have h1 : 2 * γ * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km)) ≤
        2 * Real.sqrt (p₁ * p₂) * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km)) := by
      nlinarith
    have h2 : 2 * γ / (kp * km) ≤ 2 * Real.sqrt (u₁ * u₂) / (kp * km) := by
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hkp0 hkm0).le
    have hsum_id : 2 * γ * C =
        2 * γ * (Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) / (kp * km)) +
          2 * γ / (kp * km) - 2 * γ := by
      simp only [C]; ring
    linarith
  have hmaster : 2 * γ * C + E_comp + H_comp ≤ 2 * (1 - ρ) := by linarith
  have hγC_ge : 2 * ρ * C ≤ 2 * γ * C := by
    have := mul_le_mul_of_nonneg_right hγ hC_pos.le; linarith
  have hmaster_ρ : 2 * ρ * C ≤ 2 * (1 - ρ) := by linarith
  have hC1 : C + 1 = (1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2))) / (kp * km) := by
    simp only [C]; ring
  have hkstar_eq : 1 / (C + 1) = kMEStar kp km := by
    rw [hC1, one_div_div]; rfl
  have hρ_le : ρ ≤ kMEStar kp km := by
    rw [← hkstar_eq, le_div_iff₀ (by linarith)]
    linarith
  refine ⟨hρ_le, ?_⟩
  intro hρ_eq
  have hρ_C : ρ * (C + 1) = 1 := by
    rw [hρ_eq, ← hkstar_eq, div_mul_cancel₀ _ (by linarith)]
  have h2ρC : 2 * ρ * C = 2 * (1 - ρ) := by linarith
  have hγC_le : 2 * γ * C ≤ 2 * ρ * C := by linarith
  have hγ_le : γ ≤ ρ := by
    by_contra hlt; push Not at hlt
    have := mul_lt_mul_of_pos_right hlt hC_pos; linarith
  have hγ_eq : γ = ρ := le_antisymm hγ_le hγ
  have hEc_eq : E_comp = 0 := by linarith
  have hHc_eq : H_comp = 0 := by linarith
  exact ⟨hEc_eq, hHc_eq, hγ_eq⟩

/-- Orthogonal projection Gram determinant inequalities (`p₁ p₂ ≥ γ²`, `u₁ u₂ ≥ γ²`) from
Cauchy-Schwarz on `P` and `I - P` whenever `a ⊥ b` (Theorem 1 Step 3). -/
lemma orth_proj_gram_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (V : Submodule ℝ H) [CompleteSpace V] {a b : H}
    (hab : ⟪a, b⟫ = 0) :
    let P := V.starProjection
    let p₁ := ‖P a‖ ^ 2
    let p₂ := ‖P b‖ ^ 2
    let u₁ := ‖a - P a‖ ^ 2
    let u₂ := ‖b - P b‖ ^ 2
    let γ := ⟪a, P b⟫
    ‖a‖ ^ 2 = p₁ + u₁ ∧ ‖b‖ ^ 2 = p₂ + u₂ ∧ γ ^ 2 ≤ p₁ * p₂ ∧ γ ^ 2 ≤ u₁ * u₂ := by
  intro P p₁ p₂ u₁ u₂ γ
  have hPa_orth : ⟪P a, a - P a⟫ = 0 := by
    rw [real_inner_comm]
    exact V.starProjection_inner_eq_zero a (P a) (V.starProjection_apply_mem a)
  have hPb_orth : ⟪P b, b - P b⟫ = 0 := by
    rw [real_inner_comm]
    exact V.starProjection_inner_eq_zero b (P b) (V.starProjection_apply_mem b)
  have hPa_Pb : ⟪a, P b⟫ = ⟪P a, P b⟫ := by
    have h0 : ⟪a - P a, P b⟫ = 0 := V.starProjection_inner_eq_zero a (P b) (V.starProjection_apply_mem b)
    rw [inner_sub_left] at h0; linarith
  have hQa_Qb : ⟪a - P a, b - P b⟫ = -γ := by
    have h1 : ⟪a - P a, P b⟫ = 0 := V.starProjection_inner_eq_zero a (P b) (V.starProjection_apply_mem b)
    have h2 : ⟪P a, b - P b⟫ = 0 := by
      rw [real_inner_comm]
      exact V.starProjection_inner_eq_zero b (P a) (V.starProjection_apply_mem a)
    have h3 : ⟪P a, b⟫ = ⟪P a, P b⟫ := by rw [inner_sub_right] at h2; linarith
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hab, h3, ← hPa_Pb]
    have : ⟪P a, P b⟫ = γ := hPa_Pb.symm
    linarith
  have ha_sq : ‖a‖ ^ 2 = p₁ + u₁ := by
    have ha_split : a = P a + (a - P a) := by abel
    conv_lhs => rw [ha_split]
    rw [norm_add_sq_real, hPa_orth, mul_zero, add_zero]
  have hb_sq : ‖b‖ ^ 2 = p₂ + u₂ := by
    have hb_split : b = P b + (b - P b) := by abel
    conv_lhs => rw [hb_split]
    rw [norm_add_sq_real, hPb_orth, mul_zero, add_zero]
  have hdetP : γ ^ 2 ≤ p₁ * p₂ := by
    have hcs := abs_real_inner_le_norm (P a) (P b)
    rw [← hPa_Pb] at hcs
    have hsq : |γ| ^ 2 ≤ (‖P a‖ * ‖P b‖) ^ 2 := by
      nlinarith [abs_nonneg γ, mul_nonneg (norm_nonneg (P a)) (norm_nonneg (P b))]
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hdetU : γ ^ 2 ≤ u₁ * u₂ := by
    have hcs := abs_real_inner_le_norm (a - P a) (b - P b)
    rw [hQa_Qb, abs_neg] at hcs
    have hsq : |γ| ^ 2 ≤ (‖a - P a‖ * ‖b - P b‖) ^ 2 := by
      nlinarith [abs_nonneg γ, mul_nonneg (norm_nonneg (a - P a)) (norm_nonneg (b - P b))]
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  exact ⟨ha_sq, hb_sq, hdetP, hdetU⟩

/-! ## Section 2: Effective 6x6 Susceptibility Tensor for `MEContinuumSystem` (Completing Lemma 0(b)) -/

section EffectiveTensor

variable {H_mech H_EM : Type*}
  [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
  [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]

/-- Total 3-field Hilbert space `H_mech ⊕ (H_EM ⊕ H_EM)` for the reduced 6-port dual energy. -/
abbrev State3 (H_mech H_EM : Type*) := HProd H_mech (HProd H_EM H_EM)

/-- Bounded symmetric uniformly coercive operator `M_3` on `State3 H_mech H_EM`
whose quadratic form `⟪x, M_3 x⟫` is `dualEnergy3 S σ E H`. -/
noncomputable def MEContinuumSystem.M3Op (S : MEContinuumSystem H_mech H_EM) :
    State3 H_mech H_EM →L[ℝ] State3 H_mech H_EM :=
  let projσ : State3 H_mech H_EM →L[ℝ] H_mech :=
    LinearMap.mkContinuous
      { toFun := fun x => x.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]; change ‖x.fst‖ ≤ ‖x‖
        have h := hprod_norm_sq x
        nlinarith [norm_nonneg x, norm_nonneg x.fst, sq_nonneg ‖x.snd‖])
  let projE : State3 H_mech H_EM →L[ℝ] H_EM :=
    LinearMap.mkContinuous
      { toFun := fun x => x.snd.fst
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]; change ‖x.snd.fst‖ ≤ ‖x‖
        have h1 := hprod_norm_sq x
        have h2 := hprod_norm_sq x.snd
        nlinarith [norm_nonneg x, norm_nonneg x.snd.fst, sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.snd‖])
  let projH : State3 H_mech H_EM →L[ℝ] H_EM :=
    LinearMap.mkContinuous
      { toFun := fun x => x.snd.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]; change ‖x.snd.snd‖ ≤ ‖x‖
        have h1 := hprod_norm_sq x
        have h2 := hprod_norm_sq x.snd
        nlinarith [norm_nonneg x, norm_nonneg x.snd.snd, sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.fst‖])
  let Mσ : State3 H_mech H_EM →L[ℝ] H_mech :=
    S.sOp.comp projσ + (S.sOp.comp S.e_adj).comp projE + (S.sOp.comp S.q_adj).comp projH
  let ME : State3 H_mech H_EM →L[ℝ] H_EM :=
    (S.e.comp S.sOp).comp projσ + S.κ_σ.comp projE
  let MH : State3 H_mech H_EM →L[ℝ] H_EM :=
    (S.q.comp S.sOp).comp projσ + S.μ_σ.comp projH
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (Mσ x, WithLp.toLp 2 (ME x, MH x))
      map_add' := fun _ _ => hprod_ext (map_add _ _ _) (hprod_ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ => hprod_ext (map_smul _ _ _) (hprod_ext (map_smul _ _ _) (map_smul _ _ _)) }
    (‖Mσ‖ + ‖ME‖ + ‖MH‖) (fun x => by
      have h1 : ‖Mσ x‖ ≤ ‖Mσ‖ * ‖x‖ := Mσ.le_opNorm x
      have h2 : ‖ME x‖ ≤ ‖ME‖ * ‖x‖ := ME.le_opNorm x
      have h3 : ‖MH x‖ ≤ ‖MH‖ * ‖x‖ := MH.le_opNorm x
      have hsq : ‖WithLp.toLp 2 (Mσ x, WithLp.toLp 2 (ME x, MH x))‖ ^ 2 ≤
          ((‖Mσ‖ + ‖ME‖ + ‖MH‖) * ‖x‖) ^ 2 := by
        rw [hprod_norm_sq]
        change ‖Mσ x‖ ^ 2 + ‖WithLp.toLp 2 (ME x, MH x)‖ ^ 2 ≤ _
        rw [hprod_norm_sq]
        change ‖Mσ x‖ ^ 2 + (‖ME x‖ ^ 2 + ‖MH x‖ ^ 2) ≤ _
        have hm1 : ‖Mσ x‖ ^ 2 ≤ (‖Mσ‖ * ‖x‖) ^ 2 := by nlinarith [norm_nonneg (Mσ x), norm_nonneg Mσ, norm_nonneg x]
        have hm2 : ‖ME x‖ ^ 2 ≤ (‖ME‖ * ‖x‖) ^ 2 := by nlinarith [norm_nonneg (ME x), norm_nonneg ME, norm_nonneg x]
        have hm3 : ‖MH x‖ ^ 2 ≤ (‖MH‖ * ‖x‖) ^ 2 := by nlinarith [norm_nonneg (MH x), norm_nonneg MH, norm_nonneg x]
        have hcross : 0 ≤ 2 * (‖Mσ‖ * ‖ME‖ + ‖Mσ‖ * ‖MH‖ + ‖ME‖ * ‖MH‖) * ‖x‖ ^ 2 := by positivity
        nlinarith
      change ‖WithLp.toLp 2 (Mσ x, WithLp.toLp 2 (ME x, MH x))‖ ≤ (‖Mσ‖ + ‖ME‖ + ‖MH‖) * ‖x‖
      have hR : 0 ≤ (‖Mσ‖ + ‖ME‖ + ‖MH‖) * ‖x‖ := by positivity
      nlinarith [norm_nonneg (WithLp.toLp 2 (Mσ x, WithLp.toLp 2 (ME x, MH x)))])

lemma MEContinuumSystem.M3Op_symm (S : MEContinuumSystem H_mech H_EM)
    (x y : State3 H_mech H_EM) : ⟪S.M3Op x, y⟫ = ⟪x, S.M3Op y⟫ := by
  have hsOp_symm : ∀ a b : H_mech, ⟪S.sOp a, b⟫ = ⟪a, S.sOp b⟫ := fun a b => by
    change ⟪S.s_half (S.s_half a), b⟫ = ⟪a, S.s_half (S.s_half b)⟫
    rw [S.hs_symm, S.hs_symm]
  have hκσ_symm : ∀ a b : H_EM, ⟪S.κ_σ a, b⟫ = ⟪a, S.κ_σ b⟫ := fun a b => by
    change ⟪S.κ_ε a + S.e (S.sOp (S.e_adj a)), b⟫ = ⟪a, S.κ_ε b + S.e (S.sOp (S.e_adj b))⟫
    rw [inner_add_left, inner_add_right, S.hκε_symm, S.he_adj, hsOp_symm,
      real_inner_comm _ (S.e_adj a), ← S.he_adj, real_inner_comm a]
  have hμσ_symm : ∀ a b : H_EM, ⟪S.μ_σ a, b⟫ = ⟪a, S.μ_σ b⟫ := fun a b => by
    change ⟪S.μ_ε a + S.q (S.sOp (S.q_adj a)), b⟫ = ⟪a, S.μ_ε b + S.q (S.sOp (S.q_adj b))⟫
    rw [inner_add_left, inner_add_right, S.hμε_symm, S.hq_adj, hsOp_symm,
      real_inner_comm _ (S.q_adj a), ← S.hq_adj, real_inner_comm a]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪S.sOp x.fst + S.sOp (S.e_adj x.snd.fst) + S.sOp (S.q_adj x.snd.snd), y.fst⟫ +
      (⟪S.e (S.sOp x.fst) + S.κ_σ x.snd.fst, y.snd.fst⟫ +
        ⟪S.q (S.sOp x.fst) + S.μ_σ x.snd.snd, y.snd.snd⟫) =
    ⟪x.fst, S.sOp y.fst + S.sOp (S.e_adj y.snd.fst) + S.sOp (S.q_adj y.snd.snd)⟫ +
      (⟪x.snd.fst, S.e (S.sOp y.fst) + S.κ_σ y.snd.fst⟫ +
        ⟪x.snd.snd, S.q (S.sOp y.fst) + S.μ_σ y.snd.snd⟫)
  simp only [inner_add_left, inner_add_right, hsOp_symm, hκσ_symm, hμσ_symm]
  have he1 : ⟪S.e_adj x.snd.fst, S.sOp y.fst⟫ = ⟪x.snd.fst, S.e (S.sOp y.fst)⟫ := by
    rw [real_inner_comm, ← S.he_adj, real_inner_comm]
  have hq1 : ⟪S.q_adj x.snd.snd, S.sOp y.fst⟫ = ⟪x.snd.snd, S.q (S.sOp y.fst)⟫ := by
    rw [real_inner_comm, ← S.hq_adj, real_inner_comm]
  have he2 : ⟪S.e (S.sOp x.fst), y.snd.fst⟫ = ⟪x.fst, S.sOp (S.e_adj y.snd.fst)⟫ := by
    rw [S.he_adj, hsOp_symm]
  have hq2 : ⟪S.q (S.sOp x.fst), y.snd.snd⟫ = ⟪x.fst, S.sOp (S.q_adj y.snd.snd)⟫ := by
    rw [S.hq_adj, hsOp_symm]
  linarith

lemma MEContinuumSystem.M3Op_quad (S : MEContinuumSystem H_mech H_EM)
    (σ : H_mech) (E H : H_EM) :
    let x : State3 H_mech H_EM := WithLp.toLp 2 (σ, WithLp.toLp 2 (E, H))
    ⟪S.M3Op x, x⟫ = S.dualEnergy3 σ E H := by
  intro x
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪S.sOp σ + S.sOp (S.e_adj E) + S.sOp (S.q_adj H), σ⟫ +
      (⟪S.e (S.sOp σ) + S.κ_σ E, E⟫ + ⟪S.q (S.sOp σ) + S.μ_σ H, H⟫) =
    ⟪σ, S.sOp σ⟫ + 2 * ⟪σ, S.sOp (S.e_adj E) + S.sOp (S.q_adj H)⟫ +
      ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫
  have hsOp_symm : ∀ a b : H_mech, ⟪S.sOp a, b⟫ = ⟪a, S.sOp b⟫ := fun a b => by
    change ⟪S.s_half (S.s_half a), b⟫ = ⟪a, S.s_half (S.s_half b)⟫
    rw [S.hs_symm, S.hs_symm]
  simp only [inner_add_left, inner_add_right]
  have h1 : ⟪S.sOp σ, σ⟫ = ⟪σ, S.sOp σ⟫ := real_inner_comm _ _
  have h2 : ⟪S.sOp (S.e_adj E), σ⟫ = ⟪σ, S.sOp (S.e_adj E)⟫ := real_inner_comm _ _
  have h3 : ⟪S.sOp (S.q_adj H), σ⟫ = ⟪σ, S.sOp (S.q_adj H)⟫ := real_inner_comm _ _
  have h4 : ⟪S.e (S.sOp σ), E⟫ = ⟪σ, S.sOp (S.e_adj E)⟫ := by rw [S.he_adj, hsOp_symm]
  have h5 : ⟪S.q (S.sOp σ), H⟫ = ⟪σ, S.sOp (S.q_adj H)⟫ := by rw [S.hq_adj, hsOp_symm]
  have h6 : ⟪S.κ_σ E, E⟫ = ⟪E, S.κ_σ E⟫ := real_inner_comm _ _
  have h7 : ⟪S.μ_σ H, H⟫ = ⟪H, S.μ_σ H⟫ := real_inner_comm _ _
  linarith

/-- Uniform coercivity of the 3-field dual energy operator `M3Op` on `State3 H_mech H_EM`. -/
lemma MEContinuumSystem.M3Op_coercive (S : MEContinuumSystem H_mech H_EM) :
    ∃ c_M > 0, ∀ x : State3 H_mech H_EM, c_M * ‖x‖ ^ 2 ≤ ⟪S.M3Op x, x⟫ := by
  -- From completing the square:
  -- dualEnergy3 σ E H = ‖s_half σ + a(E) + b(H)‖² + ⟪E, κ_ε E⟫ + ⟪H, μ_ε H⟫!
  have hquad_pos : ∀ (σ : H_mech) (E H : H_EM),
      S.dualEnergy3 σ E H =
        ‖S.s_half σ + S.aField E + S.bField H‖ ^ 2 + ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ := by
    intro σ E H
    change ⟪σ, S.s_half (S.s_half σ)⟫ +
        2 * ⟪σ, S.s_half (S.s_half (S.e_adj E)) + S.s_half (S.s_half (S.q_adj H))⟫ +
        ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ = _
    have h1 : ⟪σ, S.s_half (S.s_half σ)⟫ = ‖S.s_half σ‖ ^ 2 := by
      rw [← S.hs_symm, real_inner_self_eq_norm_sq]
    have h2 : ⟪σ, S.s_half (S.s_half (S.e_adj E)) + S.s_half (S.s_half (S.q_adj H))⟫ =
        ⟪S.s_half σ, S.s_half (S.e_adj E) + S.s_half (S.q_adj H)⟫ := by
      rw [inner_add_right, inner_add_right, ← S.hs_symm σ (S.s_half (S.e_adj E)),
        ← S.hs_symm σ (S.s_half (S.q_adj H))]
    have hab : ⟪S.s_half (S.e_adj E), S.s_half (S.q_adj H)⟫ = 0 := S.aField_orth_bField E H
    have hκ : ⟪E, S.κ_σ E⟫ = ⟪E, S.κ_ε E⟫ + ‖S.s_half (S.e_adj E)‖ ^ 2 := by
      change ⟪E, S.κ_ε E + S.e (S.s_half (S.s_half (S.e_adj E)))⟫ = _
      rw [inner_add_right, real_inner_comm (S.e _) E, S.he_adj, S.hs_symm, real_inner_self_eq_norm_sq]
    have hμ : ⟪H, S.μ_σ H⟫ = ⟪H, S.μ_ε H⟫ + ‖S.s_half (S.q_adj H)‖ ^ 2 := by
      change ⟪H, S.μ_ε H + S.q (S.s_half (S.s_half (S.q_adj H)))⟫ = _
      rw [inner_add_right, real_inner_comm (S.q _) H, S.hq_adj, S.hs_symm, real_inner_self_eq_norm_sq]
    have hnorm : ‖S.s_half σ + S.aField E + S.bField H‖ ^ 2 =
        ‖S.s_half σ‖ ^ 2 + ‖S.s_half (S.e_adj E)‖ ^ 2 + ‖S.s_half (S.q_adj H)‖ ^ 2 +
          2 * ⟪S.s_half σ, S.s_half (S.e_adj E) + S.s_half (S.q_adj H)⟫ := by
      change ‖S.s_half σ + S.s_half (S.e_adj E) + S.s_half (S.q_adj H)‖ ^ 2 = _
      rw [add_assoc, norm_add_sq_real, norm_add_sq_real, hab, mul_zero, add_zero]; ring
    linarith
  -- Choose θ ∈ (0, 1/2) small enough that (1 - 2θ) (κ_min/2, μ_min/2) absorbs θ ‖a(E) + b(H)‖²
  set Ma : ℝ := ‖S.s_half.toContinuousLinearMap.comp S.e_adj‖ ^ 2 + 1
  set Mb : ℝ := ‖S.s_half.toContinuousLinearMap.comp S.q_adj‖ ^ 2 + 1
  have hMa : 0 < Ma := by positivity
  have hMb : 0 < Mb := by positivity
  set θ : ℝ := min (1 / 2) (min (S.κ_min / (4 * Ma)) (S.μ_min / (4 * Mb)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (lt_min (div_pos S.hκ_pos (by linarith)) (div_pos S.hμ_pos (by linarith)))
  have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_κ : 4 * θ * Ma ≤ S.κ_min := by
    have h : θ ≤ S.κ_min / (4 * Ma) :=
      le_trans (min_le_right (1 / 2 : ℝ) _) (min_le_left (S.κ_min / (4 * Ma)) (S.μ_min / (4 * Mb)))
    rw [le_div_iff₀ (by linarith)] at h; linarith
  have hθ_μ : 4 * θ * Mb ≤ S.μ_min := by
    have h : θ ≤ S.μ_min / (4 * Mb) :=
      le_trans (min_le_right (1 / 2 : ℝ) _) (min_le_right (S.κ_min / (4 * Ma)) (S.μ_min / (4 * Mb)))
    rw [le_div_iff₀ (by linarith)] at h; linarith
  set c_M : ℝ := min (θ * S.s_min ^ 2) (min (S.κ_min / 2) (S.μ_min / 2))
  have hcM_pos : 0 < c_M :=
    lt_min (mul_pos hθ_pos (sq_pos_of_pos S.hs_pos)) (lt_min (by linarith [S.hκ_pos]) (by linarith [S.hμ_pos]))
  refine ⟨c_M, hcM_pos, fun x => ?_⟩
  set σ := x.fst
  set E := x.snd.fst
  set H := x.snd.snd
  have hx_eq : x = WithLp.toLp 2 (σ, WithLp.toLp 2 (E, H)) := hprod_ext rfl (hprod_ext rfl rfl)
  have hquad : ⟪S.M3Op x, x⟫ =
      ‖S.s_half σ + (S.aField E + S.bField H)‖ ^ 2 + ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ := by
    rw [hx_eq, S.M3Op_quad σ E H, hquad_pos σ E H, add_assoc (S.s_half σ)]
  -- Young's inequality: ‖u + v‖² ≥ (1/2) ‖u‖² - ‖v‖² ≥ θ ‖u‖² - 2θ ‖v‖² (since θ ≤ 1/2)
  have hyoung : θ * ‖S.s_half σ‖ ^ 2 - 2 * θ * ‖S.aField E + S.bField H‖ ^ 2 ≤
      ‖S.s_half σ + (S.aField E + S.bField H)‖ ^ 2 := by
    have htri : ‖S.s_half σ‖ ≤ ‖S.s_half σ + (S.aField E + S.bField H)‖ + ‖S.aField E + S.bField H‖ := by
      simpa using norm_sub_le (S.s_half σ + (S.aField E + S.bField H)) (S.aField E + S.bField H)
    have hsq : ‖S.s_half σ‖ ^ 2 ≤
        2 * ‖S.s_half σ + (S.aField E + S.bField H)‖ ^ 2 + 2 * ‖S.aField E + S.bField H‖ ^ 2 := by
      have h1 : ‖S.s_half σ‖ ^ 2 ≤ (‖S.s_half σ + (S.aField E + S.bField H)‖ + ‖S.aField E + S.bField H‖) ^ 2 := by
        nlinarith [norm_nonneg (S.s_half σ), norm_nonneg (S.s_half σ + (S.aField E + S.bField H)),
          norm_nonneg (S.aField E + S.bField H)]
      nlinarith [sq_nonneg (‖S.s_half σ + (S.aField E + S.bField H)‖ - ‖S.aField E + S.bField H‖)]
    nlinarith [sq_nonneg ‖S.s_half σ + (S.aField E + S.bField H)‖]
  have hab_sq : ‖S.aField E + S.bField H‖ ^ 2 = ‖S.aField E‖ ^ 2 + ‖S.bField H‖ ^ 2 := by
    rw [norm_add_sq_real, S.aField_orth_bField E H, mul_zero, add_zero]
  have ha_le : ‖S.aField E‖ ^ 2 ≤ Ma * ‖E‖ ^ 2 := by
    have h : ‖S.aField E‖ ≤ ‖S.s_half.toContinuousLinearMap.comp S.e_adj‖ * ‖E‖ :=
      (S.s_half.toContinuousLinearMap.comp S.e_adj).le_opNorm E
    have hsq : ‖S.aField E‖ ^ 2 ≤ ‖S.s_half.toContinuousLinearMap.comp S.e_adj‖ ^ 2 * ‖E‖ ^ 2 := by
      have : ‖S.aField E‖ ^ 2 ≤ (‖S.s_half.toContinuousLinearMap.comp S.e_adj‖ * ‖E‖) ^ 2 := by
        nlinarith [norm_nonneg (S.aField E), norm_nonneg (S.s_half.toContinuousLinearMap.comp S.e_adj), norm_nonneg E]
      linarith [mul_pow ‖S.s_half.toContinuousLinearMap.comp S.e_adj‖ ‖E‖ 2]
    nlinarith [sq_nonneg ‖E‖]
  have hb_le : ‖S.bField H‖ ^ 2 ≤ Mb * ‖H‖ ^ 2 := by
    have h : ‖S.bField H‖ ≤ ‖S.s_half.toContinuousLinearMap.comp S.q_adj‖ * ‖H‖ :=
      (S.s_half.toContinuousLinearMap.comp S.q_adj).le_opNorm H
    have hsq : ‖S.bField H‖ ^ 2 ≤ ‖S.s_half.toContinuousLinearMap.comp S.q_adj‖ ^ 2 * ‖H‖ ^ 2 := by
      have : ‖S.bField H‖ ^ 2 ≤ (‖S.s_half.toContinuousLinearMap.comp S.q_adj‖ * ‖H‖) ^ 2 := by
        nlinarith [norm_nonneg (S.bField H), norm_nonneg (S.s_half.toContinuousLinearMap.comp S.q_adj), norm_nonneg H]
      linarith [mul_pow ‖S.s_half.toContinuousLinearMap.comp S.q_adj‖ ‖H‖ 2]
    nlinarith [sq_nonneg ‖H‖]
  have hs_low : S.s_min ^ 2 * ‖σ‖ ^ 2 ≤ ‖S.s_half σ‖ ^ 2 := by
    have hco := S.hs_coercive σ
    have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm (S.s_half σ) σ)
    have hle : S.s_min * ‖σ‖ ≤ ‖S.s_half σ‖ := by
      by_cases hσ0 : ‖σ‖ = 0
      · simp [hσ0, norm_nonneg]
      · have hpos : 0 < ‖σ‖ := lt_of_le_of_ne (norm_nonneg σ) (Ne.symm hσ0)
        nlinarith
    have hsq : (S.s_min * ‖σ‖) ^ 2 ≤ ‖S.s_half σ‖ ^ 2 := by
      nlinarith [mul_nonneg S.hs_pos.le (norm_nonneg σ), norm_nonneg (S.s_half σ)]
    linarith [mul_pow S.s_min ‖σ‖ 2]
  have hE_low : S.κ_min * ‖E‖ ^ 2 ≤ ⟪E, S.κ_ε E⟫ := by
    rw [real_inner_comm]; exact S.hκε_coercive E
  have hH_low : S.μ_min * ‖H‖ ^ 2 ≤ ⟪H, S.μ_ε H⟫ := by
    rw [real_inner_comm]; exact S.hμε_coercive H
  have hnorm_x : ‖x‖ ^ 2 = ‖σ‖ ^ 2 + ‖E‖ ^ 2 + ‖H‖ ^ 2 := by
    rw [hprod_norm_sq x, hprod_norm_sq x.snd]; ring
  have hc1 : c_M ≤ θ * S.s_min ^ 2 := min_le_left _ _
  have hc2 : c_M ≤ S.κ_min / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc3 : c_M ≤ S.μ_min / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [hquad, hnorm_x]
  nlinarith [sq_nonneg ‖σ‖, sq_nonneg ‖E‖, sq_nonneg ‖H‖]

/-- Closed fluctuation subspace `S_BC × G_EM × G_EM ⊆ State3 H_mech H_EM`. -/
noncomputable def MEContinuumSystem.fluctSubspace (S : MEContinuumSystem H_mech H_EM) :
    Submodule ℝ (State3 H_mech H_EM) where
  carrier := { x | x.fst ∈ S.S_BC ∧ x.snd.fst ∈ S.G_EM ∧ x.snd.snd ∈ S.G_EM }
  add_mem' := fun hx hy => ⟨S.S_BC.add_mem hx.1 hy.1, S.G_EM.add_mem hx.2.1 hy.2.1, S.G_EM.add_mem hx.2.2 hy.2.2⟩
  zero_mem' := ⟨S.S_BC.zero_mem, S.G_EM.zero_mem, S.G_EM.zero_mem⟩
  smul_mem' := fun r _ hx => ⟨S.S_BC.smul_mem r hx.1, S.G_EM.smul_mem r hx.2.1, S.G_EM.smul_mem r hx.2.2⟩

lemma MEContinuumSystem.fluctSubspace_isClosed (S : MEContinuumSystem H_mech H_EM) :
    IsClosed (S.fluctSubspace : Set (State3 H_mech H_EM)) := by
  have hS : IsClosed (S.S_BC : Set H_mech) := S.E_BC.isClosed_orthogonal
  have hc1 : Continuous (fun x : State3 H_mech H_EM => x.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hc2 : Continuous (fun x : State3 H_mech H_EM => x.snd.fst) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))
  have hc3 : Continuous (fun x : State3 H_mech H_EM => x.snd.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))
  exact (hS.preimage hc1).inter ((S.hG_closed.preimage hc2).inter (S.hG_closed.preimage hc3))

/-- Constant electromagnetic excitation embedding `(Ebar, Hbar) ↦ (0, ι_EM Ebar, ι_EM Hbar)` into `State3`. -/
def MEContinuumSystem.embedEM (S : MEContinuumSystem H_mech H_EM)
    (Ebar Hbar : EuclideanSpace ℝ (Fin 3)) : State3 H_mech H_EM :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (S.ι_EM Ebar, S.ι_EM Hbar))

/-- Unique 3-field dual minimizer `(σ*, E*, H*)` for prescribed macroscopic `(Ebar, Hbar)`. -/
lemma MEContinuumSystem.existsUnique_minimizer (S : MEContinuumSystem H_mech H_EM)
    (Ebar Hbar : EuclideanSpace ℝ (Fin 3)) :
    ∃! w : S.fluctSubspace,
      ∀ v : S.fluctSubspace, ⟪S.M3Op (S.embedEM Ebar Hbar + (w : State3 H_mech H_EM)), (v : State3 H_mech H_EM)⟫ = 0 := by
  obtain ⟨c_M, hcM_pos, hcoerc⟩ := S.M3Op_coercive
  exact quadratic_min_unique S.M3Op c_M hcM_pos S.M3Op_symm hcoerc S.fluctSubspace
    S.fluctSubspace_isClosed (S.embedEM Ebar Hbar)

/-- Reduced 6x6 effective electromagnetic susceptibility `K_eff = fromBlocks κ_eff α_eff α_effᵀ μ_eff`
attaining BOTH lines of `eq:schur_proj` (Master Lemma 0(b)). -/
theorem lem0_b_effective_tensor (S : MEContinuumSystem H_mech H_EM) :
    letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
    letI : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
    let P_BC := S.V_BC.starProjection
    let Q_BC := S.W_BC.starProjection
    ∃ (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ),
      let K_eff : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks κ_eff α_eff α_effᵀ μ_eff
      K_eff.PosDef ∧ κ_eff.PosDef ∧ μ_eff.PosDef ∧
      (∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
        let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
        (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
          quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 ∧
          quad ≤ ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2) ∧
        (∃ (σ : H_mech) (E H : H_EM),
          σ ∈ S.S_BC ∧ E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
          S.dualEnergy3 σ E H = quad ∧
          ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 = quad ∧
          ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2 = quad ∧
          (∀ v : S.fluctSubspace,
            ⟪S.M3Op (WithLp.toLp 2 (σ, WithLp.toLp 2 (E, H))), (v : State3 H_mech H_EM)⟫ = 0))) := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  let : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
  intro P_BC Q_BC
  obtain ⟨c_M, hcM_pos, hcoerc⟩ := S.M3Op_coercive
  let w_opt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → S.fluctSubspace :=
    fun Ebar Hbar => Classical.choose (S.existsUnique_minimizer Ebar Hbar)
  have hw_EL : ∀ Ebar Hbar (v : S.fluctSubspace),
      ⟪S.M3Op (S.embedEM Ebar Hbar + (w_opt Ebar Hbar : State3 H_mech H_EM)), (v : State3 H_mech H_EM)⟫ = 0 :=
    fun Ebar Hbar => (Classical.choose_spec (S.existsUnique_minimizer Ebar Hbar)).1
  have hw_uniq : ∀ Ebar Hbar (w : S.fluctSubspace),
      (∀ v : S.fluctSubspace, ⟪S.M3Op (S.embedEM Ebar Hbar + (w : State3 H_mech H_EM)), (v : State3 H_mech H_EM)⟫ = 0) →
      w = w_opt Ebar Hbar :=
    fun Ebar Hbar w hw => (Classical.choose_spec (S.existsUnique_minimizer Ebar Hbar)).2 w hw
  let x_opt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → State3 H_mech H_EM :=
    fun Ebar Hbar => S.embedEM Ebar Hbar + (w_opt Ebar Hbar : State3 H_mech H_EM)
  -- Linearity of w_opt and x_opt
  have hE_add : ∀ E₁ E₂ H₁ H₂, S.embedEM (E₁ + E₂) (H₁ + H₂) = S.embedEM E₁ H₁ + S.embedEM E₂ H₂ := by
    intro E₁ E₂ H₁ H₂
    exact hprod_ext (by simp [MEContinuumSystem.embedEM])
      (hprod_ext (by simp [MEContinuumSystem.embedEM, map_add]) (by simp [MEContinuumSystem.embedEM, map_add]))
  have hE_smul : ∀ (r : ℝ) E₁ H₁, S.embedEM (r • E₁) (r • H₁) = r • S.embedEM E₁ H₁ := by
    intro r E₁ H₁
    exact hprod_ext (by simp [MEContinuumSystem.embedEM])
      (hprod_ext (by simp [MEContinuumSystem.embedEM, map_smul]) (by simp [MEContinuumSystem.embedEM, map_smul]))
  have hw_add : ∀ E₁ E₂ H₁ H₂, w_opt (E₁ + E₂) (H₁ + H₂) = w_opt E₁ H₁ + w_opt E₂ H₂ := by
    intro E₁ E₂ H₁ H₂
    symm; apply hw_uniq; intro v
    have hsplit : S.embedEM (E₁ + E₂) (H₁ + H₂) + ((w_opt E₁ H₁ + w_opt E₂ H₂ : S.fluctSubspace) : State3 H_mech H_EM) =
        x_opt E₁ H₁ + x_opt E₂ H₂ := by
      simp only [x_opt, hE_add, Submodule.coe_add]; abel
    rw [hsplit, map_add, inner_add_left, hw_EL E₁ H₁ v, hw_EL E₂ H₂ v, add_zero]
  have hw_smul : ∀ (r : ℝ) E₁ H₁, w_opt (r • E₁) (r • H₁) = r • w_opt E₁ H₁ := by
    intro r E₁ H₁
    symm; apply hw_uniq; intro v
    have hsplit : S.embedEM (r • E₁) (r • H₁) + ((r • w_opt E₁ H₁ : S.fluctSubspace) : State3 H_mech H_EM) =
        r • x_opt E₁ H₁ := by
      simp only [x_opt, hE_smul, Submodule.coe_smul, smul_add]
    rw [hsplit, map_smul, inner_smul_left, hw_EL E₁ H₁ v, mul_zero]
  have hx_add : ∀ E₁ E₂ H₁ H₂, x_opt (E₁ + E₂) (H₁ + H₂) = x_opt E₁ H₁ + x_opt E₂ H₂ := by
    intro E₁ E₂ H₁ H₂; simp only [x_opt, hE_add, hw_add, Submodule.coe_add]; abel
  have hx_smul : ∀ (r : ℝ) E₁ H₁, x_opt (r • E₁) (r • H₁) = r • x_opt E₁ H₁ := by
    intro r E₁ H₁; simp only [x_opt, hE_smul, hw_smul, Submodule.coe_smul, smul_add]
  have hx_zero : x_opt 0 0 = 0 := by have := hx_smul 0 0 0; simpa using this
  -- Standard basis of EuclideanSpace ℝ (Fin 3)
  let e3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  have he3_apply : ∀ (i j : Fin 3), e3 i j = if j = i then 1 else 0 := by
    intro i j
    change Pi.single (M := fun _ : Fin 3 => ℝ) i (1 : ℝ) j = if j = i then 1 else 0
    simp [Pi.single_apply]
  have hexpand3 : ∀ u : EuclideanSpace ℝ (Fin 3), u = ∑ i : Fin 3, u i • e3 i := by
    intro u; ext j
    have hsum : (∑ i : Fin 3, u i • e3 i) j = ∑ i : Fin 3, (u i • e3 i) j := by
      have h := congrFun (map_sum (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (fun i => u i • e3 i) Finset.univ) j
      simp [Finset.sum_apply] at h ⊢
    rw [hsum]; simp [he3_apply]
  have hsmulE : ∀ (r : ℝ) u, x_opt (r • u) 0 = r • x_opt u 0 := fun r u => by
    simpa using hx_smul r u 0
  have hsmulH : ∀ (r : ℝ) u, x_opt 0 (r • u) = r • x_opt 0 u := fun r u => by
    simpa using hx_smul r 0 u
  have hx_lin : ∀ Ebar Hbar,
      x_opt Ebar Hbar =
        (∑ i : Fin 3, Ebar i • x_opt (e3 i) 0) + (∑ j : Fin 3, Hbar j • x_opt 0 (e3 j)) := by
    intro Ebar Hbar
    have h1 : x_opt Ebar Hbar = x_opt Ebar 0 + x_opt 0 Hbar := by
      have := hx_add Ebar 0 0 Hbar; simpa using this
    have hE_sum : x_opt Ebar 0 = ∑ i : Fin 3, Ebar i • x_opt (e3 i) 0 := by
      conv_lhs => rw [hexpand3 Ebar]
      induction (Finset.univ : Finset (Fin 3)) using Finset.cons_induction with
      | empty => simpa using hx_zero
      | cons a s ha ih =>
        have hstep := hx_add (Ebar a • e3 a) (∑ x ∈ s, Ebar x • e3 x) 0 0
        simp only [add_zero] at hstep
        simp only [Finset.sum_cons, hstep, hsmulE, ih]
    have hH_sum : x_opt 0 Hbar = ∑ j : Fin 3, Hbar j • x_opt 0 (e3 j) := by
      conv_lhs => rw [hexpand3 Hbar]
      induction (Finset.univ : Finset (Fin 3)) using Finset.cons_induction with
      | empty => simpa using hx_zero
      | cons a s ha ih =>
        have hstep := hx_add 0 0 (Hbar a • e3 a) (∑ x ∈ s, Hbar x • e3 x)
        simp only [add_zero] at hstep
        simp only [Finset.sum_cons, hstep, hsmulH, ih]
    rw [h1, hE_sum, hH_sum]
  let κ_eff : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ⟪S.M3Op (x_opt (e3 i) 0), x_opt (e3 j) 0⟫
  let α_eff : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ⟪S.M3Op (x_opt (e3 i) 0), x_opt 0 (e3 j)⟫
  let μ_eff : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ⟪S.M3Op (x_opt 0 (e3 i)), x_opt 0 (e3 j)⟫
  have hbilin_κ : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (v : Fin 3 → ℝ) = ⟪S.M3Op (x_opt u 0), x_opt v 0⟫ := by
    intro u v
    have hu := hx_lin u 0; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hu
    have hv := hx_lin v 0; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hv
    rw [hu, hv]; simp only [map_sum, map_smul, dotProduct, Matrix.mulVec, κ_eff, Matrix.of_apply, Finset.mul_sum]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hbilin_α : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (u : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v : Fin 3 → ℝ) = ⟪S.M3Op (x_opt u 0), x_opt 0 v⟫ := by
    intro u v
    have hu := hx_lin u 0; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hu
    have hv := hx_lin 0 v; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hv
    rw [hu, hv]; simp only [map_sum, map_smul, dotProduct, Matrix.mulVec, α_eff, Matrix.of_apply, Finset.mul_sum]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hbilin_μ : ∀ u v : EuclideanSpace ℝ (Fin 3),
      (u : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v : Fin 3 → ℝ) = ⟪S.M3Op (x_opt 0 u), x_opt 0 v⟫ := by
    intro u v
    have hu := hx_lin 0 u; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hu
    have hv := hx_lin 0 v; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hv
    rw [hu, hv]; simp only [map_sum, map_smul, dotProduct, Matrix.mulVec, μ_eff, Matrix.of_apply, Finset.mul_sum]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hquad_eq : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      ⟪S.M3Op (x_opt Ebar Hbar), x_opt Ebar Hbar⟫ =
        (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ) := by
    intro Ebar Hbar
    have hsplit : x_opt Ebar Hbar = x_opt Ebar 0 + x_opt 0 Hbar := by
      have := hx_add Ebar 0 0 Hbar; simpa using this
    rw [hsplit, map_add, inner_add_left,
      inner_add_right (S.M3Op (x_opt Ebar 0)) (x_opt Ebar 0) (x_opt 0 Hbar),
      inner_add_right (S.M3Op (x_opt 0 Hbar)) (x_opt Ebar 0) (x_opt 0 Hbar),
      hbilin_κ, hbilin_α, hbilin_μ]
    have hsym : ⟪S.M3Op (x_opt 0 Hbar), x_opt Ebar 0⟫ = ⟪S.M3Op (x_opt Ebar 0), x_opt 0 Hbar⟫ := by
      rw [S.M3Op_symm, real_inner_comm]
    linarith
  have hκ_symm : κ_eff.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, κ_eff, Matrix.of_apply]
    rw [S.M3Op_symm, real_inner_comm]
  have hμ_symm : μ_eff.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, μ_eff, Matrix.of_apply]
    rw [S.M3Op_symm, real_inner_comm]
  have hnorm_ge : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      ‖Ebar‖ ^ 2 + ‖Hbar‖ ^ 2 ≤ ‖x_opt Ebar Hbar‖ ^ 2 := by
    intro Ebar Hbar
    have h1 := hprod_norm_sq (x_opt Ebar Hbar)
    have h2 := hprod_norm_sq (x_opt Ebar Hbar).snd
    have hE_orth : ⟪S.ι_EM Ebar, (w_opt Ebar Hbar : State3 H_mech H_EM).snd.fst⟫ = 0 :=
      S.hG_orth_const Ebar _ (w_opt Ebar Hbar).2.2.1
    have hH_orth : ⟪S.ι_EM Hbar, (w_opt Ebar Hbar : State3 H_mech H_EM).snd.snd⟫ = 0 :=
      S.hG_orth_const Hbar _ (w_opt Ebar Hbar).2.2.2
    have hE_sq : ‖(x_opt Ebar Hbar).snd.fst‖ ^ 2 = ‖Ebar‖ ^ 2 + ‖(w_opt Ebar Hbar : State3 H_mech H_EM).snd.fst‖ ^ 2 := by
      change ‖S.ι_EM Ebar + (w_opt Ebar Hbar : State3 H_mech H_EM).snd.fst‖ ^ 2 = _
      rw [norm_add_sq_real, hE_orth, mul_zero, add_zero, ← real_inner_self_eq_norm_sq, S.hι_isom,
        real_inner_self_eq_norm_sq]
    have hH_sq : ‖(x_opt Ebar Hbar).snd.snd‖ ^ 2 = ‖Hbar‖ ^ 2 + ‖(w_opt Ebar Hbar : State3 H_mech H_EM).snd.snd‖ ^ 2 := by
      change ‖S.ι_EM Hbar + (w_opt Ebar Hbar : State3 H_mech H_EM).snd.snd‖ ^ 2 = _
      rw [norm_add_sq_real, hH_orth, mul_zero, add_zero, ← real_inner_self_eq_norm_sq, S.hι_isom,
        real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖(x_opt Ebar Hbar).fst‖,
      sq_nonneg ‖(w_opt Ebar Hbar : State3 H_mech H_EM).snd.fst‖,
      sq_nonneg ‖(w_opt Ebar Hbar : State3 H_mech H_EM).snd.snd‖]
  let K_eff : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks κ_eff α_eff α_effᵀ μ_eff
  have hK_pd : K_eff.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z hz => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hκT : κ_effᵀ = κ_eff := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hκ_symm
      have hμT : μ_effᵀ = μ_eff := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hμ_symm
      simp only [K_eff, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, hκT, hμT]
    · set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (z ∘ Sum.inl)
      set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (z ∘ Sum.inr)
      have hz_eq : z = Sum.elim (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) := by ext i; rcases i with i | i <;> rfl
      rw [hz_eq, star_trivial]
      have hblock : Sum.elim (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) ⬝ᵥ
          K_eff.mulVec (Sum.elim (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) =
          (u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u : Fin 3 → ℝ) +
            2 * ((u : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v : Fin 3 → ℝ)) +
            (v : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v : Fin 3 → ℝ) := by
        simp only [K_eff, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, dotProduct_add,
          Sum.elim_comp_inl, Sum.elim_comp_inr]
        have htr : (v : Fin 3 → ℝ) ⬝ᵥ α_effᵀ.mulVec (u : Fin 3 → ℝ) =
            (u : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v : Fin 3 → ℝ) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        linarith
      rw [hblock, ← hquad_eq u v]
      have huv_pos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        by_contra h0
        push Not at h0
        have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (sq_nonneg _)))
        have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg _)))
        apply hz
        rw [hz_eq, hu0, hv0]
        ext i; rcases i with i | i <;> rfl
      nlinarith [hcoerc (x_opt u v), hnorm_ge u v]
  have hκ_pd : κ_eff.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hκ_symm, fun u hu => ?_⟩
    rw [star_trivial]
    have h := hK_pd.dotProduct_mulVec_pos (x := Sum.elim u 0) (by
      intro h0; apply hu; ext i; exact congrFun h0 (Sum.inl i))
    simpa [K_eff, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, star_trivial] using h
  have hμ_pd : μ_eff.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hμ_symm, fun v hv => ?_⟩
    rw [star_trivial]
    have h := hK_pd.dotProduct_mulVec_pos (x := Sum.elim 0 v) (by
      intro h0; apply hv; ext i; exact congrFun h0 (Sum.inr i))
    simpa [K_eff, Matrix.fromBlocks_mulVec, sum_elim_dotProduct, star_trivial] using h
  refine ⟨κ_eff, α_eff, μ_eff, hK_pd, hκ_pd, hμ_pd, fun Ebar Hbar => ?_⟩
  intro quad
  have hquad_opt : quad = ⟪S.M3Op (x_opt Ebar Hbar), x_opt Ebar Hbar⟫ := (hquad_eq Ebar Hbar).symm
  constructor
  · intro E H hE hH
    obtain ⟨hge, ⟨σ_opt, hσ_opt, hσ_eq⟩, hprimal_eq⟩ := S.elastic_schur_pointwise E H
    -- Compare quad against dualEnergy3 σ_opt E H
    let w : S.fluctSubspace :=
      ⟨WithLp.toLp 2 (σ_opt, WithLp.toLp 2 (E - S.ι_EM Ebar, H - S.ι_EM Hbar)), ⟨hσ_opt, hE, hH⟩⟩
    have htot : S.embedEM Ebar Hbar + (w : State3 H_mech H_EM) =
        WithLp.toLp 2 (σ_opt, WithLp.toLp 2 (E, H)) :=
      hprod_ext (by simp [MEContinuumSystem.embedEM, w])
        (hprod_ext (by simp [MEContinuumSystem.embedEM, w]) (by simp [MEContinuumSystem.embedEM, w]))
    have hexp := quadratic_min_expansion S.M3Op S.M3Op_symm S.fluctSubspace (S.embedEM Ebar Hbar)
      (w_opt Ebar Hbar) w (hw_EL Ebar Hbar)
    have hdiff_psd : 0 ≤ ⟪S.M3Op ((w : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)),
        (w : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)⟫ := by
      nlinarith [hcoerc ((w : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)),
        sq_nonneg ‖(w : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)‖]
    have hle_dual : quad ≤ S.dualEnergy3 σ_opt E H := by
      rw [hquad_opt, ← S.M3Op_quad σ_opt E H, ← htot]
      linarith
    rw [hσ_eq] at hle_dual
    exact ⟨hle_dual, by rwa [← hprimal_eq]⟩
  · set σ_s : H_mech := (x_opt Ebar Hbar).fst
    set E_s : H_EM := (x_opt Ebar Hbar).snd.fst
    set H_s : H_EM := (x_opt Ebar Hbar).snd.snd
    have hσ_mem : σ_s ∈ S.S_BC := by
      change (0 : H_mech) + (w_opt Ebar Hbar : State3 H_mech H_EM).fst ∈ S.S_BC
      rw [zero_add]; exact (w_opt Ebar Hbar).2.1
    have hE_mem : E_s - S.ι_EM Ebar ∈ S.G_EM := by
      change (S.ι_EM Ebar + (w_opt Ebar Hbar : State3 H_mech H_EM).snd.fst) - S.ι_EM Ebar ∈ S.G_EM
      rw [add_sub_cancel_left]; exact (w_opt Ebar Hbar).2.2.1
    have hH_mem : H_s - S.ι_EM Hbar ∈ S.G_EM := by
      change (S.ι_EM Hbar + (w_opt Ebar Hbar : State3 H_mech H_EM).snd.snd) - S.ι_EM Hbar ∈ S.G_EM
      rw [add_sub_cancel_left]; exact (w_opt Ebar Hbar).2.2.2
    have hx_eq_triple : WithLp.toLp 2 (σ_s, WithLp.toLp 2 (E_s, H_s)) = x_opt Ebar Hbar :=
      hprod_ext rfl (hprod_ext rfl rfl)
    have hdual_eq : S.dualEnergy3 σ_s E_s H_s = quad := by
      rw [hquad_opt, ← S.M3Op_quad σ_s E_s H_s, hx_eq_triple]
    obtain ⟨hge_σ, ⟨σ_opt, hσ_opt, hσ_eq⟩, hprimal_eq⟩ := S.elastic_schur_pointwise E_s H_s
    have hge1 : ⟪E_s, S.κ_σ E_s⟫ + ⟪H_s, S.μ_σ H_s⟫ - ‖P_BC (S.aField E_s + S.bField H_s)‖ ^ 2 ≤ quad := by
      rw [← hdual_eq]; exact hge_σ σ_s hσ_mem
    let w' : S.fluctSubspace :=
      ⟨WithLp.toLp 2 (σ_opt, WithLp.toLp 2 (E_s - S.ι_EM Ebar, H_s - S.ι_EM Hbar)), ⟨hσ_opt, hE_mem, hH_mem⟩⟩
    have htot' : S.embedEM Ebar Hbar + (w' : State3 H_mech H_EM) =
        WithLp.toLp 2 (σ_opt, WithLp.toLp 2 (E_s, H_s)) :=
      hprod_ext (by simp [MEContinuumSystem.embedEM, w'])
        (hprod_ext (by simp [MEContinuumSystem.embedEM, w']) (by simp [MEContinuumSystem.embedEM, w']))
    have hexp' := quadratic_min_expansion S.M3Op S.M3Op_symm S.fluctSubspace (S.embedEM Ebar Hbar)
      (w_opt Ebar Hbar) w' (hw_EL Ebar Hbar)
    have hdiff_psd' : 0 ≤ ⟪S.M3Op ((w' : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)),
        (w' : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)⟫ := by
      nlinarith [hcoerc ((w' : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)),
        sq_nonneg ‖(w' : State3 H_mech H_EM) - (w_opt Ebar Hbar : State3 H_mech H_EM)‖]
    have hle1 : quad ≤ ⟪E_s, S.κ_σ E_s⟫ + ⟪H_s, S.μ_σ H_s⟫ - ‖P_BC (S.aField E_s + S.bField H_s)‖ ^ 2 := by
      rw [← hσ_eq, hquad_opt, ← S.M3Op_quad σ_opt E_s H_s, ← htot']; linarith
    have hJ_eq : ⟪E_s, S.κ_σ E_s⟫ + ⟪H_s, S.μ_σ H_s⟫ - ‖P_BC (S.aField E_s + S.bField H_s)‖ ^ 2 = quad :=
      le_antisymm hge1 hle1
    refine ⟨σ_s, E_s, H_s, hσ_mem, hE_mem, hH_mem, hdual_eq, hJ_eq, hprimal_eq.symm.trans hJ_eq, ?_⟩
    intro v
    rw [hx_eq_triple]
    exact hw_EL Ebar Hbar v

end EffectiveTensor

/-! ## Section 3: Theorem 1(a), Theorem 1(c), and Proposition 3.1 -/

section Theorem1AndProp31

variable {H_mech H_EM : Type*}
  [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
  [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]

/-- Splitting `⟪E, κ^σ E⟫` into active-phase (`χ_p_EM`) and complementary-phase (`I - χ_p_EM`) parts. -/
lemma MEContinuumSystem.κ_σ_phase_split (S : MEContinuumSystem H_mech H_EM) (E : H_EM) :
    ⟪E, S.κ_σ E⟫ =
      (⟪S.χ_p_EM E, S.κ_ε (S.χ_p_EM E)⟫ + ‖S.aField E‖ ^ 2) +
        ⟪E - S.χ_p_EM E, S.κ_ε (E - S.χ_p_EM E)⟫ ∧
    0 ≤ ⟪E - S.χ_p_EM E, S.κ_ε (E - S.χ_p_EM E)⟫ := by
  have horth : ⟪S.χ_p_EM E, S.κ_ε (E - S.χ_p_EM E)⟫ = 0 := by
    rw [S.hχpEM_symm, ← S.hκε_comm_p, map_sub, S.hχpEM_idem, sub_self, map_zero, inner_zero_right]
  have horth' : ⟪E - S.χ_p_EM E, S.κ_ε (S.χ_p_EM E)⟫ = 0 := by
    rw [real_inner_comm, S.hκε_symm]; exact horth
  have hE_split : E = S.χ_p_EM E + (E - S.χ_p_EM E) := by abel
  have hκε_split : ⟪E, S.κ_ε E⟫ = ⟪S.χ_p_EM E, S.κ_ε (S.χ_p_EM E)⟫ + ⟪E - S.χ_p_EM E, S.κ_ε (E - S.χ_p_EM E)⟫ := by
    conv_lhs => rw [hE_split]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add]
  have hκσ_eq : ⟪E, S.κ_σ E⟫ = ⟪E, S.κ_ε E⟫ + ‖S.aField E‖ ^ 2 := by
    change ⟪E, S.κ_ε E + S.e (S.s_half (S.s_half (S.e_adj E)))⟫ = _
    rw [inner_add_right, real_inner_comm (S.e _) E, S.he_adj, S.hs_symm, real_inner_self_eq_norm_sq]; rfl
  have hcomp_nonneg : 0 ≤ ⟪E - S.χ_p_EM E, S.κ_ε (E - S.χ_p_EM E)⟫ := by
    rw [real_inner_comm]; nlinarith [S.hκε_coercive (E - S.χ_p_EM E), S.hκ_pos, sq_nonneg ‖E - S.χ_p_EM E‖]
  exact ⟨by linarith, hcomp_nonneg⟩

lemma MEContinuumSystem.μ_σ_phase_split (S : MEContinuumSystem H_mech H_EM) (H : H_EM) :
    ⟪H, S.μ_σ H⟫ =
      (⟪S.χ_m_EM H, S.μ_ε (S.χ_m_EM H)⟫ + ‖S.bField H‖ ^ 2) +
        ⟪H - S.χ_m_EM H, S.μ_ε (H - S.χ_m_EM H)⟫ ∧
    0 ≤ ⟪H - S.χ_m_EM H, S.μ_ε (H - S.χ_m_EM H)⟫ := by
  have horth : ⟪S.χ_m_EM H, S.μ_ε (H - S.χ_m_EM H)⟫ = 0 := by
    rw [S.hχmEM_symm, ← S.hμε_comm_m, map_sub, S.hχmEM_idem, sub_self, map_zero, inner_zero_right]
  have horth' : ⟪H - S.χ_m_EM H, S.μ_ε (S.χ_m_EM H)⟫ = 0 := by
    rw [real_inner_comm, S.hμε_symm]; exact horth
  have hH_split : H = S.χ_m_EM H + (H - S.χ_m_EM H) := by abel
  have hμε_split : ⟪H, S.μ_ε H⟫ = ⟪S.χ_m_EM H, S.μ_ε (S.χ_m_EM H)⟫ + ⟪H - S.χ_m_EM H, S.μ_ε (H - S.χ_m_EM H)⟫ := by
    conv_lhs => rw [hH_split]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add]
  have hμσ_eq : ⟪H, S.μ_σ H⟫ = ⟪H, S.μ_ε H⟫ + ‖S.bField H‖ ^ 2 := by
    change ⟪H, S.μ_ε H + S.q (S.s_half (S.s_half (S.q_adj H)))⟫ = _
    rw [inner_add_right, real_inner_comm (S.q _) H, S.hq_adj, S.hs_symm, real_inner_self_eq_norm_sq]; rfl
  have hcomp_nonneg : 0 ≤ ⟪H - S.χ_m_EM H, S.μ_ε (H - S.χ_m_EM H)⟫ := by
    rw [real_inner_comm]; nlinarith [S.hμε_coercive (H - S.χ_m_EM H), S.hμ_pos, sq_nonneg ‖H - S.χ_m_EM H‖]
  exact ⟨by linarith, hcomp_nonneg⟩

omit [CompleteSpace H_mech] [CompleteSpace H_EM] in
private lemma state3_avg_eq (σ_m σ_p : H_mech) (E_m H_m : H_EM) :
    WithLp.toLp 2 ((1 / 2 : ℝ) • (σ_m + σ_p), WithLp.toLp 2 (E_m, (0 : H_EM))) =
      (1 / 2 : ℝ) • (WithLp.toLp 2 (σ_m, WithLp.toLp 2 (E_m, H_m)) +
        WithLp.toLp 2 (σ_p, WithLp.toLp 2 (E_m, -H_m))) := by
  apply hprod_ext
  · rfl
  · apply hprod_ext
    · change E_m = (1 / 2 : ℝ) • (E_m + E_m)
      rw [← two_smul ℝ E_m, smul_smul]; norm_num
    · change (0 : H_EM) = (1 / 2 : ℝ) • (H_m + -H_m)
      rw [add_neg_cancel, smul_zero]

private lemma crossProduct_eq_zero_parallel (a b : Fin 3 → ℝ) (hb : b ≠ 0)
    (hcross : crossProduct a b = 0) : ∃ c : ℝ, a = c • b := by
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [crossProduct] using congrFun hcross 0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [crossProduct] using congrFun hcross 1
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [crossProduct] using congrFun hcross 2
  have hb_ex : b 0 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hb; ext i; fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  rcases hb_ex with h0 | h1 | h2
  · refine ⟨a 0 / b 0, ?_⟩; ext i; fin_cases i
    · change a 0 = (a 0 / b 0) * b 0; field_simp [h0]
    · change a 1 = (a 0 / b 0) * b 1; field_simp [h0]; linarith
    · change a 2 = (a 0 / b 0) * b 2; field_simp [h0]; linarith
  · refine ⟨a 1 / b 1, ?_⟩; ext i; fin_cases i
    · change a 0 = (a 1 / b 1) * b 0; field_simp [h1]; linarith
    · change a 1 = (a 1 / b 1) * b 1; field_simp [h1]
    · change a 2 = (a 1 / b 1) * b 2; field_simp [h1]; linarith
  · refine ⟨a 2 / b 2, ?_⟩; ext i; fin_cases i
    · change a 0 = (a 2 / b 2) * b 0; field_simp [h2]; linarith
    · change a 1 = (a 2 / b 2) * b 1; field_simp [h2]; linarith
    · change a 2 = (a 2 / b 2) * b 2; field_simp [h2]

/-- Core normalized-port bound and null-Lagrangian strictness lemma for Theorem 1(a) and
Proposition 3.1. -/
private lemma thm1_norm_port (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hvar :
      letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
      let P_BC := S.V_BC.starProjection
      ∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
        let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
        (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
          quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2) ∧
        (∃ (σ : H_mech) (E H : H_EM),
          σ ∈ S.S_BC ∧ E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
          S.dualEnergy3 σ E H = quad ∧
          ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 = quad ∧
          (∀ v : S.fluctSubspace,
            ⟪S.M3Op (WithLp.toLp 2 (σ, WithLp.toLp 2 (E, H))), (v : State3 H_mech H_EM)⟫ = 0)))
    (u_hat v_hat : EuclideanSpace ℝ (Fin 3))
    (hu1 : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1)
    (hv1 : (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1)
    (hρ_pos : 0 < (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) :
    let ρ := (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)
    ρ ≤ kMEStar S.kp S.km ∧
    (ρ = kMEStar S.kp S.km → S.HasCrossNullLagrangian → False) := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  set P_BC := S.V_BC.starProjection
  intro ρ
  -- Get minimizer (σ_m, E_m, H_m) for (u_hat, -v_hat) attaining Q_- = 2(1 - ρ)
  obtain ⟨hQ_plus_le, _⟩ := hvar u_hat v_hat
  obtain ⟨_, σ_m, E_m, H_m, hσm_mem, hEm_mem, hHm_mem, hdual_m, hJm_eq, hEL_m⟩ := hvar u_hat (-v_hat)
  have hQm_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
      2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) +
      ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) =
      2 * (1 - ρ) := by
    change (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
      2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (-(v_hat : Fin 3 → ℝ))) +
      (-(v_hat : Fin 3 → ℝ)) ⬝ᵥ μ_eff.mulVec (-(v_hat : Fin 3 → ℝ)) = 2 * (1 - ρ)
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hu1, hv1]
    change 1 + 2 * (-ρ) + 1 = 2 * (1 - ρ); ring
  have hQp_val : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
      2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) +
      (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 2 * (1 + ρ) := by
    rw [hu1, hv1]; change 1 + 2 * ρ + 1 = 2 * (1 + ρ); ring
  rw [hQm_val] at hJm_eq hdual_m
  -- Sign-flip trial (E_m, -H_m) is admissible for (u_hat, +v_hat)
  have hnegHm_mem : (-H_m) - S.ι_EM v_hat ∈ S.G_EM := by
    have h1 : (-H_m) - S.ι_EM v_hat = -(H_m - S.ι_EM (-v_hat)) := by rw [map_neg]; abel
    rw [h1]; exact S.G_EM.neg_mem hHm_mem
  have htrial := hQ_plus_le E_m (-H_m) hEm_mem hnegHm_mem
  rw [hQp_val] at htrial
  set a_m := S.aField E_m
  set b_m := S.bField H_m
  set γ := ⟪a_m, P_BC b_m⟫
  have hb_neg : S.bField (-H_m) = -b_m := by simp only [MEContinuumSystem.bField, map_neg]; rfl
  have hμ_neg : ⟪-H_m, S.μ_σ (-H_m)⟫ = ⟪H_m, S.μ_σ H_m⟫ := by simp
  have hP_symm : ∀ x y : H_mech, ⟪P_BC x, y⟫ = ⟪x, P_BC y⟫ := fun x y => by
    have hx : ⟪x - P_BC x, P_BC y⟫ = 0 := S.V_BC.starProjection_inner_eq_zero x _ (S.V_BC.starProjection_apply_mem y)
    have hy : ⟪P_BC x, y - P_BC y⟫ = 0 := by
      rw [real_inner_comm]
      exact S.V_BC.starProjection_inner_eq_zero y _ (S.V_BC.starProjection_apply_mem x)
    rw [inner_sub_left] at hx; rw [inner_sub_right] at hy; linarith
  have hP_idem : ∀ x : H_mech, P_BC (P_BC x) = P_BC x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (S.V_BC.starProjection_apply_mem x)
  have hP_diff : ‖P_BC (a_m + b_m)‖ ^ 2 - ‖P_BC (a_m - b_m)‖ ^ 2 = 4 * γ := by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
    have hcross : ⟪P_BC a_m, P_BC b_m⟫ = γ := by rw [hP_symm, hP_idem]
    linarith
  have hγ_ge : ρ ≤ γ := by
    rw [hb_neg, hμ_neg, ← sub_eq_add_neg] at htrial
    linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le hρ_pos hγ_ge
  -- Orthogonal projection Gram inequalities
  obtain ⟨ha_sq, hb_sq, hdetP, hdetU⟩ := orth_proj_gram_ineq S.V_BC (S.aField_orth_bField E_m H_m)
  have ha_pos : 0 < ‖a_m‖ ^ 2 := by
    by_contra h0
    have ha0 : a_m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hγ0 : γ = 0 := by simp [γ, ha0]
    linarith
  have hb_pos : 0 < ‖b_m‖ ^ 2 := by
    by_contra h0
    have hb0 : b_m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hγ0 : γ = 0 := by simp [γ, hb0]
    linarith
  have hkp_pos : 0 < S.kp := by
    have h := S.hkp_bound E_m
    by_contra h0
    have hkp0 : S.kp = 0 := le_antisymm (not_lt.mp h0) S.hkp_nonneg
    rw [hkp0, zero_pow two_ne_zero, zero_mul] at h
    exact absurd h (not_le.mpr ha_pos)
  have hkm_pos : 0 < S.km := by
    have h := S.hkm_bound H_m
    by_contra h0
    have hkm0 : S.km = 0 := le_antisymm (not_lt.mp h0) S.hkm_nonneg
    rw [hkm0, zero_pow two_ne_zero, zero_mul] at h
    exact absurd h (not_le.mpr hb_pos)
  obtain ⟨hκ_split, hEc_nonneg⟩ := S.κ_σ_phase_split E_m
  obtain ⟨hμ_split, hHc_nonneg⟩ := S.μ_σ_phase_split H_m
  set E_comp := ⟪E_m - S.χ_p_EM E_m, S.κ_ε (E_m - S.χ_p_EM E_m)⟫
  set H_comp := ⟪H_m - S.χ_m_EM H_m, S.μ_ε (H_m - S.χ_m_EM H_m)⟫
  have hκ_low : ‖a_m‖ ^ 2 / S.kp ^ 2 + E_comp ≤ ⟪E_m, S.κ_σ E_m⟫ := by
    have h : ‖a_m‖ ^ 2 ≤ S.kp ^ 2 * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖a_m‖ ^ 2) := S.hkp_bound E_m
    have hdiv : ‖a_m‖ ^ 2 / S.kp ^ 2 ≤ ⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖a_m‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hkp_pos)).mpr (by linarith)
    linarith
  have hμ_low : ‖b_m‖ ^ 2 / S.km ^ 2 + H_comp ≤ ⟪H_m, S.μ_σ H_m⟫ := by
    have h : ‖b_m‖ ^ 2 ≤ S.km ^ 2 * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖b_m‖ ^ 2) := S.hkm_bound H_m
    have hdiv : ‖b_m‖ ^ 2 / S.km ^ 2 ≤ ⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖b_m‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hkm_pos)).mpr (by linarith)
    linarith
  have hP_exp : ‖P_BC (a_m + b_m)‖ ^ 2 = ‖P_BC a_m‖ ^ 2 + ‖P_BC b_m‖ ^ 2 + 2 * γ := by
    rw [map_add, norm_add_sq_real]
    have hcross : ⟪P_BC a_m, P_BC b_m⟫ = γ := by rw [hP_symm, hP_idem]
    linarith
  have hQ_ineq : (‖P_BC a_m‖ ^ 2 + ‖a_m - P_BC a_m‖ ^ 2) / S.kp ^ 2 + E_comp +
      (‖P_BC b_m‖ ^ 2 + ‖b_m - P_BC b_m‖ ^ 2) / S.km ^ 2 + H_comp -
      ‖P_BC a_m‖ ^ 2 - ‖P_BC b_m‖ ^ 2 - 2 * γ ≤ 2 * (1 - ρ) := by
    rw [← ha_sq, ← hb_sq]; linarith
  obtain ⟨hρ_le, hρ_eq_imp⟩ := gram_amgm_ceiling_with_slack hkp_pos S.hkp_lt hkm_pos S.hkm_lt
    hρ_pos hγ_ge (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    hEc_nonneg hHc_nonneg hdetP hdetU hQ_ineq
  refine ⟨hρ_le, ?_⟩
  intro hρ_eq hnull
  obtain ⟨hEc0, hHc0, hγ_eq⟩ := hρ_eq_imp hρ_eq
  have hEm_supp : S.χ_p_EM E_m = E_m := by
    have hco := S.hκε_coercive (E_m - S.χ_p_EM E_m)
    rw [real_inner_comm] at hco
    have hnorm0 : ‖E_m - S.χ_p_EM E_m‖ = 0 := by
      have hsq0 : ‖E_m - S.χ_p_EM E_m‖ ^ 2 ≤ 0 := by nlinarith [S.hκ_pos]
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hHm_supp : S.χ_m_EM H_m = H_m := by
    have hco := S.hμε_coercive (H_m - S.χ_m_EM H_m)
    rw [real_inner_comm] at hco
    have hnorm0 : ‖H_m - S.χ_m_EM H_m‖ = 0 := by
      have hsq0 : ‖H_m - S.χ_m_EM H_m‖ ^ 2 ≤ 0 := by nlinarith [S.hμ_pos]
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hcross0 : crossProduct (u_hat : Fin 3 → ℝ) ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) = 0 :=
    hnull u_hat (-v_hat) E_m H_m hEm_mem hHm_mem hEm_supp hHm_supp
  obtain ⟨_, hσp_ex, _⟩ := S.elastic_schur_pointwise E_m (-H_m)
  rcases hσp_ex with ⟨σ_p, hσp_mem, hσp_eq⟩
  have hQp_attained : S.dualEnergy3 σ_p E_m (-H_m) = 2 * (1 + ρ) := by
    rw [hσp_eq, hb_neg, hμ_neg, ← sub_eq_add_neg]; linarith
  have hEL_p : ∀ v : S.fluctSubspace,
      ⟪S.M3Op (WithLp.toLp 2 (σ_p, WithLp.toLp 2 (E_m, -H_m))), (v : State3 H_mech H_EM)⟫ = 0 := by
    intro v
    have hmin_ge : ∀ t : ℝ, 2 * (1 + ρ) ≤
        ⟪S.M3Op (WithLp.toLp 2 (σ_p, WithLp.toLp 2 (E_m, -H_m)) + t • (v : State3 H_mech H_EM)),
          WithLp.toLp 2 (σ_p, WithLp.toLp 2 (E_m, -H_m)) + t • (v : State3 H_mech H_EM)⟫ := by
      intro t
      set σt := σ_p + t • (v : State3 H_mech H_EM).fst
      set Et := E_m + t • (v : State3 H_mech H_EM).snd.fst
      set Ht := -H_m + t • (v : State3 H_mech H_EM).snd.snd
      have htot : WithLp.toLp 2 (σ_p, WithLp.toLp 2 (E_m, -H_m)) + t • (v : State3 H_mech H_EM) =
          WithLp.toLp 2 (σt, WithLp.toLp 2 (Et, Ht)) :=
        hprod_ext rfl (hprod_ext rfl rfl)
      rw [htot, S.M3Op_quad σt Et Ht]
      have hEt : Et - S.ι_EM u_hat ∈ S.G_EM := by
        have : Et - S.ι_EM u_hat = (E_m - S.ι_EM u_hat) + t • (v : State3 H_mech H_EM).snd.fst := by
          simp only [Et]; abel
        rw [this]; exact S.G_EM.add_mem hEm_mem (S.G_EM.smul_mem t v.2.2.1)
      have hHt : Ht - S.ι_EM v_hat ∈ S.G_EM := by
        have : Ht - S.ι_EM v_hat = ((-H_m) - S.ι_EM v_hat) + t • (v : State3 H_mech H_EM).snd.snd := by
          simp only [Ht]; abel
        rw [this]; exact S.G_EM.add_mem hnegHm_mem (S.G_EM.smul_mem t v.2.2.2)
      have hσt : σt ∈ S.S_BC := S.S_BC.add_mem hσp_mem (S.S_BC.smul_mem t v.2.1)
      have h1 := hQ_plus_le Et Ht hEt hHt
      rw [hQp_val] at h1
      exact le_trans h1 ((S.elastic_schur_pointwise Et Ht).1 σt hσt)
    set x₀ : State3 H_mech H_EM := WithLp.toLp 2 (σ_p, WithLp.toLp 2 (E_m, -H_m))
    have hx0_val : ⟪S.M3Op x₀, x₀⟫ = 2 * (1 + ρ) := by rw [S.M3Op_quad]; exact hQp_attained
    set c₁ := ⟪S.M3Op x₀, (v : State3 H_mech H_EM)⟫
    set c₂ := ⟪S.M3Op (v : State3 H_mech H_EM), (v : State3 H_mech H_EM)⟫
    have hquad_t : ∀ t : ℝ, 0 ≤ 2 * t * c₁ + t ^ 2 * c₂ := by
      intro t
      have h := hmin_ge t
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at h
      have hsym : ⟪S.M3Op (v : State3 H_mech H_EM), x₀⟫ = c₁ := by rw [S.M3Op_symm, real_inner_comm]
      rw [hx0_val, hsym] at h
      change 2 * (1 + ρ) ≤ 2 * (1 + ρ) + t * c₁ + t * (c₁ + t * c₂) at h
      linarith
    by_contra hc1
    have hpos : 0 < |c₂| + 1 := by positivity
    set t₀ := -c₁ / (|c₂| + 1)
    have ht := hquad_t t₀
    have hstep : 2 * t₀ * c₁ + t₀ ^ 2 * c₂ ≤ -c₁ ^ 2 / (|c₂| + 1) := by
      have hc2_le : c₂ ≤ |c₂| + 1 := by linarith [le_abs_self c₂]
      have hsq : 0 ≤ t₀ ^ 2 := sq_nonneg t₀
      have : t₀ ^ 2 * c₂ ≤ t₀ ^ 2 * (|c₂| + 1) := mul_le_mul_of_nonneg_left hc2_le hsq
      have hid : 2 * t₀ * c₁ + t₀ ^ 2 * (|c₂| + 1) = -c₁ ^ 2 / (|c₂| + 1) := by
        simp only [t₀]; field_simp [hpos.ne']; ring
      linarith
    have hneg : -c₁ ^ 2 / (|c₂| + 1) < 0 := by
      have hc1_sq : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc1
      exact div_neg_of_neg_of_pos (by linarith) hpos
    linarith
  set σ_e : H_mech := (1 / 2 : ℝ) • (σ_m + σ_p)
  have hEL_e : ∀ v : S.fluctSubspace,
      ⟪S.M3Op (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM)))), (v : State3 H_mech H_EM)⟫ = 0 := by
    intro v
    rw [state3_avg_eq σ_m σ_p E_m H_m, map_smul, map_add, inner_smul_left, inner_add_left,
      hEL_m v, hEL_p v, add_zero, mul_zero]
  set D_e : H_EM := S.e (S.sOp σ_e) + S.κ_σ E_m
  have hDe_orth_G : ∀ g ∈ S.G_EM, ⟪D_e, g⟫ = 0 := by
    intro g hg
    have h := hEL_e ⟨WithLp.toLp 2 (0, WithLp.toLp 2 (g, 0)), ⟨S.S_BC.zero_mem, hg, S.G_EM.zero_mem⟩⟩
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
    change ⟪S.sOp σ_e + S.sOp (S.e_adj E_m) + S.sOp (S.q_adj (0 : H_EM)), (0 : H_mech)⟫ +
        (⟪S.e (S.sOp σ_e) + S.κ_σ E_m, g⟫ + ⟪S.q (S.sOp σ_e) + S.μ_σ (0 : H_EM), (0 : H_EM)⟫) = 0 at h
    simpa [D_e] using h
  have hDe_orth_Hm : ⟪D_e, H_m⟫ = 0 := by
    have h1 : ⟪S.e (S.sOp σ_e), H_m⟫ = 0 := by
      rw [S.he_adj, ← S.he_supp_in H_m, ← hHm_supp, S.hχEM_disjoint, map_zero, inner_zero_right]
    have h2 : ⟪S.κ_σ E_m, H_m⟫ = 0 := by
      change ⟪S.κ_ε E_m + S.e (S.sOp (S.e_adj E_m)), H_m⟫ = 0
      rw [inner_add_left]
      have h2a : ⟪S.κ_ε E_m, H_m⟫ = 0 := by
        rw [← hEm_supp, ← hHm_supp, S.hκε_comm_p, S.hχpEM_symm, S.hχEM_disjoint, inner_zero_right]
      have h2b : ⟪S.e (S.sOp (S.e_adj E_m)), H_m⟫ = 0 := by
        rw [S.he_adj, ← S.he_supp_in H_m, ← hHm_supp, S.hχEM_disjoint, map_zero, inner_zero_right]
      linarith
    simp only [D_e, inner_add_left, h1, h2, add_zero]
  have hDe_v0 : ⟪D_e, S.ι_EM (-v_hat)⟫ = 0 := by
    have hsplit : H_m = S.ι_EM (-v_hat) + (H_m - S.ι_EM (-v_hat)) := by abel
    rw [hsplit, inner_add_right, hDe_orth_G _ hHm_mem, add_zero] at hDe_orth_Hm
    exact hDe_orth_Hm
  have hDe_u1 : ⟪D_e, S.ι_EM u_hat⟫ = 1 := by
    have hE_el : ⟪S.M3Op (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, 0))),
        WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, 0))⟫ = ⟪D_e, S.ι_EM u_hat⟫ := by
      have hsplit : WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM))) =
          S.embedEM u_hat 0 + WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m - S.ι_EM u_hat, 0)) :=
        hprod_ext (by simp [MEContinuumSystem.embedEM])
          (hprod_ext (by simp [MEContinuumSystem.embedEM]) (by simp [MEContinuumSystem.embedEM]))
      have hw_mem : WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m - S.ι_EM u_hat, (0 : H_EM))) ∈ S.fluctSubspace :=
        ⟨S.S_BC.smul_mem _ (S.S_BC.add_mem hσm_mem hσp_mem), hEm_mem, S.G_EM.zero_mem⟩
      have h1 : ⟪S.M3Op (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM)))),
            WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM)))⟫ =
          ⟪S.M3Op (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM)))),
            S.embedEM u_hat 0 + WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m - S.ι_EM u_hat, (0 : H_EM)))⟫ :=
        congrArg (inner ℝ (S.M3Op (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM)))))) hsplit
      rw [h1, inner_add_right, hEL_e ⟨_, hw_mem⟩, add_zero]
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change ⟪S.sOp σ_e + S.sOp (S.e_adj E_m) + S.sOp (S.q_adj (0 : H_EM)), (0 : H_mech)⟫ +
          (⟪S.e (S.sOp σ_e) + S.κ_σ E_m, S.ι_EM u_hat⟫ +
            ⟪S.q (S.sOp σ_e) + S.μ_σ (0 : H_EM), S.ι_EM 0⟫) = ⟪D_e, S.ι_EM u_hat⟫
      simp [D_e]
    obtain ⟨hQ0_le, σ_0, E_0, H_0, hσ0_mem, hE0_mem, hH0_mem, hdual0, _, hEL0⟩ := hvar u_hat 0
    have hquad0 : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) +
        2 * ((u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec ((0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)) +
        ((0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec ((0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) = 1 := by
      simp [hu1]
    rw [hquad0] at hdual0
    have hdiff_mem : WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM))) -
        WithLp.toLp 2 (σ_0, WithLp.toLp 2 (E_0, H_0)) ∈ S.fluctSubspace := by
      refine ⟨S.S_BC.sub_mem (S.S_BC.smul_mem _ (S.S_BC.add_mem hσm_mem hσp_mem)) hσ0_mem, ?_, ?_⟩
      · have : E_m - E_0 = (E_m - S.ι_EM u_hat) - (E_0 - S.ι_EM u_hat) := by abel
        change E_m - E_0 ∈ S.G_EM; rw [this]; exact S.G_EM.sub_mem hEm_mem hE0_mem
      · have : (0 : H_EM) - H_0 = -(H_0 - S.ι_EM 0) := by simp
        change (0 : H_EM) - H_0 ∈ S.G_EM; rw [this]; exact S.G_EM.neg_mem hH0_mem
    have hdiff_0 : ⟪S.M3Op (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, 0)) -
        WithLp.toLp 2 (σ_0, WithLp.toLp 2 (E_0, H_0))),
        WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, 0)) -
        WithLp.toLp 2 (σ_0, WithLp.toLp 2 (E_0, H_0))⟫ = 0 := by
      rw [map_sub, inner_sub_left, hEL_e ⟨_, hdiff_mem⟩, hEL0 ⟨_, hdiff_mem⟩, sub_zero]
    obtain ⟨c_M, hcM_pos, hcoerc⟩ := S.M3Op_coercive
    have heq_sol : WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM))) =
        WithLp.toLp 2 (σ_0, WithLp.toLp 2 (E_0, H_0)) := by
      have hco := hcoerc (WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, 0)) -
        WithLp.toLp 2 (σ_0, WithLp.toLp 2 (E_0, H_0)))
      rw [hdiff_0] at hco
      have hsq0 : ‖WithLp.toLp 2 (σ_e, WithLp.toLp 2 (E_m, (0 : H_EM))) -
          WithLp.toLp 2 (σ_0, WithLp.toLp 2 (E_0, H_0))‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hco hcM_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
    rw [← hE_el, heq_sol, S.M3Op_quad, hdual0]
  have hv_ne : (-v_hat : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro hv0
    have hv0' : (v_hat : Fin 3 → ℝ) = 0 := by
      have := neg_eq_zero.mp hv0
      ext i; exact congrFun (congrArg WithLp.ofLp this) i
    rw [hv0', Matrix.mulVec_zero, dotProduct_zero] at hv1
    norm_num at hv1
  have hparallel : ∃ c : ℝ, u_hat = c • (-v_hat) := by
    have hb_ne : ((-v_hat : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ≠ 0 :=
      fun h => hv_ne (WithLp.ofLp_injective 2 h)
    obtain ⟨c, hc⟩ := crossProduct_eq_zero_parallel _ _ hb_ne hcross0
    exact ⟨c, WithLp.ofLp_injective 2 hc⟩
  rcases hparallel with ⟨c, hc⟩
  rw [hc, map_smul, inner_smul_right, hDe_v0, mul_zero] at hDe_u1
  norm_num at hDe_u1

/-- Theorem 1(a) + 1(c) + Proposition 3.1 core: for any effective tensor `(κ_eff, α_eff, μ_eff)`
satisfying Lemma 0(b)'s dual variational characterization on `S`, proves:
1. Universal multiplicative ceiling `|uᵀ α_eff v| ≤ k_ME^*(k_p, k_m) √((uᵀ κ_eff u)(vᵀ μ_eff v))`;
2. Ratio ceiling `k_ME^{eff} ≤ k_ME^*(k_p, k_m) ≤ k_p k_m`;
3. Passive-phase energy-conversion no-go `FoM_ME(u, v) ≤ (k_ME^*)² (vᵀ μ_eff v) ≤ (k_ME^*)² ⟨v, μ^σ v⟩`;
4. Proposition 3.1: if `0 < k_p k_m` and `S.HasCrossNullLagrangian`, then `k_ME^{eff} < k_ME^*(k_p, k_m)`. -/
theorem thm1_universal_and_prop31 (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    (hvar :
      letI : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
      let P_BC := S.V_BC.starProjection
      ∀ (Ebar Hbar : EuclideanSpace ℝ (Fin 3)),
        let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
          2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
          (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
        (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
          quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2) ∧
        (∃ (σ : H_mech) (E H : H_EM),
          σ ∈ S.S_BC ∧ E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
          S.dualEnergy3 σ E H = quad ∧
          ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 = quad ∧
          (∀ v : S.fluctSubspace,
            ⟪S.M3Op (WithLp.toLp 2 (σ, WithLp.toLp 2 (E, H))), (v : State3 H_mech H_EM)⟫ = 0))) :
    (∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ α_eff.mulVec v| ≤
        kMEStar S.kp S.km * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v))) ∧
    (kMEEff κ_eff α_eff μ_eff ≤ kMEStar S.kp S.km ∧ kMEStar S.kp S.km ≤ S.kp * S.km) ∧
    (∀ (u v : Fin 3 → ℝ), u ≠ 0 →
      (u ⬝ᵥ α_eff.mulVec v) ^ 2 / (u ⬝ᵥ κ_eff.mulVec u) ≤
        (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) ∧
      (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) ≤
        (kMEStar S.kp S.km) ^ 2 * ⟪S.ι_EM (WithLp.toLp 2 v), S.μ_σ (S.ι_EM (WithLp.toLp 2 v))⟫) ∧
    (0 < S.kp * S.km → S.HasCrossNullLagrangian → kMEEff κ_eff α_eff μ_eff < kMEStar S.kp S.km) := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  set P_BC := S.V_BC.starProjection
  have hnorm_port := thm1_norm_port S κ_eff α_eff μ_eff hvar
  -- Deduce multiplicative bound for all u, v : Fin 3 → ℝ
  have hmult : ∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ α_eff.mulVec v| ≤
        kMEStar S.kp S.km * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by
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
          exact mul_nonneg (kMEStar_nonneg S.hkp_nonneg S.hkp_lt S.hkm_nonneg S.hkm_lt) hden.le
        · set sgn : ℝ := if 0 < u ⬝ᵥ α_eff.mulVec v then 1 else -1
          have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
          have hpos_val : 0 < sgn * (u ⬝ᵥ α_eff.mulVec v) := by
            simp only [sgn]; split_ifs with h
            · linarith
            · have : u ⬝ᵥ α_eff.mulVec v < 0 := lt_of_le_of_ne (not_lt.mp h) hα0
              linarith
          have habs_val : |u ⬝ᵥ α_eff.mulVec v| = sgn * (u ⬝ᵥ α_eff.mulVec v) := by
            simp only [sgn]; split_ifs with h
            · rw [abs_of_pos h]; ring
            · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hα0)]; ring
          let u_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((1 / Real.sqrt (u ⬝ᵥ κ_eff.mulVec u)) • u)
          let v_hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((sgn / Real.sqrt (v ⬝ᵥ μ_eff.mulVec v)) • v)
          have hu_norm : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1 := by
            change ((1 / Real.sqrt (u ⬝ᵥ κ_eff.mulVec u)) • u) ⬝ᵥ
              κ_eff.mulVec ((1 / Real.sqrt (u ⬝ᵥ κ_eff.mulVec u)) • u) = 1
            simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            have hsq : Real.sqrt (u ⬝ᵥ κ_eff.mulVec u) * Real.sqrt (u ⬝ᵥ κ_eff.mulVec u) = u ⬝ᵥ κ_eff.mulVec u :=
              Real.mul_self_sqrt hku.le
            field_simp [(Real.sqrt_pos.mpr hku).ne']; linarith
          have hv_norm : (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1 := by
            change ((sgn / Real.sqrt (v ⬝ᵥ μ_eff.mulVec v)) • v) ⬝ᵥ
              μ_eff.mulVec ((sgn / Real.sqrt (v ⬝ᵥ μ_eff.mulVec v)) • v) = 1
            simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            have hsq : Real.sqrt (v ⬝ᵥ μ_eff.mulVec v) ^ 2 = v ⬝ᵥ μ_eff.mulVec v :=
              Real.sq_sqrt hmv.le
            field_simp [(Real.sqrt_pos.mpr hmv).ne']
            rw [hsgn2, hsq]; ring
          have hρ_eq : (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ) =
              |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by
            change ((1 / Real.sqrt (u ⬝ᵥ κ_eff.mulVec u)) • u) ⬝ᵥ
              α_eff.mulVec ((sgn / Real.sqrt (v ⬝ᵥ μ_eff.mulVec v)) • v) = _
            simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              Real.sqrt_mul hku.le, habs_val]
            field_simp [(Real.sqrt_pos.mpr hku).ne', (Real.sqrt_pos.mpr hmv).ne']
          have hρ_pos : 0 < (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ) := by
            rw [hρ_eq]; exact div_pos (abs_pos.mpr hα0) hden
          have hle := (hnorm_port u_hat v_hat hu_norm hv_norm hρ_pos).1
          rw [hρ_eq, div_le_iff₀ hden] at hle
          exact hle
  -- Ratio ceiling kMEEff ≤ kMEStar ≤ kp * km
  have hratio_le : kMEEff κ_eff α_eff μ_eff ≤ kMEStar S.kp S.km := by
    unfold kMEEff
    apply csSup_le
    · let e0 : Fin 3 → ℝ := Pi.single 0 1
      have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
      exact ⟨_, e0, e0, he0, he0, rfl⟩
    · rintro r ⟨u, v, hu, hv, rfl⟩
      have hku : 0 < u ⬝ᵥ κ_eff.mulVec u := by simpa [star_trivial] using hκ_pd.dotProduct_mulVec_pos hu
      have hmv : 0 < v ⬝ᵥ μ_eff.mulVec v := by simpa [star_trivial] using hμ_pd.dotProduct_mulVec_pos hv
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hku hmv))]
      exact hmult u v
  -- Passive-phase no-go (Theorem 1(c))
  have hfom : ∀ (u v : Fin 3 → ℝ), u ≠ 0 →
      (u ⬝ᵥ α_eff.mulVec v) ^ 2 / (u ⬝ᵥ κ_eff.mulVec u) ≤
        (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) ∧
      (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) ≤
        (kMEStar S.kp S.km) ^ 2 * ⟪S.ι_EM (WithLp.toLp 2 v), S.μ_σ (S.ι_EM (WithLp.toLp 2 v))⟫ := by
    intro u v hu
    have hku : 0 < u ⬝ᵥ κ_eff.mulVec u := by simpa [star_trivial] using hκ_pd.dotProduct_mulVec_pos hu
    have hmv : 0 ≤ v ⬝ᵥ μ_eff.mulVec v := by simpa [star_trivial] using hμ_pd.posSemidef.dotProduct_mulVec_nonneg v
    have h1 := hmult u v
    have hsq : (u ⬝ᵥ α_eff.mulVec v) ^ 2 ≤
        (kMEStar S.kp S.km) ^ 2 * ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by
      have hnonneg : 0 ≤ kMEStar S.kp S.km * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) :=
        mul_nonneg (kMEStar_nonneg S.hkp_nonneg S.hkp_lt S.hkm_nonneg S.hkm_lt) (Real.sqrt_nonneg _)
      have hle2 : |u ⬝ᵥ α_eff.mulVec v| ^ 2 ≤
          (kMEStar S.kp S.km * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v))) ^ 2 := by
        nlinarith [abs_nonneg (u ⬝ᵥ α_eff.mulVec v)]
      rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hku.le hmv)] at hle2
      exact hle2
    have hpart1 : (u ⬝ᵥ α_eff.mulVec v) ^ 2 / (u ⬝ᵥ κ_eff.mulVec u) ≤
        (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) := by
      rw [div_le_iff₀ hku]; linarith
    -- Constant trial (E = 0, H = ι_EM v) in hvar 0 (toLp 2 v) gives vᵀ μ_eff v ≤ ⟪ι_EM v, μ_σ (ι_EM v)⟫
    have hpart2 : v ⬝ᵥ μ_eff.mulVec v ≤ ⟪S.ι_EM (WithLp.toLp 2 v), S.μ_σ (S.ι_EM (WithLp.toLp 2 v))⟫ := by
      obtain ⟨hle, _⟩ := hvar 0 (WithLp.toLp 2 v)
      have htrial := hle 0 (S.ι_EM (WithLp.toLp 2 v))
        (by simp [S.G_EM.zero_mem]) (by simp [S.G_EM.zero_mem])
      have hleft : ((0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec ((0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) +
          2 * (((0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec v) +
          v ⬝ᵥ μ_eff.mulVec v = v ⬝ᵥ μ_eff.mulVec v := by simp
      simp only [hleft, map_zero, inner_zero_left, zero_add] at htrial
      nlinarith [sq_nonneg ‖P_BC (S.aField 0 + S.bField (S.ι_EM (WithLp.toLp 2 v)))‖]
    exact ⟨hpart1, mul_le_mul_of_nonneg_left hpart2 (sq_nonneg _)⟩
  -- Proposition 3.1: Strict inequality via compactness on unit spheres S² × S²
  have hstrict : 0 < S.kp * S.km → S.HasCrossNullLagrangian →
      kMEEff κ_eff α_eff μ_eff < kMEStar S.kp S.km := by
    intro hkpm hnull
    have hkp_pos : 0 < S.kp := by nlinarith [S.hkp_nonneg, S.hkm_nonneg]
    have hkm_pos : 0 < S.km := by nlinarith [S.hkp_nonneg, S.hkm_nonneg]
    have hkstar_pos : 0 < kMEStar S.kp S.km := by
      unfold kMEStar
      exact div_pos hkpm (by linarith [kMEStar_denom_pos S.hkp_nonneg S.hkp_lt S.hkm_nonneg S.hkm_lt])
    -- Continuous Rayleigh quotient on compact sphere × sphere
    let f : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → ℝ := fun p =>
      |(p.1 : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (p.2 : Fin 3 → ℝ)| /
        Real.sqrt (((p.1 : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (p.1 : Fin 3 → ℝ)) *
          ((p.2 : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (p.2 : Fin 3 → ℝ)))
    let S2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    have hS2_comp : IsCompact (S2 ×ˢ S2) := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
    have hS2_ne : (S2 ×ˢ S2).Nonempty := by
      let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      have he0 : e0 ∈ S2 := by
        simp only [S2, Metric.mem_sphere, dist_zero_right]
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          simp [e0, EuclideanSpace.single]
        nlinarith [norm_nonneg e0]
      exact ⟨(e0, e0), he0, he0⟩
    have hf_cont : ContinuousOn f (S2 ×ˢ S2) := by
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          |(p.1 : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (p.2 : Fin 3 → ℝ)|) := by
        refine continuous_abs.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          Real.sqrt (((p.1 : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (p.1 : Fin 3 → ℝ)) *
            ((p.2 : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (p.2 : Fin 3 → ℝ)))) := by
        refine Real.continuous_sqrt.comp (Continuous.mul ?_ ?_) <;>
        · simp only [dotProduct, Matrix.mulVec]; fun_prop
      refine hc1.continuousOn.div hc2.continuousOn (fun p hp => ?_)
      have hp1 : (p.1 : Fin 3 → ℝ) ≠ 0 := by
        intro h0
        have h1 : ‖p.1‖ = 1 := by simpa [S2, Metric.mem_sphere] using hp.1
        have h2 : p.1 = 0 := WithLp.ofLp_injective 2 h0
        rw [h2, norm_zero] at h1; norm_num at h1
      have hp2 : (p.2 : Fin 3 → ℝ) ≠ 0 := by
        intro h0
        have h1 : ‖p.2‖ = 1 := by simpa [S2, Metric.mem_sphere] using hp.2
        have h2 : p.2 = 0 := WithLp.ofLp_injective 2 h0
        rw [h2, norm_zero] at h1; norm_num at h1
      have hku : 0 < (p.1 : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (p.1 : Fin 3 → ℝ) := by
        simpa [star_trivial] using hκ_pd.dotProduct_mulVec_pos hp1
      have hmv : 0 < (p.2 : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (p.2 : Fin 3 → ℝ) := by
        simpa [star_trivial] using hμ_pd.dotProduct_mulVec_pos hp2
      exact (Real.sqrt_pos.mpr (mul_pos hku hmv)).ne'
    obtain ⟨⟨u_s, v_s⟩, hmem, hmax⟩ := hS2_comp.exists_isMaxOn hS2_ne hf_cont
    -- Show every Rayleigh quotient is ≤ f (u_s, v_s), hence kMEEff ≤ f (u_s, v_s)
    have hkeff_le_max : kMEEff κ_eff α_eff μ_eff ≤ f (u_s, v_s) := by
      unfold kMEEff
      apply csSup_le
      · let e0 : Fin 3 → ℝ := Pi.single 0 1
        have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
        exact ⟨_, e0, e0, he0, he0, rfl⟩
      · rintro r ⟨u, v, hu, hv, rfl⟩
        let ue : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 u
        let ve : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
        have hue_pos : 0 < ‖ue‖ := norm_pos_iff.mpr fun h => hu (congrArg WithLp.ofLp h)
        have hve_pos : 0 < ‖ve‖ := norm_pos_iff.mpr fun h => hv (congrArg WithLp.ofLp h)
        let u1 : EuclideanSpace ℝ (Fin 3) := ‖ue‖⁻¹ • ue
        let v1 : EuclideanSpace ℝ (Fin 3) := ‖ve‖⁻¹ • ve
        have hu1_mem : u1 ∈ S2 := by
          simp [S2, u1, norm_smul, inv_mul_cancel₀ hue_pos.ne']
        have hv1_mem : v1 ∈ S2 := by
          simp [S2, v1, norm_smul, inv_mul_cancel₀ hve_pos.ne']
        have hscale : f (u1, v1) =
            |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by
          simp only [f, u1, v1]
          change |(‖ue‖⁻¹ • u) ⬝ᵥ α_eff.mulVec (‖ve‖⁻¹ • v)| /
            Real.sqrt (((‖ue‖⁻¹ • u) ⬝ᵥ κ_eff.mulVec (‖ue‖⁻¹ • u)) *
              ((‖ve‖⁻¹ • v) ⬝ᵥ μ_eff.mulVec (‖ve‖⁻¹ • v))) = _
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hue_pos), abs_of_pos (inv_pos.mpr hve_pos)]
          have hku : 0 ≤ u ⬝ᵥ κ_eff.mulVec u := by
            simpa [star_trivial] using hκ_pd.posSemidef.dotProduct_mulVec_nonneg u
          have hmv : 0 ≤ v ⬝ᵥ μ_eff.mulVec v := by
            simpa [star_trivial] using hμ_pd.posSemidef.dotProduct_mulVec_nonneg v
          have hrew : ‖ue‖⁻¹ * (‖ue‖⁻¹ * (u ⬝ᵥ κ_eff.mulVec u)) *
              (‖ve‖⁻¹ * (‖ve‖⁻¹ * (v ⬝ᵥ μ_eff.mulVec v))) =
              (‖ue‖⁻¹ * ‖ve‖⁻¹) ^ 2 * ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) := by ring
          rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          field_simp [hue_pos.ne', hve_pos.ne']
        rw [← hscale]
        exact hmax ⟨hu1_mem, hv1_mem⟩
    -- Show f (u_s, v_s) < kMEStar S.kp S.km!
    have hus_ne : (u_s : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have h1 : ‖u_s‖ = 1 := by simpa [S2, Metric.mem_sphere] using hmem.1
      have h2 : u_s = 0 := WithLp.ofLp_injective 2 h0
      rw [h2, norm_zero] at h1; norm_num at h1
    have hvs_ne : (v_s : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have h1 : ‖v_s‖ = 1 := by simpa [S2, Metric.mem_sphere] using hmem.2
      have h2 : v_s = 0 := WithLp.ofLp_injective 2 h0
      rw [h2, norm_zero] at h1; norm_num at h1
    have hku : 0 < (u_s : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_s : Fin 3 → ℝ) := by
      simpa [star_trivial] using hκ_pd.dotProduct_mulVec_pos hus_ne
    have hmv : 0 < (v_s : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_s : Fin 3 → ℝ) := by
      simpa [star_trivial] using hμ_pd.dotProduct_mulVec_pos hvs_ne
    have hf_le : f (u_s, v_s) ≤ kMEStar S.kp S.km := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hku hmv))]
      exact hmult u_s v_s
    have hf_ne : f (u_s, v_s) ≠ kMEStar S.kp S.km := by
      intro heq
      have hα_ne : (u_s : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_s : Fin 3 → ℝ) ≠ 0 := by
        intro h0
        have : f (u_s, v_s) = 0 := by simp [f, h0]
        linarith
      set sgn : ℝ := if 0 < (u_s : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_s : Fin 3 → ℝ) then 1 else -1
      have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
      have habs_val : |(u_s : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_s : Fin 3 → ℝ)| =
          sgn * ((u_s : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_s : Fin 3 → ℝ)) := by
        simp only [sgn]; split_ifs with h
        · rw [abs_of_pos h]; ring
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hα_ne)]; ring
      let u_hat : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ((1 / Real.sqrt ((u_s : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_s : Fin 3 → ℝ))) • (u_s : Fin 3 → ℝ))
      let v_hat : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ((sgn / Real.sqrt ((v_s : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_s : Fin 3 → ℝ))) • (v_s : Fin 3 → ℝ))
      have hu_norm : (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1 := by
        change ((1 / Real.sqrt _) • (u_s : Fin 3 → ℝ)) ⬝ᵥ κ_eff.mulVec ((1 / Real.sqrt _) • (u_s : Fin 3 → ℝ)) = 1
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq := Real.mul_self_sqrt hku.le
        field_simp [(Real.sqrt_pos.mpr hku).ne']; linarith
      have hv_norm : (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1 := by
        change ((sgn / Real.sqrt _) • (v_s : Fin 3 → ℝ)) ⬝ᵥ μ_eff.mulVec ((sgn / Real.sqrt _) • (v_s : Fin 3 → ℝ)) = 1
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hsq : Real.sqrt ((v_s : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_s : Fin 3 → ℝ)) ^ 2 =
            (v_s : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_s : Fin 3 → ℝ) := Real.sq_sqrt hmv.le
        field_simp [(Real.sqrt_pos.mpr hmv).ne']
        rw [hsgn2, hsq]; ring
      have hρ_eq : (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ) = f (u_s, v_s) := by
        change ((1 / Real.sqrt _) • (u_s : Fin 3 → ℝ)) ⬝ᵥ α_eff.mulVec ((sgn / Real.sqrt _) • (v_s : Fin 3 → ℝ)) = _
        simp only [f, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          Real.sqrt_mul hku.le, habs_val]
        field_simp [(Real.sqrt_pos.mpr hku).ne', (Real.sqrt_pos.mpr hmv).ne']
      exact (hnorm_port u_hat v_hat hu_norm hv_norm (by rw [hρ_eq, heq]; exact hkstar_pos)).2
        (hρ_eq.trans heq) hnull
    exact lt_of_le_of_lt hkeff_le_max (lt_of_le_of_ne hf_le hf_ne)
  exact ⟨hmult, ⟨hratio_le, kMEStar_le_mul S.hkp_nonneg S.hkp_lt S.hkm_nonneg S.hkm_lt⟩, hfom, hstrict⟩

end Theorem1AndProp31

/-! ## Section 4: Theorem 1(b) — Limiting Sharpness via Decoupled Uniaxial 3D Rank-1 Laminates -/

section Theorem1b

/-- Vanishing parasitic-shunting limit for the uniaxial rank-1 laminate at `t = tStar(k_p, k_m)`. -/
private lemma thm1_b_laminate_limit {kp km cpe cmh κpσ μmσ : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hcpe : 0 < cpe) (hcmh : 0 < cmh) (hκpσ : 0 < κpσ) (hμmσ : 0 < μmσ)
    (hval : uniaxialLimitKMESq kp km (tStar kp km) = (kMEStar kp km) ^ 2) :
    ∀ fp : ℝ, 0 < fp → fp < 1 →
      fp * cpe / (fp * cpe + (1 - fp) * cmh) = tStar kp km →
      ∀ ε > 0, ∃ δ > 0, ∀ κm μp : ℝ,
        0 < κm → κm / κpσ < δ → 0 < μp → μp / μmσ < δ →
        |uniaxialLaminateKME fp (1 - fp) cpe cmh kp km κpσ μmσ κm μp - kMEStar kp km| < ε := by
  set t_s := tStar kp km
  have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
  have h1km : 0 < 1 - km ^ 2 := by nlinarith
  have hrp : 0 < Real.sqrt (1 - kp ^ 2) := Real.sqrt_pos.mpr h1kp
  have hrm : 0 < Real.sqrt (1 - km ^ 2) := Real.sqrt_pos.mpr h1km
  intro fp hfp0 hfp1 ht_eq ε hε
  set fm := 1 - fp
  have hfm0 : 0 < fm := by linarith
  have ht0 : 0 < t_s := div_pos hrp (by linarith)
  have ht1 : t_s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set A₀ := fp * (1 - (1 - t_s) * kp ^ 2)
  set B₀ := fm * (1 - t_s * km ^ 2)
  have hA₀ : 0 < A₀ := mul_pos hfp0 (by nlinarith)
  have hB₀ : 0 < B₀ := mul_pos hfm0 (by nlinarith)
  have hkstar_pos : 0 < kMEStar kp km := by
    unfold kMEStar
    exact div_pos (mul_pos hkp0 hkm0) (by linarith [kMEStar_denom_pos hkp0.le hkp1 hkm0.le hkm1])
  have hformula : ∀ κm μp : ℝ, 0 < κm → 0 < μp →
      uniaxialLaminateKME fp fm cpe cmh kp km κpσ μmσ κm μp =
        kMEStar kp km /
          Real.sqrt ((1 + (fm / A₀) * (κm / κpσ)) * (1 + (fp / B₀) * (μp / μmσ))) := by
    intro κm μp hκm hμp
    have hden_pos : 0 < fp * cpe + fm * cmh := by nlinarith
    have h1mt : 1 - t_s = fm * cmh / (fp * cpe + fm * cmh) := by
      rw [← ht_eq]; field_simp [hden_pos.ne']; ring
    have hnum_sq : (uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ) ^ 2 =
        (fp * fm * κpσ * μmσ) * (kp ^ 2 * km ^ 2 * t_s * (1 - t_s)) := by
      unfold uniaxialLaminateAlphaEff
      rw [h1mt, ← ht_eq]
      have h1 : Real.sqrt (cpe * κpσ) ^ 2 = cpe * κpσ := Real.sq_sqrt (mul_pos hcpe hκpσ).le
      have h2 : Real.sqrt (cmh * μmσ) ^ 2 = cmh * μmσ := Real.sq_sqrt (mul_pos hcmh hμmσ).le
      have h3 : (fp * fm * (kp * Real.sqrt (cpe * κpσ)) * (km * Real.sqrt (cmh * μmσ)) /
          (fp * cpe + fm * cmh)) ^ 2 =
          fp ^ 2 * fm ^ 2 * kp ^ 2 * km ^ 2 * (Real.sqrt (cpe * κpσ) ^ 2) *
            (Real.sqrt (cmh * μmσ) ^ 2) / (fp * cpe + fm * cmh) ^ 2 := by
        rw [div_pow]; ring
      rw [h3, h1, h2]
      field_simp [hden_pos.ne']
    have hnum_nonneg : 0 ≤ uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ := by
      unfold uniaxialLaminateAlphaEff; positivity
    have hκ_eq : uniaxialLaminateKappaEff fp fm cpe cmh kp κpσ κm =
        (A₀ * κpσ) * (1 + (fm / A₀) * (κm / κpσ)) := by
      unfold uniaxialLaminateKappaEff
      dsimp only []
      rw [ht_eq]
      field_simp [hA₀.ne', hκpσ.ne']; ring
    have hμ_eq : uniaxialLaminateMuEff fp fm cpe cmh km μmσ μp =
        (B₀ * μmσ) * (1 + (fp / B₀) * (μp / μmσ)) := by
      unfold uniaxialLaminateMuEff
      dsimp only []
      rw [ht_eq]
      field_simp [hB₀.ne', hμmσ.ne']; ring
    have hprod_eq : uniaxialLaminateKappaEff fp fm cpe cmh kp κpσ κm *
        uniaxialLaminateMuEff fp fm cpe cmh km μmσ μp =
        (A₀ * B₀ * κpσ * μmσ) *
          ((1 + (fm / A₀) * (κm / κpσ)) * (1 + (fp / B₀) * (μp / μmσ))) := by
      rw [hκ_eq, hμ_eq]; ring
    have hbase_sq : (uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ) ^ 2 /
        (A₀ * B₀ * κpσ * μmσ) = (kMEStar kp km) ^ 2 := by
      rw [hnum_sq, ← hval]
      unfold uniaxialLimitKMESq
      simp only [A₀, B₀]
      have hd1 : 1 - (1 - t_s) * kp ^ 2 ≠ 0 := by nlinarith
      have hd2 : 1 - t_s * km ^ 2 ≠ 0 := by nlinarith
      field_simp [hfp0.ne', hfm0.ne', hκpσ.ne', hμmσ.ne', hd1, hd2]
    have hbase : uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ /
        Real.sqrt (A₀ * B₀ * κpσ * μmσ) = kMEStar kp km := by
      have hpos_d : 0 < A₀ * B₀ * κpσ * μmσ := by positivity
      have hsq_eq : (uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ /
          Real.sqrt (A₀ * B₀ * κpσ * μmσ)) ^ 2 = (kMEStar kp km) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hpos_d.le]; exact hbase_sq
      have hL_nonneg : 0 ≤ uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ /
          Real.sqrt (A₀ * B₀ * κpσ * μmσ) := by positivity
      have hdiff : (uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ /
          Real.sqrt (A₀ * B₀ * κpσ * μmσ) - kMEStar kp km) *
          (uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ /
          Real.sqrt (A₀ * B₀ * κpσ * μmσ) + kMEStar kp km) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · linarith
    unfold uniaxialLaminateKME
    rw [hprod_eq, Real.sqrt_mul (by positivity), ← div_div, hbase]
  set Cmax := max (fm / A₀) (fp / B₀) + 1
  have hCmax : 0 < Cmax := by positivity
  set δ := min (1 / Cmax) (ε / (2 * kMEStar kp km * Cmax))
  have hδ : 0 < δ := lt_min (div_pos one_pos hCmax) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun κm μp hκm hκm_lt hμp hμp_lt => ?_⟩
  rw [hformula κm μp hκm hμp]
  set s₁ := 1 + (fm / A₀) * (κm / κpσ)
  set s₂ := 1 + (fp / B₀) * (μp / μmσ)
  have hs1_gt : 1 < s₁ := by
    have : 0 < (fm / A₀) * (κm / κpσ) := by positivity
    linarith
  have hs2_gt : 1 < s₂ := by
    have : 0 < (fp / B₀) * (μp / μmσ) := by positivity
    linarith
  have hrad_gt : 1 < Real.sqrt (s₁ * s₂) := by
    have hprod_gt : 1 < s₁ * s₂ := by
      have := mul_lt_mul' hs1_gt.le hs2_gt zero_le_one (by linarith)
      linarith
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hprod_gt
  have hlt_k : kMEStar kp km / Real.sqrt (s₁ * s₂) < kMEStar kp km :=
    div_lt_self hkstar_pos hrad_gt
  rw [abs_of_neg (by linarith), neg_sub]
  have hs1_le : s₁ < 1 + Cmax * δ := by
    have h1' : fm / A₀ < Cmax := by linarith [le_max_left (fm / A₀) (fp / B₀)]
    have h2' : (fm / A₀) * (κm / κpσ) < Cmax * δ :=
      mul_lt_mul' h1'.le hκm_lt (by positivity) hCmax
    linarith
  have hs2_le : s₂ < 1 + Cmax * δ := by
    have h1' : fp / B₀ < Cmax := by linarith [le_max_right (fm / A₀) (fp / B₀)]
    have h2' : (fp / B₀) * (μp / μmσ) < Cmax * δ :=
      mul_lt_mul' h1'.le hμp_lt (by positivity) hCmax
    linarith
  have hR_lt : Real.sqrt (s₁ * s₂) < 1 + Cmax * δ := by
    have hprod : s₁ * s₂ < (1 + Cmax * δ) ^ 2 := by
      have hm1 : s₁ * s₂ < (1 + Cmax * δ) * s₂ := mul_lt_mul_of_pos_right hs1_le (by linarith)
      have hm2 : (1 + Cmax * δ) * s₂ < (1 + Cmax * δ) * (1 + Cmax * δ) :=
        mul_lt_mul_of_pos_left hs2_le (by positivity)
      have hsq : (1 + Cmax * δ) * (1 + Cmax * δ) = (1 + Cmax * δ) ^ 2 := by ring
      linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + Cmax * δ)]
    exact Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) hprod
  have htight : kMEStar kp km - kMEStar kp km / Real.sqrt (s₁ * s₂) <
      kMEStar kp km * (Cmax * δ) := by
    have hstep : 1 - 1 / Real.sqrt (s₁ * s₂) < Cmax * δ := by
      have hRpos : 0 < Real.sqrt (s₁ * s₂) := by linarith
      rw [sub_div' hRpos.ne', div_lt_iff₀ hRpos]
      have h1' : Real.sqrt (s₁ * s₂) - 1 < Cmax * δ := by linarith
      have h2' : Cmax * δ < Cmax * δ * Real.sqrt (s₁ * s₂) := by
        have := mul_lt_mul_of_pos_left hrad_gt (mul_pos hCmax hδ)
        linarith
      linarith
    calc kMEStar kp km - kMEStar kp km / Real.sqrt (s₁ * s₂)
        = kMEStar kp km * (1 - 1 / Real.sqrt (s₁ * s₂)) := by ring
      _ < kMEStar kp km * (Cmax * δ) := mul_lt_mul_of_pos_left hstep hkstar_pos
  have hδ_bound : kMEStar kp km * (Cmax * δ) ≤ ε / 2 := by
    have h := min_le_right (1 / Cmax) (ε / (2 * kMEStar kp km * Cmax))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  linarith

/-- Geometric-mean stiffness matching equivalence, stationarity `d/dt k_ME^2(t^*) = 0`,
exact limiting value `k_ME^2(t^*) = (k_ME^*)^2`, and vanishing parasitic-shunting limit
(Theorem 1(b), eq. (10)). -/
theorem thm1_b_limiting_sharpness {kp km cpe cmh κpσ μmσ : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hcpe : 0 < cpe) (hcmh : 0 < cmh) (hκpσ : 0 < κpσ) (hμmσ : 0 < μmσ) :
    let cpd := cpe / (1 - kp ^ 2)
    let cmb := cmh / (1 - km ^ 2)
    let t_s := tStar kp km
    (∃! fp : ℝ, 0 < fp ∧ fp < 1 ∧
      fp * Real.sqrt (cpe * cpd) = (1 - fp) * Real.sqrt (cmh * cmb)) ∧
    (∀ fp : ℝ, 0 < fp → fp < 1 →
      (fp * Real.sqrt (cpe * cpd) = (1 - fp) * Real.sqrt (cmh * cmb) ↔
        fp * cpe / (fp * cpe + (1 - fp) * cmh) = t_s)) ∧
    uniaxialLimitKMESq kp km t_s = (kMEStar kp km) ^ 2 ∧
    HasDerivAt (uniaxialLimitKMESq kp km) 0 t_s ∧
    (∀ fp : ℝ, 0 < fp → fp < 1 →
      fp * cpe / (fp * cpe + (1 - fp) * cmh) = t_s →
      ∀ ε > 0, ∃ δ > 0, ∀ κm μp : ℝ,
        0 < κm → κm / κpσ < δ → 0 < μp → μp / μmσ < δ →
        |uniaxialLaminateKME fp (1 - fp) cpe cmh kp km κpσ μmσ κm μp - kMEStar kp km| < ε) := by
  intro cpd cmb t_s
  have h1kp : 0 < 1 - kp ^ 2 := by nlinarith
  have h1km : 0 < 1 - km ^ 2 := by nlinarith
  set rp := Real.sqrt (1 - kp ^ 2)
  set rm := Real.sqrt (1 - km ^ 2)
  have hrp : 0 < rp := Real.sqrt_pos.mpr h1kp
  have hrm : 0 < rm := Real.sqrt_pos.mpr h1km
  have hrp2 : rp ^ 2 = 1 - kp ^ 2 := Real.sq_sqrt h1kp.le
  have hrm2 : rm ^ 2 = 1 - km ^ 2 := Real.sq_sqrt h1km.le
  have hcpd_sqrt : Real.sqrt (cpe * cpd) = cpe / rp := by
    have : cpe * cpd = cpe ^ 2 / (1 - kp ^ 2) := by simp only [cpd]; ring
    rw [this, Real.sqrt_div (sq_nonneg cpe), Real.sqrt_sq hcpe.le]
  have hcmb_sqrt : Real.sqrt (cmh * cmb) = cmh / rm := by
    have : cmh * cmb = cmh ^ 2 / (1 - km ^ 2) := by simp only [cmb]; ring
    rw [this, Real.sqrt_div (sq_nonneg cmh), Real.sqrt_sq hcmh.le]
  -- Equivalence of geometric-mean stiffness matching and t = tStar
  have hequiv : ∀ fp : ℝ, 0 < fp → fp < 1 →
      (fp * Real.sqrt (cpe * cpd) = (1 - fp) * Real.sqrt (cmh * cmb) ↔
        fp * cpe / (fp * cpe + (1 - fp) * cmh) = t_s) := by
    intro fp hfp0 hfp1
    have hden : 0 < fp * cpe + (1 - fp) * cmh := by nlinarith
    rw [hcpd_sqrt, hcmb_sqrt]
    simp only [t_s, tStar]
    change fp * (cpe / rp) = (1 - fp) * (cmh / rm) ↔ fp * cpe / (fp * cpe + (1 - fp) * cmh) = rp / (rp + rm)
    rw [div_eq_div_iff hden.ne' (by linarith)]
    constructor
    · intro h
      have h' : fp * cpe * rm = (1 - fp) * cmh * rp := by
        have := congrArg (fun x => x * (rp * rm)) h
        field_simp [hrp.ne', hrm.ne'] at this ⊢
        linarith
      linarith
    · intro h
      have h' : fp * cpe * rm = (1 - fp) * cmh * rp := by linarith
      field_simp [hrp.ne', hrm.ne']
      linarith
  -- Unique fp ∈ (0, 1)
  have huniq : ∃! fp : ℝ, 0 < fp ∧ fp < 1 ∧
      fp * Real.sqrt (cpe * cpd) = (1 - fp) * Real.sqrt (cmh * cmb) := by
    set A := Real.sqrt (cpe * cpd)
    set B := Real.sqrt (cmh * cmb)
    have hA : 0 < A := by rw [show A = cpe / rp from hcpd_sqrt]; exact div_pos hcpe hrp
    have hB : 0 < B := by rw [show B = cmh / rm from hcmb_sqrt]; exact div_pos hcmh hrm
    refine ⟨B / (A + B), ⟨div_pos hB (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩, ?_⟩
    · field_simp [(by linarith : A + B ≠ 0)]; ring
    · rintro fp ⟨_, _, hfp⟩
      have h1 : fp * (A + B) = B := by linarith
      exact (eq_div_iff (by linarith : A + B ≠ 0)).mpr h1
  -- Exact value at t_s
  have hval : uniaxialLimitKMESq kp km t_s = (kMEStar kp km) ^ 2 := by
    unfold uniaxialLimitKMESq kMEStar
    have ht_s : t_s = rp / (rp + rm) := rfl
    have h1mts : 1 - t_s = rm / (rp + rm) := by
      rw [ht_s]; field_simp [(by linarith : rp + rm ≠ 0)]; ring
    have hrad : Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)) = rp * rm :=
      Real.sqrt_mul h1kp.le (1 - km ^ 2)
    rw [h1mts, ht_s, hrad]
    have hden1 : 1 - rm / (rp + rm) * kp ^ 2 = rp * (1 + rp * rm) / (rp + rm) := by
      field_simp [(by linarith : rp + rm ≠ 0)]
      have : kp ^ 2 = 1 - rp ^ 2 := by linarith
      rw [this]; ring
    have hden2 : 1 - rp / (rp + rm) * km ^ 2 = rm * (1 + rp * rm) / (rp + rm) := by
      field_simp [(by linarith : rp + rm ≠ 0)]
      have : km ^ 2 = 1 - rm ^ 2 := by linarith
      rw [this]; ring
    rw [hden1, hden2]
    have hsum : rp + rm ≠ 0 := by linarith
    have h1pr : 1 + rp * rm ≠ 0 := by positivity
    field_simp [hsum, hrp.ne', hrm.ne', h1pr]
  -- Derivative = 0 at t_s
  have hderiv : HasDerivAt (uniaxialLimitKMESq kp km) 0 t_s := by
    have ht_s : t_s = rp / (rp + rm) := rfl
    have hden1_pos : 0 < 1 - (1 - t_s) * kp ^ 2 := by
      have : 0 < t_s ∧ t_s < 1 := ⟨div_pos hrp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      nlinarith
    have hden2_pos : 0 < 1 - t_s * km ^ 2 := by
      have : 0 < t_s ∧ t_s < 1 := ⟨div_pos hrp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      nlinarith
    let N : ℝ → ℝ := fun t => kp ^ 2 * km ^ 2 * t * (1 - t)
    let D : ℝ → ℝ := fun t => (1 - (1 - t) * kp ^ 2) * (1 - t * km ^ 2)
    have hN : HasDerivAt N (kp ^ 2 * km ^ 2 * (1 - 2 * t_s)) t_s := by
      have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t_s) t_s := by
        have ha : HasDerivAt (fun t : ℝ => t) 1 t_s := hasDerivAt_id t_s
        have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) t_s := by
          have hsub := (hasDerivAt_const t_s (1 : ℝ)).sub (hasDerivAt_id t_s)
          have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun t : ℝ => 1 - t) := rfl
          rw [hfn] at hsub; convert hsub using 1; norm_num
        have hm := ha.mul hb
        have hfn : ((fun t : ℝ => t) * (fun t : ℝ => 1 - t)) = (fun t : ℝ => t * (1 - t)) := rfl
        rw [hfn] at hm; convert hm using 1; ring
      have h2 := h1.const_mul (kp ^ 2 * km ^ 2)
      have hfn : (fun t : ℝ => kp ^ 2 * km ^ 2 * (t * (1 - t))) = N := by
        funext t; simp [N]; ring
      rw [hfn] at h2
      exact h2
    have hD1 : HasDerivAt (fun t : ℝ => 1 - (1 - t) * kp ^ 2) (kp ^ 2) t_s := by
      have hb : HasDerivAt (fun t : ℝ => (1 - t) * kp ^ 2) (-kp ^ 2) t_s := by
        have hsub := (hasDerivAt_const t_s (1 : ℝ)).sub (hasDerivAt_id t_s)
        have hfn0 : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun t : ℝ => 1 - t) := rfl
        rw [hfn0] at hsub
        have h1 := hsub.mul_const (kp ^ 2)
        convert h1 using 1; ring
      have h2 := (hasDerivAt_const t_s (1 : ℝ)).sub hb
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - (fun t : ℝ => (1 - t) * kp ^ 2)) =
          (fun t : ℝ => 1 - (1 - t) * kp ^ 2) := rfl
      rw [hfn] at h2; convert h2 using 1; ring
    have hD2 : HasDerivAt (fun t : ℝ => 1 - t * km ^ 2) (-km ^ 2) t_s := by
      have hb : HasDerivAt (fun t : ℝ => t * km ^ 2) (km ^ 2) t_s := by
        have h1 := (hasDerivAt_id t_s).mul_const (km ^ 2)
        have hfn : (fun y : ℝ => id y * km ^ 2) = (fun t : ℝ => t * km ^ 2) := rfl
        rw [hfn] at h1; convert h1 using 1; ring
      have h2 := (hasDerivAt_const t_s (1 : ℝ)).sub hb
      have hfn : ((fun _ : ℝ => (1 : ℝ)) - (fun t : ℝ => t * km ^ 2)) =
          (fun t : ℝ => 1 - t * km ^ 2) := rfl
      rw [hfn] at h2; convert h2 using 1; ring
    have hD : HasDerivAt D (kp ^ 2 * (1 - t_s * km ^ 2) + (1 - (1 - t_s) * kp ^ 2) * (-km ^ 2)) t_s :=
      hD1.mul hD2
    have hq := hN.div hD (mul_pos hden1_pos hden2_pos).ne'
    have hnum_zero : (kp ^ 2 * km ^ 2 * (1 - 2 * t_s)) * D t_s -
        N t_s * (kp ^ 2 * (1 - t_s * km ^ 2) + (1 - (1 - t_s) * kp ^ 2) * (-km ^ 2)) = 0 := by
      have hfactor : (kp ^ 2 * km ^ 2 * (1 - 2 * t_s)) * D t_s -
          N t_s * (kp ^ 2 * (1 - t_s * km ^ 2) + (1 - (1 - t_s) * kp ^ 2) * (-km ^ 2)) =
          kp ^ 2 * km ^ 2 * ((1 - t_s) ^ 2 * (1 - kp ^ 2) - t_s ^ 2 * (1 - km ^ 2)) := by
        simp only [N, D]; ring
      rw [hfactor]
      have hbal : (1 - t_s) ^ 2 * (1 - kp ^ 2) - t_s ^ 2 * (1 - km ^ 2) = 0 := by
        rw [ht_s, ← hrp2, ← hrm2]
        have hsum : rp + rm ≠ 0 := by linarith
        field_simp [hsum]; ring
      rw [hbal, mul_zero]
    have hfn_eq : N / D = uniaxialLimitKMESq kp km := by funext t; rfl
    rw [hfn_eq, hnum_zero, zero_div] at hq
    exact hq
  exact ⟨huniq, hequiv, hval, hderiv, thm1_b_laminate_limit hkp0 hkp1 hkm0 hkm1 hcpe hcmh hκpσ hμmσ hval⟩

end Theorem1b

end MultiferroicCeiling
