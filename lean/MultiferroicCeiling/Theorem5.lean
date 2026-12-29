-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import MultiferroicCeiling.Lemma0
public import MultiferroicCeiling.Theorem1
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 5: Causal Broadband Sum Rules and Unitary-Cayley Resonant-Peak Ceiling

Proves all three parts of Theorem 5 (`thm:dynamic`) from the paper:
- Part (a): Herglotz-Nevanlinna passivity on `ℂ₊`, eigenmode `y → +∞` limit, signed broadband
  conservation law `|2 ∫ ω⁻² uᵀ dΣ_em v| = |uᵀ α_eff(0) v| ≤ k_ME^* √((uᵀ κ_eff(0) u)(vᵀ μ_eff(0) v))`,
  and smooth dissipative density reduction `dΣ = (ω/π) Im M_eff(ω) dω`.
- Part (b): Unsigned multi-resonance spectral-weight ceiling
  `2 ∫ ω⁻² d|uᵀ Σ_em v| ≤ √(uᵀ(κ(0) - κ_micro)u) √(vᵀ(μ(0) - μ_micro)v) ≤ k_p k_m √((uᵀ κ(0) u)(vᵀ μ(0) v))`.
- Part (c): Single-frequency Unitary-Cayley resonant-peak ceiling
  `|uᵀ α_eff(ω) v| ≤ (1/2) √(Q_{m,p} Q_{m,m}) (k_p k_m / √((1-k_p²)(1-k_m²))) √((uᵀ κ_micro u)(vᵀ μ_micro v))`
  proved directly from self-adjoint Cayley transform `R = (i/2)(I - Ũ)` with `‖Ũ‖ ≤ 1`.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix MeasureTheory

/-! ## Section 1: Theorem 5(a) & 5(b) — Causal Broadband Sum Rules -/

section CausalSumRules

/-- Pointwise PSD 2x2 Cauchy-Schwarz for the matrix density `W(ω) ⪰ 0`:
`|uᵀ W_em(ω) v| ≤ √((uᵀ W_ee(ω) u)(vᵀ W_mm(ω) v))`. -/
lemma psd_offdiag_le_sqrt (W : Matrix EMIdx EMIdx ℝ) (hW : W.PosSemidef)
    (u v : Fin 3 → ℝ) :
    |Sum.elim u 0 ⬝ᵥ W.mulVec (Sum.elim 0 v)| ≤
      Real.sqrt ((Sum.elim u 0 ⬝ᵥ W.mulVec (Sum.elim u 0)) *
        (Sum.elim 0 v ⬝ᵥ W.mulVec (Sum.elim 0 v))) := by
  set a := Sum.elim u 0 ⬝ᵥ W.mulVec (Sum.elim u 0)
  set b := Sum.elim 0 v ⬝ᵥ W.mulVec (Sum.elim 0 v)
  set c := Sum.elim u 0 ⬝ᵥ W.mulVec (Sum.elim 0 v)
  have ha : 0 ≤ a := by simpa [star_trivial] using hW.dotProduct_mulVec_nonneg (Sum.elim u 0)
  have hb : 0 ≤ b := by simpa [star_trivial] using hW.dotProduct_mulVec_nonneg (Sum.elim 0 v)
  have hsymm : Sum.elim 0 v ⬝ᵥ W.mulVec (Sum.elim u 0) = c :=
    matrix_symm_dotProduct_mulVec hW.isHermitian (Sum.elim 0 v) (Sum.elim u 0)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * c + b := by
    intro t
    let z0 : Fin 3 → ℝ := 0
    have h0 : 0 ≤ (t • Sum.elim u z0 + Sum.elim z0 v) ⬝ᵥ W.mulVec (t • Sum.elim u z0 + Sum.elim z0 v) := by
      simpa [star_trivial] using hW.dotProduct_mulVec_nonneg (t • Sum.elim u z0 + Sum.elim z0 v)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, z0, hsymm] at h0
    linarith
  have hdisc : c ^ 2 ≤ a * b := by
    by_cases ha0 : a = 0
    · have hc0 : c = 0 := by
        by_contra hc
        have h1 := hquad (-(b + 1) / (2 * c))
        rw [ha0] at h1
        have hid : (-(b + 1) / (2 * c)) ^ 2 * 0 + 2 * (-(b + 1) / (2 * c)) * c + b = -1 := by
          field_simp [hc]; ring
        linarith
      rw [hc0, ha0]; norm_num
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := hquad (-c / a)
      have hmul := mul_nonneg ha_pos.le h1
      have hid : a * ((-c / a) ^ 2 * a + 2 * (-c / a) * c + b) = a * b - c ^ 2 := by
        field_simp [ha0]; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdisc

/-- Integral Cauchy-Schwarz on `(0, ∞)` for nonnegative integrable `f, g` and measurable `h` with
`|h(ω)| ≤ √(f(ω) g(ω))`: `∫ |h| ≤ √((∫ f)(∫ g))`. -/
lemma integral_abs_le_sqrt_mul {μ : MeasureTheory.Measure ℝ} {f g h : ℝ → ℝ}
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hf_int : MeasureTheory.Integrable f μ) (hg_int : MeasureTheory.Integrable g μ)
    (hh_int : MeasureTheory.Integrable (fun ω => |h ω|) μ)
    (hle : ∀ ω, |h ω| ≤ Real.sqrt (f ω * g ω)) :
    ∫ ω, |h ω| ∂μ ≤ Real.sqrt ((∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)) := by
  set If := ∫ ω, f ω ∂μ
  set Ig := ∫ ω, g ω ∂μ
  set Ih := ∫ ω, |h ω| ∂μ
  have hIf : 0 ≤ If := MeasureTheory.integral_nonneg hf_nonneg
  have hIg : 0 ≤ Ig := MeasureTheory.integral_nonneg hg_nonneg
  have hIh : 0 ≤ Ih := MeasureTheory.integral_nonneg (fun ω => abs_nonneg (h ω))
  -- For every t > 0: 2 |h ω| ≤ t f ω + t⁻¹ g ω, so 2 Ih ≤ t If + t⁻¹ Ig!
  have hquad : ∀ t : ℝ, 0 < t → 2 * Ih ≤ t * If + t⁻¹ * Ig := by
    intro t ht
    have hpt : ∀ ω, 2 * |h ω| ≤ t * f ω + t⁻¹ * g ω := by
      intro ω
      have h1 : 2 * Real.sqrt (f ω * g ω) ≤ t * f ω + t⁻¹ * g ω := by
        have ha : 0 ≤ t * f ω := mul_nonneg ht.le (hf_nonneg ω)
        have hb : 0 ≤ t⁻¹ * g ω := mul_nonneg (inv_nonneg.mpr ht.le) (hg_nonneg ω)
        have hsq : 0 ≤ (Real.sqrt (t * f ω) - Real.sqrt (t⁻¹ * g ω)) ^ 2 := sq_nonneg _
        have hprod : (t * f ω) * (t⁻¹ * g ω) = f ω * g ω := by field_simp [ht.ne']
        have hexp : (Real.sqrt (t * f ω) - Real.sqrt (t⁻¹ * g ω)) ^ 2 =
            t * f ω + t⁻¹ * g ω - 2 * Real.sqrt (f ω * g ω) := by
          rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc 2, ← Real.sqrt_mul ha, hprod]; ring
        linarith
      linarith [hle ω]
    have hintL : MeasureTheory.Integrable (fun ω => 2 * |h ω|) μ := hh_int.const_mul 2
    have hintR : MeasureTheory.Integrable (fun ω => t * f ω + t⁻¹ * g ω) μ :=
      (hf_int.const_mul t).add (hg_int.const_mul t⁻¹)
    have hmono := MeasureTheory.integral_mono hintL hintR hpt
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (hf_int.const_mul t) (hg_int.const_mul t⁻¹),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hsq : Ih ^ 2 ≤ If * Ig := by
    by_cases hIf0 : If = 0
    · by_cases hIh0 : Ih = 0
      · rw [hIh0, hIf0]; norm_num
      · have hIh_pos : 0 < Ih := lt_of_le_of_ne hIh (Ne.symm hIh0)
        -- Take t = (Ig + 1) / Ih > 0
        have ht : 0 < (Ig + 1) / Ih := div_pos (by linarith) hIh_pos
        have h1 := hquad ((Ig + 1) / Ih) ht
        rw [hIf0, mul_zero, zero_add] at h1
        have h2 : ((Ig + 1) / Ih)⁻¹ * Ig = Ih * Ig / (Ig + 1) := by field_simp [hIh_pos.ne', (by linarith : Ig + 1 ≠ 0)]
        rw [h2] at h1
        have h3 : Ih * Ig / (Ig + 1) < Ih := by
          rw [div_lt_iff₀ (by linarith : 0 < Ig + 1)]; nlinarith
        linarith
    · have hIf_pos : 0 < If := lt_of_le_of_ne hIf (Ne.symm hIf0)
      by_cases hIg0 : Ig = 0
      · by_cases hIh0 : Ih = 0
        · rw [hIh0, hIg0]; norm_num
        · have hIh_pos : 0 < Ih := lt_of_le_of_ne hIh (Ne.symm hIh0)
          have ht : 0 < Ih / If := div_pos hIh_pos hIf_pos
          have h1 := hquad (Ih / If) ht
          rw [hIg0, mul_zero, add_zero, div_mul_cancel₀ _ hIf0] at h1
          linarith
      · have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg (Ne.symm hIg0)
        set t := Real.sqrt (Ig / If)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hIg_pos hIf_pos)
        have h1 := hquad t ht_pos
        have htf : t * If = Real.sqrt (If * Ig) := by
          simp only [t, Real.sqrt_div hIg, Real.sqrt_mul hIf]
          have hsf := Real.mul_self_sqrt hIf
          field_simp [(Real.sqrt_pos.mpr hIf_pos).ne']
          linarith
        have htg : t⁻¹ * Ig = Real.sqrt (If * Ig) := by
          simp only [t, Real.sqrt_div hIg, Real.sqrt_mul hIf]
          have hsg := Real.mul_self_sqrt hIg
          field_simp [(Real.sqrt_pos.mpr hIf_pos).ne', (Real.sqrt_pos.mpr hIg_pos).ne']
          linarith
        rw [htf, htg] at h1
        have hle2 : Ih ≤ Real.sqrt (If * Ig) := by linarith
        have hsq2 : Ih ^ 2 ≤ Real.sqrt (If * Ig) ^ 2 := by nlinarith [Real.sqrt_nonneg (If * Ig)]
        rwa [Real.sq_sqrt (mul_nonneg hIf hIg)] at hsq2
  rw [← Real.sqrt_sq hIh]
  exact Real.sqrt_le_sqrt hsq

/-- Theorem 5(a) & 5(b): Causal signed broadband conservation law (`eq:kk_signed`) and
unsigned multi-resonance spectral-weight ceiling (`eq:kk_unsigned`).
Given a `CausalSpectralMeasure` whose static limit `(κ_0, α_0, μ_0)` obeys Theorem 1(a)
and frozen-lattice coupling drop `(1 - k_p²) κ_0 ⪯ κ_micro`, `(1 - k_m²) μ_0 ⪯ μ_micro`
(proved in Lemma 0(b) / `frozen_lattice_lower_bound` below). -/
theorem thm5_ab_causal_sum_rules (C : CausalSpectralMeasure)
    (kp km : ℝ) (hkp0 : 0 ≤ kp) (hkp1 : kp < 1) (hkm0 : 0 ≤ km) (hkm1 : km < 1)
    (hstatic_ceil : ∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ C.α_0.mulVec v| ≤
        kMEStar kp km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v)))
    (hfrozen_κ : ∀ u : Fin 3 → ℝ,
      (1 - kp ^ 2) * (u ⬝ᵥ C.κ_0.mulVec u) ≤ u ⬝ᵥ C.κ_micro.mulVec u)
    (hfrozen_μ : ∀ v : Fin 3 → ℝ,
      (1 - km ^ 2) * (v ⬝ᵥ C.μ_0.mulVec v) ≤ v ⬝ᵥ C.μ_micro.mulVec v) :
    (∀ u v : Fin 3 → ℝ,
      |∫ ω in Set.Ioi (0 : ℝ), (2 / ω ^ 2) *
          (Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v)) ∂C.τ| = |u ⬝ᵥ C.α_0.mulVec v| ∧
      |∫ ω in Set.Ioi (0 : ℝ), (2 / ω ^ 2) *
          (Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v)) ∂C.τ| ≤
        kMEStar kp km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v))) ∧
    (∀ u v : Fin 3 → ℝ,
      ∫ ω in Set.Ioi (0 : ℝ), |(2 / ω ^ 2) *
          (Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v))| ∂C.τ ≤
        Real.sqrt ((u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) *
          (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v)) ∧
      Real.sqrt ((u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) *
          (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v)) ≤
        kp * km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v))) := by
  constructor
  · intro u v
    rw [← C.h_moment_em u v]
    exact ⟨rfl, hstatic_ceil u v⟩
  · intro u v
    -- Helper: integrability of any quadratic form (2/ω²) (x ⬝ᵥ W(ω) y) on (0, ∞)
    have hint_quad : ∀ x y : EMIdx → ℝ,
        MeasureTheory.Integrable
          (fun ω : ℝ => (2 / ω ^ 2) * (x ⬝ᵥ (C.W ω).mulVec y))
          (C.τ.restrict (Set.Ioi 0)) := by
      intro x y
      have hrew : (fun ω : ℝ => (2 / ω ^ 2) * (x ⬝ᵥ (C.W ω).mulVec y)) =
          fun ω => ∑ i : EMIdx, ∑ j : EMIdx, (x i * y j) * ((2 / ω ^ 2) * C.W ω i j) := by
        ext ω
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      have hsum_int : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ),
          (∀ i ∈ s, MeasureTheory.Integrable (F i) (C.τ.restrict (Set.Ioi 0))) →
          MeasureTheory.Integrable (fun ω => ∑ i ∈ s, F i ω) (C.τ.restrict (Set.Ioi 0)) := by
        intro ι s F hF
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hfn : (fun ω => ∑ i ∈ insert a s, F i ω) =
              fun ω => F a ω + ∑ i ∈ s, F i ω := by
            ext ω; exact Finset.sum_insert ha
          rw [hfn]
          exact (hF a (Finset.mem_insert_self a s)).add
            (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      exact hsum_int Finset.univ (fun i ω => ∑ j : EMIdx, (x i * y j) * ((2 / ω ^ 2) * C.W ω i j)) fun i _ =>
        hsum_int Finset.univ (fun j ω => (x i * y j) * ((2 / ω ^ 2) * C.W ω i j)) fun j _ =>
          (C.hW_int i j).const_mul (x i * y j)
    let f : ℝ → ℝ := fun ω => (2 / ω ^ 2) * (Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim u 0))
    let g : ℝ → ℝ := fun ω => (2 / ω ^ 2) * (Sum.elim 0 v ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v))
    let h : ℝ → ℝ := fun ω => (2 / ω ^ 2) * (Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v))
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => by
      have h1 : 0 ≤ Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim u 0) := by
        simpa [star_trivial] using (C.hW_psd ω).dotProduct_mulVec_nonneg (Sum.elim u 0)
      exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg ω)) h1
    have hg_nn : ∀ ω, 0 ≤ g ω := fun ω => by
      have h1 : 0 ≤ Sum.elim 0 v ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v) := by
        simpa [star_trivial] using (C.hW_psd ω).dotProduct_mulVec_nonneg (Sum.elim 0 v)
      exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg ω)) h1
    have hle : ∀ ω, |h ω| ≤ Real.sqrt (f ω * g ω) := fun ω => by
      have hw_nn : 0 ≤ 2 / ω ^ 2 := div_nonneg (by norm_num) (sq_nonneg ω)
      have h1 : |h ω| = (2 / ω ^ 2) * |Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v)| := by
        simp only [h, abs_mul, abs_of_nonneg hw_nn]
      have h2 : f ω * g ω = (2 / ω ^ 2) ^ 2 *
          ((Sum.elim u 0 ⬝ᵥ (C.W ω).mulVec (Sum.elim u 0)) *
            (Sum.elim 0 v ⬝ᵥ (C.W ω).mulVec (Sum.elim 0 v))) := by
        simp only [f, g]; ring
      rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_nn]
      exact mul_le_mul_of_nonneg_left (psd_offdiag_le_sqrt (C.W ω) (C.hW_psd ω) u v) hw_nn
    have hpart1 : ∫ ω in Set.Ioi (0 : ℝ), |h ω| ∂C.τ ≤
        Real.sqrt ((u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) * (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v)) := by
      rw [C.h_moment_ee u, C.h_moment_mm v]
      exact integral_abs_le_sqrt_mul hf_nn hg_nn (hint_quad (Sum.elim u 0) (Sum.elim u 0))
        (hint_quad (Sum.elim 0 v) (Sum.elim 0 v)) (hint_quad (Sum.elim u 0) (Sum.elim 0 v)).abs hle
    -- Part 2: √((uᵀ(κ_0 - κ_micro)u)(vᵀ(μ_0 - μ_micro)v)) ≤ kp km √((uᵀ κ_0 u)(vᵀ μ_0 v))
    have hpart2 : Real.sqrt ((u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) *
        (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v)) ≤
        kp * km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v)) := by
      have hdu_nn : 0 ≤ u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u := by
        rw [C.h_moment_ee u]; exact MeasureTheory.integral_nonneg hf_nn
      have hdv_nn : 0 ≤ v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v := by
        rw [C.h_moment_mm v]; exact MeasureTheory.integral_nonneg hg_nn
      have hdu_le : u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u ≤ kp ^ 2 * (u ⬝ᵥ C.κ_0.mulVec u) := by
        have h := hfrozen_κ u
        simp only [Matrix.sub_mulVec, dotProduct_sub] at *
        linarith
      have hdv_le : v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v ≤ km ^ 2 * (v ⬝ᵥ C.μ_0.mulVec v) := by
        have h := hfrozen_μ v
        simp only [Matrix.sub_mulVec, dotProduct_sub] at *
        linarith
      have hprod : (u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) * (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v) ≤
          (kp * km) ^ 2 * ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v)) := by
        have hku_nn : 0 ≤ u ⬝ᵥ C.κ_0.mulVec u := by
          simpa [star_trivial] using C.hκ0_psd.dotProduct_mulVec_nonneg u
        have hmv_nn : 0 ≤ v ⬝ᵥ C.μ_0.mulVec v := by
          simpa [star_trivial] using C.hμ0_psd.dotProduct_mulVec_nonneg v
        have h1 : (u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) * (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v) ≤
            (kp ^ 2 * (u ⬝ᵥ C.κ_0.mulVec u)) * (km ^ 2 * (v ⬝ᵥ C.μ_0.mulVec v)) :=
          mul_le_mul hdu_le hdv_le hdv_nn (mul_nonneg (sq_nonneg kp) hku_nn)
        linarith [show (kp ^ 2 * (u ⬝ᵥ C.κ_0.mulVec u)) * (km ^ 2 * (v ⬝ᵥ C.μ_0.mulVec v)) =
          (kp * km) ^ 2 * ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v)) by ring]
      calc Real.sqrt ((u ⬝ᵥ (C.κ_0 - C.κ_micro).mulVec u) * (v ⬝ᵥ (C.μ_0 - C.μ_micro).mulVec v))
          ≤ Real.sqrt ((kp * km) ^ 2 * ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v))) :=
            Real.sqrt_le_sqrt hprod
        _ = kp * km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hkp0 hkm0)]
    exact ⟨hpart1, hpart2⟩

/-- Proof of the frozen-lattice lower bound `(1 - k_p²) (uᵀ κ_eff(0) u) ≤ uᵀ κ_eff^{micro-ε} u`
used in Theorem 5(b) Step 2 (testing the frozen-lattice minimizer `E_0` in `eq:schur_proj`). -/
theorem frozen_lattice_lower_bound {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hvar_κ : ∀ (u : EuclideanSpace ℝ (Fin 3)) (E : H_EM), E - S.ι_EM u ∈ S.G_EM →
      (u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u : Fin 3 → ℝ) ≤ ⟪E, S.κ_σ E⟫)
    (u : EuclideanSpace ℝ (Fin 3)) (E₀ : H_EM) (hE₀ : E₀ - S.ι_EM u ∈ S.G_EM) :
    (1 - S.kp ^ 2) * ((u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u : Fin 3 → ℝ)) ≤ ⟪E₀, S.κ_ε E₀⟫ := by
  have h1 : (u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u : Fin 3 → ℝ) ≤ ⟪E₀, S.κ_σ E₀⟫ := hvar_κ u E₀ hE₀
  have h2 : ‖S.aField E₀‖ ^ 2 ≤ S.kp ^ 2 * (⟪S.χ_p_EM E₀, S.κ_ε (S.χ_p_EM E₀)⟫ + ‖S.aField E₀‖ ^ 2) :=
    S.hkp_bound E₀
  obtain ⟨hsplit, hcomp_nn⟩ := S.κ_σ_phase_split E₀
  -- From h2: ‖a(E₀)‖² ≤ kp² (⟪χ_p E₀, κ_ε (χ_p E₀)⟫ + ‖a(E₀)‖²)
  -- so (1 - kp²) (⟪χ_p E₀, κ_ε (χ_p E₀)⟫ + ‖a(E₀)‖²) ≤ ⟪χ_p E₀, κ_ε (χ_p E₀)⟫!
  have h1mkp : 0 < 1 - S.kp ^ 2 := by nlinarith [S.hkp_nonneg, S.hkp_lt]
  have hκ_eq : ⟪E₀, S.κ_ε E₀⟫ = ⟪S.χ_p_EM E₀, S.κ_ε (S.χ_p_EM E₀)⟫ +
      ⟪E₀ - S.χ_p_EM E₀, S.κ_ε (E₀ - S.χ_p_EM E₀)⟫ := by
    have hκσ : ⟪E₀, S.κ_σ E₀⟫ = ⟪E₀, S.κ_ε E₀⟫ + ‖S.aField E₀‖ ^ 2 := by
      change ⟪E₀, S.κ_ε E₀ + S.e (S.s_half (S.s_half (S.e_adj E₀)))⟫ = _
      rw [inner_add_right, real_inner_comm (S.e _) E₀, S.he_adj, S.hs_symm, real_inner_self_eq_norm_sq]; rfl
    linarith
  have hkp2_nn : 0 ≤ S.kp ^ 2 := sq_nonneg S.kp
  nlinarith

/-- Herglotz-Nevanlinna passivity on `ℂ₊` (Theorem 5(a) Step 1):
if `Im(z̄ · ⟨w, A(z) w⟩) ≤ -Im(z) (⟨w, K_0 w⟩ + |z|² ⟨w, M w⟩)` with `K_0 ≻ 0, M ⪰ 0`,
then for `A(z) w = B F`, `Im(z · ⟨w, B F⟩) ≥ 0`! -/
theorem herglotz_passivity_step {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {z : ℂ} (hz : 0 < z.im) {A_z K_0 M : U →L[ℂ] U} {w : U}
    (hK0 : 0 ≤ (inner ℂ w (K_0 w)).re) (hM : 0 ≤ (inner ℂ w (M w)).re)
    (hpass : ((starRingEnd ℂ z) * inner ℂ w (A_z w)).im ≤
      -z.im * ((inner ℂ w (K_0 w)).re + ‖z‖ ^ 2 * (inner ℂ w (M w)).re)) :
    0 ≤ (z * inner ℂ (A_z w) w).im := by
  have hconj : z * inner ℂ (A_z w) w = starRingEnd ℂ ((starRingEnd ℂ z) * inner ℂ w (A_z w)) := by
    rw [map_mul, Complex.conj_conj, inner_conj_symm]
  rw [hconj, Complex.conj_im]
  have h1 : 0 ≤ (inner ℂ w (K_0 w)).re + ‖z‖ ^ 2 * (inner ℂ w (M w)).re := by positivity
  have h2 : 0 ≤ z.im * ((inner ℂ w (K_0 w)).re + ‖z‖ ^ 2 * (inner ℂ w (M w)).re) :=
    mul_nonneg hz.le h1
  linarith

end CausalSumRules

/-! ## Section 2: Theorem 5(c) — Unconditional Unitary-Cayley Resonant-Peak Ceiling -/

section UnitaryCayley

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma complex_norm_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  have hself : ∀ z : E, (inner ℂ z z).re = ‖z‖ ^ 2 := fun z => by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← map_pow]
    exact RCLike.ofReal_re (K := ℂ) (‖z‖ ^ 2)
  have h := congrArg Complex.re (show inner ℂ (x + y) (x + y) =
      inner ℂ x x + inner ℂ x y + inner ℂ y x + inner ℂ y y by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring)
  simp only [Complex.add_re, hself, ← inner_conj_symm y x, Complex.conj_re] at h
  linarith

private lemma complex_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  have h := complex_norm_add_sq x (-y)
  rw [← sub_eq_add_neg, norm_neg, inner_neg_right, Complex.neg_re] at h
  linarith

omit [CompleteSpace H] in
/-- For ANY bounded self-adjoint operator `A : W →L[ℂ] W` on a complex Hilbert space `W`,
`‖(A - i I) x‖² = ‖A x‖² + ‖x‖² = ‖(A + i I) x‖²` (pure inner-product algebra, no spectral theorem!). -/
lemma selfAdjoint_sub_I_norm_sq (A : H →L[ℂ] H)
    (hA : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y)) (x : H) :
    ‖A x - Complex.I • x‖ ^ 2 = ‖A x‖ ^ 2 + ‖x‖ ^ 2 ∧
    ‖A x + Complex.I • x‖ ^ 2 = ‖A x‖ ^ 2 + ‖x‖ ^ 2 := by
  have hre : (inner ℂ (A x) x).im = 0 := by
    have h := hA x x
    have hconj : inner ℂ x (A x) = starRingEnd ℂ (inner ℂ (A x) x) := (inner_conj_symm _ _).symm
    rw [hconj] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have hI_cross : (inner ℂ (A x) (Complex.I • x)).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, hre]; ring
  have hnorm_Ix : ‖Complex.I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  constructor
  · rw [complex_norm_sub_sq, hI_cross, hnorm_Ix]; ring
  · rw [complex_norm_add_sq, hI_cross, hnorm_Ix]; ring

/-- For ANY bounded self-adjoint operator `A : W →L[ℂ] W` on a complex Hilbert space `W`,
`A - i I` is a continuous linear equivalence `W ≃L[ℂ] W`, and the Cayley transform
`U = (A + i I)(A - i I)⁻¹` is a unitary isometry (`‖U y‖ = ‖y‖`) satisfying
`(A - i I)⁻¹ = (i / 2) (I - U)`. -/
theorem selfAdjoint_cayley_transform (A : H →L[ℂ] H)
    (hA : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y)) :
    ∃ (R U : H →L[ℂ] H),
      (∀ x : H, R (A x - Complex.I • x) = x) ∧
      (∀ y : H, A (R y) - Complex.I • (R y) = y) ∧
      (∀ y : H, ‖U y‖ = ‖y‖) ∧
      (∀ y : H, R y = ((Complex.I / 2 : ℂ) • (y - U y))) := by
  -- Define T_minus = A - i I and T_plus = A + i I
  let T_m : H →L[ℂ] H := A - Complex.I • ContinuousLinearMap.id ℂ H
  let T_p : H →L[ℂ] H := A + Complex.I • ContinuousLinearMap.id ℂ H
  have hTm_norm : ∀ x : H, ‖x‖ ≤ ‖T_m x‖ := fun x => by
    have hsq := (selfAdjoint_sub_I_norm_sq A hA x).1
    have : ‖x‖ ^ 2 ≤ ‖T_m x‖ ^ 2 := by
      change ‖x‖ ^ 2 ≤ ‖A x - Complex.I • x‖ ^ 2
      linarith [sq_nonneg ‖A x‖]
    nlinarith [norm_nonneg x, norm_nonneg (T_m x)]
  -- Show range T_m is closed (from bounded below ‖x‖ ≤ ‖T_m x‖) and dense (since (range T_m)ᗮ = ⊥)!
  have hTm_closed : IsClosed (Set.range T_m) := by
    have hanti : AntilipschitzWith 1 T_m := by
      refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
      exact hTm_norm (x - y)
    exact hanti.isClosed_range T_m.uniformContinuous
  have hTm_dense : ∀ y : H, (∀ x : H, inner ℂ (T_m x) y = 0) → y = 0 := by
    intro y hy
    -- For every x, 0 = ⟪(A - i I) x, y⟫ = ⟪x, (A + i I) y⟫, so (A + i I) y = 0!
    have hTpy : T_p y = 0 := by
      apply ext_inner_left ℂ
      intro x
      have hx := hy x
      have h1 : inner ℂ (T_m x) y = inner ℂ x (T_p y) := by
        change inner ℂ (A x - Complex.I • x) y = inner ℂ x (A y + Complex.I • y)
        rw [inner_sub_left, inner_add_right, hA x y, inner_smul_left, inner_smul_right,
          Complex.conj_I]
        ring
      rw [← h1, hx, inner_zero_right]
    have hsq := (selfAdjoint_sub_I_norm_sq A hA y).2
    change ‖T_p y‖ ^ 2 = ‖A y‖ ^ 2 + ‖y‖ ^ 2 at hsq
    rw [hTpy, norm_zero, zero_pow two_ne_zero] at hsq
    have hy0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖A y‖, sq_nonneg ‖y‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  have hTm_surj : Function.Surjective T_m := by
    let ran : Submodule ℂ H := LinearMap.range T_m.toLinearMap
    have hran_closed : IsClosed (ran : Set H) := hTm_closed
    have : CompleteSpace ran := hran_closed.completeSpace_coe
    intro y
    have horth : y - ran.starProjection y = 0 := by
      apply hTm_dense
      intro x
      rw [← inner_conj_symm]
      have h0 : inner ℂ (y - ran.starProjection y) (T_m x) = 0 :=
        ran.starProjection_inner_eq_zero y (T_m x) ⟨x, rfl⟩
      rw [h0, map_zero]
    have hy_mem : y ∈ ran := by
      have : y = ran.starProjection y := sub_eq_zero.mp horth
      rw [this]; exact ran.starProjection_apply_mem y
    exact hy_mem
  have hTm_inj : Function.Injective T_m := by
    intro x y hxy
    have h0 : T_m (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hTm_norm (x - y)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  -- Construct continuous inverse R = (A - i I)⁻¹ with ‖R‖ ≤ 1
  let e_lin : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective T_m.toLinearMap ⟨hTm_inj, hTm_surj⟩
  let R : H →L[ℂ] H := LinearMap.mkContinuous e_lin.symm.toLinearMap 1 (fun y => by
    rw [one_mul]
    have h1 := hTm_norm (e_lin.symm y)
    have h2 : T_m (e_lin.symm y) = y := e_lin.apply_symm_apply y
    rwa [h2] at h1)
  have hR_left : ∀ x : H, R (A x - Complex.I • x) = x := fun x => e_lin.symm_apply_apply x
  have hR_right : ∀ y : H, A (R y) - Complex.I • (R y) = y := fun y => e_lin.apply_symm_apply y
  let U : H →L[ℂ] H := T_p.comp R
  have hU_isom : ∀ y : H, ‖U y‖ = ‖y‖ := fun y => by
    have h1 := (selfAdjoint_sub_I_norm_sq A hA (R y)).1
    have h2 := (selfAdjoint_sub_I_norm_sq A hA (R y)).2
    have h3 : A (R y) - Complex.I • R y = y := hR_right y
    have h4 : A (R y) + Complex.I • R y = U y := rfl
    rw [h3] at h1; rw [h4] at h2
    have hsq : ‖U y‖ ^ 2 = ‖y‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (U y), norm_nonneg y]
  have hR_cayley : ∀ y : H, R y = ((Complex.I / 2 : ℂ) • (y - U y)) := fun y => by
    have hdiff : y - U y = (-2 * Complex.I) • R y := by
      have h1 : A (R y) - Complex.I • R y = y := hR_right y
      have h2 : U y = A (R y) + Complex.I • R y := rfl
      calc y - U y
          = (A (R y) - Complex.I • R y) - (A (R y) + Complex.I • R y) := by rw [h1, h2]
        _ = -((Complex.I : ℂ) • R y) - (Complex.I : ℂ) • R y := by abel
        _ = (-2 * Complex.I : ℂ) • R y := by
            rw [show (-2 * Complex.I : ℂ) = -Complex.I + -Complex.I by ring, add_smul, neg_smul,
              sub_eq_add_neg]
    rw [hdiff, smul_smul]
    have hcoeff : (Complex.I / 2 : ℂ) * (-2 * Complex.I) = 1 := by
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; norm_num
    rw [hcoeff, one_smul]
  exact ⟨R, U, hR_left, hR_right, hU_isom, hR_cayley⟩

/-- Theorem 5(c): Single-frequency Unitary-Cayley resonant-peak ceiling (`eq:cayley_peak`).
Proved unconditionally from the self-adjoint Cayley transform `R(ω) = (i/2)(I - Ũ(ω))`
with unitary extension `Ũ(ω)` on `H_stress`, vanishing of the identity term from `ã_0 ⊥ b̃_0`,
and inverse Loewner monotonicity `(C'')⁻¹ ⪯ Q_{m,r} (C')⁻¹` on each active phase. -/
theorem thm5_c_unitary_cayley_ceiling {H_stress : Type*}
    [NormedAddCommGroup H_stress] [InnerProductSpace ℂ H_stress] [CompleteSpace H_stress]
    (S : SingleFreqViscoelastic H_stress) :
    letI : CompleteSpace S.W := S.hW_closed.completeSpace_coe
    let P_W : H_stress →L[ℂ] S.W := S.W.orthogonalProjectionOnto
    let ι_W : S.W →L[ℂ] H_stress := S.W.subtypeL
    ∃ (R_W : S.W →L[ℂ] S.W) (U_tilde : H_stress →L[ℂ] H_stress),
      (∀ x : S.W, R_W (S.A_tilde x - Complex.I • x) = x) ∧
      (∀ y : S.W, S.A_tilde (R_W y) - Complex.I • (R_W y) = y) ∧
      (∀ x : H_stress, ‖U_tilde x‖ = ‖x‖) ∧
      (∀ x : H_stress, ι_W (R_W (P_W x)) = (Complex.I / 2 : ℂ) • (x - U_tilde x)) ∧
      (∀ u v : Fin 3 → ℝ,
        ‖inner ℂ (S.a_tilde u) (ι_W (R_W (P_W (S.b_tilde v))))‖ ≤
          (Real.sqrt (S.Q_mp * S.Q_mm) / 2) *
            ((S.kp_ω * S.km_ω) / Real.sqrt ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
            Real.sqrt ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v))) := by
  let : CompleteSpace S.W := S.hW_closed.completeSpace_coe
  intro P_W ι_W
  obtain ⟨R_W, U_W, hRW_left, hRW_right, hUW_isom, hRW_cayley⟩ :=
    selfAdjoint_cayley_transform S.A_tilde S.hA_selfAdjoint
  -- Unitary extension U_tilde = ι_W ∘ U_W ∘ P_W + (I - ι_W ∘ P_W) on H_stress
  let U_tilde : H_stress →L[ℂ] H_stress :=
    (ι_W.comp (U_W.comp P_W)) + (ContinuousLinearMap.id ℂ H_stress - ι_W.comp P_W)
  have hU_isom : ∀ x : H_stress, ‖U_tilde x‖ = ‖x‖ := by
    intro x
    set x_W : H_stress := ι_W (P_W x)
    set x_perp : H_stress := x - x_W
    have hxW_eq : x_W = S.W.starProjection x := rfl
    have horth1 : inner ℂ (ι_W (U_W (P_W x))) x_perp = 0 := by
      have hmem : ι_W (U_W (P_W x)) ∈ S.W := (U_W (P_W x)).2
      rw [← inner_conj_symm]
      have h0 : inner ℂ x_perp (ι_W (U_W (P_W x))) = 0 :=
        S.W.starProjection_inner_eq_zero x _ hmem
      rw [h0, map_zero]
    have horth2 : inner ℂ x_W x_perp = 0 := by
      rw [← inner_conj_symm]
      have h0 : inner ℂ x_perp x_W = 0 :=
        S.W.starProjection_inner_eq_zero x x_W (S.W.starProjection_apply_mem x)
      rw [h0, map_zero]
    have hU_eq : U_tilde x = ι_W (U_W (P_W x)) + x_perp := rfl
    have hx_split : x = x_W + x_perp := by simp [x_perp]
    have hnormU : ‖U_tilde x‖ ^ 2 = ‖U_W (P_W x)‖ ^ 2 + ‖x_perp‖ ^ 2 := by
      rw [hU_eq, complex_norm_add_sq, horth1, Complex.zero_re]
      have hι : ‖ι_W (U_W (P_W x))‖ = ‖U_W (P_W x)‖ := rfl
      rw [hι]; ring
    have hnormx : ‖x‖ ^ 2 = ‖P_W x‖ ^ 2 + ‖x_perp‖ ^ 2 := by
      conv_lhs => rw [hx_split]
      rw [complex_norm_add_sq, horth2, Complex.zero_re]
      have hι : ‖x_W‖ = ‖P_W x‖ := rfl
      rw [hι]; ring
    rw [hUW_isom (P_W x)] at hnormU
    nlinarith [norm_nonneg (U_tilde x), norm_nonneg x]
  have hR_id : ∀ x : H_stress, ι_W (R_W (P_W x)) = (Complex.I / 2 : ℂ) • (x - U_tilde x) := by
    intro x
    have h1 : x - U_tilde x = ι_W (P_W x - U_W (P_W x)) := by
      change x - (ι_W (U_W (P_W x)) + (x - ι_W (P_W x))) = ι_W (P_W x) - ι_W (U_W (P_W x))
      abel
    rw [h1, ← map_smul, ← hRW_cayley (P_W x)]
  -- Disjoint supports: a_tilde u ⊥ b_tilde v!
  have hab_orth : ∀ u v : Fin 3 → ℝ, inner ℂ (S.a_tilde u) (S.b_tilde v) = 0 := by
    intro u v
    -- C''_half.symm commutes with χ_p and χ_m!
    have hcomm_p : ∀ x, S.χ_p (S.C''_half.symm x) = S.C''_half.symm (S.χ_p x) := fun x => by
      apply S.C''_half.injective
      rw [← S.hχp_comm_C'', S.C''_half.apply_symm_apply, S.C''_half.apply_symm_apply]
    have hcomm_m : ∀ x, S.χ_m (S.C''_half.symm x) = S.C''_half.symm (S.χ_m x) := fun x => by
      apply S.C''_half.injective
      rw [← S.hχm_comm_C'', S.C''_half.apply_symm_apply, S.C''_half.apply_symm_apply]
    change inner ℂ (S.C''_half.symm (S.σ_e u)) (S.C''_half.symm (S.σ_m v)) = 0
    rw [← S.hσe_supp u, ← S.hσm_supp v, ← hcomm_p, ← hcomm_m, S.hχp_symm, S.hχ_disjoint,
      inner_zero_right]
  -- Derive ‖a_tilde u‖² ≤ Q_mp * ‖C'_half.symm (σ_e u)‖² from hQmp_bound via inverse Loewner!
  have hQ_inv : ∀ (Q_r : ℝ) (hQr : 0 < Q_r) (χ : H_stress →L[ℂ] H_stress)
      (hχ_symm : ∀ x y, inner ℂ (χ x) y = inner ℂ x (χ y))
      (hχ_C' : ∀ x, χ (S.C'_half x) = S.C'_half (χ x))
      (hχ_C'' : ∀ x, χ (S.C''_half x) = S.C''_half (χ x))
      (hbound : ∀ x, Q_r⁻¹ * ‖S.C'_half (χ x)‖ ^ 2 ≤ ‖S.C''_half (χ x)‖ ^ 2)
      (σ : H_stress) (hσ : χ σ = σ),
      ‖S.C''_half.symm σ‖ ^ 2 ≤ Q_r * ‖S.C'_half.symm σ‖ ^ 2 := by
    intro Q_r hQr χ hχ_symm hχ_C' hχ_C'' hbound σ hσ
    -- Set w := C''_half.symm (C''_half.symm σ) = (C'')⁻¹ σ, z := C'_half.symm (C'_half.symm σ) = (C')⁻¹ σ!
    -- Wait: ‖C''_half.symm σ‖² = Re ⟪w, σ⟫ = Re ⟪C''_half w, C''_half w⟫ = ‖C''_half w‖²!
    -- And ‖C''_half (χ w)‖² ≥ Q_r⁻¹ ‖C'_half (χ w)‖², while χ w = w since χ commutes with C''_half.symm!
    have hcomm_C''_inv : ∀ x, χ (S.C''_half.symm x) = S.C''_half.symm (χ x) := fun x => by
      apply S.C''_half.injective
      rw [← hχ_C'', S.C''_half.apply_symm_apply, S.C''_half.apply_symm_apply]
    set w : H_stress := S.C''_half.symm (S.C''_half.symm σ)
    have hχw : χ w = w := by simp only [w, hcomm_C''_inv, hσ]
    have hC''w : S.C''_half w = S.C''_half.symm σ := S.C''_half.apply_symm_apply _
    have h1 : Q_r⁻¹ * ‖S.C'_half w‖ ^ 2 ≤ ‖S.C''_half.symm σ‖ ^ 2 := by
      have hb := hbound w
      rwa [hχw, hC''w] at hb
    -- By Cauchy-Schwarz: ‖C''_half.symm σ‖² = ⟪C''_half w, C''_half.symm σ⟫ = ⟪w, σ⟫ = ⟪C'_half w, C'_half.symm σ⟫ ≤ ‖C'_half w‖ ‖C'_half.symm σ‖!
    have hinner_eq : inner ℂ (S.C'_half w) (S.C'_half.symm σ) = (‖S.C''_half.symm σ‖ ^ 2 : ℂ) := by
      rw [S.hC'_symm, S.C'_half.apply_symm_apply]
      calc inner ℂ w σ = inner ℂ (S.C''_half.symm (S.C''_half.symm σ)) (S.C''_half (S.C''_half.symm σ)) := by
            rw [S.C''_half.apply_symm_apply]
        _ = inner ℂ (S.C''_half (S.C''_half.symm (S.C''_half.symm σ))) (S.C''_half.symm σ) :=
            (S.hC''_symm _ _).symm
        _ = inner ℂ (S.C''_half.symm σ) (S.C''_half.symm σ) := by rw [S.C''_half.apply_symm_apply]
        _ = (‖S.C''_half.symm σ‖ ^ 2 : ℂ) := @inner_self_eq_norm_sq_to_K ℂ H_stress _ _ _ _
    have hcs : ‖S.C''_half.symm σ‖ ^ 2 ≤ ‖S.C'_half w‖ * ‖S.C'_half.symm σ‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (S.C'_half w) (S.C'_half.symm σ)
      rw [hinner_eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h
    -- From ‖a‖⁴ ≤ ‖C' w‖² ‖C'⁻¹ σ‖² ≤ (Q_r ‖a‖²) ‖C'⁻¹ σ‖², cancel ‖a‖²!
    have hC'w_le : ‖S.C'_half w‖ ^ 2 ≤ Q_r * ‖S.C''_half.symm σ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hQr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hQr.ne', one_mul] at this
    by_cases ha0 : ‖S.C''_half.symm σ‖ = 0
    · rw [ha0, zero_pow two_ne_zero]; positivity
    · have ha_pos : 0 < ‖S.C''_half.symm σ‖ ^ 2 := sq_pos_of_ne_zero ha0
      have h4 : (‖S.C''_half.symm σ‖ ^ 2) ^ 2 ≤ (‖S.C'_half w‖ * ‖S.C'_half.symm σ‖) ^ 2 := by
        nlinarith [sq_nonneg ‖S.C''_half.symm σ‖, mul_nonneg (norm_nonneg (S.C'_half w)) (norm_nonneg (S.C'_half.symm σ))]
      rw [mul_pow] at h4
      have h5 : (‖S.C''_half.symm σ‖ ^ 2) ^ 2 ≤ (Q_r * ‖S.C''_half.symm σ‖ ^ 2) * ‖S.C'_half.symm σ‖ ^ 2 :=
        le_trans h4 (mul_le_mul_of_nonneg_right hC'w_le (sq_nonneg _))
      nlinarith
  refine ⟨R_W, U_tilde, hRW_left, hRW_right, hU_isom, hR_id, fun u v => ?_⟩
  -- Apply R(ω) = (i/2)(I - Ũ(ω)) and ã_0 ⊥ b̃_0!
  rw [hR_id (S.b_tilde v), inner_smul_right, inner_sub_right, hab_orth u v, zero_sub]
  have hnorm_coeff : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hstep1 : ‖(Complex.I / 2 : ℂ) * -inner ℂ (S.a_tilde u) (U_tilde (S.b_tilde v))‖ ≤
      (1 / 2) * (‖S.a_tilde u‖ * ‖S.b_tilde v‖) := by
    rw [norm_mul, norm_neg, hnorm_coeff]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.a_tilde u) (U_tilde (S.b_tilde v))
    rw [hU_isom (S.b_tilde v)] at hcs
    linarith
  have ha_sq : ‖S.a_tilde u‖ ^ 2 ≤
      S.Q_mp * (S.kp_ω ^ 2 / (1 - S.kp_ω ^ 2)) * (u ⬝ᵥ S.κ_micro.mulVec u) := by
    have h1 := hQ_inv S.Q_mp S.hQmp_pos S.χ_p S.hχp_symm S.hχp_comm_C' S.hχp_comm_C''
      S.hQmp_bound (S.σ_e u) (S.hσe_supp u)
    have h2 := S.hkp_ω_bound u
    calc ‖S.a_tilde u‖ ^ 2 ≤ S.Q_mp * ‖S.C'_half.symm (S.σ_e u)‖ ^ 2 := h1
      _ ≤ S.Q_mp * ((S.kp_ω ^ 2 / (1 - S.kp_ω ^ 2)) * (u ⬝ᵥ S.κ_micro.mulVec u)) :=
          mul_le_mul_of_nonneg_left h2 S.hQmp_pos.le
      _ = S.Q_mp * (S.kp_ω ^ 2 / (1 - S.kp_ω ^ 2)) * (u ⬝ᵥ S.κ_micro.mulVec u) := by ring
  have hb_sq : ‖S.b_tilde v‖ ^ 2 ≤
      S.Q_mm * (S.km_ω ^ 2 / (1 - S.km_ω ^ 2)) * (v ⬝ᵥ S.μ_micro.mulVec v) := by
    have h1 := hQ_inv S.Q_mm S.hQmm_pos S.χ_m S.hχm_symm S.hχm_comm_C' S.hχm_comm_C''
      S.hQmm_bound (S.σ_m v) (S.hσm_supp v)
    have h2 := S.hkm_ω_bound v
    calc ‖S.b_tilde v‖ ^ 2 ≤ S.Q_mm * ‖S.C'_half.symm (S.σ_m v)‖ ^ 2 := h1
      _ ≤ S.Q_mm * ((S.km_ω ^ 2 / (1 - S.km_ω ^ 2)) * (v ⬝ᵥ S.μ_micro.mulVec v)) :=
          mul_le_mul_of_nonneg_left h2 S.hQmm_pos.le
      _ = S.Q_mm * (S.km_ω ^ 2 / (1 - S.km_ω ^ 2)) * (v ⬝ᵥ S.μ_micro.mulVec v) := by ring
  have h1kp : 0 < 1 - S.kp_ω ^ 2 := by nlinarith [S.hkp_nonneg, S.hkp_lt]
  have h1km : 0 < 1 - S.km_ω ^ 2 := by nlinarith [S.hkm_nonneg, S.hkm_lt]
  have hku_nn : 0 ≤ u ⬝ᵥ S.κ_micro.mulVec u := by simpa [star_trivial] using S.hκ_psd.dotProduct_mulVec_nonneg u
  have hmv_nn : 0 ≤ v ⬝ᵥ S.μ_micro.mulVec v := by simpa [star_trivial] using S.hμ_psd.dotProduct_mulVec_nonneg v
  have hprod_le : ‖S.a_tilde u‖ * ‖S.b_tilde v‖ ≤
      Real.sqrt (S.Q_mp * S.Q_mm) *
        ((S.kp_ω * S.km_ω) / Real.sqrt ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
        Real.sqrt ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v)) := by
    have hsq : (‖S.a_tilde u‖ * ‖S.b_tilde v‖) ^ 2 ≤
        (S.Q_mp * S.Q_mm) * ((S.kp_ω * S.km_ω) ^ 2 / ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
          ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v)) := by
      rw [mul_pow]
      have ha_rhs_nn : 0 ≤ S.Q_mp * (S.kp_ω ^ 2 / (1 - S.kp_ω ^ 2)) * (u ⬝ᵥ S.κ_micro.mulVec u) :=
        mul_nonneg (mul_nonneg S.hQmp_pos.le (div_nonneg (sq_nonneg _) h1kp.le)) hku_nn
      have hmul := mul_le_mul ha_sq hb_sq (sq_nonneg _) ha_rhs_nn
      have hid : (S.Q_mp * (S.kp_ω ^ 2 / (1 - S.kp_ω ^ 2)) * (u ⬝ᵥ S.κ_micro.mulVec u)) *
          (S.Q_mm * (S.km_ω ^ 2 / (1 - S.km_ω ^ 2)) * (v ⬝ᵥ S.μ_micro.mulVec v)) =
          (S.Q_mp * S.Q_mm) * ((S.kp_ω * S.km_ω) ^ 2 / ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
            ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v)) := by
        field_simp [h1kp.ne', h1km.ne']
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (S.Q_mp * S.Q_mm) *
        ((S.kp_ω * S.km_ω) / Real.sqrt ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
        Real.sqrt ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v)) := by
      have hkpkm : 0 ≤ S.kp_ω * S.km_ω := mul_nonneg S.hkp_nonneg S.hkm_nonneg
      positivity
    have hrhs_sq : (Real.sqrt (S.Q_mp * S.Q_mm) *
        ((S.kp_ω * S.km_ω) / Real.sqrt ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
        Real.sqrt ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v))) ^ 2 =
        (S.Q_mp * S.Q_mm) * ((S.kp_ω * S.km_ω) ^ 2 / ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
          ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v)) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (mul_pos S.hQmp_pos S.hQmm_pos).le,
        Real.sq_sqrt (mul_pos h1kp h1km).le, Real.sq_sqrt (mul_nonneg hku_nn hmv_nn)]
    nlinarith [mul_nonneg (norm_nonneg (S.a_tilde u)) (norm_nonneg (S.b_tilde v))]
  linarith

end UnitaryCayley

/-! ## Section 3: Theorem 5(a) High-Frequency Eigenmode Decay & Smooth Density Reduction -/

section HighFreqAndSmooth

/-- Theorem 5(a) Step 1 high-frequency eigenmode decay (`y → +∞`):
for any nonnegative mode weights `c_n ≥ 0` and positive eigenvalues `λ_n > 0` with
finite static energy `∑ c_n / λ_n < ∞`, the dynamic response `∑ c_n / (λ_n + y²)`
converges to `0` as `y → +∞` (proving `M_eff(iy) → M_∞` and `‖w(iy)‖_{H^1} → 0`). -/
theorem thm5_a_high_freq_decay (c lam : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hlam : ∀ n, 0 < lam n)
    (hsumm : Summable (fun n => c n / lam n)) :
    Filter.Tendsto (fun y : ℝ => ∑' n : ℕ, c n / (lam n + y ^ 2)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Split tail at N using summability of c_n / λ_n
  have htail : Filter.Tendsto (fun N : ℕ => ∑' n : ℕ, c (n + N) / lam (n + N))
      Filter.atTop (nhds 0) := by
    have hsum_range : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n / lam n)
        Filter.atTop (nhds (∑' n : ℕ, c n / lam n)) := hsumm.hasSum.tendsto_sum_nat
    have hsub : Filter.Tendsto (fun N : ℕ => (∑' n : ℕ, c n / lam n) - ∑ n ∈ Finset.range N, c n / lam n)
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, c n / lam n)).sub hsum_range
    refine hsub.congr fun N => ?_
    have hsplit := hsumm.sum_add_tsum_nat_add N
    linarith
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  have htailN : ∑' n : ℕ, c (n + N) / lam (n + N) < ε / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => div_nonneg (hc _) (hlam _).le)] at h
    exact h
  -- Bound finite head sum ∑_{n < N} c_n / (λ_n + y²) ≤ (∑_{n < N} c_n) / y² < ε/2 for large y!
  set C_head : ℝ := ∑ n ∈ Finset.range N, c n
  have hC_nn : 0 ≤ C_head := Finset.sum_nonneg fun n _ => hc n
  refine ⟨Real.sqrt (2 * (C_head + 1) / ε) + 1, fun y hy => ?_⟩
  have hy_pos : 0 < y := by
    have : 0 ≤ Real.sqrt (2 * (C_head + 1) / ε) := Real.sqrt_nonneg _
    linarith
  have hy_sq : 2 * (C_head + 1) / ε < y ^ 2 := by
    have h1 : Real.sqrt (2 * (C_head + 1) / ε) < y := by linarith
    have hnn : 0 ≤ 2 * (C_head + 1) / ε := by positivity
    calc 2 * (C_head + 1) / ε = (Real.sqrt (2 * (C_head + 1) / ε)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ < y ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * (C_head + 1) / ε)]
  have hsumm_y : Summable (fun n => c n / (lam n + y ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (hc n) (add_pos (hlam n) (sq_pos_of_pos hy_pos)).le) (fun n => ?_) hsumm
    exact div_le_div_of_nonneg_left (hc n) (hlam n) (by nlinarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => div_nonneg (hc n) (add_pos (hlam n) (sq_pos_of_pos hy_pos)).le)]
  rw [← hsumm_y.sum_add_tsum_nat_add N]
  have hhead_le : ∑ n ∈ Finset.range N, c n / (lam n + y ^ 2) ≤ C_head / y ^ 2 := by
    simp only [C_head, Finset.sum_div]
    refine Finset.sum_le_sum fun n _ => ?_
    exact div_le_div_of_nonneg_left (hc n) (sq_pos_of_pos hy_pos) (by linarith [hlam n])
  have hhead_lt : C_head / y ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hy_pos)]
    have h2 : 2 * (C_head + 1) < y ^ 2 * ε := (div_lt_iff₀ hε).mp hy_sq
    linarith
  have htail_le : ∑' n : ℕ, c (n + N) / (lam (n + N) + y ^ 2) ≤ ∑' n : ℕ, c (n + N) / lam (n + N) := by
    refine Summable.tsum_le_tsum (fun n => div_le_div_of_nonneg_left (hc _) (hlam _) (by nlinarith))
      ((summable_nat_add_iff N).mpr hsumm_y) ((summable_nat_add_iff N).mpr hsumm)
  linarith

/-- Theorem 5(a,b) smooth dissipative density reduction: whenever `dΣ(ω) = (ω / π) Im M_eff(ω) dω`
for `ω > 0`, the inverse-square integrand `(2 / ω²) (ω / π) a` equals `(2 / π) ω⁻¹ a`. -/
theorem thm5_ab_smooth_density_integrand {ω pi_val a : ℝ} (hω : 0 < ω) (hpi : 0 < pi_val) :
    (2 / ω ^ 2) * ((ω / pi_val) * a) = (2 / pi_val) * (a / ω) := by
  field_simp [hω.ne', hpi.ne']

end HighFreqAndSmooth

end MultiferroicCeiling
