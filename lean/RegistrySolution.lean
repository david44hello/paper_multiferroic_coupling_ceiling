-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling

@[expose] public section

/-!
# Solution Entrypoints

Proves every headline theorem listed in `comparator.json` and `RegistryChallenge.lean`
from the library `MultiferroicCeiling` using only Lean's three standard axioms.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix MeasureTheory

private lemma orth_proj_eq_starProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    (P : H →L[ℝ] H) (hmem : ∀ x, P x ∈ V) (horth : ∀ x, ∀ v ∈ V, ⟪x - P x, v⟫ = 0) :
    letI : CompleteSpace V := hV.completeSpace_coe
    ∀ x : H, P x = V.starProjection x := by
  let : CompleteSpace V := hV.completeSpace_coe
  intro x
  have h1 : ⟪x - P x, P x - V.starProjection x⟫ = 0 :=
    horth x _ (V.sub_mem (hmem x) (V.starProjection_apply_mem x))
  have h2 : ⟪x - V.starProjection x, P x - V.starProjection x⟫ = 0 :=
    V.starProjection_inner_eq_zero x _ (V.sub_mem (hmem x) (V.starProjection_apply_mem x))
  have h3 : ⟪P x - V.starProjection x, P x - V.starProjection x⟫ = 0 := by
    have hsub : ⟪(x - V.starProjection x) - (x - P x), P x - V.starProjection x⟫ = 0 := by
      rw [inner_sub_left, h2, h1, sub_zero]
    rwa [show (x - V.starProjection x) - (x - P x) = P x - V.starProjection x by abel] at hsub
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)

/-- Master Lemma 0(a) (pointwise partial-Legendre SPD formulation). -/
theorem paper_lemma0_a_pointwise (D : LocalConstitutiveData) :
    Paper_Lemma0_a_Pointwise D :=
  lem0_a_pointwise_LM D

/-- Master Lemma 0(a) (Hilbert-space homogenization duality). -/
theorem paper_lemma0_a_homog_duality {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : DualHomogSystem H) :
    Paper_Lemma0_a_HomogDuality S := by
  let L_eq := symmetricCoerciveEquiv S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower
  have hL_app : ∀ x, L_eq x = S.L x :=
    symmetricCoerciveEquiv_apply S.L S.ℓ_min S.hℓ_pos S.hL_symm S.hL_lower
  refine ⟨L_eq.symm.toContinuousLinearMap, ?_, ?_, lem0_a_homog_duality S⟩
  · intro x; rw [← hL_app]; exact L_eq.apply_symm_apply x
  · intro x; rw [← hL_app]; exact L_eq.symm_apply_apply x

/-- Master Lemma 0(b) (elastic-Schur orthogonal projection identity `eq:schur_proj`). -/
theorem paper_lemma0_b_elastic_schur {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM) :
    Paper_Lemma0_b_ElasticSchur S := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  let : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
  let P_BC : H_mech →L[ℝ] H_mech := S.V_BC.starProjection
  let Q_BC : H_mech →L[ℝ] H_mech := ContinuousLinearMap.id ℝ H_mech - P_BC
  obtain ⟨κ_eff, α_eff, μ_eff, hK_pd, hκ_pd, hμ_pd, hvar⟩ := lem0_b_effective_tensor S
  refine ⟨S.aField_orth_bField, P_BC, Q_BC, κ_eff, α_eff, μ_eff,
    fun x => S.V_BC.starProjection_apply_mem x,
    fun x v hv => S.V_BC.starProjection_inner_eq_zero x v hv,
    fun _ => rfl, ?_, hK_pd, hκ_pd, hμ_pd, ?_⟩
  · intro x
    have horth : Q_BC x ∈ S.V_BCᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [real_inner_comm]
      exact S.V_BC.starProjection_inner_eq_zero x v hv
    exact S.V_BC_orthogonal_eq_W_BC ▸ horth
  · intro Ebar Hbar
    obtain ⟨hle, σ, E, H, _, hE, hH, _, hval, _⟩ := hvar Ebar Hbar
    refine ⟨fun E' H' hE' hH' => ⟨(hle E' H' hE' hH').1, ?_⟩, ⟨E, H, hE, hH, hval⟩⟩
    have hpt := S.elastic_schur_pointwise E' H'
    have hQ_eq : ‖Q_BC (S.aField E' + S.bField H')‖ = ‖S.W_BC.starProjection (S.aField E' + S.bField H')‖ := by
      have h1 : Q_BC (S.aField E' + S.bField H') = S.W_BC.starProjection (S.aField E' + S.bField H') := by
        refine orth_proj_eq_starProjection S.W_BC S.W_BC_isClosed Q_BC ?_ ?_ (S.aField E' + S.bField H')
        · intro x
          have horth : Q_BC x ∈ S.V_BCᗮ := by
            rw [Submodule.mem_orthogonal]; intro v hv; rw [real_inner_comm]
            exact S.V_BC.starProjection_inner_eq_zero x v hv
          exact S.V_BC_orthogonal_eq_W_BC ▸ horth
        · intro x w hw
          have hsub : x - Q_BC x = P_BC x := by simp [Q_BC]
          rw [hsub]
          have hw' : w ∈ S.V_BCᗮ := S.V_BC_orthogonal_eq_W_BC.symm ▸ hw
          rw [Submodule.mem_orthogonal] at hw'
          exact hw' (P_BC x) (S.V_BC.starProjection_apply_mem x)
      rw [h1]
    rw [hQ_eq]; exact hpt.2.2

/-- Master Lemma 0(c) (port-compression contraction, inversion invariance, Schur contraction). -/
theorem paper_lemma0_c_port_contraction {X₁ X₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [Nontrivial X₁] [Nontrivial X₂] [Nontrivial Y₁] [Nontrivial Y₂]
    (B : BlockPortOperator X₁ X₂)
    (V₁ : Y₁ →L[ℝ] X₁) (V₂ : Y₂ →L[ℝ] X₂)
    (c_v : ℝ) (hcv_pos : 0 < c_v)
    (hV₁_low : ∀ y₁ : Y₁, c_v * ‖y₁‖ ≤ ‖V₁ y₁‖)
    (hV₂_low : ∀ y₂ : Y₂, c_v * ‖y₂‖ ≤ ‖V₂ y₂‖) :
    Paper_Lemma0_c_PortContraction B V₁ V₂ := by
  have hV₁_inj : Function.Injective V₁ := fun a b hab => by
    have h := hV₁_low (a - b); rw [map_sub, hab, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have hV₂_inj : Function.Injective V₂ := fun a b hab => by
    have h := hV₂_low (a - b); rw [map_sub, hab, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  let K_eq := symmetricCoerciveEquiv B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
  have hK_app : ∀ x, K_eq x = B.K x :=
    symmetricCoerciveEquiv_apply B.K B.c_min B.hc_pos B.hK_symm B.hK_coercive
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
  obtain ⟨hcomp_le, hcomp_eq⟩ := lem0_c_compression B V₁ V₂ hV₁_inj hV₂_inj
  have hinv_eq := lem0_c_inversion_invariance B
  obtain ⟨B_sub, hBsub_eq, hschur_le⟩ := lem0_c_schur_contraction B V₁ V₂ c_v hcv_pos hV₁_low hV₂_low
  let Keff_eq := symmetricCoerciveEquiv B_sub.K B_sub.c_min B_sub.hc_pos B_sub.hK_symm B_sub.hK_coercive
  have hKeff_app : ∀ y, Keff_eq y = B_sub.K y :=
    symmetricCoerciveEquiv_apply B_sub.K B_sub.c_min B_sub.hc_pos B_sub.hK_symm B_sub.hK_coercive
  refine ⟨V, K_eq.symm.toContinuousLinearMap, Keff_eq.symm.toContinuousLinearMap, fun _ => rfl,
    fun x => by rw [← hK_app]; exact K_eq.apply_symm_apply x,
    fun x => by rw [← hK_app]; exact K_eq.symm_apply_apply x,
    ⟨fun y => by rw [← hBsub_eq, ← hKeff_app]; exact Keff_eq.apply_symm_apply y,
     fun y => by rw [← hBsub_eq, ← hKeff_app]; exact Keff_eq.symm_apply_apply y⟩,
    hcomp_le, hcomp_eq, hinv_eq, hschur_le⟩

/-- Theorem 1(a,c) & Proposition 3.1. -/
theorem paper_theorem1_ac_and_prop31 {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM) :
    Paper_Theorem1_ac_and_Prop31 S := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  obtain ⟨κ_eff, α_eff, μ_eff, hK_pd, hκ_pd, hμ_pd, hvar⟩ := lem0_b_effective_tensor S
  have hvar1 : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖S.V_BC.starProjection (S.aField E + S.bField H)‖ ^ 2) ∧
      (∃ (σ : H_mech) (E H : H_EM),
        σ ∈ S.S_BC ∧ E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
        S.dualEnergy3 σ E H = quad ∧
        ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖S.V_BC.starProjection (S.aField E + S.bField H)‖ ^ 2 = quad ∧
        (∀ v : S.fluctSubspace,
          ⟪S.M3Op (WithLp.toLp 2 (σ, WithLp.toLp 2 (E, H))), (v : State3 H_mech H_EM)⟫ = 0)) := by
    intro Ebar Hbar
    obtain ⟨hle, σ, E, H, h1, h2, h3, h4, h5, _, h7⟩ := hvar Ebar Hbar
    exact ⟨fun E' H' hE' hH' => (hle E' H' hE' hH').1, ⟨σ, E, H, h1, h2, h3, h4, h5, h7⟩⟩
  obtain ⟨hmult, hratio, hfom, hprop31⟩ := thm1_universal_and_prop31 S κ_eff α_eff μ_eff hκ_pd hμ_pd hvar1
  refine ⟨S.V_BC.starProjection, κ_eff, α_eff, μ_eff,
    fun x => S.V_BC.starProjection_apply_mem x,
    fun x v hv => S.V_BC.starProjection_inner_eq_zero x v hv,
    hK_pd, hκ_pd, hμ_pd, ?_, hmult, hratio, ?_, hfom, hprop31⟩
  · intro Ebar Hbar
    obtain ⟨hle, σ, E, H, _, hE, hH, _, hval, _⟩ := hvar Ebar Hbar
    exact ⟨fun E' H' hE' hH' => (hle E' H' hE' hH').1, ⟨E, H, hE, hH, hval⟩⟩
  · intro hpos
    have hkp0 : 0 < S.kp := by
      by_contra h; have : S.kp = 0 := le_antisymm (not_lt.mp h) S.hkp_nonneg; rw [this, zero_mul] at hpos; linarith
    have hkm0 : 0 < S.km := by
      by_contra h; have : S.km = 0 := le_antisymm (not_lt.mp h) S.hkm_nonneg; rw [this, mul_zero] at hpos; linarith
    have hrt : 0 < Real.sqrt ((1 - S.kp ^ 2) * (1 - S.km ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos (by nlinarith [S.hkp_lt]) (by nlinarith [S.hkm_lt]))
    have hden : 1 < 1 + Real.sqrt ((1 - S.kp ^ 2) * (1 - S.km ^ 2)) := by linarith
    have hlt_prod : kMEStar S.kp S.km < S.kp * S.km := by
      unfold kMEStar
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hlt_min : kMEStar S.kp S.km < min S.kp S.km := by
      rw [lt_min_iff]
      exact ⟨lt_of_lt_of_le hlt_prod (by nlinarith [S.hkm_lt]),
             lt_of_lt_of_le hlt_prod (by nlinarith [S.hkp_lt])⟩
    exact ⟨hlt_min, hlt_prod⟩

/-- Theorem 1(b) limiting sharpness. -/
theorem paper_theorem1_b_limiting_sharpness {kp km cpe cmh κpσ μmσ : ℝ}
    (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hcpe : 0 < cpe) (hcmh : 0 < cmh) (hκpσ : 0 < κpσ) (hμmσ : 0 < μmσ) :
    Paper_Theorem1_b_LimitingSharpness kp km cpe cmh κpσ μmσ :=
  thm1_b_limiting_sharpness hkp0 hkp1 hkm0 hkm1 hcpe hcmh hκpσ hμmσ

/-- Theorem 2(a) clamping order, exact Schur jump, and shear-transfer inversion. -/
theorem paper_theorem2_a_clamping_and_shear {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V_free V_clamp : Submodule ℝ H)
    (hVf_cl : IsClosed (V_free : Set H)) (hVc_cl : IsClosed (V_clamp : Set H))
    (hsub : V_free ≤ V_clamp)
    (s_eff : Matrix (Fin 6) (Fin 6) ℝ) (hs_pd : s_eff.PosDef)
    (d_eff q_m_eff : Matrix (Fin 3) (Fin 6) ℝ)
    (κ_free α_free μ_free : Matrix (Fin 3) (Fin 3) ℝ)
    (hM_pd : (Matrix.fromBlocks s_eff (Matrix.fromCols d_effᵀ q_m_effᵀ)
      (Matrix.fromCols d_effᵀ q_m_effᵀ)ᵀ (Matrix.fromBlocks κ_free α_free α_freeᵀ μ_free)).PosDef)
    (fp fm c44p c44m e15 q15 : ℝ)
    (hfp : 0 < fp) (hfm : 0 < fm) (hc44p : 0 < c44p) (hc44m : 0 < c44m)
    (he15 : e15 ≠ 0) (hq15 : q15 ≠ 0) :
    Paper_Theorem2_a_ClampingAndShear V_free V_clamp s_eff d_eff q_m_eff
      κ_free α_free μ_free fp fm c44p c44m e15 q15 := by
  let : CompleteSpace V_free := hVf_cl.completeSpace_coe
  let : CompleteSpace V_clamp := hVc_cl.completeSpace_coe
  refine ⟨⟨V_free.starProjection, V_clamp.starProjection,
    fun x => V_free.starProjection_apply_mem x,
    fun x v hv => V_free.starProjection_inner_eq_zero x v hv,
    fun x => V_clamp.starProjection_apply_mem x,
    fun x v hv => V_clamp.starProjection_inner_eq_zero x v hv,
    fun x => projection_loewner_mono V_free V_clamp hsub x⟩,
    thm2_a_schur_jump s_eff hs_pd d_eff q_m_eff κ_free α_free μ_free hM_pd,
    thm2_a_shear_inversion hfp hfm hc44p hc44m he15 hq15⟩

/-- Theorem 2(b) Part 1: substrate-energy-shunting ceiling, monotonicity, and plane-stress contraction. -/
theorem paper_theorem2_b_substrate_shunting {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (Q_BC : H_mech →L[ℝ] H_mech)
    (hQ_mem : ∀ x : H_mech, Q_BC x ∈ S.W_BC)
    (hQ_orth : ∀ x : H_mech, ∀ w ∈ S.W_BC, ⟪x - Q_BC x, w⟫ = 0)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    (kp_full km_full η : ℝ)
    (hkp_le : S.kp ≤ kp_full) (hkp_lt : kp_full < 1)
    (hkm_le : S.km ≤ km_full) (hkm_lt : km_full < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hshunt : ∀ E H : H_EM, ‖Q_BC (S.aField E + S.bField H)‖ ^ 2 ≤ (1 - η) * ‖S.aField E + S.bField H‖ ^ 2)
    (hvar_primal : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2) ∧
      (∃ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
        ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2 = quad))
    (s : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (hs_pd : s.PosDef)
    (d : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    Paper_Theorem2_b_SubstrateShunting S κ_eff α_eff μ_eff kp_full km_full η s d := by
  let : CompleteSpace S.W_BC := S.W_BC_isClosed.completeSpace_coe
  have hQ_eq : ∀ x, Q_BC x = S.W_BC.starProjection x :=
    orth_proj_eq_starProjection S.W_BC S.W_BC_isClosed Q_BC hQ_mem hQ_orth
  have hcore := thm2_b_shunting_core S κ_eff α_eff μ_eff hκ_pd hμ_pd hη0 hη1
    (fun E H => by rw [← hQ_eq]; exact hshunt E H)
    (fun Ebar Hbar => by
      obtain ⟨h1, h2⟩ := hvar_primal Ebar Hbar
      exact ⟨fun E H hE hH => by rw [← hQ_eq]; exact h1 E H hE hH,
        by obtain ⟨E, H, hE, hH, heq⟩ := h2; exact ⟨E, H, hE, hH, by rw [← hQ_eq]; exact heq⟩⟩)
  obtain ⟨hmono, hstrict⟩ := kMESub_mono_and_strict S.hkp_nonneg hkp_le hkp_lt S.hkm_nonneg hkm_le hkm_lt hη0 hη1
  refine ⟨fun u v => ⟨hcore u v, mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg _)⟩,
    hstrict, kMESub_at_zero kp_full km_full,
    fun hkp0 hkm0 => by
      obtain ⟨hanti, hlim⟩ := kMESub_strictAnti_and_limit hkp0 hkp_lt hkm0 hkm_lt
      refine ⟨hanti, fun ε hε => ?_⟩
      obtain ⟨δ, hδ, hlt⟩ := hlim ε hε
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun η' h1 h2 => ?_⟩
      exact hlt η' (by linarith [min_le_right δ 1]) h2 (by linarith [min_le_left δ 1]),
    plane_stress_schur_contraction s hs_pd d⟩

/-- Theorem 2(b) Part 2: clad-stack shared-strain shunting and analytic limiting sharpness. -/
theorem paper_theorem2_b_clad_stack_sharpness
    (fp fm fsub lam : ℝ) (hfp : 0 < fp) (hfm : 0 < fm) (hfsub : 0 ≤ fsub) (hlam : 0 ≤ lam)
    (Cp Cm Csub : Matrix (Fin 3) (Fin 3) ℝ)
    (hCp : Cp.PosDef) (hCm : Cm.PosDef) (hCsub : Csub.PosSemidef)
    (hsub_stiff : MatrixLE (lam • (fp • Cp + fm • Cm)) (fsub • Csub))
    (kp km η : ℝ) (hkp0 : 0 < kp) (hkp1 : kp < 1) (hkm0 : 0 < km) (hkm1 : km < 1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Paper_Theorem2_b_CladStackSharpness fp fm fsub lam Cp Cm Csub kp km η :=
  ⟨fun gp gm ε hε => shared_strain_substrate_shunting fp fm fsub lam hfp hfm hfsub hlam
      Cp Cm Csub hCp hCm hCsub hsub_stiff gp gm ε hε,
    thm2_b_clad_stack_sharpness hkp0 hkp1 hkm0 hkm1 hη0 hη1⟩

/-- Theorem 2(c)(i): 2-2 rigid-substrate multilayer annihilation. -/
theorem paper_theorem2_ci_rigid_22_annihilation {H_EM : Type*}
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (ι_EM : EuclideanSpace ℝ (Fin 3) →L[ℝ] H_EM) (G_EM : Submodule ℝ H_EM)
    (J_E J_H : H_EM → ℝ)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hdecouple : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      (∀ E H : H_EM, E - ι_EM Ebar ∈ G_EM → H - ι_EM Hbar ∈ G_EM → quad ≤ J_E E + J_H H) ∧
      (∃ E H : H_EM, E - ι_EM Ebar ∈ G_EM ∧ H - ι_EM Hbar ∈ G_EM ∧ J_E E + J_H H = quad))
    (hJH_even : ∀ H : H_EM, J_H (-H) = J_H H) :
    Paper_Theorem2_ci_Rigid22Annihilation α_eff :=
  thm2_c_i_rigid_22_annihilation ι_EM G_EM J_E J_H κ_eff α_eff μ_eff hdecouple hJH_even

/-- Theorem 2(c)(ii): extruded 1-3 vertical nanopillar two-sided `O(a/h)` Loewner convergence. -/
theorem paper_theorem2_cii_rigid_13_convergence
    (K_par : Matrix EMIdx EMIdx ℝ) (hKpar_pd : K_par.PosDef)
    (C1' C3 : ℝ) (hC1'_nn : 0 ≤ C1') (hC3_nn : 0 ≤ C3)
    (M_sq : ℝ) (hM_sq : ∀ y : EMIdx → ℝ, (K_par.mulVec y) ⬝ᵥ (K_par.mulVec y) ≤ M_sq * (y ⬝ᵥ y))
    (hM_nn : 0 ≤ M_sq) :
    Paper_Theorem2_cii_Rigid13Convergence K_par C1' C3 := by
  obtain ⟨C, hC_nn, hbound⟩ := thm2_c_ii_rigid_13_pillar_convergence K_par hKpar_pd C1' C3 hC1'_nn hC3_nn M_sq hM_sq hM_nn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun a h K_rigid ha hah hKrig hpr hdu => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound a h K_rigid ha hah hKrig hpr hdu
  have hah_pos : 0 < a / h := div_pos ha (lt_trans ha hah)
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hstep : MatrixLE (0 : Matrix EMIdx EMIdx ℝ) (((max C 1 - C) * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) := by
    rw [MatrixLE, sub_zero]
    exact Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hC_le) hah_pos.le)
  constructor
  · rw [MatrixLE]
    have hrew : K_rigid - (K_par - (max C 1 * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) =
        (K_rigid - (K_par - (C * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ))) +
          (((max C 1 - C) * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) := by
      ext i j; simp [sub_mul]; ring
    rw [hrew]
    exact hlo.add (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hC_le) hah_pos.le))
  · rw [MatrixLE]
    have hrew : (K_par + (max C 1 * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) - K_rigid =
        ((K_par + (C * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) - K_rigid) +
          (((max C 1 - C) * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) := by
      ext i j; simp [sub_mul]; ring
    rw [hrew]
    exact hhi.add (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hC_le) hah_pos.le))

/-- Theorem 3(1) & 3(2): saddle-free 12x12 HSW matrix enclosures, Wiener endpoints, and rank-1 exactness. -/
theorem paper_theorem3_12_hsw_enclosures {N : ℕ}
    (U : Matrix TotalIdx (Fin 7) ℝ) (hU_inj : Function.Injective U.mulVec)
    (f : Fin N → ℝ) (hf_pos : ∀ r, 0 < f r) (hf_sum : ∑ r : Fin N, f r = 1)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ) (hL_pd : ∀ r, (L_phase r).PosDef)
    (L₀_lo P₀_lo L₀_hi P₀_hi L_eff : Matrix TotalIdx TotalIdx ℝ)
    (hL₀_lo : L₀_lo.PosDef) (hP₀_lo_nn : P₀_lo.PosSemidef) (hP₀_lo_le : MatrixLE P₀_lo L₀_lo⁻¹)
    (hL₀_hi : L₀_hi.PosDef) (hP₀_hi_nn : P₀_hi.PosSemidef) (hP₀_hi_le : MatrixLE P₀_hi L₀_hi⁻¹)
    (hLeff_pd : L_eff.PosDef)
    (hord_lo : ∀ r, MatrixLT L₀_lo (L_phase r))
    (hord_hi : ∀ r, MatrixLT (L_phase r) L₀_hi)
    (hpol_lo : ∀ (Xbar : TotalIdx → ℝ) (τ : Fin N → TotalIdx → ℝ),
      let τbar := ∑ r : Fin N, f r • τ r
      Xbar ⬝ᵥ L₀_lo.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) -
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (L_phase r - L₀_lo)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀_lo.mulVec (τ r - τbar))) ≤
      Xbar ⬝ᵥ L_eff.mulVec Xbar)
    (hpol_hi : ∀ (Xbar : TotalIdx → ℝ) (τ : Fin N → TotalIdx → ℝ),
      let τbar := ∑ r : Fin N, f r • τ r
      Xbar ⬝ᵥ L_eff.mulVec Xbar ≤
        Xbar ⬝ᵥ L₀_hi.mulVec Xbar + 2 * (τbar ⬝ᵥ Xbar) +
        (∑ r : Fin N, f r * (τ r ⬝ᵥ (L₀_hi - L_phase r)⁻¹.mulVec (τ r))) -
        (∑ r : Fin N, f r * ((τ r - τbar) ⬝ᵥ P₀_hi.mulVec (τ r - τbar)))) :
    Paper_Theorem3_12_HSWEnclosures U f L_phase L₀_lo P₀_lo L₀_hi P₀_hi L_eff := by
  obtain ⟨hULU, hΓ_psd, hΓ_le⟩ := refGreenSymbol_bounds U hU_inj L₀_lo hL₀_lo
  obtain ⟨hR_pd, hR_le⟩ := thm3_1_wiener_reuss f hf_pos hf_sum L_phase hL_pd L₀_lo P₀_lo hL₀_lo hP₀_lo_nn hP₀_lo_le hord_lo
  obtain ⟨hlo_pd, hlo_le⟩ := thm3_1_hsw_lower_bound f hf_pos hf_sum L_phase L₀_lo P₀_lo L_eff hL₀_lo hP₀_lo_nn hLeff_pd.isHermitian hord_lo hpol_lo
  obtain ⟨_, hhi_le⟩ := thm3_1_hsw_upper_bound f hf_pos hf_sum L_phase hL_pd L₀_hi P₀_hi L_eff hL₀_hi hP₀_hi_nn hP₀_hi_le hLeff_pd.isHermitian hord_hi hpol_hi
  have hhi_pd : (L_HS f L_phase L₀_hi P₀_hi).PosDef := by
    have hsplit : L_HS f L_phase L₀_hi P₀_hi = L_eff + (L_HS f L_phase L₀_hi P₀_hi - L_eff) := by abel
    rw [hsplit]
    exact posDef_add_posSemidef hLeff_pd hhi_le
  obtain ⟨hV_pd, hV_le⟩ := thm3_1_wiener_voigt f hf_pos hf_sum L_phase hL_pd L₀_hi P₀_hi hL₀_hi hP₀_hi_nn hP₀_hi_le hord_hi
  obtain ⟨hd1, hd2, hrank1⟩ := thm3_1_2_dual_and_rank1_exact _ _ _ hlo_pd hLeff_pd hhi_pd hlo_le hhi_le
  exact ⟨hULU, hΓ_psd, hΓ_le, hR_pd, hlo_pd, hhi_pd, hV_pd, hR_le, hlo_le, hhi_le, hV_le, hd1, hd2, hrank1⟩

/-- Theorem 3(3)(i): single-port parasitic-shunting refinement for a fixed nonzero pair `(u, v)`. -/
theorem paper_theorem3_3_i_single_port_shunting {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (P_BC : H_mech →L[ℝ] H_mech)
    (hP_mem : ∀ x : H_mech, P_BC x ∈ S.V_BC)
    (hP_orth : ∀ x : H_mech, ∀ v ∈ S.V_BC, ⟪x - P_BC x, v⟫ = 0)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    (hvar : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      ∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2)
    (δ_e δ_m : ℝ) (hδe : 0 ≤ δ_e) (hδm : 0 ≤ δ_m)
    (u v : Fin 3 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h_leak : ∀ (u_hat v_hat : EuclideanSpace ℝ (Fin 3)),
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
    Paper_Theorem3_3_i_SinglePortShunting S κ_eff α_eff μ_eff δ_e δ_m u v := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  have hP_eq : ∀ x, P_BC x = S.V_BC.starProjection x :=
    orth_proj_eq_starProjection S.V_BC S.V_BC_isClosed P_BC hP_mem hP_orth
  refine thm3_3_parasitic_shunting S κ_eff α_eff μ_eff hκ_pd hμ_pd
    (fun Ebar Hbar E H hE hH => by rw [← hP_eq]; exact hvar Ebar Hbar E H hE hH)
    hδe hδm u v hu hv (fun u_hat v_hat h1 h2 h3 h4 h5 => ?_)
  obtain ⟨E_m, H_m, ha, hb, hc, hd, he⟩ := h_leak u_hat v_hat h1 h2 h3 h4 h5
  exact ⟨E_m, H_m, ha, hb, by rw [← hP_eq]; exact hc, hd, he⟩

/-- Theorem 3(3)(ii): uniform operator-norm parasitic-shunting refinement. -/
theorem paper_theorem3_3_parasitic_shunting {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (P_BC : H_mech →L[ℝ] H_mech)
    (hP_mem : ∀ x : H_mech, P_BC x ∈ S.V_BC)
    (hP_orth : ∀ x : H_mech, ∀ v ∈ S.V_BC, ⟪x - P_BC x, v⟫ = 0)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hκ_pd : κ_eff.PosDef) (hμ_pd : μ_eff.PosDef)
    (hvar : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      ∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2)
    (δ_e δ_m : ℝ) (hδe : 0 ≤ δ_e) (hδm : 0 ≤ δ_m)
    (h_leak_all : ∀ (u v : Fin 3 → ℝ), u ≠ 0 → v ≠ 0 →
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
    Paper_Theorem3_3_ParasiticShunting S κ_eff α_eff μ_eff δ_e δ_m := by
  let : CompleteSpace S.V_BC := S.V_BC_isClosed.completeSpace_coe
  have hP_eq : ∀ x, P_BC x = S.V_BC.starProjection x :=
    orth_proj_eq_starProjection S.V_BC S.V_BC_isClosed P_BC hP_mem hP_orth
  have hvar' : ∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      ∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖S.V_BC.starProjection (S.aField E + S.bField H)‖ ^ 2 :=
    fun Ebar Hbar E H hE hH => by rw [← hP_eq]; exact hvar Ebar Hbar E H hE hH
  have hleak' : ∀ (u v : Fin 3 → ℝ), u ≠ 0 → v ≠ 0 →
      ∀ (u_hat v_hat : EuclideanSpace ℝ (Fin 3)),
        (u_hat : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u_hat : Fin 3 → ℝ) = 1 →
        (v_hat : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (v_hat : Fin 3 → ℝ) = 1 →
        0 < (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ) →
        (∃ c₁ : ℝ, c₁ > 0 ∧ (u_hat : Fin 3 → ℝ) = c₁ • u) →
        (∃ c₂ : ℝ, c₂ ≠ 0 ∧ (v_hat : Fin 3 → ℝ) = c₂ • v) →
        ∃ (E_m H_m : H_EM),
          E_m - S.ι_EM u_hat ∈ S.G_EM ∧ H_m - S.ι_EM (-v_hat) ∈ S.G_EM ∧
          ⟪E_m, S.κ_σ E_m⟫ + ⟪H_m, S.μ_σ H_m⟫ - ‖S.V_BC.starProjection (S.aField E_m + S.bField H_m)‖ ^ 2 =
            2 * (1 - (u_hat : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (v_hat : Fin 3 → ℝ)) ∧
          δ_e * (⟪S.χ_p_EM E_m, S.κ_ε (S.χ_p_EM E_m)⟫ + ‖S.aField E_m‖ ^ 2) ≤
            ⟪E_m - S.χ_p_EM E_m, S.κ_ε (E_m - S.χ_p_EM E_m)⟫ ∧
          δ_m * (⟪S.χ_m_EM H_m, S.μ_ε (S.χ_m_EM H_m)⟫ + ‖S.bField H_m‖ ^ 2) ≤
            ⟪H_m - S.χ_m_EM H_m, S.μ_ε (H_m - S.χ_m_EM H_m)⟫ := by
    intro u v hu hv u_hat v_hat h1 h2 h3 h4 h5
    obtain ⟨E_m, H_m, ha, hb, hc, hd, he⟩ := h_leak_all u v hu hv u_hat v_hat h1 h2 h3 h4 h5
    exact ⟨E_m, H_m, ha, hb, by rw [← hP_eq]; exact hc, hd, he⟩
  obtain ⟨hop, hmono⟩ := thm3_3_ii_operator_norm_refinement S κ_eff α_eff μ_eff hκ_pd hμ_pd hvar' hδe hδm hleak'
  have hsingle0 := thm3_3_parasitic_shunting S κ_eff α_eff μ_eff hκ_pd hμ_pd hvar' hδe hδm
    (Pi.single 0 1) (Pi.single 0 1)
    (by intro h; have := congrFun h 0; simp at this)
    (by intro h; have := congrFun h 0; simp at this)
    (hleak' _ _ (by intro h; have := congrFun h 0; simp at this)
      (by intro h; have := congrFun h 0; simp at this))
  exact ⟨fun u v hu hv => (thm3_3_parasitic_shunting S κ_eff α_eff μ_eff hκ_pd hμ_pd hvar' hδe hδm u v hu hv (hleak' u v hu hv)).1,
    hop, hmono, hsingle0.2.2⟩

/-- Theorem 4(a,b): finite-body variational identity, polarizability ceiling, and ellipsoid law. -/
theorem paper_theorem4_ab_finite_body {H_mech H_body H_ext : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_body] [InnerProductSpace ℝ H_body] [CompleteSpace H_body]
    [NormedAddCommGroup H_ext] [InnerProductSpace ℝ H_ext] [CompleteSpace H_ext]
    (F : FiniteBodySystem H_mech H_body H_ext) :
    Paper_Theorem4_ab_FiniteBody F := by
  let : CompleteSpace F.V_free := F.V_free_isClosed.completeSpace_coe
  obtain ⟨Λ_ee, Λ_em, Λ_mm, hΛ_psd, hvar⟩ := thm4_a_finite_body_variational F
  obtain ⟨hceil, hellip⟩ := thm4_b_polarizability_and_ellipsoid F Λ_ee Λ_em Λ_mm hΛ_psd hvar
  refine ⟨F.V_free.starProjection, Λ_ee, Λ_em, Λ_mm,
    fun x => F.V_free.starProjection_apply_mem x,
    fun x v hv => F.V_free.starProjection_inner_eq_zero x v hv,
    hΛ_psd, hvar, hceil, hellip,
    fun vol κ ε₀ N_e hvol hε₀ hκ hNe0 hNe1 => ellipsoid_energy_min hvol hε₀ hκ hNe0 hNe1⟩

/-- Theorem 5(a,b): causal broadband sum rules, high-frequency decay, and smooth density reduction. -/
theorem paper_theorem5_ab_causal_sum_rules (C : CausalSpectralMeasure)
    (kp km : ℝ) (hkp0 : 0 ≤ kp) (hkp1 : kp < 1) (hkm0 : 0 ≤ km) (hkm1 : km < 1)
    (hstatic_ceil : ∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ C.α_0.mulVec v| ≤
        kMEStar kp km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v)))
    (hfrozen_κ : ∀ u : Fin 3 → ℝ,
      (1 - kp ^ 2) * (u ⬝ᵥ C.κ_0.mulVec u) ≤ u ⬝ᵥ C.κ_micro.mulVec u)
    (hfrozen_μ : ∀ v : Fin 3 → ℝ,
      (1 - km ^ 2) * (v ⬝ᵥ C.μ_0.mulVec v) ≤ v ⬝ᵥ C.μ_micro.mulVec v) :
    Paper_Theorem5_ab_CausalSumRules C kp km := by
  obtain ⟨hsigned, hunsigned⟩ := thm5_ab_causal_sum_rules C kp km hkp0 hkp1 hkm0 hkm1 hstatic_ceil hfrozen_κ hfrozen_μ
  exact ⟨hsigned, hunsigned,
    fun c lam hc hlam hsumm => thm5_a_high_freq_decay c lam hc hlam hsumm,
    fun ω pi_val a hω hpi => thm5_ab_smooth_density_integrand hω hpi⟩

/-- Theorem 5(a,b) supporting steps: frozen-lattice lower bound and Herglotz passivity on `ℂ₊`. -/
theorem paper_theorem5_frozen_lattice_and_passivity {H_mech H_EM U : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (hvar_κ : ∀ (u : EuclideanSpace ℝ (Fin 3)) (E : H_EM), E - S.ι_EM u ∈ S.G_EM →
      (u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u : Fin 3 → ℝ) ≤ ⟪E, S.κ_σ E⟫)
    (u : EuclideanSpace ℝ (Fin 3)) (E₀ : H_EM) (hE₀ : E₀ - S.ι_EM u ∈ S.G_EM)
    (K_star K_stiff M_op : U →L[ℂ] U)
    (z : ℂ) (hz_im : 0 < z.im) (w : U) (K₀_val : ℝ)
    (hK₀_nn : 0 ≤ K₀_val)
    (hpass : (inner ℂ w ((star z) • K_star w)).im ≤ -z.im * K₀_val)
    (hstiff_im : (inner ℂ w (K_stiff w)).im = 0)
    (hstiff_re : 0 ≤ (inner ℂ w (K_stiff w)).re)
    (hM_im : (inner ℂ w (M_op w)).im = 0)
    (hM_re : 0 ≤ (inner ℂ w (M_op w)).re) :
    Paper_Theorem5_FrozenAndPassivity S κ_eff u E₀ K_star K_stiff M_op z w K₀_val := by
  refine ⟨frozen_lattice_lower_bound S κ_eff hvar_κ u E₀ hE₀, ?_⟩
  set A_w : U := K_star w + K_stiff w - (z ^ 2) • M_op w
  have hexp : inner ℂ w ((star z) • A_w) =
      inner ℂ w ((star z) • K_star w) + (star z) * inner ℂ w (K_stiff w) -
        ((star z) * z ^ 2) * inner ℂ w (M_op w) := by
    simp only [A_w, smul_sub, smul_add, inner_sub_right, inner_add_right, inner_smul_right,
      smul_smul]
  have him1 : ((star z) * inner ℂ w (K_stiff w)).im = -z.im * (inner ℂ w (K_stiff w)).re := by
    rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, hstiff_im]; ring
  have hnorm_sq : (star z) * z ^ 2 = ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by
    have hmul : (star z) * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc (star z) * z ^ 2 = ((star z) * z) * z := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by rw [hmul]
  have him2 : (((star z) * z ^ 2) * inner ℂ w (M_op w)).im =
      (‖z‖ ^ 2 * z.im) * (inner ℂ w (M_op w)).re := by
    rw [hnorm_sq, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hM_im]; ring
  have him_tot : (inner ℂ w ((star z) • A_w)).im =
      (inner ℂ w ((star z) • K_star w)).im - z.im * (inner ℂ w (K_stiff w)).re -
        (‖z‖ ^ 2 * z.im) * (inner ℂ w (M_op w)).re := by
    rw [hexp, Complex.sub_im, Complex.add_im, him1, him2]; ring
  have hstiff_nn : 0 ≤ z.im * (inner ℂ w (K_stiff w)).re := mul_nonneg hz_im.le hstiff_re
  have hbound : z.im * (K₀_val + ‖z‖ ^ 2 * (inner ℂ w (M_op w)).re) ≤ -(inner ℂ w ((star z) • A_w)).im := by
    rw [him_tot]; nlinarith
  exact ⟨hbound, le_trans (mul_nonneg hz_im.le (add_nonneg hK₀_nn (mul_nonneg (sq_nonneg _) hM_re))) hbound⟩

/-- Theorem 5(c): single-frequency Unitary-Cayley resonant-peak ceiling. -/
theorem paper_theorem5_c_unitary_cayley {H_stress : Type*}
    [NormedAddCommGroup H_stress] [InnerProductSpace ℂ H_stress] [CompleteSpace H_stress]
    (S : SingleFreqViscoelastic H_stress) :
    Paper_Theorem5_c_UnitaryCayley S := by
  let : CompleteSpace S.W := S.hW_closed.completeSpace_coe
  obtain ⟨R_W, U_tilde, h1, h2, h3, h4, h5⟩ := thm5_c_unitary_cayley_ceiling S
  refine ⟨S.W.orthogonalProjectionOnto, R_W, U_tilde, ?_, h1, h2, h3, h4, h5⟩
  intro x w
  exact S.W.starProjection_inner_eq_zero x (w : H_stress) w.2

end MultiferroicCeiling
