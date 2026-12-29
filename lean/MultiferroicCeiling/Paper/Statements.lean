-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MultiferroicCeiling.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Paper Headline Statements

Exact formal `Prop`-valued statements for every numbered main result in the paper
(*Two Material Constants Cap Static Magnetoelectric Coupling in Every Linear Strain-Coupled
Composite, Whatever Its 3D Geometry*, version 1):
- Master Lemma 0(a), 0(b), 0(c) (`lem:master`)
- Theorem 1(a,b,c) (`thm:universal`) and Proposition 3.1 (`prop:strict`)
- Theorem 2(a), 2(b), 2(c)(i), 2(c)(ii) (`thm:clamping`)
- Theorem 3(1), 3(2), 3(3)(i,ii) (`thm:hsw`)
- Theorem 4(a), 4(b) (`thm:finite`)
- Theorem 5(a), 5(b), 5(c) (`thm:dynamic`)

All mathematical definitions come exclusively from `MultiferroicCeiling.Defs`. No proof
tactics appear inside statement types, so `RegistryChallenge` and `RegistrySolution` share
identical elaborated theorem signatures.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix MeasureTheory

/-! ## Master Lemma 0 (`lem:master`) -/

/-- Master Lemma 0(a) (pointwise partial-Legendre SPD formulation):
Given `D : LocalConstitutiveData` satisfying `(H1)–(H3)` (symmetric SPD `C`, `κ_ε`, `μ_ε` with
two-sided bounds, disjoint active-phase coupling `e C⁻¹ qᵀ = 0`, and coupling factors
`kp, km ∈ [0, 1)`), the 12x12 internal-energy stiffness `D.L` and Gibbs compliance `D.M` are
symmetric, mutual inverses (`L * M = I`, `M * L = I`), strictly SPD, and `D.L` satisfies pointwise
two-sided ellipticity `ℓ_min I ⪯ D.L ⪯ ℓ_max I` for some `0 < ℓ_min ≤ ℓ_max`. -/
def Paper_Lemma0_a_Pointwise (D : LocalConstitutiveData) : Prop :=
  D.L.IsHermitian ∧ D.M.IsHermitian ∧ D.L * D.M = 1 ∧ D.M * D.L = 1 ∧
    D.L.PosDef ∧ D.M.PosDef ∧
    ∃ ℓ_min ℓ_max : ℝ, 0 < ℓ_min ∧ ℓ_min ≤ ℓ_max ∧
      MatrixLE (ℓ_min • (1 : Matrix TotalIdx TotalIdx ℝ)) D.L ∧
      MatrixLE D.L (ℓ_max • (1 : Matrix TotalIdx TotalIdx ℝ))

/-- Master Lemma 0(a) (Hilbert-space complementary homogenization duality):
Given a `DualHomogSystem H` with orthogonal closed decomposition `H = range(ι₀) ⊕ E₀ ⊕ S₀`
and bounded symmetric uniformly coercive `L` (`ℓ_min I ⪯ L ⪯ ℓ_max I`, `0 < ℓ_min ≤ ℓ_max`),
there exist the bounded inverse `M_op = L⁻¹` and unique SPD 12x12 homogenized matrices
`L_eff, M_eff` (`L_eff * M_eff = I`, `M_eff * L_eff = I`) uniquely attaining the complementary
primal (`eq:primal_min`) and dual (`eq:dual_min`) minimum principles. -/
def Paper_Lemma0_a_HomogDuality {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : DualHomogSystem H) : Prop :=
  ∃ (M_op : H →L[ℝ] H),
    (∀ x : H, S.L (M_op x) = x) ∧ (∀ x : H, M_op (S.L x) = x) ∧
    ∃ (L_eff M_eff : Matrix TotalIdx TotalIdx ℝ),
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
            (Ybar : TotalIdx → ℝ) ⬝ᵥ M_eff.mulVec (Ybar : TotalIdx → ℝ))

/-- Master Lemma 0(b) (exact dual-primal elastic-Schur orthogonal projection identity `eq:schur_proj`):
Given `S : MEContinuumSystem H_mech H_EM` satisfying `(H1)–(H3)` with closed subspaces `G_EM ⊥ ι_EM(ℝ³)`
and `E_BC`, the active fields obey `a(E) ⊥ b(H)` for all `E, H : H_EM`, there exist the orthogonal
projection `P_BC` onto `V_BC = s^{1/2} S_BC` and complementary projection `Π_BC = I - P_BC` onto
`W_BC = C^{1/2} E_BC`, and there exists a symmetric SPD 6x6 effective susceptibility tensor
`K_eff = fromBlocks κ_eff α_eff α_effᵀ μ_eff` satisfying both lines of the dual-primal
elastic-Schur minimum principle (`eq:schur_proj`). -/
def Paper_Lemma0_b_ElasticSchur {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM) : Prop :=
  (∀ E H : H_EM, ⟪S.aField E, S.bField H⟫ = 0) ∧
  ∃ (P_BC Q_BC : H_mech →L[ℝ] H_mech) (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ),
    (∀ x : H_mech, P_BC x ∈ S.V_BC) ∧
    (∀ x : H_mech, ∀ v ∈ S.V_BC, ⟪x - P_BC x, v⟫ = 0) ∧
    (∀ x : H_mech, Q_BC x = x - P_BC x) ∧
    (∀ x : H_mech, Q_BC x ∈ S.W_BC) ∧
    (Matrix.fromBlocks κ_eff α_eff α_effᵀ μ_eff).PosDef ∧
    κ_eff.PosDef ∧ μ_eff.PosDef ∧
    (∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 ∧
        ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 =
          ⟪E, S.κ_ε E⟫ + ⟪H, S.μ_ε H⟫ + ‖Q_BC (S.aField E + S.bField H)‖ ^ 2) ∧
      (∃ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
        ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 = quad))

/-- Master Lemma 0(c) (block-diagonal port-compression contraction, inversion invariance,
and Schur-complement contraction):
Given a symmetric uniformly coercive `B : BlockPortOperator X₁ X₂` on nontrivial Hilbert spaces
`X₁, X₂`, nontrivial Hilbert spaces `Y₁, Y₂`, and bounded linear maps `V₁ : Y₁ →L[ℝ] X₁`,
`V₂ : Y₂ →L[ℝ] X₂` bounded below by `c_v > 0` (hence injective with closed range):
(1) `V = diag(V₁, V₂)` satisfies `portCoupling (V* K V) ≤ portCoupling K` (with equality when
`V₁, V₂` are surjective); (2) the inverse `K_inv = K⁻¹` satisfies `portCoupling K_inv = portCoupling K`;
(3) the compressed Schur complement `K_eff = (V* K⁻¹ V)⁻¹` satisfies `portCoupling K_eff ≤ portCoupling K`. -/
def Paper_Lemma0_c_PortContraction {X₁ X₂ Y₁ Y₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]
    [Nontrivial X₁] [Nontrivial X₂] [Nontrivial Y₁] [Nontrivial Y₂]
    (B : BlockPortOperator X₁ X₂)
    (V₁ : Y₁ →L[ℝ] X₁) (V₂ : Y₂ →L[ℝ] X₂) : Prop :=
  ∃ (V : HProd Y₁ Y₂ →L[ℝ] HProd X₁ X₂)
    (K_inv : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂)
    (K_eff : HProd Y₁ Y₂ →L[ℝ] HProd Y₁ Y₂),
    (∀ p : HProd Y₁ Y₂, V p = WithLp.toLp 2 (V₁ p.fst, V₂ p.snd)) ∧
    (∀ x, B.K (K_inv x) = x) ∧ (∀ x, K_inv (B.K x) = x) ∧
    (let VKinvV : HProd Y₁ Y₂ →L[ℝ] HProd Y₁ Y₂ :=
      (ContinuousLinearMap.adjoint V).comp (K_inv.comp V)
     (∀ y, VKinvV (K_eff y) = y) ∧ (∀ y, K_eff (VKinvV y) = y)) ∧
    portCoupling ((ContinuousLinearMap.adjoint V).comp (B.K.comp V)) ≤ portCoupling B.K ∧
    (Function.Surjective V₁ → Function.Surjective V₂ →
      portCoupling ((ContinuousLinearMap.adjoint V).comp (B.K.comp V)) = portCoupling B.K) ∧
    portCoupling K_inv = portCoupling B.K ∧
    portCoupling K_eff ≤ portCoupling B.K

/-! ## Theorem 1 (`thm:universal`) & Proposition 3.1 (`prop:strict`) -/

/-- Theorem 1(a,c) & Proposition 3.1 (universal 3D geometry-free ME ceiling, passive-phase
energy-conversion no-go, and strict inequality at finite contrast):
Given `S : MEContinuumSystem H_mech H_EM` satisfying `(H1)–(H3)`, the effective susceptibility
`(κ_eff, α_eff, μ_eff)` of Lemma 0(b) obeys:
(a) multiplicative bound `|uᵀ α_eff v| ≤ kMEStar kp km * √((uᵀ κ_eff u)(vᵀ μ_eff v))` for all
`u, v ∈ ℝ³` and ratio bound `kMEEff κ_eff α_eff μ_eff ≤ kMEStar kp km ≤ kp * km` (with strict
`kMEStar kp km < min kp km` and `kMEStar kp km < kp * km` whenever `0 < kp * km`);
(c) passive-phase no-go `FoM_ME(u, v) = (uᵀ α_eff v)² / (uᵀ κ_eff u) ≤ (kMEStar kp km)² (vᵀ μ_eff v)
≤ (kMEStar kp km)² ⟨ι_EM v, μ_σ (ι_EM v)⟩` for all `u ≠ 0, v ∈ ℝ³`;
(Prop 3.1) strict inequality `kMEEff κ_eff α_eff μ_eff < kMEStar kp km` whenever `0 < kp * km`
and `S.HasCrossNullLagrangian` holds. -/
def Paper_Theorem1_ac_and_Prop31 {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM) : Prop :=
  ∃ (P_BC : H_mech →L[ℝ] H_mech) (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ),
    (∀ x : H_mech, P_BC x ∈ S.V_BC) ∧
    (∀ x : H_mech, ∀ v ∈ S.V_BC, ⟪x - P_BC x, v⟫ = 0) ∧
    (Matrix.fromBlocks κ_eff α_eff α_effᵀ μ_eff).PosDef ∧
    κ_eff.PosDef ∧ μ_eff.PosDef ∧
    (∀ Ebar Hbar : EuclideanSpace ℝ (Fin 3),
      let quad := (Ebar : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (Ebar : Fin 3 → ℝ) +
        2 * ((Ebar : Fin 3 → ℝ) ⬝ᵥ α_eff.mulVec (Hbar : Fin 3 → ℝ)) +
        (Hbar : Fin 3 → ℝ) ⬝ᵥ μ_eff.mulVec (Hbar : Fin 3 → ℝ)
      (∀ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM → H - S.ι_EM Hbar ∈ S.G_EM →
        quad ≤ ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2) ∧
      (∃ E H : H_EM, E - S.ι_EM Ebar ∈ S.G_EM ∧ H - S.ι_EM Hbar ∈ S.G_EM ∧
        ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫ - ‖P_BC (S.aField E + S.bField H)‖ ^ 2 = quad)) ∧
    (∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ α_eff.mulVec v| ≤
        kMEStar S.kp S.km * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v))) ∧
    (kMEEff κ_eff α_eff μ_eff ≤ kMEStar S.kp S.km ∧ kMEStar S.kp S.km ≤ S.kp * S.km) ∧
    (0 < S.kp * S.km → kMEStar S.kp S.km < min S.kp S.km ∧ kMEStar S.kp S.km < S.kp * S.km) ∧
    (∀ u v : Fin 3 → ℝ, u ≠ 0 →
      (u ⬝ᵥ α_eff.mulVec v) ^ 2 / (u ⬝ᵥ κ_eff.mulVec u) ≤
        (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) ∧
      (kMEStar S.kp S.km) ^ 2 * (v ⬝ᵥ μ_eff.mulVec v) ≤
        (kMEStar S.kp S.km) ^ 2 * ⟪S.ι_EM (WithLp.toLp 2 v), S.μ_σ (S.ι_EM (WithLp.toLp 2 v))⟫) ∧
    (0 < S.kp * S.km → S.HasCrossNullLagrangian → kMEEff κ_eff α_eff μ_eff < kMEStar S.kp S.km)

/-- Theorem 1(b) (limiting sharpness via geometric-mean stiffness matching `eq:geom_mean`):
For any `kp, km ∈ (0, 1)` and positive stiffnesses/susceptibilities `cpe, cmh, κpσ, μmσ > 0`,
there exists a unique volume fraction `fp ∈ (0, 1)` satisfying geometric-mean stiffness matching
(equivalently `t = tStar kp km`), `uniaxialLimitKMESq kp km` is stationary at `tStar kp km` with
value `(kMEStar kp km)²`, and `uniaxialLaminateKME → kMEStar kp km` as `κm/κpσ, μp/μmσ → 0⁺`. -/
def Paper_Theorem1_b_LimitingSharpness (kp km cpe cmh κpσ μmσ : ℝ) : Prop :=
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
      |uniaxialLaminateKME fp (1 - fp) cpe cmh kp km κpσ μmσ κm μp - kMEStar kp km| < ε)

/-! ## Theorem 2 (`thm:clamping`) -/

/-- Theorem 2(a) (free-vs-clamped Loewner ordering, exact Schur jump `eq:clamp_jump`,
and shear-transfer clamping inversion):
(1) For nested closed subspaces `V_free ⊆ V_clamp` of a Hilbert space `H`, their orthogonal
projections satisfy `P_free ⪯ P_clamp` and `Π_clamp ⪯ Π_free`;
(2) For any SPD 12x12 `M_eff = fromBlocks s_eff B_effᵀ B_eff K_free`, `K_clamp = K_free - B_eff s_eff⁻¹ B_effᵀ`
equals `(L_eff[6:12, 6:12])⁻¹`, is SPD, satisfies `K_clamp ⪯ K_free`, and obeys
`α_free - α_clamp = d_eff * s_eff⁻¹ * q_{m,eff}ᵀ`;
(3) For any `fp, fm, c44p, c44m > 0` and `e15 ≠ 0, q15 ≠ 0`, `zLaminateShearAlphaClamp ≠ 0`. -/
def Paper_Theorem2_a_ClampingAndShear {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V_free V_clamp : Submodule ℝ H)
    (s_eff : Matrix (Fin 6) (Fin 6) ℝ) (d_eff q_m_eff : Matrix (Fin 3) (Fin 6) ℝ)
    (κ_free α_free μ_free : Matrix (Fin 3) (Fin 3) ℝ)
    (fp fm c44p c44m e15 q15 : ℝ) : Prop :=
  (∃ (P_free P_clamp : H →L[ℝ] H),
    (∀ x, P_free x ∈ V_free) ∧ (∀ x, ∀ v ∈ V_free, ⟪x - P_free x, v⟫ = 0) ∧
    (∀ x, P_clamp x ∈ V_clamp) ∧ (∀ x, ∀ v ∈ V_clamp, ⟪x - P_clamp x, v⟫ = 0) ∧
    (∀ x : H, ‖P_free x‖ ^ 2 ≤ ‖P_clamp x‖ ^ 2 ∧ ‖x - P_clamp x‖ ^ 2 ≤ ‖x - P_free x‖ ^ 2)) ∧
  (let B_eff : Matrix EMIdx (Fin 6) ℝ := (Matrix.fromCols d_effᵀ q_m_effᵀ)ᵀ
   let K_free : Matrix EMIdx EMIdx ℝ := Matrix.fromBlocks κ_free α_free α_freeᵀ μ_free
   let M_eff : Matrix TotalIdx TotalIdx ℝ := Matrix.fromBlocks s_eff B_effᵀ B_eff K_free
   let C_eff : Matrix (Fin 6) (Fin 6) ℝ := s_eff⁻¹
   let K_clamp : Matrix EMIdx EMIdx ℝ := K_free - B_eff * C_eff * B_effᵀ
   let L_22 : Matrix EMIdx EMIdx ℝ := (M_eff⁻¹).submatrix Sum.inr Sum.inr
   K_clamp.PosDef ∧ L_22 * K_clamp = 1 ∧ K_clamp * L_22 = 1 ∧
   MatrixLE K_clamp K_free ∧
   α_free - (K_clamp.submatrix Sum.inl Sum.inr) = d_eff * C_eff * q_m_effᵀ) ∧
  (zLaminateShearAlphaClamp fp fm c44p c44m e15 q15 ≠ 0 ∧
   0 < |zLaminateShearAlphaClamp fp fm c44p c44m e15 q15|)

/-- Theorem 2(b) Part 1 (reduced-kinematics substrate-energy-shunting ceiling `eq:thm2b_bound`,
strict monotonicity of `kMESub` in `(kp, km)`, strict decay to `0` as `η → 1⁻`, and plane-stress
Schur condensation contraction `d_I (s_{II})⁻¹ d_Iᵀ ⪯ d s⁻¹ dᵀ`):
Given `S : MEContinuumSystem H_mech H_EM` whose active strain projection `Π_BC` obeys the
energy-shunting bound `‖Π_BC (a + b)‖² ≤ (1 - η) ‖a + b‖²` for `η ∈ [0, 1)` and reduced
coupling factors `S.kp ≤ kp_full < 1`, `S.km ≤ km_full < 1`, and any 6x6 SPD compliance `s`
with coupling `d`, the effective tensor obeys both inequalities of `eq:thm2b_bound`, `kMESub`
is strictly monotone in `(kp, km)` and strictly decreasing to `0` as `η → 1⁻`, and plane-stress
condensation contracts the compliance Schur complement. -/
def Paper_Theorem2_b_SubstrateShunting {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (kp_full km_full η : ℝ)
    (s : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (d : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ) : Prop :=
  (∀ u v : Fin 3 → ℝ,
    |u ⬝ᵥ α_eff.mulVec v| ≤
      kMESub S.kp S.km η * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) ∧
    kMESub S.kp S.km η * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) ≤
      kMESub kp_full km_full η * Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v))) ∧
  (0 < kp_full * km_full →
    (kMESub S.kp S.km η < kMESub kp_full km_full η ↔ S.kp < kp_full ∨ S.km < km_full)) ∧
  (kMESub kp_full km_full 0 = kMEStar kp_full km_full) ∧
  (0 < kp_full → 0 < km_full →
    (∀ η₁ η₂ : ℝ, 0 ≤ η₁ → η₁ < η₂ → η₂ < 1 →
      kMESub kp_full km_full η₂ < kMESub kp_full km_full η₁) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ η' : ℝ, 1 - δ < η' → η' < 1 → kMESub kp_full km_full η' < ε)) ∧
  (let s_II : Matrix (Fin 3) (Fin 3) ℝ := s.submatrix Sum.inl Sum.inl
   let d_I : Matrix (Fin 3) (Fin 3) ℝ := d.submatrix id Sum.inl
   s_II.PosDef ∧ MatrixLE (d_I * s_II⁻¹ * d_Iᵀ) (d * s⁻¹ * dᵀ))

/-- Theorem 2(b) Part 2 (shared-strain clad-stack shunting verification `η = λ/(1+λ)` and
analytic limiting sharpness at `tStarSub kp km η`):
Given positive active fractions `fp, fm > 0`, substrate fraction `fsub ≥ 0`, stiffness ratio
`lam ≥ 0`, SPD `Cp, Cm`, PSD `Csub` with `fsub Csub ⪰ lam (fp Cp + fm Cm)`, and `kp, km ∈ (0, 1)`,
`η ∈ [0, 1)`, the shared-strain Rayleigh quotient is bounded by `(1 - lam/(1+lam))` times the
active compliance energy, and `substrateLimitKMESq kp km η t` attains its exact maximum
`(kMESub kp km η)²` on `(0, 1)` at `tStarSub kp km η ∈ (0, 1)`. -/
def Paper_Theorem2_b_CladStackSharpness
    (fp fm fsub lam : ℝ) (Cp Cm Csub : Matrix (Fin 3) (Fin 3) ℝ)
    (kp km η : ℝ) : Prop :=
  (∀ gp gm ε : Fin 3 → ℝ, ε ≠ 0 →
    (fp * (gp ⬝ᵥ ε) + fm * (gm ⬝ᵥ ε)) ^ 2 /
      (ε ⬝ᵥ (fp • Cp + fm • Cm + fsub • Csub).mulVec ε) ≤
      (1 - lam / (1 + lam)) * (fp * (gp ⬝ᵥ Cp⁻¹.mulVec gp) + fm * (gm ⬝ᵥ Cm⁻¹.mulVec gm))) ∧
  (let ts := tStarSub kp km η
   0 < ts ∧ ts < 1 ∧
   (∀ t : ℝ, 0 < t → t < 1 → substrateLimitKMESq kp km η t ≤ (kMESub kp km η) ^ 2) ∧
   substrateLimitKMESq kp km η ts = (kMESub kp km η) ^ 2)

/-- Theorem 2(c)(i) (horizontally uniform 2-2 rigid-substrate multilayer annihilation):
When horizontal translation invariance and traction-free top equilibrium decouple the
reduced electromagnetic energy into `J_E E + J_H H` with even `J_H (-H) = J_H H`,
the effective magnetoelectric coupling tensor vanishes identically (`α_eff = 0`). -/
def Paper_Theorem2_ci_Rigid22Annihilation
    (α_eff : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  α_eff = 0

/-- Theorem 2(c)(ii) (extruded 1-3 vertical nanopillar two-sided `O(a/h)` Loewner convergence `eq:13_escape`):
Given SPD `K_par` with operator norm bound `M_sq` and primal/dual boundary-layer constants
`C1', C3 ≥ 0`, there exists `C > 0` independent of `a, h` such that for all `0 < a < h`
and every SPD `K_rigid` obeying the primal bottom-cutoff upper bound on `K_rigid⁻¹` and dual
top-slab upper bound on `K_rigid`, `K_par - C (a/h) I_6 ⪯ K_rigid ⪯ K_par + C (a/h) I_6`. -/
def Paper_Theorem2_cii_Rigid13Convergence
    (K_par : Matrix EMIdx EMIdx ℝ) (C1' C3 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a h : ℝ) (K_rigid : Matrix EMIdx EMIdx ℝ),
      0 < a → a < h → K_rigid.PosDef →
      MatrixLE K_rigid⁻¹ (K_par⁻¹ + (C1' * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) →
      MatrixLE K_rigid (K_par + (C3 * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) →
      MatrixLE (K_par - (C * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ)) K_rigid ∧
      MatrixLE K_rigid (K_par + (C * (a / h)) • (1 : Matrix EMIdx EMIdx ℝ))

/-! ## Theorem 3 (`thm:hsw`) -/

/-- Theorem 3(1) & Loewner-squeeze collapse (from Theorem 3(2)):
Given full-column-rank `U`, `N` SPD phases `L_phase` with positive volume fractions summing to `1`,
strictly ordered SPD comparison tensors `L₀⁻ ≺ L_r ≺ L₀⁺`, Willis tensors `0 ⪯ P₀⁻ ⪯ (L₀⁻)⁻¹`
and `0 ⪯ P₀⁺ ⪯ (L₀⁺)⁻¹`, and an SPD `L_eff` obeying the lower and upper Fenchel-Willis
polarization inequalities:
(1) `refGreenSymbol U L₀⁻` satisfies `0 ⪯ Γ₀ ⪯ (L₀⁻)⁻¹`, all HSW matrices are SPD,
`reussMean ⪯ L_HS(L₀⁻) ⪯ L_eff ⪯ L_HS(L₀⁺) ⪯ voigtMean`, and
`L_HS(L₀⁺)⁻¹ ⪯ L_eff⁻¹ ⪯ L_HS(L₀⁻)⁻¹`;
(2) whenever the lower and upper HSW bounds coincide (`L_HS(L₀⁻) = L_HS(L₀⁺)`), both equal `L_eff`. -/
def Paper_Theorem3_12_HSWEnclosures {N : ℕ}
    (U : Matrix TotalIdx (Fin 7) ℝ)
    (f : Fin N → ℝ) (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (L₀_lo P₀_lo L₀_hi P₀_hi L_eff : Matrix TotalIdx TotalIdx ℝ) : Prop :=
  (Uᵀ * L₀_lo * U).PosDef ∧
  (refGreenSymbol U L₀_lo).PosSemidef ∧
  MatrixLE (refGreenSymbol U L₀_lo) L₀_lo⁻¹ ∧
  (reussMean f L_phase).PosDef ∧
  (L_HS f L_phase L₀_lo P₀_lo).PosDef ∧
  (L_HS f L_phase L₀_hi P₀_hi).PosDef ∧
  (voigtMean f L_phase).PosDef ∧
  MatrixLE (reussMean f L_phase) (L_HS f L_phase L₀_lo P₀_lo) ∧
  MatrixLE (L_HS f L_phase L₀_lo P₀_lo) L_eff ∧
  MatrixLE L_eff (L_HS f L_phase L₀_hi P₀_hi) ∧
  MatrixLE (L_HS f L_phase L₀_hi P₀_hi) (voigtMean f L_phase) ∧
  MatrixLE (L_HS f L_phase L₀_hi P₀_hi)⁻¹ L_eff⁻¹ ∧
  MatrixLE L_eff⁻¹ (L_HS f L_phase L₀_lo P₀_lo)⁻¹ ∧
  (L_HS f L_phase L₀_lo P₀_lo = L_HS f L_phase L₀_hi P₀_hi →
    L_HS f L_phase L₀_lo P₀_lo = L_eff ∧ L_HS f L_phase L₀_hi P₀_hi = L_eff)

/-- Theorem 3(3)(i) (single-port parasitic-shunting refinement):
Given `S : MEContinuumSystem H_mech H_EM`, SPD `(κ_eff, μ_eff)`, and leakage ratios `δ_e, δ_m ≥ 0`
on the complementary phases for a fixed nonzero port pair `(u, v)`, setting
`kt_p = kp / √(1 + δ_e)` and `kt_m = km / √(1 + δ_m)` yields the refined directional bound
`|uᵀ α_eff v| / √((uᵀ κ_eff u)(vᵀ μ_eff v)) ≤ kMEStar kt_p kt_m ≤ kMEStar kp km`,
with strict tightening whenever `0 < kp * km` and `0 < δ_e + δ_m`. -/
def Paper_Theorem3_3_i_SinglePortShunting {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (δ_e δ_m : ℝ) (u v : Fin 3 → ℝ) : Prop :=
  let kt_p := S.kp / Real.sqrt (1 + δ_e)
  let kt_m := S.km / Real.sqrt (1 + δ_m)
  |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) ≤
    kMEStar kt_p kt_m ∧
  kMEStar kt_p kt_m ≤ kMEStar S.kp S.km ∧
  (0 < S.kp * S.km → 0 < δ_e + δ_m → kMEStar kt_p kt_m < kMEStar S.kp S.km)

/-- Theorem 3(3)(ii) (uniform operator-norm parasitic-shunting refinement):
Given `S : MEContinuumSystem H_mech H_EM`, SPD `(κ_eff, μ_eff)`, and uniform leakage ratios
`δ_e, δ_m ≥ 0` across all nonzero port pairs `(u, v)`, proves the operator-norm ceiling
`kMEEff κ_eff α_eff μ_eff ≤ kMEStar kt_p kt_m ≤ kMEStar kp km`, with strict tightening whenever
`0 < kp * km` and `0 < δ_e + δ_m`. -/
def Paper_Theorem3_3_ParasiticShunting {H_mech H_EM : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff α_eff μ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (δ_e δ_m : ℝ) : Prop :=
  let kt_p := S.kp / Real.sqrt (1 + δ_e)
  let kt_m := S.km / Real.sqrt (1 + δ_m)
  (∀ u v : Fin 3 → ℝ, u ≠ 0 → v ≠ 0 →
    |u ⬝ᵥ α_eff.mulVec v| / Real.sqrt ((u ⬝ᵥ κ_eff.mulVec u) * (v ⬝ᵥ μ_eff.mulVec v)) ≤
      kMEStar kt_p kt_m) ∧
  kMEEff κ_eff α_eff μ_eff ≤ kMEStar kt_p kt_m ∧
  kMEStar kt_p kt_m ≤ kMEStar S.kp S.km ∧
  (0 < S.kp * S.km → 0 < δ_e + δ_m → kMEStar kt_p kt_m < kMEStar S.kp S.km)

/-! ## Theorem 4 (`thm:finite`) -/

/-- Theorem 4(a,b) (finite-body variational identity `eq:finite_var`, universal extrinsic
polarizability ceiling `eq:finite_bound`, and triaxial ellipsoid shape law `eq:ellipsoid_bound`):
Given `F : FiniteBodySystem H_mech H_body H_ext` in vacuum `(ε₀, μ₀)` with positive clamped
susceptibility and vacuum-adjusted coupling factors `kt_p, kt_m ∈ [0, 1)`, there exist
the orthogonal projection `P_free` onto `s^{1/2} S_free` and symmetric PSD 6x6 extrinsic
dipole-polarizability tensor `Λ_ext = fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm` obeying:
(a) the exact finite-body variational identity `eq:finite_var`;
(b) the universal extrinsic polarizability ceiling
`|uᵀ Λ_em v| ≤ kMEStar kt_p kt_m * √((uᵀ Λ_ee u)(vᵀ Λ_mm v))` for all `u, v ∈ ℝ³`, exact triaxial
ellipsoid energy minimization, and the ellipsoidal shape ceiling `eq:ellipsoid_bound`. -/
def Paper_Theorem4_ab_FiniteBody {H_mech H_body H_ext : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_body] [InnerProductSpace ℝ H_body] [CompleteSpace H_body]
    [NormedAddCommGroup H_ext] [InnerProductSpace ℝ H_ext] [CompleteSpace H_ext]
    (F : FiniteBodySystem H_mech H_body H_ext) : Prop :=
  let V_free : Submodule ℝ H_mech := Submodule.map F.s_half.toLinearMap F.S_free
  let sOp : H_mech →L[ℝ] H_mech := F.s_half.toContinuousLinearMap.comp F.s_half.toContinuousLinearMap
  let Δκ_σ : H_body →L[ℝ] H_body := F.Δκ_ε + F.e.comp (sOp.comp F.e_adj)
  let Δμ_σ : H_body →L[ℝ] H_body := F.Δμ_ε + F.q.comp (sOp.comp F.q_adj)
  ∃ (P_free : H_mech →L[ℝ] H_mech) (Λ_ee Λ_em Λ_mm : Matrix (Fin 3) (Fin 3) ℝ),
    (∀ x : H_mech, P_free x ∈ V_free) ∧
    (∀ x : H_mech, ∀ v ∈ V_free, ⟪x - P_free x, v⟫ = 0) ∧
    (Matrix.fromBlocks Λ_ee Λ_em Λ_emᵀ Λ_mm).PosSemidef ∧
    (∀ E₀ H₀ : EuclideanSpace ℝ (Fin 3),
      let quad := (E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_ee.mulVec (E₀ : Fin 3 → ℝ) +
        2 * ((E₀ : Fin 3 → ℝ) ⬝ᵥ Λ_em.mulVec (H₀ : Fin 3 → ℝ)) +
        (H₀ : Fin 3 → ℝ) ⬝ᵥ Λ_mm.mulVec (H₀ : Fin 3 → ℝ)
      let redE : H_ext → H_ext → ℝ := fun φ ψ =>
        let E := F.ι_body E₀ - F.grad_body φ
        let H := F.ι_body H₀ - F.grad_body ψ
        ⟪E, Δκ_σ E⟫ + ⟪H, Δμ_σ H⟫ -
          ‖P_free (F.s_half (F.e_adj E) + F.s_half (F.q_adj H))‖ ^ 2 +
          F.ε₀ * ‖φ‖ ^ 2 + F.μ₀ * ‖ψ‖ ^ 2
      (∀ φ ψ : H_ext, quad ≤ redE φ ψ) ∧ (∃ φ ψ : H_ext, redE φ ψ = quad)) ∧
    (∀ u v : Fin 3 → ℝ,
      |u ⬝ᵥ Λ_em.mulVec v| ≤
        kMEStar F.kt_p F.kt_m * Real.sqrt ((u ⬝ᵥ Λ_ee.mulVec u) * (v ⬝ᵥ Λ_mm.mulVec v))) ∧
    (∀ κ_max μ_max N_e N_m : ℝ, ∀ u v : Fin 3 → ℝ,
      F.ε₀ ≤ κ_max → F.μ₀ ≤ μ_max → 0 < N_e → N_e < 1 → 0 < N_m → N_m < 1 →
      (∀ E : H_body, ⟪E, Δκ_σ E⟫ ≤ (κ_max - F.ε₀) * ‖E‖ ^ 2) →
      (∀ H : H_body, ⟪H, Δμ_σ H⟫ ≤ (μ_max - F.μ₀) * ‖H‖ ^ 2) →
      (∃ φ_e : H_ext,
        (κ_max - F.ε₀) * ‖F.ι_body (WithLp.toLp 2 u) - F.grad_body φ_e‖ ^ 2 + F.ε₀ * ‖φ_e‖ ^ 2 ≤
          F.vol * ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e) →
      (∃ ψ_m : H_ext,
        (μ_max - F.μ₀) * ‖F.ι_body (WithLp.toLp 2 v) - F.grad_body ψ_m‖ ^ 2 + F.μ₀ * ‖ψ_m‖ ^ 2 ≤
          F.vol * ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m) →
      |u ⬝ᵥ Λ_em.mulVec v| / F.vol ≤
        kMEStar F.kt_p F.kt_m *
          Real.sqrt (ellipsoidPolarizabilityDensity κ_max F.ε₀ N_e *
            ellipsoidPolarizabilityDensity μ_max F.μ₀ N_m)) ∧
    (∀ vol κ ε₀ N_e : ℝ, 0 < vol → 0 < ε₀ → ε₀ ≤ κ → 0 < N_e → N_e < 1 →
      let c_opt := ε₀ / (ε₀ + N_e * (κ - ε₀))
      (∀ c : ℝ, vol * ellipsoidPolarizabilityDensity κ ε₀ N_e ≤ ellipsoidEnergy vol κ ε₀ N_e c) ∧
      ellipsoidEnergy vol κ ε₀ N_e c_opt = vol * ellipsoidPolarizabilityDensity κ ε₀ N_e)

/-! ## Theorem 5 (`thm:dynamic`) -/

/-- Theorem 5(a,b) (causal broadband sum rules `eq:kk_signed` & `eq:kk_unsigned`, high-frequency
series decay, and smooth-density integrand identity):
Given a `CausalSpectralMeasure` whose static limit `(κ_0, α_0, μ_0)` obeys Theorem 1(a) and
the frozen-lattice lower bounds `(1 - kp²) κ_0 ⪯ κ_micro`, `(1 - km²) μ_0 ⪯ μ_micro`,
proves both `eq:kk_signed` and `eq:kk_unsigned` for all `u, v ∈ ℝ³`, together with the
series limit `∑ c_n / (λ_n + y²) → 0` as `y → +∞` for nonnegative summable `c_n / λ_n` and
the algebraic integrand identity `(2 / ω²)((ω / π) a) = (2 / π)(a / ω)` for `ω, π > 0`.
(Helper lemmas `frozen_lattice_lower_bound` and `herglotz_passivity_step` are proved in `Theorem5.lean`.) -/
def Paper_Theorem5_ab_CausalSumRules (C : CausalSpectralMeasure) (kp km : ℝ) : Prop :=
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
      kp * km * Real.sqrt ((u ⬝ᵥ C.κ_0.mulVec u) * (v ⬝ᵥ C.μ_0.mulVec v))) ∧
  (∀ (c lam : ℕ → ℝ), (∀ n, 0 ≤ c n) → (∀ n, 0 < lam n) →
    Summable (fun n => c n / lam n) →
    Filter.Tendsto (fun y : ℝ => ∑' n : ℕ, c n / (lam n + y ^ 2)) Filter.atTop (nhds 0)) ∧
  (∀ ω pi_val a : ℝ, 0 < ω → 0 < pi_val →
    (2 / ω ^ 2) * ((ω / pi_val) * a) = (2 / pi_val) * (a / ω))

/-- Theorem 5(a,b) supporting steps (frozen-lattice lower bound and Herglotz passivity on `ℂ₊`):
(1) Given `S : MEContinuumSystem H_mech H_EM` and static `κ_eff` bounded above by `⟪E, κ_σ E⟫` on
`ι_EM u + G_EM`, any frozen-lattice trial `E₀ ∈ ι_EM u + G_EM` obeys `(1 - kp²) (uᵀ κ_eff u) ≤ ⟪E₀, κ_ε E₀⟫`;
(2) Given `z ∈ ℂ` (`z.im > 0`), passive `K_star` (`(inner ℂ w ((star z) • K_star w)).im ≤ -z.im * K₀_val`),
and Hermitian nonnegative `K_stiff` and `M_op`, `-(inner ℂ w ((star z) • A w)).im ≥ z.im * (K₀_val + ‖z‖² * M_val) ≥ 0`. -/
def Paper_Theorem5_FrozenAndPassivity {H_mech H_EM U : Type*}
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (S : MEContinuumSystem H_mech H_EM)
    (κ_eff : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (E₀ : H_EM)
    (K_star K_stiff M_op : U →L[ℂ] U)
    (z : ℂ) (w : U) (K₀_val : ℝ) : Prop :=
  ((1 - S.kp ^ 2) * ((u : Fin 3 → ℝ) ⬝ᵥ κ_eff.mulVec (u : Fin 3 → ℝ)) ≤ ⟪E₀, S.κ_ε E₀⟫) ∧
  (let A_w : U := K_star w + K_stiff w - (z ^ 2) • M_op w
   z.im * (K₀_val + ‖z‖ ^ 2 * (inner ℂ w (M_op w)).re) ≤ -(inner ℂ w ((star z) • A_w)).im ∧
   0 ≤ -(inner ℂ w ((star z) • A_w)).im)

/-- Theorem 5(c) (single-frequency Unitary-Cayley resonant-peak ceiling `eq:cayley_peak`):
Given `S : SingleFreqViscoelastic H_stress` with closed subspace `W`, bounded self-adjoint
reduced operator `A_tilde : W →L[ℂ] W`, positive-definite `C'_half, C''_half` satisfying
phase quality-factor bounds `Q_mp, Q_mm > 0` and coupling bounds `kp_ω, km_ω ∈ [0, 1)` on
disjoint active phases, there exist the orthogonal projection `P_W : H_stress →L[ℂ] S.W`,
resolvent `R_W = (A_tilde - i I)⁻¹`, and isometric extension `U_tilde` on `H_stress` satisfying
`R(ω) = (i/2)(I - U_tilde)` and the Unitary-Cayley resonant-peak ceiling `eq:cayley_peak`
for all `u, v ∈ ℝ³`. -/
def Paper_Theorem5_c_UnitaryCayley {H_stress : Type*}
    [NormedAddCommGroup H_stress] [InnerProductSpace ℂ H_stress] [CompleteSpace H_stress]
    (S : SingleFreqViscoelastic H_stress) : Prop :=
  ∃ (P_W : H_stress →L[ℂ] S.W) (R_W : S.W →L[ℂ] S.W) (U_tilde : H_stress →L[ℂ] H_stress),
    (∀ x : H_stress, ∀ w : S.W, inner ℂ (x - (P_W x : H_stress)) (w : H_stress) = 0) ∧
    (∀ x : S.W, R_W (S.A_tilde x - Complex.I • x) = x) ∧
    (∀ y : S.W, S.A_tilde (R_W y) - Complex.I • (R_W y) = y) ∧
    (∀ x : H_stress, ‖U_tilde x‖ = ‖x‖) ∧
    (∀ x : H_stress, (R_W (P_W x) : H_stress) = (Complex.I / 2 : ℂ) • (x - U_tilde x)) ∧
    (∀ u v : Fin 3 → ℝ,
      ‖inner ℂ (S.a_tilde u) (R_W (P_W (S.b_tilde v)) : H_stress)‖ ≤
        (Real.sqrt (S.Q_mp * S.Q_mm) / 2) *
          ((S.kp_ω * S.km_ω) / Real.sqrt ((1 - S.kp_ω ^ 2) * (1 - S.km_ω ^ 2))) *
          Real.sqrt ((u ⬝ᵥ S.κ_micro.mulVec u) * (v ⬝ᵥ S.μ_micro.mulVec v)))

end MultiferroicCeiling
