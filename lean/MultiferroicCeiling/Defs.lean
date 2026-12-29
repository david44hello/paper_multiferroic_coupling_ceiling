-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

/-!
# Shared Definitions (Multiferroic Coupling Ceiling)

All definitions used by the compared main theorems (Lemma 0, Theorems 1--5,
and Proposition 3.1) are collected here.
-/

namespace MultiferroicCeiling

open scoped RealInnerProductSpace Matrix

/-! ## 1. Universal Coupling Ceilings and Optimal Stiffness Fractions -/

/-- Universal 3D geometry-free magnetoelectric coupling ceiling `k_ME^*(k_p, k_m)` (eq. (7)). -/
noncomputable def kMEStar (kp km : ℝ) : ℝ :=
  kp * km / (1 + Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)))

/-- Shared-strain substrate-energy-shunting degradation ceiling `k_ME^{sub}(k_p, k_m; η)` (eq. (15)). -/
noncomputable def kMESub (kp km η : ℝ) : ℝ :=
  (1 - η) * kp * km /
    (Real.sqrt ((1 - η * kp ^ 2) * (1 - η * km ^ 2)) +
      Real.sqrt ((1 - kp ^ 2) * (1 - km ^ 2)))

/-- Optimal stiffness fraction `t^*(k_p, k_m)` for geometric-mean stiffness matching (eq. (10)). -/
noncomputable def tStar (kp km : ℝ) : ℝ :=
  Real.sqrt (1 - kp ^ 2) / (Real.sqrt (1 - kp ^ 2) + Real.sqrt (1 - km ^ 2))

/-- Optimal stiffness fraction `t^*(η)` for the substrate-shunted 5-layer stack (Theorem 2(b)). -/
noncomputable def tStarSub (kp km η : ℝ) : ℝ :=
  Real.sqrt ((1 - kp ^ 2) * (1 - η * km ^ 2)) /
    (Real.sqrt ((1 - kp ^ 2) * (1 - η * km ^ 2)) +
      Real.sqrt ((1 - km ^ 2) * (1 - η * kp ^ 2)))

/-! ## 2. Matrix Loewner Order and Pointwise 12x12 Partial-Legendre Tensors -/

/-- Index type for the 6-component electromagnetic vector `(E, H)` or `(D, B)`. -/
abbrev EMIdx := Fin 3 ⊕ Fin 3

/-- Index type for the 12-component coupled vector `(ε, D, B)` or `(σ, E, H)`. -/
abbrev TotalIdx := Fin 6 ⊕ EMIdx

/-- Loewner positive-semidefinite matrix order `A ⪯ B` (`B - A` is PSD). -/
def MatrixLE {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

/-- Strict Loewner positive-definite matrix order `A ≺ B` (`B - A` is SPD). -/
def MatrixLT {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosDef

/-- Pointwise local magnetoelectroelastic constitutive data satisfying (H1)--(H3). -/
structure LocalConstitutiveData where
  C : Matrix (Fin 6) (Fin 6) ℝ
  κ_ε : Matrix (Fin 3) (Fin 3) ℝ
  μ_ε : Matrix (Fin 3) (Fin 3) ℝ
  e : Matrix (Fin 3) (Fin 6) ℝ
  q : Matrix (Fin 3) (Fin 6) ℝ
  c_min : ℝ
  c_max : ℝ
  κ_min : ℝ
  κ_max : ℝ
  μ_min : ℝ
  μ_max : ℝ
  kp : ℝ
  km : ℝ
  hc_pos : 0 < c_min
  hc_le : c_min ≤ c_max
  hκ_pos : 0 < κ_min
  hκ_le : κ_min ≤ κ_max
  hμ_pos : 0 < μ_min
  hμ_le : μ_min ≤ μ_max
  hkp_nonneg : 0 ≤ kp
  hkp_lt : kp < 1
  hkm_nonneg : 0 ≤ km
  hkm_lt : km < 1
  hC_symm : C.IsHermitian
  hκ_symm : κ_ε.IsHermitian
  hμ_symm : μ_ε.IsHermitian
  hC_lower : MatrixLE (c_min • (1 : Matrix (Fin 6) (Fin 6) ℝ)) C
  hC_upper : MatrixLE C (c_max • (1 : Matrix (Fin 6) (Fin 6) ℝ))
  hκ_lower : MatrixLE (κ_min • (1 : Matrix (Fin 3) (Fin 3) ℝ)) κ_ε
  hκ_upper : MatrixLE κ_ε (κ_max • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  hμ_lower : MatrixLE (μ_min • (1 : Matrix (Fin 3) (Fin 3) ℝ)) μ_ε
  hμ_upper : MatrixLE μ_ε (μ_max • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  /-- Pointwise disjoint active-phase support consequence (H1): `e * C⁻¹ * qᵀ = 0`. -/
  h_disjoint : e * C⁻¹ * qᵀ = 0
  /-- Coupling factor bound (H3) for piezoelectric phase: `(1 - kp²) κ^σ ⪯ κ^ε`. -/
  hkp_bound : MatrixLE ((1 - kp ^ 2) • (κ_ε + e * C⁻¹ * eᵀ)) κ_ε
  /-- Coupling factor bound (H3) for piezomagnetic phase: `(1 - km²) μ^σ ⪯ μ^ε`. -/
  hkm_bound : MatrixLE ((1 - km ^ 2) • (μ_ε + q * C⁻¹ * qᵀ)) μ_ε

namespace LocalConstitutiveData

noncomputable def s (D : LocalConstitutiveData) : Matrix (Fin 6) (Fin 6) ℝ := D.C⁻¹
noncomputable def d (D : LocalConstitutiveData) : Matrix (Fin 3) (Fin 6) ℝ := D.e * D.s
noncomputable def q_m (D : LocalConstitutiveData) : Matrix (Fin 3) (Fin 6) ℝ := D.q * D.s
noncomputable def κ_σ (D : LocalConstitutiveData) : Matrix (Fin 3) (Fin 3) ℝ :=
  D.κ_ε + D.e * D.s * D.eᵀ
noncomputable def μ_σ (D : LocalConstitutiveData) : Matrix (Fin 3) (Fin 3) ℝ :=
  D.μ_ε + D.q * D.s * D.qᵀ
noncomputable def C_DB (D : LocalConstitutiveData) : Matrix (Fin 6) (Fin 6) ℝ :=
  D.C + D.eᵀ * D.κ_ε⁻¹ * D.e + D.qᵀ * D.μ_ε⁻¹ * D.q

/-- Off-diagonal coupling block `[-eᵀ (κ^ε)⁻¹, -qᵀ (μ^ε)⁻¹]` of `L`. -/
noncomputable def L_12 (D : LocalConstitutiveData) : Matrix (Fin 6) EMIdx ℝ :=
  Matrix.fromCols (-(D.eᵀ * D.κ_ε⁻¹)) (-(D.qᵀ * D.μ_ε⁻¹))

/-- Lower-right electromagnetic block `diag((κ^ε)⁻¹, (μ^ε)⁻¹)` of `L`. -/
noncomputable def L_22 (D : LocalConstitutiveData) : Matrix EMIdx EMIdx ℝ :=
  Matrix.fromBlocks D.κ_ε⁻¹ 0 0 D.μ_ε⁻¹

/-- Partial-Legendre 12x12 internal-energy stiffness matrix `L` (eq. (4)). -/
noncomputable def L (D : LocalConstitutiveData) : Matrix TotalIdx TotalIdx ℝ :=
  Matrix.fromBlocks D.C_DB D.L_12 D.L_12ᵀ D.L_22

/-- Off-diagonal coupling block `[dᵀ, q_mᵀ]` of `M`. -/
noncomputable def M_12 (D : LocalConstitutiveData) : Matrix (Fin 6) EMIdx ℝ :=
  Matrix.fromCols D.dᵀ D.q_mᵀ

/-- Lower-right electromagnetic block `diag(κ^σ, μ^σ)` of `M`. -/
noncomputable def M_22 (D : LocalConstitutiveData) : Matrix EMIdx EMIdx ℝ :=
  Matrix.fromBlocks D.κ_σ 0 0 D.μ_σ

/-- Gibbs compliance 12x12 matrix `M = L⁻¹` (eq. (4)). -/
noncomputable def M (D : LocalConstitutiveData) : Matrix TotalIdx TotalIdx ℝ :=
  Matrix.fromBlocks D.s D.M_12 D.M_12ᵀ D.M_22

end LocalConstitutiveData

/-! ## 3. Hilbert-Space Complementary Homogenization (Lemma 0(a)) -/

/-- Abstract Hilbert-space complementary homogenization splitting `H = range ι₀ ⊕ E₀ ⊕ S₀`
with bounded symmetric uniformly coercive constitutive operator `L`. -/
structure DualHomogSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  ι₀ : EuclideanSpace ℝ TotalIdx →L[ℝ] H
  E₀ : Submodule ℝ H
  S₀ : Submodule ℝ H
  L : H →L[ℝ] H
  ℓ_min : ℝ
  ℓ_max : ℝ
  hℓ_pos : 0 < ℓ_min
  hℓ_le : ℓ_min ≤ ℓ_max
  hι_isom : ∀ x y : EuclideanSpace ℝ TotalIdx, ⟪ι₀ x, ι₀ y⟫ = ⟪x, y⟫
  hE_closed : IsClosed (E₀ : Set H)
  hS_closed : IsClosed (S₀ : Set H)
  hE_orth_const : ∀ x : EuclideanSpace ℝ TotalIdx, ∀ e ∈ E₀, ⟪ι₀ x, e⟫ = 0
  hS_orth_const : ∀ x : EuclideanSpace ℝ TotalIdx, ∀ s ∈ S₀, ⟪ι₀ x, s⟫ = 0
  hES_orth : ∀ e ∈ E₀, ∀ s ∈ S₀, ⟪e, s⟫ = 0
  h_decomp : ∀ v : H, ∃ (c : EuclideanSpace ℝ TotalIdx) (e : H) (s : H),
    e ∈ E₀ ∧ s ∈ S₀ ∧ v = ι₀ c + e + s
  hL_symm : ∀ x y : H, ⟪L x, y⟫ = ⟪x, L y⟫
  hL_lower : ∀ x : H, ℓ_min * ‖x‖ ^ 2 ≤ ⟪L x, x⟫
  hL_upper : ∀ x : H, ⟪L x, x⟫ ≤ ℓ_max * ‖x‖ ^ 2

/-! ## 4. Block-Diagonal Port-Compression Framework (Lemma 0(c)) -/

/-- Hilbert-space direct sum `X₁ × X₂` equipped with the `L²` inner product. -/
abbrev HProd (X₁ X₂ : Type*) := WithLp 2 (X₁ × X₂)

/-- Bounded symmetric uniformly coercive block operator `K` on `X₁ ⊕ X₂`. -/
structure BlockPortOperator (X₁ X₂ : Type*)
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂] where
  K : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂
  c_min : ℝ
  hc_pos : 0 < c_min
  hK_symm : ∀ x y : HProd X₁ X₂, ⟪K x, y⟫ = ⟪x, K y⟫
  hK_coercive : ∀ x : HProd X₁ X₂, c_min * ‖x‖ ^ 2 ≤ ⟪K x, x⟫

/-- Dimensionless port coupling `ρ(K) = sup_{x₁,x₂ ≠ 0} |⟨(x₁,0), K (0,x₂)⟩| / √(⟨(x₁,0),K(x₁,0)⟩ ⟨(0,x₂),K(0,x₂)⟩)`. -/
noncomputable def portCoupling {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
    (K : HProd X₁ X₂ →L[ℝ] HProd X₁ X₂) : ℝ :=
  sSup { r : ℝ | ∃ (x₁ : X₁) (x₂ : X₂), x₁ ≠ 0 ∧ x₂ ≠ 0 ∧
    r = |⟪WithLp.toLp 2 (x₁, (0 : X₂)), K (WithLp.toLp 2 ((0 : X₁), x₂))⟫| /
      Real.sqrt (⟪WithLp.toLp 2 (x₁, (0 : X₂)), K (WithLp.toLp 2 (x₁, (0 : X₂)))⟫ *
        ⟪WithLp.toLp 2 ((0 : X₁), x₂), K (WithLp.toLp 2 ((0 : X₁), x₂))⟫) }

/-- Dimensionless effective magnetoelectric coupling factor `k_ME^{eff}` of a 6x6 SPD block matrix
`(κ, α, μ)`. -/
noncomputable def kMEEff (κ α μ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (u v : Fin 3 → ℝ), u ≠ 0 ∧ v ≠ 0 ∧
    r = |u ⬝ᵥ α.mulVec v| / Real.sqrt ((u ⬝ᵥ κ.mulVec u) * (v ⬝ᵥ μ.mulVec v)) }

/-! ## 5. Elastic-Schur Multiferroic Continuum System (Lemma 0(b), Thms 1, 2, 3, Prop 3.1) -/

/-- Abstract Hilbert-space continuum formulation of a linear insulating strain-coupled
multiferroic composite satisfying (H1)--(H3) with mechanical boundary splitting
`H_mech = E_BC ⊕ S_BC` and electromagnetic splitting `H_EM = range ι_EM ⊕ G_EM ⊕ F_EM`. -/
structure MEContinuumSystem (H_mech H_EM : Type*)
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM] where
  ι_EM : EuclideanSpace ℝ (Fin 3) →L[ℝ] H_EM
  G_EM : Submodule ℝ H_EM
  E_BC : Submodule ℝ H_mech
  s_half : H_mech ≃L[ℝ] H_mech
  χ_p : H_mech →L[ℝ] H_mech
  χ_m : H_mech →L[ℝ] H_mech
  χ_p_EM : H_EM →L[ℝ] H_EM
  χ_m_EM : H_EM →L[ℝ] H_EM
  e : H_mech →L[ℝ] H_EM
  e_adj : H_EM →L[ℝ] H_mech
  q : H_mech →L[ℝ] H_EM
  q_adj : H_EM →L[ℝ] H_mech
  κ_ε : H_EM →L[ℝ] H_EM
  μ_ε : H_EM →L[ℝ] H_EM
  s_min : ℝ
  κ_min : ℝ
  μ_min : ℝ
  kp : ℝ
  km : ℝ
  hs_pos : 0 < s_min
  hκ_pos : 0 < κ_min
  hμ_pos : 0 < μ_min
  hkp_nonneg : 0 ≤ kp
  hkp_lt : kp < 1
  hkm_nonneg : 0 ≤ km
  hkm_lt : km < 1
  hι_isom : ∀ u v : EuclideanSpace ℝ (Fin 3), ⟪ι_EM u, ι_EM v⟫ = ⟪u, v⟫
  hG_closed : IsClosed (G_EM : Set H_EM)
  hG_orth_const : ∀ u : EuclideanSpace ℝ (Fin 3), ∀ g ∈ G_EM, ⟪ι_EM u, g⟫ = 0
  hE_closed : IsClosed (E_BC : Set H_mech)
  hs_symm : ∀ x y : H_mech, ⟪s_half x, y⟫ = ⟪x, s_half y⟫
  hs_coercive : ∀ x : H_mech, s_min * ‖x‖ ^ 2 ≤ ⟪s_half x, x⟫
  hχp_symm : ∀ x y : H_mech, ⟪χ_p x, y⟫ = ⟪x, χ_p y⟫
  hχp_idem : ∀ x : H_mech, χ_p (χ_p x) = χ_p x
  hχm_symm : ∀ x y : H_mech, ⟪χ_m x, y⟫ = ⟪x, χ_m y⟫
  hχm_idem : ∀ x : H_mech, χ_m (χ_m x) = χ_m x
  /-- Disjoint active phase supports (H1) in mechanical space. -/
  hχ_disjoint : ∀ x : H_mech, χ_p (χ_m x) = 0
  hχp_comm_s : ∀ x : H_mech, χ_p (s_half x) = s_half (χ_p x)
  hχm_comm_s : ∀ x : H_mech, χ_m (s_half x) = s_half (χ_m x)
  hχpEM_symm : ∀ x y : H_EM, ⟪χ_p_EM x, y⟫ = ⟪x, χ_p_EM y⟫
  hχpEM_idem : ∀ x : H_EM, χ_p_EM (χ_p_EM x) = χ_p_EM x
  hχmEM_symm : ∀ x y : H_EM, ⟪χ_m_EM x, y⟫ = ⟪x, χ_m_EM y⟫
  hχmEM_idem : ∀ x : H_EM, χ_m_EM (χ_m_EM x) = χ_m_EM x
  /-- Disjoint active phase supports (H1) in electromagnetic space. -/
  hχEM_disjoint : ∀ x : H_EM, χ_p_EM (χ_m_EM x) = 0
  he_adj : ∀ (σ : H_mech) (E : H_EM), ⟪e σ, E⟫ = ⟪σ, e_adj E⟫
  hq_adj : ∀ (σ : H_mech) (H : H_EM), ⟪q σ, H⟫ = ⟪σ, q_adj H⟫
  he_supp_out : ∀ E : H_EM, χ_p (e_adj E) = e_adj E
  he_supp_in : ∀ E : H_EM, e_adj (χ_p_EM E) = e_adj E
  hq_supp_out : ∀ H : H_EM, χ_m (q_adj H) = q_adj H
  hq_supp_in : ∀ H : H_EM, q_adj (χ_m_EM H) = q_adj H
  hκε_symm : ∀ x y : H_EM, ⟪κ_ε x, y⟫ = ⟪x, κ_ε y⟫
  hκε_coercive : ∀ x : H_EM, κ_min * ‖x‖ ^ 2 ≤ ⟪κ_ε x, x⟫
  hκε_comm_p : ∀ x : H_EM, κ_ε (χ_p_EM x) = χ_p_EM (κ_ε x)
  hμε_symm : ∀ x y : H_EM, ⟪μ_ε x, y⟫ = ⟪x, μ_ε y⟫
  hμε_coercive : ∀ x : H_EM, μ_min * ‖x‖ ^ 2 ≤ ⟪μ_ε x, x⟫
  hμε_comm_m : ∀ x : H_EM, μ_ε (χ_m_EM x) = χ_m_EM (μ_ε x)
  /-- Intrinsic piezoelectric coupling bound (H3) on `Ω_p`. -/
  hkp_bound : ∀ E : H_EM,
    ‖s_half (e_adj E)‖ ^ 2 ≤
      kp ^ 2 * (⟪χ_p_EM E, κ_ε (χ_p_EM E)⟫ + ‖s_half (e_adj E)‖ ^ 2)
  /-- Intrinsic piezomagnetic coupling bound (H3) on `Ω_m`. -/
  hkm_bound : ∀ H : H_EM,
    ‖s_half (q_adj H)‖ ^ 2 ≤
      km ^ 2 * (⟪χ_m_EM H, μ_ε (χ_m_EM H)⟫ + ‖s_half (q_adj H)‖ ^ 2)

namespace MEContinuumSystem

variable {H_mech H_EM : Type*}
  [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
  [NormedAddCommGroup H_EM] [InnerProductSpace ℝ H_EM] [CompleteSpace H_EM]

/-- Self-equilibrated stress subspace `S_BC = E_BCᗮ`. -/
noncomputable def S_BC (S : MEContinuumSystem H_mech H_EM) : Submodule ℝ H_mech :=
  S.E_BCᗮ

/-- Divergence-free electromagnetic flux subspace `F_EM = (range ι_EM ⊔ G_EM)ᗮ`. -/
noncomputable def F_EM (S : MEContinuumSystem H_mech H_EM) : Submodule ℝ H_EM :=
  (LinearMap.range S.ι_EM.toLinearMap ⊔ S.G_EM)ᗮ

/-- Compliance operator `s = s^{1/2} ∘ s^{1/2}`. -/
def sOp (S : MEContinuumSystem H_mech H_EM) : H_mech →L[ℝ] H_mech :=
  S.s_half.toContinuousLinearMap.comp S.s_half.toContinuousLinearMap

/-- Stiffness square root `C^{1/2} = (s^{1/2})⁻¹`. -/
def C_half (S : MEContinuumSystem H_mech H_EM) : H_mech ≃L[ℝ] H_mech :=
  S.s_half.symm

/-- Elastic stiffness operator `C = C^{1/2} ∘ C^{1/2}`. -/
def COp (S : MEContinuumSystem H_mech H_EM) : H_mech →L[ℝ] H_mech :=
  S.C_half.toContinuousLinearMap.comp S.C_half.toContinuousLinearMap

/-- Scaled piezoelectric stress field `a(E) = s^{1/2} eᵀ E = C^{-1/2} eᵀ E`. -/
def aField (S : MEContinuumSystem H_mech H_EM) (E : H_EM) : H_mech :=
  S.s_half (S.e_adj E)

/-- Scaled piezomagnetic stress field `b(H) = s^{1/2} qᵀ H = C^{-1/2} qᵀ H`. -/
def bField (S : MEContinuumSystem H_mech H_EM) (H : H_EM) : H_mech :=
  S.s_half (S.q_adj H)

/-- Stress-free permittivity operator `κ^σ = κ^ε + e s eᵀ`. -/
def κ_σ (S : MEContinuumSystem H_mech H_EM) : H_EM →L[ℝ] H_EM :=
  S.κ_ε + S.e.comp (S.sOp.comp S.e_adj)

/-- Stress-free permeability operator `μ^σ = μ^ε + q s qᵀ`. -/
def μ_σ (S : MEContinuumSystem H_mech H_EM) : H_EM →L[ℝ] H_EM :=
  S.μ_ε + S.q.comp (S.sOp.comp S.q_adj)

/-- Scaled self-equilibrated stress subspace `V_BC = s^{1/2} S_BC`. -/
noncomputable def V_BC (S : MEContinuumSystem H_mech H_EM) : Submodule ℝ H_mech :=
  S.S_BC.map S.s_half.toLinearMap

/-- Scaled compatible strain subspace `W_BC = C^{1/2} E_BC`. -/
noncomputable def W_BC (S : MEContinuumSystem H_mech H_EM) : Submodule ℝ H_mech :=
  S.E_BC.map S.C_half.toLinearMap

/-- Full 3-field dual energy `⟨σ, s σ⟩ + 2⟨σ, s eᵀ E + s qᵀ H⟩ + ⟨E, κ^σ E⟩ + ⟨H, μ^σ H⟩`. -/
noncomputable def dualEnergy3 (S : MEContinuumSystem H_mech H_EM) (σ : H_mech) (E H : H_EM) : ℝ :=
  ⟪σ, S.sOp σ⟫ + 2 * ⟪σ, S.sOp (S.e_adj E) + S.sOp (S.q_adj H)⟫ +
    ⟪E, S.κ_σ E⟫ + ⟪H, S.μ_σ H⟫

/-- Gradient cross-product null-Lagrangian hypothesis (classical div-curl identity on `T³`
or bounded Lipschitz domains `Ω` with `G_0(Ω)`): if `E ∈ u + G_EM` and `H ∈ v + G_EM` have
disjoint active supports `χ_p_EM E = E` and `χ_m_EM H = H`, then `u × v = 0`. -/
def HasCrossNullLagrangian (S : MEContinuumSystem H_mech H_EM) : Prop :=
  ∀ (u v : EuclideanSpace ℝ (Fin 3)) (E H : H_EM),
    E - S.ι_EM u ∈ S.G_EM → H - S.ι_EM v ∈ S.G_EM →
    S.χ_p_EM E = E → S.χ_m_EM H = H →
    crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) = 0

end MEContinuumSystem

/-! ## 6. Decoupled Uniaxial 3D Rank-1 Laminate (Theorem 1(b)) -/

/-- Exact effective axial permittivity `κ_33^{eff}`, permeability `μ_33^{eff}`,
magnetoelectric coefficient `α_33^{eff}`, and squared coupling `k_ME^2` for the
decoupled uniaxial 3D rank-1 parallel-strain laminate of Theorem 1(b) Step 5. -/
noncomputable def uniaxialLaminateKappaEff (fp fm cpe cmh kp κpσ κm : ℝ) : ℝ :=
  let t := fp * cpe / (fp * cpe + fm * cmh)
  fp * κpσ * (1 - (1 - t) * kp ^ 2) + fm * κm

noncomputable def uniaxialLaminateMuEff (fp fm cpe cmh km μmσ μp : ℝ) : ℝ :=
  let t := fp * cpe / (fp * cpe + fm * cmh)
  fm * μmσ * (1 - t * km ^ 2) + fp * μp

noncomputable def uniaxialLaminateAlphaEff (fp fm cpe cmh kp km κpσ μmσ : ℝ) : ℝ :=
  let ep := kp * Real.sqrt (cpe * κpσ)
  let qm := km * Real.sqrt (cmh * μmσ)
  fp * fm * ep * qm / (fp * cpe + fm * cmh)

noncomputable def uniaxialLaminateKME (fp fm cpe cmh kp km κpσ μmσ κm μp : ℝ) : ℝ :=
  uniaxialLaminateAlphaEff fp fm cpe cmh kp km κpσ μmσ /
    Real.sqrt (uniaxialLaminateKappaEff fp fm cpe cmh kp κpσ κm *
      uniaxialLaminateMuEff fp fm cpe cmh km μmσ μp)

/-- Limiting squared coupling `k_ME^2(t)` as parasitic shunting vanishes (Theorem 1(b) Step 5). -/
noncomputable def uniaxialLimitKMESq (kp km t : ℝ) : ℝ :=
  kp ^ 2 * km ^ 2 * t * (1 - t) / ((1 - (1 - t) * kp ^ 2) * (1 - t * km ^ 2))

/-! ## 7. Clamping Inversion & 5-Layer Substrate-Shunted Stack (Theorem 2) -/

/-- Exact shear-transfer magnetoelectric coefficient `α_11^{clamp}` for a z-stacked
2-2 6mm laminate under full 3D macroscopic clamping (Theorem 2(a) Step 1). -/
noncomputable def zLaminateShearAlphaClamp (fp fm c44p c44m e15 q15 : ℝ) : ℝ :=
  -(fp * fm * e15 * q15) / (fp * c44m + fm * c44p)

/-- Limiting squared coupling `k^2(t; η)` for the substrate-shunted 5-layer clad stack
as parasitic shunting vanishes (Theorem 2(b) Step 2(iii)). -/
noncomputable def substrateLimitKMESq (kp km η t : ℝ) : ℝ :=
  let s := 1 - η
  s ^ 2 * t * (1 - t) * kp ^ 2 * km ^ 2 /
    ((1 - kp ^ 2 + s * t * kp ^ 2) * (1 - km ^ 2 + s * (1 - t) * km ^ 2))

/-! ## 8. 12x12 Hashin-Shtrikman-Willis System (Theorem 3) -/

/-- Reference Green's symbol `Γ_0(U, L_0) = U (Uᵀ L_0 U)⁻¹ Uᵀ` (eq. (18)). -/
noncomputable def refGreenSymbol (U : Matrix TotalIdx (Fin 7) ℝ)
    (L₀ : Matrix TotalIdx TotalIdx ℝ) : Matrix TotalIdx TotalIdx ℝ :=
  U * (Uᵀ * L₀ * U)⁻¹ * Uᵀ

/-- Hashin-Shtrikman-Willis effective tensor estimate `L_HS(L_0)` for `N` phases
with volume fractions `f_r`, phase stiffnesses `L_r`, and Willis tensor `P_0` (eq. (20)). -/
noncomputable def L_HS {N : ℕ} (f : Fin N → ℝ) (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ)
    (L₀ P₀ : Matrix TotalIdx TotalIdx ℝ) : Matrix TotalIdx TotalIdx ℝ :=
  let S := ∑ r : Fin N, f r • ((L_phase r - L₀)⁻¹ + P₀)⁻¹
  L₀ + (S⁻¹ - P₀)⁻¹

/-- Voigt (arithmetic) mean `⟨L⟩ = ∑ f_r L_r`. -/
noncomputable def voigtMean {N : ℕ} (f : Fin N → ℝ)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ) : Matrix TotalIdx TotalIdx ℝ :=
  ∑ r : Fin N, f r • L_phase r

/-- Reuss (harmonic) mean `⟨L⁻¹⟩⁻¹ = (∑ f_r L_r⁻¹)⁻¹`. -/
noncomputable def reussMean {N : ℕ} (f : Fin N → ℝ)
    (L_phase : Fin N → Matrix TotalIdx TotalIdx ℝ) : Matrix TotalIdx TotalIdx ℝ :=
  (∑ r : Fin N, f r • (L_phase r)⁻¹)⁻¹

/-! ## 9. Finite-Body Stray-Field System (Theorem 4) -/

/-- Abstract Hilbert-space finite-body system in vacuum `(ε₀, μ₀)` with positive clamped
excess susceptibility and Beppo-Levi exterior potential space `H_ext`. -/
structure FiniteBodySystem (H_mech H_body H_ext : Type*)
    [NormedAddCommGroup H_mech] [InnerProductSpace ℝ H_mech] [CompleteSpace H_mech]
    [NormedAddCommGroup H_body] [InnerProductSpace ℝ H_body] [CompleteSpace H_body]
    [NormedAddCommGroup H_ext] [InnerProductSpace ℝ H_ext] [CompleteSpace H_ext] where
  /-- Constant applied field embedding `R³ → L²(Ω; R³)` (scaled by `√|Ω|`). -/
  ι_body : EuclideanSpace ℝ (Fin 3) →L[ℝ] H_body
  /-- Restriction of potential gradient `∇φ̃` to the body `Ω`. -/
  grad_body : H_ext →L[ℝ] H_body
  /-- Self-equilibrated traction-free stress space `S_free(Ω)`. -/
  S_free : Submodule ℝ H_mech
  s_half : H_mech ≃L[ℝ] H_mech
  χ_p : H_mech →L[ℝ] H_mech
  χ_m : H_mech →L[ℝ] H_mech
  χ_p_body : H_body →L[ℝ] H_body
  χ_m_body : H_body →L[ℝ] H_body
  e : H_mech →L[ℝ] H_body
  e_adj : H_body →L[ℝ] H_mech
  q : H_mech →L[ℝ] H_body
  q_adj : H_body →L[ℝ] H_mech
  /-- Clamped excess permittivity `κ^ε - ε₀ I ⪰ 0` on `Ω`. -/
  Δκ_ε : H_body →L[ℝ] H_body
  /-- Clamped excess permeability `μ^ε - μ₀ I ⪰ 0` on `Ω`. -/
  Δμ_ε : H_body →L[ℝ] H_body
  ε₀ : ℝ
  μ₀ : ℝ
  vol : ℝ
  s_min : ℝ
  kt_p : ℝ
  kt_m : ℝ
  hε₀_pos : 0 < ε₀
  hμ₀_pos : 0 < μ₀
  hvol_pos : 0 < vol
  hs_pos : 0 < s_min
  hktp_nonneg : 0 ≤ kt_p
  hktp_lt : kt_p < 1
  hktm_nonneg : 0 ≤ kt_m
  hktm_lt : kt_m < 1
  hι_norm : ∀ u v : EuclideanSpace ℝ (Fin 3), ⟪ι_body u, ι_body v⟫ = vol * ⟪u, v⟫
  hS_closed : IsClosed (S_free : Set H_mech)
  hs_symm : ∀ x y : H_mech, ⟪s_half x, y⟫ = ⟪x, s_half y⟫
  hs_coercive : ∀ x : H_mech, s_min * ‖x‖ ^ 2 ≤ ⟪s_half x, x⟫
  hχp_symm : ∀ x y : H_mech, ⟪χ_p x, y⟫ = ⟪x, χ_p y⟫
  hχp_idem : ∀ x : H_mech, χ_p (χ_p x) = χ_p x
  hχm_symm : ∀ x y : H_mech, ⟪χ_m x, y⟫ = ⟪x, χ_m y⟫
  hχm_idem : ∀ x : H_mech, χ_m (χ_m x) = χ_m x
  hχ_disjoint : ∀ x : H_mech, χ_p (χ_m x) = 0
  hχp_comm_s : ∀ x : H_mech, χ_p (s_half x) = s_half (χ_p x)
  hχm_comm_s : ∀ x : H_mech, χ_m (s_half x) = s_half (χ_m x)
  hχpB_symm : ∀ x y : H_body, ⟪χ_p_body x, y⟫ = ⟪x, χ_p_body y⟫
  hχpB_idem : ∀ x : H_body, χ_p_body (χ_p_body x) = χ_p_body x
  hχmB_symm : ∀ x y : H_body, ⟪χ_m_body x, y⟫ = ⟪x, χ_m_body y⟫
  hχmB_idem : ∀ x : H_body, χ_m_body (χ_m_body x) = χ_m_body x
  hχB_disjoint : ∀ x : H_body, χ_p_body (χ_m_body x) = 0
  he_adj : ∀ (σ : H_mech) (E : H_body), ⟪e σ, E⟫ = ⟪σ, e_adj E⟫
  hq_adj : ∀ (σ : H_mech) (H : H_body), ⟪q σ, H⟫ = ⟪σ, q_adj H⟫
  he_supp_out : ∀ E : H_body, χ_p (e_adj E) = e_adj E
  he_supp_in : ∀ E : H_body, e_adj (χ_p_body E) = e_adj E
  hq_supp_out : ∀ H : H_body, χ_m (q_adj H) = q_adj H
  hq_supp_in : ∀ H : H_body, q_adj (χ_m_body H) = q_adj H
  hΔκε_symm : ∀ x y : H_body, ⟪Δκ_ε x, y⟫ = ⟪x, Δκ_ε y⟫
  hΔκε_psd : ∀ x : H_body, 0 ≤ ⟪Δκ_ε x, x⟫
  hΔκε_comm_p : ∀ x : H_body, Δκ_ε (χ_p_body x) = χ_p_body (Δκ_ε x)
  hΔμε_symm : ∀ x y : H_body, ⟪Δμ_ε x, y⟫ = ⟪x, Δμ_ε y⟫
  hΔμε_psd : ∀ x : H_body, 0 ≤ ⟪Δμ_ε x, x⟫
  hΔμε_comm_m : ∀ x : H_body, Δμ_ε (χ_m_body x) = χ_m_body (Δμ_ε x)
  /-- Vacuum-adjusted coupling bound (eq. (24)) on `Ω_p`. -/
  hktp_bound : ∀ E : H_body,
    ‖s_half (e_adj E)‖ ^ 2 ≤
      kt_p ^ 2 * (⟪χ_p_body E, Δκ_ε (χ_p_body E)⟫ + ‖s_half (e_adj E)‖ ^ 2)
  /-- Vacuum-adjusted coupling bound (eq. (24)) on `Ω_m`. -/
  hktm_bound : ∀ H : H_body,
    ‖s_half (q_adj H)‖ ^ 2 ≤
      kt_m ^ 2 * (⟪χ_m_body H, Δμ_ε (χ_m_body H)⟫ + ‖s_half (q_adj H)‖ ^ 2)

/-- Ellipsoid depolarization energy functional `|Ω| [(κ - ε₀) c² + (ε₀ / N_e)(1 - c)²]`. -/
noncomputable def ellipsoidEnergy (vol κ ε₀ N_e c : ℝ) : ℝ :=
  vol * ((κ - ε₀) * c ^ 2 + (ε₀ / N_e) * (1 - c) ^ 2)

/-- Exact closed-form ellipsoid polarizability density `(κ - ε₀) / (1 + N_e (κ/ε₀ - 1))`. -/
noncomputable def ellipsoidPolarizabilityDensity (κ ε₀ N_e : ℝ) : ℝ :=
  (κ - ε₀) / (1 + N_e * (κ / ε₀ - 1))

/-! ## 10. Causal Viscoelastic Dynamics and Unitary-Cayley Resonant Peak (Theorem 5) -/

/-- Single-frequency passive viscoelastic continuum system at `ω > 0` for Theorem 5(c).
Here `W` is the closed range `range(T) ⊆ H_stress` of `T w = (C'')^{1/2} ∇_s w`,
`A_tilde : W →L[ℂ] W` is the bounded self-adjoint reduced operator
`T_0^{-*} (K'(ω) + K_stiff^e + K_stiff^m - ω² M) T_0^{-1}`,
`C'_half` and `C''_half` are the symmetric positive-definite square roots of
the real storage and loss moduli `C'(ω)` and `C''(ω)` on `H_stress`,
and `σ_e(u) = eᵀ E_0(u)`, `σ_m(v) = qᵀ H_0(v)` are the frozen-lattice active stress fields
supported on disjoint active phases `χ_p, χ_m`. -/
structure SingleFreqViscoelastic (H_stress : Type*)
    [NormedAddCommGroup H_stress] [InnerProductSpace ℂ H_stress] [CompleteSpace H_stress] where
  W : Submodule ℂ H_stress
  hW_closed : IsClosed (W : Set H_stress)
  A_tilde : W →L[ℂ] W
  hA_selfAdjoint : ∀ x y : W, inner ℂ (A_tilde x) y = inner ℂ x (A_tilde y)
  C'_half : H_stress ≃L[ℂ] H_stress
  C''_half : H_stress ≃L[ℂ] H_stress
  hC'_symm : ∀ x y : H_stress, inner ℂ (C'_half x) y = inner ℂ x (C'_half y)
  hC''_symm : ∀ x y : H_stress, inner ℂ (C''_half x) y = inner ℂ x (C''_half y)
  χ_p : H_stress →L[ℂ] H_stress
  χ_m : H_stress →L[ℂ] H_stress
  hχp_symm : ∀ x y : H_stress, inner ℂ (χ_p x) y = inner ℂ x (χ_p y)
  hχm_symm : ∀ x y : H_stress, inner ℂ (χ_m x) y = inner ℂ x (χ_m y)
  hχ_disjoint : ∀ x : H_stress, χ_p (χ_m x) = 0
  hχp_comm_C' : ∀ x : H_stress, χ_p (C'_half x) = C'_half (χ_p x)
  hχm_comm_C' : ∀ x : H_stress, χ_m (C'_half x) = C'_half (χ_m x)
  hχp_comm_C'' : ∀ x : H_stress, χ_p (C''_half x) = C''_half (χ_p x)
  hχm_comm_C'' : ∀ x : H_stress, χ_m (C''_half x) = C''_half (χ_m x)
  /-- Frozen-lattice homogenized permittivity `κ_eff^{micro-ε}` and permeability `μ_eff^{micro-ε}`. -/
  κ_micro : Matrix (Fin 3) (Fin 3) ℝ
  μ_micro : Matrix (Fin 3) (Fin 3) ℝ
  hκ_psd : κ_micro.PosSemidef
  hμ_psd : μ_micro.PosSemidef
  /-- Frozen-lattice active stress fields `σ_e(u) = eᵀ E_0(u)` and `σ_m(v) = qᵀ H_0(v)`. -/
  σ_e : (Fin 3 → ℝ) → H_stress
  σ_m : (Fin 3 → ℝ) → H_stress
  hσe_supp : ∀ u : Fin 3 → ℝ, χ_p (σ_e u) = σ_e u
  hσm_supp : ∀ v : Fin 3 → ℝ, χ_m (σ_m v) = σ_m v
  Q_mp : ℝ
  Q_mm : ℝ
  kp_ω : ℝ
  km_ω : ℝ
  hQmp_pos : 0 < Q_mp
  hQmm_pos : 0 < Q_mm
  hkp_nonneg : 0 ≤ kp_ω
  hkp_lt : kp_ω < 1
  hkm_nonneg : 0 ≤ km_ω
  hkm_lt : km_ω < 1
  /-- Phase mechanical quality factor bound (eq. (32)) on `Ω_p`: `C'' ⪰ Q_{m,p}⁻¹ C'`. -/
  hQmp_bound : ∀ x : H_stress,
    Q_mp⁻¹ * ‖C'_half (χ_p x)‖ ^ 2 ≤ ‖C''_half (χ_p x)‖ ^ 2
  /-- Phase mechanical quality factor bound (eq. (32)) on `Ω_m`: `C'' ⪰ Q_{m,m}⁻¹ C'`. -/
  hQmm_bound : ∀ x : H_stress,
    Q_mm⁻¹ * ‖C'_half (χ_m x)‖ ^ 2 ≤ ‖C''_half (χ_m x)‖ ^ 2
  /-- Coupling factor bound (H3) for `C'(ω)` on `Ω_p`: `‖(C')^{-1/2} eᵀ E_0(u)‖² ≤ (k_p²/(1-k_p²)) uᵀ κ_micro u`. -/
  hkp_ω_bound : ∀ u : Fin 3 → ℝ,
    ‖C'_half.symm (σ_e u)‖ ^ 2 ≤ (kp_ω ^ 2 / (1 - kp_ω ^ 2)) * (u ⬝ᵥ κ_micro.mulVec u)
  /-- Coupling factor bound (H3) for `C'(ω)` on `Ω_m`: `‖(C')^{-1/2} qᵀ H_0(v)‖² ≤ (k_m²/(1-k_m²)) vᵀ μ_micro v`. -/
  hkm_ω_bound : ∀ v : Fin 3 → ℝ,
    ‖C'_half.symm (σ_m v)‖ ^ 2 ≤ (km_ω ^ 2 / (1 - km_ω ^ 2)) * (v ⬝ᵥ μ_micro.mulVec v)

namespace SingleFreqViscoelastic

variable {H_stress : Type*}
  [NormedAddCommGroup H_stress] [InnerProductSpace ℂ H_stress] [CompleteSpace H_stress]

/-- Loss-scaled piezoelectric forcing `ã_0(u) = (C'')^{-1/2} eᵀ E_0(u)`. -/
def a_tilde (S : SingleFreqViscoelastic H_stress) (u : Fin 3 → ℝ) : H_stress :=
  S.C''_half.symm (S.σ_e u)

/-- Loss-scaled piezomagnetic forcing `b̃_0(v) = (C'')^{-1/2} qᵀ H_0(v)`. -/
def b_tilde (S : SingleFreqViscoelastic H_stress) (v : Fin 3 → ℝ) : H_stress :=
  S.C''_half.symm (S.σ_m v)

end SingleFreqViscoelastic

/-- Causal viscoelastic broadband system on `(0, ∞)` with Herglotz-Nevanlinna representing
matrix measure `dΣ(ω) = W(ω) dτ(ω)` (`W(ω) ⪰ 0`, `τ` supported on `(0, ∞)`) for Theorem 5(a,b). -/
structure CausalSpectralMeasure where
  τ : MeasureTheory.Measure ℝ
  W : ℝ → Matrix EMIdx EMIdx ℝ
  hτ_support : τ (Set.Iic 0) = 0
  hW_psd : ∀ ω : ℝ, (W ω).PosSemidef
  /-- Static effective tensor `M_eff(0)` and frozen-lattice tensor `M_∞ = diag(κ_micro, μ_micro)`. -/
  κ_0 : Matrix (Fin 3) (Fin 3) ℝ
  α_0 : Matrix (Fin 3) (Fin 3) ℝ
  μ_0 : Matrix (Fin 3) (Fin 3) ℝ
  κ_micro : Matrix (Fin 3) (Fin 3) ℝ
  μ_micro : Matrix (Fin 3) (Fin 3) ℝ
  hκ0_psd : κ_0.PosSemidef
  hμ0_psd : μ_0.PosSemidef
  /-- Inverse-square integrability of `2 ω⁻² W(ω)` against `τ` on `(0, ∞)`. -/
  hW_int : ∀ i j : EMIdx,
    MeasureTheory.Integrable (fun ω : ℝ => (2 / ω ^ 2) * W ω i j) (τ.restrict (Set.Ioi 0))
  /-- Herglotz-Nevanlinna representation identity at `z = i y` (`y > 0`):
  `M_eff(iy) - M_∞ = 2 ∫_{(0,∞)} (ω² + y²)⁻¹ W(ω) dτ(ω)` yielding the `y → 0⁺` moment. -/
  h_moment_ee : ∀ u : Fin 3 → ℝ,
    u ⬝ᵥ (κ_0 - κ_micro).mulVec u =
      ∫ ω in Set.Ioi (0 : ℝ), (2 / ω ^ 2) *
        (Sum.elim u 0 ⬝ᵥ (W ω).mulVec (Sum.elim u 0)) ∂τ
  h_moment_mm : ∀ v : Fin 3 → ℝ,
    v ⬝ᵥ (μ_0 - μ_micro).mulVec v =
      ∫ ω in Set.Ioi (0 : ℝ), (2 / ω ^ 2) *
        (Sum.elim 0 v ⬝ᵥ (W ω).mulVec (Sum.elim 0 v)) ∂τ
  h_moment_em : ∀ u v : Fin 3 → ℝ,
    u ⬝ᵥ α_0.mulVec v =
      ∫ ω in Set.Ioi (0 : ℝ), (2 / ω ^ 2) *
        (Sum.elim u 0 ⬝ᵥ (W ω).mulVec (Sum.elim 0 v)) ∂τ

end MultiferroicCeiling
