<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**
18 conditional Lean statements formalize parts of Master Lemma 0, Theorems 1–5, and Proposition 3.1 in Lean's abstract Hilbert-space variational and matrix-operator formulation (no custom Lean axioms). The complete paper statements of Master Lemma 0, Proposition 3.1, and Theorems 1–5 remain unproved in Lean; abstract consequences of the continuum, representation, and intermediate steps of this paper's own proof are supplied as explicit typed hypotheses and structure fields (summarized below; read each Lean declaration and its referenced definitions for all hypotheses).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | the proof library and `RegistrySolution` compile under Lean's kernel with no custom axioms; open proof bodies appear only in `RegistryChallenge` | passed |
| nanoda | an independent proof checker verified the exported proof environment | passed |
| Comparator | the 18 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` (Comparator does not check statements against the paper prose) | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_multiferroic_coupling_ceiling/
<!-- LIVE-LINKS-END -->

# MultiferroicCeiling — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.
The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_multiferroic_coupling_ceiling).

Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization of parts of:

> *Two Material Constants Cap Static Magnetoelectric Coupling in Every Linear Strain-Coupled Composite, Whatever Its 3D Geometry*

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the guided reading order and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem map against version 1 of the paper.

## Scope and Honest Accounting of Inputs

All 18 compared conditional headline declarations in `RegistrySolution.lean` (mirrored in `RegistryChallenge.lean`) compile with no `sorry` in the proof library and no custom `axiom` declarations. The complete paper statements of Master Lemma 0, Proposition 3.1, and Theorems 1–5 remain unproved in Lean:
- **Theorem 1:** abstract ceiling, passive-phase FoM no-go, conditional strict inequality, and algebraic limiting formula only (the admissible 3D laminate construction establishing sharpness is missing).
- **Theorem 2:** algebraic and conditional variational results only (omits the concrete inversion example and sharpness construction, and assumes the thin-film reductions).
- **Theorem 3:** conditional matrix bounds, conditional Loewner squeeze, and restricted leakage refinements (assumes the polarization inequalities, omits rank-1 exactness, and requires uniform leakage for the supremum result).
- **Theorem 4:** abstract energy-minimum tensor, first bound of `eq:finite_bound`, and conditional ellipsoid bound (neither identifies the tensor with physical dipoles nor proves the second inequality of `eq:finite_bound`).
- **Theorem 5:** conditional spectral inequalities and reduced-resolvent estimate (omits the causal representation, continuum limits, and physical resolvent identification).

Explicit compiled inhabitants in `MultiferroicCeiling/Witnesses.lean` show that all seven abstract structures (`LocalConstitutiveData`, `DualHomogSystem`, `BlockPortOperator`, `MEContinuumSystem`, `FiniteBodySystem`, `CausalSpectralMeasure`, `SingleFreqViscoelastic`) are inhabited, with selected nonzero components (for example, the local witness has `q = 0`, the homogenization witness has `L = 2I`, and the frequency witness has identity reduced operator and orthogonal forcings).

### Coverage of Main Results (18 Compared Conditional Statements)

| Paper result | Lean declaration | Nature of proof and exact scope |
|---|---|---|
| Master Lemma 0(a) (pointwise) | `paper_lemma0_a_pointwise` | Pointwise 12x12 SPD `L`, `M = L⁻¹`, and two-sided ellipticity given the local matrix hypotheses in `LocalConstitutiveData` (including `e C⁻¹ qᵀ = 0` and intrinsic coupling inequalities (6)–(7)) |
| Master Lemma 0(a) (duality) | `paper_lemma0_a_homog_duality` | Hilbert-space Lax–Milgram proof of primal/dual duality `M_eff = L_eff⁻¹` on `DualHomogSystem` |
| Master Lemma 0(b) | `paper_lemma0_b_elastic_schur` | Hilbert-space proof of `a(E) ⊥ b(H)` and `eq:schur_proj` on `MEContinuumSystem` (reduced 6x6 `eq:mixed_primal` omitted as a separate conjunct; 12x12 duality is in Lemma 0(a)) |
| Master Lemma 0(c) | `paper_lemma0_c_port_contraction` | Port compression, inversion invariance, and Schur-complement contraction on nontrivial Hilbert spaces with both maps bounded below by a positive constant, using the supremum-of-ratios definition `portCoupling` (operator-norm identification is outside these declarations) |
| Theorem 1(a,c) & Prop. 3.1 | `paper_theorem1_ac_and_prop31` | Abstract universal ceiling, passive-phase FoM no-go (for `u ≠ 0`), and strict inequality under `HasCrossNullLagrangian` when `k_p k_m > 0` |
| Theorem 1(b) | `paper_theorem1_b_limiting_sharpness` | Unique geometric-mean stiffness matching, stationarity of the limiting squared formula `uniaxialLimitKMESq`, and convergence of `uniaxialLaminateKME` at the matching fraction for `0 < k_p, k_m < 1` and positive stiffnesses and susceptibilities (admissible 3D laminate construction missing) |
| Theorem 2(a) | `paper_theorem2_a_clamping_and_shear` | Projection ordering for given nested closed subspaces, the algebraic 12x12 Schur jump `eq:clamp_jump` for a supplied SPD block matrix (defining the clamped tensor by the Schur complement), and nonvanishing of `zLaminateShearAlphaClamp` for `fp, fm, c44p, c44m > 0` and `e15, q15 ≠ 0` |
| Theorem 2(b) (shunting) | `paper_theorem2_b_substrate_shunting` | Assuming the effective diagonal blocks are SPD, given the primal minimum, substrate shunting inequality, and reduced-factor bounds, proves `eq:thm2b_bound`, strict monotonicity and decay of `kMESub` for positive full coupling factors (`0 < k_p k_m`), and a separate matrix plane-stress Schur contraction |
| Theorem 2(b) (clad stack) | `paper_theorem2_b_clad_stack_sharpness` | Shared-strain shunting trial quotient `η = λ/(1+λ)` under the substrate stiffness inequality (for nonnegative substrate fraction and stiffness ratio, SPD active stiffnesses, PSD substrate stiffness, positive active fractions, nonzero trial strain, and `0 < k_p, k_m < 1`), and independent algebraic maximization of `substrateLimitKMESq` at `tStarSub` over free `0 ≤ η < 1` |
| Theorem 2(c)(i) | `paper_theorem2_ci_rigid_22_annihilation` | Sign-flip proof of `α_eff = 0` from assumed decoupled reduced energy `hdecouple` and evenness `hJH_even` |
| Theorem 2(c)(ii) | `paper_theorem2_cii_rigid_13_convergence` | Two-sided `O(a/h)` Loewner bounds (`C > 0`) for SPD matrices, `0 < a < h`, nonnegative slab constants, and a supplied squared operator-norm bound, given the primal bottom-cutoff and dual top-slab bounds |
| Theorem 3(1) & squeeze | `paper_theorem3_12_hsw_enclosures` | Assuming full column rank, positive phase fractions summing to 1, strict reference ordering `L₀⁻ ≺ L_r ≺ L₀⁺` of SPD data, effective-tensor positive definiteness `hLeff_pd`, averaged Willis bounds `0 ⪯ P₀± ⪯ (L₀±)⁻¹`, and both polarization inequalities `hpol_lo`/`hpol_hi`, proves lower-reference Green's symbol bounds, the matrix Reuss–HSW–Voigt chain `eq:HS_order`, dual bounds, and conditional Loewner-squeeze collapse |
| Theorem 3(3)(i) | `paper_theorem3_3_i_single_port_shunting` | Assuming the effective diagonal blocks are SPD, given the effective-tensor variational inequality and minimizing fields of energy `2(1 - ρ)` satisfying directional leakage bounds for a fixed nonzero pair `(u, v)`, proves the directional parasitic-shunting refinement, with strict tightening when `k_p k_m > 0` and total leakage `δ_e + δ_m > 0` |
| Theorem 3(3)(ii) | `paper_theorem3_3_parasitic_shunting` | Assuming the effective diagonal blocks are SPD, given the effective-tensor variational inequality and minimizing fields of energy `2(1 - ρ)` satisfying uniform leakage bounds across all nonzero port pairs, proves the uniform supremum-of-ratios parasitic-shunting refinement (identification with the paper's matrix operator norm is absent) |
| Theorem 4(a,b) | `paper_theorem4_ab_finite_body` | Assuming both paper-derived vacuum-adjusted coupling estimates, upper bounds on both excess susceptibility operators, admissible scalar maxima, and `0 < N_e, N_m < 1`, proves existence, reciprocity/PSD, and ceiling of the abstract energy-minimum tensor `Λ_ext` (not identified with physical dipole integrals), first inequality of `eq:finite_bound` (second omitted), scalar triaxial ellipsoid minimization, and `eq:ellipsoid_bound` given the two optimized trial bounds |
| Theorem 5(a,b) | `paper_theorem5_ab_causal_sum_rules` | Given PSD spectral data, weighted entrywise integrability `hW_int`, this paper's three assumed spectral moment identities (`h_moment_ee`, `h_moment_mm`, `h_moment_em`), the static ceiling `hstatic_ceil`, and both frozen-lattice bounds, proves `eq:kk_signed` and the density formulation of the unsigned inequality (integrating the absolute value of the supplied density against `τ`; no identification with the paper's total-variation measure in `eq:kk_unsigned`), plus series decay and smooth integrand identity |
| Theorem 5(a,b) (steps) | `paper_theorem5_frozen_lattice_and_passivity` | Conditional electric trial-field lower bound (given an admissible electric trial field and the electric trial inequality on `MEContinuumSystem`) and scalar mechanical imaginary-part passivity estimate (given positive imaginary frequency, nonnegative static value, and real nonnegative stiffening and mass quadratic forms) |
| Theorem 5(c) | `paper_theorem5_c_unitary_cayley` | Complex Hilbert-space Cayley isometry `R = (i/2)(I - Ũ)` and bound on the reduced resolvent pairing `eq:cayley_peak` given the reduced operator and forcing estimates in `SingleFreqViscoelastic` (no identification with the physical `α_eff(ω)`) |

### Explicit Typed Hypotheses, Background References, and Scope Boundaries

Rather than constructing 3D Lipschitz Sobolev spaces, Korn/Poincaré trace theorems, and matrix Herglotz–Nevanlinna integral representation theory from scratch in Mathlib, the Lean statements work in the paper's abstract Hilbert-space variational and matrix-operator setting and assume abstract consequences of the continuum, representation, and intermediate PDE/variational reduction arguments as explicit typed hypotheses or structure fields (not proved in this repository; read each Lean declaration and its referenced definitions for every hypothesis):

1. **Abstract Hilbert-space and matrix structures (background references vs. structure fields):**
   - Lax–Milgram minimization is used through Mathlib (`Lemma0.lean`) and the algebraic Cayley identity is proved directly in Lean (`Theorem5.lean`).
   - Background references for the concrete continuum spaces are Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*; Ciarlet (2013), *Linear and Nonlinear Functional Analysis with Applications* (Korn's and Poincaré–Korn inequalities); Lieb and Loss (2001), *Analysis* (Beppo–Levi space $D^{1,2}(\mathbb{R}^3)$); Kato (1995), *Perturbation Theory for Linear Operators*; and Reed and Simon (1980), *Methods of Modern Mathematical Physics, Vol. I*.
   - Abstract consequences of the continuum arguments—closedness, orthogonal decompositions, uniform operator ellipticity, disjoint-support cross-block/coupling inequalities, and both paper-derived vacuum-adjusted active-phase coupling estimates—are supplied as structure fields of `LocalConstitutiveData`, `DualHomogSystem`, `MEContinuumSystem`, `FiniteBodySystem`, and `SingleFreqViscoelastic` (no concrete-domain realization is constructed in Lean).
2. **Proposition 3.1 disjoint-support cross-product hypothesis:** The disjoint-support cross-product implication ($u \times v = 0$ on disjoint supports) is supplied as the explicit predicate `S.HasCrossNullLagrangian`; `Theorem1.lean` uses it for parallelism, while orthogonality follows separately from the variational equations and supports.
3. **Theorem 1(b), Theorem 2(a), and Theorem 2(b) algebraic/analytic formulas:** Lean defines the formulas `uniaxialLaminateKME`, `uniaxialLimitKMESq`, `zLaminateShearAlphaClamp`, and `substrateLimitKMESq` and proves convergence/limit-stationarity, nonvanishing (for `fp, fm, c44p, c44m > 0` and `e15, q15 ≠ 0`), or maximum over free `0 ≤ η < 1`, respectively, rather than constructing concrete 3D piecewise-constant PDE solutions on $\mathbb{T}^3$ or evaluating $k_{\mathrm{ME}}^{\mathrm{clamp}} > k_{\mathrm{ME}}^{\mathrm{free}}$ on a 2-2 $z$-laminate.
4. **Theorem 2(c)(i) & 2(c)(ii) thin-film PDE reductions (steps of this paper's own proof):** In part (c)(i), reduction of a horizontally uniform 2-2 rigid-substrate film to a decoupled reduced energy $J_E(E) + J_H(H)$ with even $J_H$ (`hdecouple`, `hJH_even`) is taken as an explicit hypothesis. In part (c)(ii), the primal bottom-cutoff upper bound on $K_{\mathrm{rigid}}^{-1}$ and the dual top-slab upper bound on $K_{\mathrm{rigid}}$ are taken as explicit hypotheses; for SPD matrices, $0 < a < h$, nonnegative slab constants, and a supplied squared operator-norm bound, Lean proves the two-sided $O(a/h)$ Loewner enclosure (`eq:13_escape`) with $C > 0$.
5. **Theorem 3(1) & 3(2) Fenchel–Willis polarization bounds and rank-1 equality:** Assuming full column rank, positive phase fractions summing to 1, strict reference ordering $L_0^- \prec L_r \prec L_0^+$ of SPD phase/reference data, the paper's effective-tensor positive definiteness `hLeff_pd`, averaged Willis bounds $0 \preceq P_0^\pm \preceq (L_0^\pm)^{-1}$, and both piecewise-constant polarization inequalities (`hpol_lo`, `hpol_hi`, obtained in the paper from Fenchel duality in Ekeland and Temam 1999, *Convex Analysis and Variational Problems*, Parseval, and the Willis two-point spectral factorization in Willis 1977, *J. Mech. Phys. Solids* 25, and Milton 2002, *The Theory of Composites*), Lean proves the lower-reference Green's symbol bounds, the matrix Reuss–HSW–Voigt chain `eq:HS_order`, dual inversion, and conditional Loewner-squeeze collapse ($L_{\mathrm{HS}}(L_0^-) = L_{\mathrm{HS}}(L_0^+) \Rightarrow \text{both} = L_{\mathrm{eff}}$). Averaging the Green's symbol to $P_0^\pm$ and proving $L_{\mathrm{HS}}(L_0^-) = L_{\mathrm{HS}}(L_0^+)$ for a 2-2 laminate (Theorem 3(2)) are not formalized in Lean.
6. **Theorem 4(a,b) finite-body tensor and ellipsoid trial-energy bounds:** Assuming both paper-derived vacuum-adjusted active-phase coupling estimates in `FiniteBodySystem`, upper bounds on both excess susceptibility operators, admissible scalar maxima, $0 < N_e, N_m < 1$, and the two optimized ellipsoid trial bounds obtained in the paper using the cited ellipsoid formula (Osborn 1945, *Phys. Rev.* 67; Landau, Lifshitz, and Pitaevskii 1984, *Electrodynamics of Continuous Media*), Lean proves existence, reciprocity/PSD, and ceiling of the PSD tensor $\Lambda_{\mathrm{ext}}$ defined by the abstract energy minimum (without identifying it with physical dipole integrals), the first inequality of `eq:finite_bound`, separate scalar triaxial ellipsoid energy minimization (`ellipsoid_energy_min`), and `eq:ellipsoid_bound`. The second general-body inequality of `eq:finite_bound` (with $\Lambda^{\max}(\Omega)$) is omitted.
7. **Theorem 5(a,b,c) spectral data and viscoelastic Schur elimination:** `paper_theorem5_ab_causal_sum_rules` assumes PSD spectral data, weighted entrywise integrability `hW_int`, this paper's three spectral moment identities `h_moment_ee`, `h_moment_mm`, and `h_moment_em` (derived in the paper from the zero-frequency limit using the cited Herglotz–Nevanlinna representation in Gesztesy and Tsekanovskii 2000, *Math. Nachr.* 218, and Bernland, Luger, and Gustafsson 2011, *J. Phys. A* 44, with `h_moment_em` supplying the signed conservation equality of `eq:kk_signed`), the static ceiling, and both frozen-lattice bounds on `CausalSpectralMeasure` (there is no Herglotz representing-function relation in Lean, neither frozen bound for the supplied spectral record is discharged by the separate conditional electric trial-field estimate in `paper_theorem5_frozen_lattice_and_passivity`, and the unsigned bound is proved in density form against `τ` with no identification with the paper's total-variation measure). The 3D PDE proof of $\mathcal{M}_{\mathrm{eff}}(iy) \to \mathcal{M}_\infty$, continuous boundary extension $d\boldsymbol{\Sigma}(\omega) = (\omega/\pi)\operatorname{Im}\mathcal{M}_{\mathrm{eff}}(\omega)\,d\omega$, viscoelastic Schur elimination (omitted; its reduced operator and forcing estimates are inputs in `SingleFreqViscoelastic`, with no identification of the reduced resolvent pairing with the physical $\alpha_{\mathrm{eff}}(\omega)$), and surjectivity of the isometric extension $\tilde{U}$ are not formalized in Lean.
8. **Not formalized in Lean:** The 3D numerical spectral/FEM simulations, numerical benchmark tables (Tables 3–6 and Appendices A–C, including Appendix B for constituent tensors), and Figures 1–4 in version 1 are numerical/empirical evaluations rather than mathematical theorems and are not formalized in Lean.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which selects Lean `v4.37.1` from `lean-toolchain`), then from this `lean/` directory run:

```bash
./scripts/check.sh
```

Expected final output:
- Each `#print axioms` line in `PrintAxioms.lean` lists only Lean's three standard axioms.
- `lake --no-cache comparator` prints `Your solution is okay!`.
- The final line prints `ALL CHECKS PASSED.` with exit code 0.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [`../LICENSE`](../LICENSE).
