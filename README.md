# Two Material Constants Cap Static Magnetoelectric Coupling in Every Linear Strain-Coupled Composite, Whatever Its 3D Geometry

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/BXKDX.WVRMC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25763695  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25763694

## Abstract

Composites of a piezoelectric and a piezomagnetic phase turn magnetic into electric signals through strain, although neither phase does so alone. How strong can this magnetoelectric coupling be? Let $`k_p,k_m<1`$ be the largest electromechanical and magnetomechanical coupling factors of the two phases. We prove that every such linear, insulating composite under quasistatic loads, with any measurable three-dimensional geometry, any anisotropy and any passive phases of positive stiffness, stress-free or clamped, has a coupling factor of at most $`k_{\mathrm{ME}}^\star=k_pk_m/\bigl(1+\sqrt{(1-k_p^2)(1-k_m^2)}\bigr)`$. For $`\mathrm{BaTiO}_3/\mathrm{CoFe}_2\mathrm{O}_4`$ this is $0.03012$, $33$ times below the limit $1$ from stability. The ceiling is the best possible one in terms of $`k_p`$ and $`k_m`$ alone, but no composite of fixed materials with $`k_pk_m>0`$ attains it. An ideal one-dimensional lever has the same optimum; new is the bound for all three-dimensional geometries. We also prove: (1) clamping a laminate can switch on coupling in directions where the free laminate has none, while on a rigid substrate, with a free top face, uniform layers lose all coupling and pillars of height $h$ and lateral period $a$ tend to a clamped bulk limit with error $O(a/h)$; (2) two-sided bounds for the full $`12\times12`$ effective tensor under Willis' spectral factorization; (3) a ceiling for the magnetoelectric polarizability of finite bodies with positive clamped susceptibilities, stray fields included; (4) for passive viscoelastic composites, sum rules over all frequencies and a bound at resonance proportional to $`\frac12\sqrt{Q_{m,p}Q_{m,m}}`$, with the mechanical quality factors of the phases. Three-dimensional simulations illustrate the results.

## Contents

- `paper/multiferroic_coupling_ceiling_v1.pdf`: the paper (v1, 45 pages).
- `paper/multiferroic_coupling_ceiling_v1.tex`: its LaTeX source.
- `paper/fig1_universal_ceiling.pdf, paper/fig2_hsw_and_shapes.pdf, paper/fig4_dynamic_kk_and_exp.pdf, paper/fig3_3d_gpu_homogenization.pdf`: the figures.
- `lean/`: Lean 4 (`v4.37.1`) formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_multiferroic_coupling_ceiling/tree/main/lean

The `lean/` folder contains a Lean 4 (`v4.37.1`) formalization of parts of Master Lemma 0, Theorems 1–5, and Proposition 3.1 (checked with Lean 4, `nanoda`, and `lake comparator`), including the statement file `RegistryChallenge.lean`, proof entrypoint `RegistrySolution.lean`, `PrintAxioms.lean`, claim map `CLAIM_MAP.tsv`, reading guide `WHAT_TO_READ.md`, and standalone verification script `scripts/check.sh`. Eighteen conditional headline statements compile with no custom axioms in Lean's abstract Hilbert-space and matrix-operator formulation; the complete paper statements of Master Lemma 0, Proposition 3.1, and Theorems 1–5 remain unproved in Lean. Abstract consequences of the continuum, representation, and intermediate steps of this paper's own proof (background references: Brezis 2011, Ciarlet 2013, Lieb–Loss 2001, Kato 1995, Reed–Simon 1980, Ekeland–Temam 1999, Willis 1977, Milton 2002, Osborn 1945, Landau–Lifshitz–Pitaevskii 1984, Gesztesy–Tsekanovskii 2000, Bernland et al. 2011) are supplied as explicit typed hypotheses and structure fields rather than proved in this repository (summarized in [`lean/README.md`](https://github.com/david44hello/paper_multiferroic_coupling_ceiling/blob/main/lean/README.md); read each Lean declaration and its referenced definitions for every hypothesis).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_multiferroic_coupling_ceiling/blob/main/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_multiferroic_coupling_ceiling/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_multiferroic_coupling_ceiling/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:57:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_multiferroic_coupling_ceiling/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_multiferroic_coupling_ceiling/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (22 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 22:33:26 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 22:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
