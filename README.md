# Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension, Classifying 1D Hard-Point Gases

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/NSHZH.SBZND  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25641714  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25641713

## Abstract

We prove transverse spectral rigidity for the geodesic flow on every compact, connected, oriented flat polyhedral cone d-manifold (M, Σ) in every dimension d ≥ 2 and for every real spectral parameter λ ∈ ℝ: every L² eigenfunction satisfying f ∘ Ψ_t = e^(iλt) f for all t ∈ ℝ satisfies ∇^⊥ f = 0 and ∇_x f = iλv f distributionally in every flat chart. This extends the two-dimensional spectral-rigidity and weak-mixing theory of OpenAI (2026) and Hu (2026) to all dimensions d ≥ 3 while recovering d = 2 uniformly. Combining transverse rigidity with Haar cocycle trivialization and a Lie-algebraic density criterion for reflection subgroups of O(d), we prove: (1) On every compact, connected, oriented flat polyhedral cone d-manifold (d ≥ 2), the Koopman group U_t has no nonzero eigenfrequencies (E_λ(U) = {0} for all λ ≠ 0) and invariant subspace E₀(U) ≃ L²(S^(d-1), σ)^Hol(M°). In particular, the geodesic flow is weakly mixing if and only if it is ergodic, if and only if the closure of Hol(M°) in SO(d) acts transitively on S^(d-1). (2) For every bounded Euclidean polytope Q ⊂ ℝ^d (d ≥ 2, convex or nonconvex, with connected nonempty interior), the unit-speed billiard flow has no nonzero L² eigenfrequencies and invariant subspace L²(S^(d-1), σ)^Γ(Q); it is weakly mixing if and only if it is ergodic, if and only if its linear facet-reflection group Γ(Q) ⊂ O(d) is dense in O(d), if and only if Γ(Q) is infinite and irreducible on ℝ^d—with no Diophantine or single-vertex hypothesis. (3) For the one-dimensional gas of N ≥ 3 elastically colliding hard-point particles of positive masses (m₁, …, m_N) in the fixed linear ordering sector 0 ≤ x₁ ≤ … ≤ x_N ≤ 1 on [0, 1] with rigid endpoints, the constant-positive-energy flow is ergodic and weakly mixing for every mass tuple outside a finite list of exceptions (up to positive scaling): for N = 3 and all N ≥ 5, the unique exception is equal masses (1, …, 1) (type B_N, zero unequal-mass exceptions); for N = 4, the exceptions are equal masses together with exactly twelve unequal-mass tuples (two of type F₄ and ten of type H₄ in ℚ(√5)). In particular, the alternating diatomic gas (m, M, m, M, …) on [0, 1] is ergodic and weakly mixing for all N ≥ 3 and every m ≠ M. On the circle S¹ (N ≥ 4) in the fixed cyclic ordering sector, the constant-positive-relative-energy, zero-momentum flow reduced modulo simultaneous translation is ergodic and weakly mixing for every mass tuple except (up to positive scaling and cyclic permutation) equal masses (A_(N-1)) and a single cyclic orbit (1, φ³, …, φ³) (φ³ = 2 + √5) for N = 4 (H₃) and N = 5 (H₄), with zero unequal-mass exceptions for all N ≥ 6.

## Contents

- `paper/polyhedral_billiards_weak_mixing.pdf`: the paper (v1, 38 pages).
- `paper/polyhedral_billiards_weak_mixing.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 22:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981605** (`2026-12-25 22:29:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
