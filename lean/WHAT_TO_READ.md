# Reading Guide

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File Map

This release contains the minimal 14 Lean files required to build and verify the four compared headline statements:

- `PolyhedralBilliards/ChallengeDefs.lean` — All definitions referenced by the four compared statements, placed in one file in the exact same order and with the exact same Mathlib imports as `RegistryChallenge.lean` (`Z5`, `h3RootsList`, `h4RootsList`, `OrthGroup`, `reflOrth`, `reflectionSubgroup`, `ActsIrreducibly`, `MassTuple`, `intervalSimplex`, `IsExceptionalIntervalMass`, `IsAlternatingDiatomic`, `RelativeHyperplane`, `ringNormalAmbient`, `ringNormalSet`, `IsExceptionalRingMass`, `BoundedPolytope`, `IsAmbientFacetNormal`, `facetReflectionGroup`, `CoxeterClassificationHypothesis`).
- `PolyhedralBilliards/Defs.lean` — Re-exports `ChallengeDefs.lean` and adds supporting geometric definitions used by the proof modules (`orthToLinearIsometryEquiv`, `orthDet`, `SpecialOrthGroup`, `intervalNormals`).
- `PolyhedralBilliards/ExternalInputs.lean` — Re-exports `CoxeterClassificationHypothesis` and `H3UnitRoots`/`H4UnitRoots`.
- `PolyhedralBilliards/LieAlgebraClosed.lean` — Cartan closed linear subgroup Lie algebra in real Banach algebras, adapted from `MathePhysics/4D_Wilson_Loop_RG` (`CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.ExpUnit` and `ClosedSubgroup.LieAlgebra`, CC0-1.0 public domain) for Lean `v4.37.1` module format.
- `PolyhedralBilliards/LieDensity.lean` — Lie-algebraic density core lemmas for reflection subgroups in `O(E)`.
- `PolyhedralBilliards/ReflectionDensity.lean` — Unconditional proof of Theorem 5.3 (`theorem_5_3_reflection_density`).
- `PolyhedralBilliards/Sec6HardPointGas.lean` — Kernel-verified `ℤ[√5]` and `ℚ(√5)` arithmetic for `F_4` (48 roots), `H_3` (30 roots), `H_4` (120 roots), the `3 × 3` table `F(a, b)`, exhaustive tests for `det(G_4) = 0` over all 81 candidate tuples (finding exactly 5 zeros) and `det(G_5) = 0` over all 243 candidate tuples (finding exactly 6 zeros), and explicit root embeddings.
- `PolyhedralBilliards/HardPointBridge.lean` — Real-number bridge from `Sec6HardPointGas.lean` and `CoxeterClassificationHypothesis` to `EuclideanVec N` and `RelativeHyperplane M`, proving Lemma 6.1 root-angle values (`lemma_6_1_root_angles`, given `CoxeterClassificationHypothesis`), automatic irreducibility on `[0, 1]` and `S^1`, full `120 × 120` reflection closure of `H4UnitRoots` via the binary icosahedral group `2I`, and the infinitude classifications behind Theorem 1.4, Corollary 1.5, and Theorem 1.6.
- `PolyhedralBilliards/SimplexPolytope.lean` — Concrete construction of `intervalPolytope : BoundedPolytope N` realizing `intervalSimplex M` for all `N ≥ 2` and positive `M`, together with exact ambient facet-normal characterization (`isAmbientFacetNormal_of_carrier_intervalSimplex`) and `facetReflectionGroup_eq_of_carrier_intervalSimplex`.
- `PolyhedralBilliards/Statements.lean` — Headline assembly of `theorem_1_4_interval_reflection_group_classification`, `corollary_1_5_diatomic_reflection_group_dense`, and `theorem_1_6_ring_reflection_group_classification` (combining `SimplexPolytope`, `HardPointBridge`, and `ReflectionDensity`).
- `PolyhedralBilliards.lean` — Library root module importing the 10 modules above.
- `RegistryChallenge.lean` — Self-contained challenge file containing verbatim definitions from `ChallengeDefs.lean` and the four compared theorem statements with open proof bodies.
- `RegistrySolution.lean` — Publicly re-exports `PolyhedralBilliards` for Comparator verification.
- `PrintAxioms.lean` — Prints the elaborated type and foundational dependencies of all four compared theorems.

## Proof Guide, Conventions, and Input Scope

1. **Zero-based indexing:** Lean's `Fin N` indexes particle masses `0, 1, ..., N - 1`, corresponding to `(m_1, ..., m_N)` in the paper.
2. **Unconditional vs. conditional compared statements:**
   - **Theorem 5.3 (`theorem_5_3_reflection_density`)** is 100% unconditional: it takes no external hypotheses.
   - **Theorem 1.4 (`theorem_1_4_interval_reflection_group_classification`)**, **Corollary 1.5 (`corollary_1_5_diatomic_reflection_group_dense`)**, and **Theorem 1.6 (`theorem_1_6_ring_reflection_group_classification`)** formalize the reflection-group classifications from which the paper deduces those results (Sections 6.2–6.3 with Theorem 5.3), given `CoxeterClassificationHypothesis` (assembled from Coxeter 1934/1935, Bourbaki 2002 Ch. VI §1.3 & §4.2, and Humphreys 1990 §2.7, §2.9, §2.10, §2.13, including containment of all `H_3`/`H_4` reflection normals in the 30- and 120-element lists). The paper also states and proves the Coxeter group types (`B_N, F_4, H_4, A_{N-1}, H_3`) and group orders; Lean does not (for exceptional masses, Lean states only that the group is finite and irreducible).
3. **Unformalized continuum, simplex-reduction, and dynamical parts:**
   - No part of Theorem 1.2 is formalized in this package. Of Theorem 1.3(b), only (iii) ⇔ (iv) follows from compared Theorem 5.3. End-to-end manifold construction of the geodesic flow on `FlatConeManifold`, global fiberwise spherical harmonics on manifolds, universal covers and developing maps, explicit construction of the billiard flow and polyhedral metric double `D(Q)` (Proposition 2.6), the physical-coordinate reduction of the 1D gas to a simplex billiard (Sections 6.2–6.3), the reduced ring simplex of Theorem 1.6, and the ergodicity and weak-mixing conclusions are not formalized here.
4. **Upstream attribution:**
   - `PolyhedralBilliards/LieAlgebraClosed.lean` is adapted from `https://github.com/MathePhysics/4D_Wilson_Loop_RG` (CC0-1.0 public domain), credited in `../NOTICE` and `formalization.yaml`.

## Verification Checks

- **Lean 4 kernel (`v4.37.1`):** `lake build` and `lake env lean PrintAxioms.lean` confirm complete proofs in `PolyhedralBilliards` and exact elaborated types for all four compared theorems.
- **Comparator (`lake comparator` and `lake comparator --paranoid`):** verifies that `RegistrySolution` proves the exact statements declared in `RegistryChallenge` under the permitted standard foundations (Lean default, Lean paranoid, `nanoda 0.4.32`, bundled `nanoda`, `lean4lean`, `con-leche`, and `con-ron`).
- **Independent checker (`nanoda 0.4.32`):** replays the exported kernel environment independently of Lean's kernel.
- **Source & manifest audit (`./scripts/check.sh`):** verifies SHA-256 hashes of frozen statement files, scans all Lean sources for forbidden constructs, and confirms every declaration in `CLAIM_MAP.tsv` is present and clean.
