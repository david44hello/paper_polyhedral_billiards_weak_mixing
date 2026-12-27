<!-- LIVE-LINKS-START -->
**All twelve main results checked by Lean 4; six selected statements also checked by nanoda and compared with Comparator.**

All twelve main results of the paper are proved from Lean's three standard axioms and the definitions in the library, with no cited external results as hypotheses. For Theorem 1.8 and Corollary 5.3, the formal cone model (`FlatConeMfd`) takes two short steps of this paper's own proof—the Appendix A.2 one-dimensional circle-link facts (S1₁) and (S2₁) (finite circle-link volume and a uniform ambient-isometric ball radius)—as link data rather than deriving them from Definition A.1. For all polytope and gas results (Theorems 1.1, 1.2, 1.3, 1.5 and 1.7 and Corollaries 1.4, 1.6, 5.5 and 5.6), all cone and link properties are proved directly on the constructed double; Theorem 5.4 is proved directly in finite-dimensional Euclidean inner product spaces.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs of all twelve main results and their supporting lemmas. | passed |
| nanoda | An independent proof checker verified the proofs exported for six selected statements (Theorems 1.1, 1.2, 1.3 and 5.4 and Corollaries 1.4 and 5.5). | passed |
| Comparator | The solution for those six selected statements (Theorems 1.1, 1.2, 1.3 and 5.4 and Corollaries 1.4 and 5.5) proves exactly the Lean statements in the comparison file. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polyhedral_billiards_weak_mixing/
<!-- LIVE-LINKS-END -->

# Almost Every Billiard Path Fills Its Polytope Evenly, in Every Dimension

[Front page of this repository](https://github.com/david44hello/paper_polyhedral_billiards_weak_mixing) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

Theorem numbers as in version 2 of the paper.

Some comments and auxiliary names in the Lean files use older numbers.

## Results

The twelve main results are Theorems 1.1, 1.2, 1.3, 1.5, 1.7, 1.8 and 5.4 and Corollaries 1.4, 1.6, 5.3, 5.5 and 5.6. None requires a cited result as a hypothesis. The library declares no custom axiom. The registry comparison selects Theorems 1.1, 1.2, 1.3 and 5.4 and Corollaries 1.4 and 5.5. Theorems 1.5, 1.7 and 1.8 and Corollaries 1.6, 5.3 and 5.6 require further definitions (flat cone manifolds, particle systems, or closed-group Haar measures) that are not in the statement file and are checked in the library.

| Paper | Scope in Lean | External input |
| --- | --- | --- |
| Theorem 1.1 | Bounded Euclidean polytopes in dimension at least two, finite unions of closed full-dimensional simplices equal to the closure of their connected nonempty interior, convex or not. Almost every specular billiard orbit is complete, nonsingular and uniformly distributed in the table for all continuous functions simultaneously. Includes the coordinate center-of-mass specialization. | None |
| Theorem 1.2 | Weak mixing and ergodicity for the billiard flow in any such polytope are each equivalent to density of the facet-reflection group in O(d), which holds exactly when the group is infinite and acts irreducibly on the ambient real vector space. | None |
| Theorem 1.3 | Complete L² eigenfunction classification for the billiard flow in any such polytope. Nonzero frequencies have zero L² eigenspace. Invariant L² functions are exactly the square-integrable functions of direction fixed by every facet reflection. | None |
| Corollary 1.4 | For any L¹ probability density on phase space of any such polytope, there is a single measurable density-one set of times along which the spatial distribution converges to normalized volume on every Lebesgue-measurable subset of the table simultaneously. | None |
| Theorem 1.5 | Interval gas at positive energy with at least three particles of positive mass. The ergodic tuples are exactly those outside the exceptional list up to scale. Ergodicity is equivalent to weak mixing. | None |
| Corollary 1.6 | At positive energy, alternating distinct positive masses for at least three particles give both ergodicity and weak mixing on the interval. | None |
| Theorem 1.7 | Cyclic gas with at least four particles of positive mass, reduced by simultaneous translation at zero momentum and positive relative energy. Ergodicity and weak mixing hold exactly outside the exceptional list up to scale and cyclic permutation. | None |
| Theorem 1.8 | Compact connected oriented flat polyhedral cone manifolds modeled by `FlatConeMfd` (taking the two short Appendix A.2 circle-link facts (S1₁) and (S2₁) as link data, detailed below) with connected regular part in every dimension at least two, including the smooth case. When the singular set is empty the scale in the tube estimate is one. Transverse spectral rigidity, classification of eigenfunctions and equivalence of weak mixing, ergodicity and transitivity of the holonomy closure. | None |
| Corollary 5.3 | For every compact connected oriented flat polyhedral cone manifold modeled by `FlatConeMfd` (taking the two short Appendix A.2 circle-link facts (S1₁) and (S2₁) as link data, detailed below) of dimension at least two, almost every complete unit-speed straight-line geodesic is uniformly distributed in the manifold for all continuous functions simultaneously. | None |
| Theorem 5.4 | For a finite-dimensional real inner product space E of dimension at least two, a group generated by hyperplane reflections is dense in O(E) if and only if it is infinite and irreducible on E. | None |
| Corollary 5.5 | For every such polytope and every particle count k at least one, almost every k-tuple of initial states gives complete specular trajectories whose joint positions are uniformly distributed in the k-fold product table for all continuous functions simultaneously. | None |
| Corollary 5.6 | For every such polytope and almost every unit direction v, the billiard flow on the product of the table with the closed reflection-group orbit of v admits a family of Borel maps, one for each time, that preserves the product measure, satisfies the group law almost everywhere for each pair of times, agrees almost everywhere with the specular map at each time, and is ergodic. | None |

The [main dynamical declarations](PolyhedralBilliards/MainResults.lean), [UniformBilliards.lean](PolyhedralBilliards/UniformBilliards.lean), [UniformGeodesics.lean](PolyhedralBilliards/UniformGeodesics.lean), [MultiParticleAndMixing.lean](PolyhedralBilliards/MultiParticleAndMixing.lean) and [ErgodicComponents.lean](PolyhedralBilliards/ErgodicComponents.lean) give the precise hypotheses. [DoubleDynamics.lean](PolyhedralBilliards/DoubleDynamics.lean) proves that almost every starting state admits a complete nonsingular billiard trajectory. The selected [registry statement](RegistryChallenge.lean) has six deliberately open proofs, one for each compared result. Its [solution](RegistrySolution.lean) imports the proved library. The remaining claims are checked in the library.

## Conventions and limits

The gas theorems use physical positions and velocities. Lean defines each gas flow by transporting the time-rescaled billiard flow of the mass-weighted simplex to physical coordinates. The measurable sets and probability measure are transported by the same bijection. This defines the normalized gas measure in Lean. There is no separate comparison with a construction by disintegration of Liouville measure. The interval includes the wall reflections. On the ring the center-of-mass gauge removes simultaneous translation. The collision formulas and conservation laws are in [BilliardFlow.lean](PolyhedralBilliards/BilliardFlow.lean). [ExceptionalOrders.lean](PolyhedralBilliards/ExceptionalOrders.lean) identifies the concrete reflection groups and computes their orders directly at each exceptional mass tuple.

[PhysicalTrajectories.lean](PolyhedralBilliards/PhysicalTrajectories.lean) proves that almost every initial state follows a complete physical trajectory with elastic collisions. [ExceptionalList.lean](PolyhedralBilliards/ExceptionalList.lean) proves that the twelve unequal four-particle interval exceptions are distinct up to scaling and that reversal interchanges the third and fourth pairs of H4 tuples. [ConjugatePairs.lean](PolyhedralBilliards/ConjugatePairs.lean) verifies coordinate by coordinate that after dividing by the first mass, the ten H4 tuples form five conjugate pairs under changing the sign of the square root of five.

## What is assumed

For Theorem 1.8 and Corollary 5.3 the [definition of a flat cone manifold](PolyhedralBilliards/ConeMetric.lean) (`FlatConeMfd` and `IsSphericalConeMfd`) includes its volume measure and local spherical-ball data on links. In regular charts the volume is Lebesgue measure and it vanishes on the singular set. Near each singular point the volume element is the product of `r^(d−1) dr` with a measure on the link, and each spherical cone chart uses the corresponding sine power for its radial measure. For one-dimensional links (`IsSphericalConeMfd`), the definition takes two short steps of this paper's own proof—the Appendix A.2 circle-link facts (S1₁) and (S2₁) (finite total volume and a positive uniform radius for ambient-isometric spherical balls)—as link data rather than deriving them from Definition A.1; for higher-dimensional links, it carries finite-volume ambient-isometric spherical balls around every regular point. Theorem 1.8 and Corollary 5.3 use these fields as part of the `FlatConeMfd` definition. For every bounded Euclidean polytope (Theorems 1.1, 1.2, 1.3, 1.5 and 1.7 and Corollaries 1.4, 1.6, 5.5 and 5.6), all of these cone and link properties are proved directly on the constructed double in [SphericalDoubling.lean](PolyhedralBilliards/SphericalDoubling.lean) and [EuclideanDouble.lean](PolyhedralBilliards/EuclideanDouble.lean).

All masses are positive. The gas theorems use the stated particle counts and energies. The proofs require no extra classification hypothesis. [CoxeterClassification.lean](PolyhedralBilliards/CoxeterClassification.lean) proves the part of the classification that the gas theorems use. In rank at least three a finite irreducible reflection group is orthogonally conjugate to the standard H3 or H4 group, or its reflection normals lie on lines through a finite set of nonzero vectors with integral Cartan numbers and squared length ratios 1, 2 or 1/2. [ReflectionNormals.lean](PolyhedralBilliards/ReflectionNormals.lean) proves that every unit reflection normal in the standard H3 and H4 groups lies in the respective list of 30 or 120 vectors.

## What is not in Lean

The library does not enumerate the crystallographic types by name or give the finer angle lists for each type in Lemma 6.1(a). It proves the Cartan and length restrictions needed to deduce the permitted angles and the exceptional mass lists. Some unnumbered remarks of the paper, such as the one on rods, are also not in Lean. The [guide](WHAT_TO_READ.md) explains the argument.

## Reproduce the checks

From the `lean` directory with Elan, Git, Python 3 and Bash installed, run the following commands. The toolchain and Mathlib revision are pinned in this directory.

```sh
./scripts/check.sh
lake env lean PrintAxioms.lean
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

The script checks the manifest, scans the sources, builds the library and audits all mapped declarations. A successful run ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks the six selected results. Its success message is `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE). [LieAlgebraClosed.lean](PolyhedralBilliards/LieAlgebraClosed.lean) adapts material from [MathePhysics](https://github.com/MathePhysics/4D_Wilson_Loop_RG) under CC0-1.0. [BirkhoffErgodic.lean](PolyhedralBilliards/BirkhoffErgodic.lean) adapts the discrete Birkhoff ergodic theorem from [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore) (Apache License 2.0, Copyright (c) 2026 LMLExplore contributors), itself adapted from [RemyDegenne/evalues_research](https://github.com/RemyDegenne/evalues_research) at commit `6db2ef6`.
