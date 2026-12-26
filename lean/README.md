<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Four compared headline statements (Theorem 5.3 and the reflection-group classifications from which the paper deduces Theorem 1.4, Corollary 1.5, and Theorem 1.6 in Sections 6.2–6.3 with Theorem 5.3) are proved using only Lean's standard foundations — one unconditionally and three given an explicit classification hypothesis assembled from cited results in the literature (zero custom Lean axioms; scope exceptions for Theorems 1.2–1.3 and the continuum, simplex-reduction, and dynamical parts of Theorems 1.4–1.6 are listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard foundations | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polyhedral_billiards_weak_mixing/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension, Classifying 1D Hard-Point Gases

Theorem numbers as in version 1 of the paper.

1 of 4 compared statements (`PolyhedralBilliards.theorem_5_3_reflection_density`) is proved unconditionally without external hypotheses, and 3 (`PolyhedralBilliards.theorem_1_4_interval_reflection_group_classification`, `PolyhedralBilliards.corollary_1_5_diatomic_reflection_group_dense`, and `PolyhedralBilliards.theorem_1_6_ring_reflection_group_classification`) are proved given one explicit hypothesis, `CoxeterClassificationHypothesis`, a consequence assembled from several cited results (Coxeter 1934/1935, Bourbaki 2002 Ch. VI §1.3 & §4.2, and Humphreys 1990 §2.7, §2.9, §2.10, §2.13; not formalized in Lean, and not custom Lean axioms). It includes that every unit reflection normal in the $`H_3`$ and $`H_4`$ cases lies in the 30- or 120-element list (argued in the proof of Lemma 6.1 of the paper).

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_polyhedral_billiards_weak_mixing).

## What is proved

All four compared theorems are declared in `RegistryChallenge.lean` and proved in `PolyhedralBilliards/ReflectionDensity.lean` and `PolyhedralBilliards/Statements.lean` (exported through `RegistrySolution.lean`), with zero custom Lean axioms:

1. **`PolyhedralBilliards.theorem_5_3_reflection_density`** — Theorem 5.3 (**unconditional**, no external hypotheses): for every finite-dimensional real inner product space $`E`$ with $`\dim E \ge 2`$ and every subset $`S \subseteq S(E)`$ of unit vectors, the reflection subgroup $`\Gamma = \langle r_u : u \in S \rangle \le O(E)`$ is dense in $`O(E)`$ if and only if $`\Gamma`$ is infinite and acts irreducibly on $`E`$.
2. **`PolyhedralBilliards.theorem_1_4_interval_reflection_group_classification`** — Reflection-group classification from which the paper deduces Theorem 1.4 on $`[0, 1]`$ (Sections 6.2 and 5.2, given `CoxeterClassificationHypothesis`): for every $`N \ge 3`$ and every positive mass tuple $`M = (m_1, \dots, m_N)`$, (1) the mass-weighted simplex $`Q(m_1, \dots, m_N)`$ (`intervalSimplex M`) is realized by a `BoundedPolytope N`, and (2) for every `BoundedPolytope N` with carrier `intervalSimplex M`, its ambient facet-reflection group $`\Gamma(Q) \le O(\mathbb{R}^N)`$ acts irreducibly on $`\mathbb{R}^N`$ for every $`M`$, is dense in $`O(\mathbb{R}^N)`$ if and only if $`M`$ is not proportional (up to positive scaling) to equal masses or (for $`N = 4`$) one of the twelve listed unequal-mass tuples (two rational and ten in $`\mathbb{Q}(\sqrt{5})`$), and is infinite if and only if $`M`$ is not exceptional. The paper also states and proves the Coxeter group types ($`B_N, F_4, H_4`$) and orders, the gas-to-billiard reduction, and ergodicity/weak mixing; Lean does not (for exceptional masses, Lean states only that the group is finite and irreducible).
3. **`PolyhedralBilliards.corollary_1_5_diatomic_reflection_group_dense`** — Reflection-group density from which the paper deduces Corollary 1.5 (Sections 6.2 and 5.2, given `CoxeterClassificationHypothesis`): for every $`N \ge 3`$ and every alternating diatomic positive mass tuple $`(m, M, m, M, \dots)`$ with $`m \neq M`$, `intervalSimplex M` is realized by a `BoundedPolytope N` whose ambient facet-reflection group is dense in $`O(\mathbb{R}^N)`$, infinite, and irreducible on $`\mathbb{R}^N`$. The gas-to-billiard reduction and ergodicity/weak mixing are not stated.
4. **`PolyhedralBilliards.theorem_1_6_ring_reflection_group_classification`** — Reflection-group classification from which the paper deduces Theorem 1.6 on the ring $`S^1`$ (Sections 6.3 and 5.2, given `CoxeterClassificationHypothesis`): for every $`N \ge 4`$ and every positive mass tuple $`M = (m_1, \dots, m_N)`$, (1) all $`N`$ ring collision normals lie in the center-of-mass hyperplane $`H_0 = \{y \in \mathbb{R}^N : \sum \sqrt{m_k}\, y_k = 0\}`$ with unit norm, and (2) the reflection group generated by those $`N`$ normals in $`O(H_0)`$ acts irreducibly on $`H_0`$ for every $`M`$, is dense in $`O(H_0)`$ if and only if $`M`$ is not proportional up to positive scaling and cyclic permutation to equal masses, $`(1, \varphi^3, \varphi^3, \varphi^3)`$ for $`N = 4`$, or $`(1, \varphi^3, \varphi^3, \varphi^3, \varphi^3)`$ for $`N = 5`$, and is infinite if and only if $`M`$ is not exceptional. The paper also states and proves the Coxeter group types ($`A_{N-1}, H_3, H_4`$) and orders, the reduced ring simplex, the gas-to-billiard reduction, and ergodicity/weak mixing; Lean does not (the group is defined directly from the $`N`$ collision normals in $`H_0`$, and for exceptional masses Lean states only that the group is finite and irreducible).

This release package contains only the minimal proof modules needed to verify these four statements: Cartan closed linear subgroup Lie algebra (`LieAlgebraClosed.lean`, adapted from `MathePhysics/4D_Wilson_Loop_RG`, CC0-1.0), Lie-algebraic density (`LieDensity.lean`, `ReflectionDensity.lean`), kernel-verified $`\mathbb{Z}[\sqrt{5}]`$/$`\mathbb{Q}(\sqrt{5})`$ arithmetic and complete $`F_4`$/$`H_3`$/$`H_4`$ root systems including full $`120 \times 120`$ reflection closure via the binary icosahedral group $`2I \subset S^3`$ (`Sec6HardPointGas.lean`, `HardPointBridge.lean`, including Lemma 6.1 root-angle values given `CoxeterClassificationHypothesis`), and the concrete `BoundedPolytope N` realization and ambient facet-normal identification of `intervalSimplex M` (`SimplexPolytope.lean`).

## What is assumed (explicit theorem hypothesis; zero custom axioms)

Theorem 5.3 assumes **nothing** beyond Lean's standard foundations. Theorem 1.4, Corollary 1.5, and Theorem 1.6 take a single explicit typed `Prop` hypothesis (`CoxeterClassificationHypothesis`, defined in `PolyhedralBilliards/ChallengeDefs.lean` and repeated verbatim in `RegistryChallenge.lean`); this external input is not formalized in Lean (and is not a custom Lean axiom):

- **`CoxeterClassificationHypothesis`**: A consequence assembled from Coxeter's classification of finite irreducible reflection groups in $`O(\mathbb{R}^d)`$ for $`d \ge 3`$ (H. S. M. Coxeter, *Discrete groups generated by reflections*, Ann. of Math. 35 (1934), 588–621, doi:10.2307/1968753; *The complete enumeration of finite groups of the form $`R_i^2 = (R_i R_j)^{k_{ij}} = 1`$*, J. London Math. Soc. s1-10 (1935), 21–25; N. Bourbaki, *Lie Groups and Lie Algebras: Chapters 4–6*, Springer, 2002, doi:10.1007/978-3-540-89394-3, Ch. VI §1.3 & §4.2; J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990, doi:10.1017/CBO9780511623646, §2.7, §2.9, §2.10, §2.13; packaged as in §6.1, proof of Lemma 6.1, paragraphs 1–3 of version 1 of the paper). Specifically, for every finite irreducible reflection subgroup $`W \le O(\mathbb{R}^d)`$ ($`d \ge 3`$), either: (i) there exists a finite set $`\Phi \subset \mathbb{R}^d \setminus \{0\}`$ with integer Cartan pairings $`2\langle \alpha, \beta \rangle / \langle \alpha, \alpha \rangle \in \mathbb{Z}`$ and squared-length ratios in $`\{1, 2, 1/2\}`$ whose lines cover every unit reflection normal of $`W`$; or (ii) $`d = 3`$ (resp. $`d = 4`$) and one orthogonal transformation sends every unit reflection normal of $`W`$ into the 30-element `H3UnitRoots` (resp. 120-element `H4UnitRoots`) set. It names no group type.

## What is not formalized

Because Mathlib `v4.37.1` does not yet provide unit tangent bundle geodesic flows on Riemannian manifolds, Riemannian volume forms and Liouville measures, global fiberwise spherical harmonic bundle decompositions on manifolds, universal covering spaces and developing maps of flat manifolds, or metric doubles of arbitrary nonconvex polyhedral complexes, the following parts of the paper are **not** formalized in this package:

- **Theorem 1.2 (all parts (a), (b), (c))** and the continuum cone-manifold/analytic sections (**Sections 2–4 and Lemmas 5.1–5.2**).
- **Theorem 1.3 and Proposition 2.6:** end-to-end construction of the specular billiard flow $`\Phi_Q`$ and polyhedral metric double $`D(Q)`$ and full manifold-to-billiard assembly of Theorem 1.3 (of Theorem 1.3(b), only the reflection-group equivalence (iii) $`\Leftrightarrow`$ (iv) follows from compared Theorem 5.3).
- **Dynamical and group-type parts of Theorems 1.4 and 1.6 and Corollary 1.5:** the mass-weighted coordinate reductions of the 1D hard-point gas to a simplex billiard (Sections 6.2 and 6.3), the reduced ring simplex in Theorem 1.6, the Coxeter isomorphism types and group orders ($`B_N, F_4, H_4, A_{N-1}, H_3`$ and their cardinalities), and the ergodicity and weak-mixing conclusions. For Theorem 1.4 and Corollary 1.5, the simplex realization (`BoundedPolytope`) and ambient facet-reflection group classification are formalized; for Theorem 1.6, the reflection group generated by the $`N`$ collision normals in $`H_0`$ is classified.

## Guide and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the file map, proof guide, and full discussion of inputs, upstream attribution, and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To inspect the elaborated types and foundations directly:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE`. `PolyhedralBilliards/LieAlgebraClosed.lean` is adapted from `MathePhysics/4D_Wilson_Loop_RG` (CC0-1.0 public domain).
