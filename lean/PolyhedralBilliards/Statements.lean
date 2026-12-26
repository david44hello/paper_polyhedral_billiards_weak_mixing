-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ExternalInputs
public import PolyhedralBilliards.ReflectionDensity
public import PolyhedralBilliards.SimplexPolytope
public import PolyhedralBilliards.HardPointBridge

/-!
# Headline Statements

Assembles the four compared headline theorems of
*Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension,
Classifying 1D Hard-Point Gases* (Version 1):

1. `theorem_5_3_reflection_density` (Theorem 5.3, unconditional; proved in `ReflectionDensity.lean`).
2. `theorem_1_4_interval_reflection_group_classification` (reflection-group classification behind
   Theorem 1.4 on `[0, 1]` for `N ≥ 3`, conditional on `CoxeterClassificationHypothesis`).
3. `corollary_1_5_diatomic_reflection_group_dense` (reflection-group density behind Corollary 1.5
   for alternating diatomic hard-point gases on `[0, 1]` for `N ≥ 3`, conditional on
   `CoxeterClassificationHypothesis`).
4. `theorem_1_6_ring_reflection_group_classification` (reflection-group classification behind
   Theorem 1.6 on `S^1` for `N ≥ 4`, conditional on `CoxeterClassificationHypothesis`).

The comments above the compared theorems name all hypotheses. All other comments of the library,
also those at the head of a file, are short descriptions. They do not always repeat each
hypothesis. What is proved is the Lean statement below the comment.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace

/-- **Theorem 1.4 (Reflection-group density and exact classification on `[0, 1]`, `N ≥ 3`):**
    Assuming `CoxeterClassificationHypothesis`, for every `N ≥ 3` and every positive mass tuple
    `M : MassTuple N`:
    (1) the mass-weighted `[0, 1]` hard-point gas simplex `intervalSimplex M ⊂ ℝ^N` is realized
        by a `BoundedPolytope N`;
    (2) for every `BoundedPolytope N` with carrier `intervalSimplex M`, its ambient
        facet-reflection group `facetReflectionGroup Q ≤ O(ℝ^N)` acts irreducibly on `ℝ^N`,
        is dense in `O(ℝ^N)` if and only if `M.m` is not an exceptional interval mass tuple
        (`IsExceptionalIntervalMass N M.m`), and is infinite if and only if `M.m` is not
        exceptional. -/
theorem theorem_1_4_interval_reflection_group_classification
    (hCox : CoxeterClassificationHypothesis)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) :
    (∃ Q : BoundedPolytope N (Nat.le_of_succ_le hN), Q.carrier = intervalSimplex M) ∧
    ∀ (Q : BoundedPolytope N (Nat.le_of_succ_le hN)),
      Q.carrier = intervalSimplex M →
      ActsIrreducibly (facetReflectionGroup Q) ∧
      (Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ↔
        ¬ IsExceptionalIntervalMass N M.m) ∧
      (Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ↔
        ¬ IsExceptionalIntervalMass N M.m) := by
  refine ⟨⟨intervalPolytope M (Nat.le_of_succ_le hN), rfl⟩, fun Q hQ => ?_⟩
  have hS : ∀ u ∈ Set.range (intervalNormals (by omega : 1 ≤ N) M), ‖u‖ = 1 := by
    rintro _ ⟨i, rfl⟩
    exact intervalNormals_norm (by omega) M i
  have hEq : facetReflectionGroup Q = intervalReflectionGroup (by omega) M := by
    unfold intervalReflectionGroup
    exact facetReflectionGroup_eq_of_carrier_intervalSimplex M (Nat.le_of_succ_le hN) Q hQ hS
  have hirr : ActsIrreducibly (intervalReflectionGroup (by omega) M) :=
    interval_reflection_group_irreducible (by omega) M
  have hinf : Set.Infinite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) ↔
      ¬ IsExceptionalIntervalMass N M.m :=
    theorem_1_4_interval_group_classification hCox hN M
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanVec N) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdense_iff :
      Dense (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) ↔
        Set.Infinite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) ∧
        ActsIrreducibly (intervalReflectionGroup (by omega) M) :=
    theorem_5_3_reflection_density hdim (Set.range (intervalNormals (by omega) M)) hS
  rw [hEq]
  refine ⟨hirr, ?_, hinf⟩
  rw [hdense_iff]
  exact ⟨fun h => hinf.mp h.1, fun h => ⟨hinf.mpr h, hirr⟩⟩

/-- **Corollary 1.5 (Alternating diatomic hard-point gas reflection-group density, `N ≥ 3`):**
    Assuming `CoxeterClassificationHypothesis`, for every `N ≥ 3` and every alternating diatomic
    positive mass tuple `M : MassTuple N` (`IsAlternatingDiatomic M.m`):
    (1) `intervalSimplex M` is realized by a `BoundedPolytope N`;
    (2) for every `BoundedPolytope N` with carrier `intervalSimplex M`, its ambient
        facet-reflection group `facetReflectionGroup Q` is dense in `O(ℝ^N)`, infinite, and
        irreducible on `ℝ^N`. -/
theorem corollary_1_5_diatomic_reflection_group_dense
    (hCox : CoxeterClassificationHypothesis)
    {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) (hdiat : IsAlternatingDiatomic M.m) :
    (∃ Q : BoundedPolytope N (Nat.le_of_succ_le hN), Q.carrier = intervalSimplex M) ∧
    ∀ (Q : BoundedPolytope N (Nat.le_of_succ_le hN)),
      Q.carrier = intervalSimplex M →
      Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ∧
      Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec N))) ∧
      ActsIrreducibly (facetReflectionGroup Q) := by
  have h14 := theorem_1_4_interval_reflection_group_classification hCox hN M
  have hinf_diat :
      Set.Infinite (intervalReflectionGroup (by omega) M : Set (OrthGroup (EuclideanVec N))) :=
    corollary_1_5_diatomic_infinite hCox hN M hdiat
  have hnot_exc : ¬ IsExceptionalIntervalMass N M.m :=
    (theorem_1_4_interval_group_classification hCox hN M).mp hinf_diat
  refine ⟨h14.1, fun Q hQ => ?_⟩
  obtain ⟨hirr, hdense, hinf⟩ := h14.2 Q hQ
  exact ⟨hdense.mpr hnot_exc, hinf.mpr hnot_exc, hirr⟩

/-- **Theorem 1.6 (Reflection-group density and exact classification on the ring `S^1`, `N ≥ 4`):**
    Assuming `CoxeterClassificationHypothesis`, for every `N ≥ 4` and every positive mass tuple
    `M : MassTuple N`:
    (1) every ring collision normal `ringNormalAmbient` lies in the center-of-mass hyperplane
        `RelativeHyperplane M` and has unit Euclidean norm;
    (2) the ring reflection group `W = reflectionSubgroup (ringNormalSet _ M) hS ≤ O(RelativeHyperplane M)`
        acts irreducibly on `RelativeHyperplane M`, is dense in `O(RelativeHyperplane M)` if and
        only if `M.m` is not an exceptional ring mass tuple (`IsExceptionalRingMass N M.m`),
        and is infinite if and only if `M.m` is not exceptional. -/
theorem theorem_1_6_ring_reflection_group_classification
    (hCox : CoxeterClassificationHypothesis)
    {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) :
    let hN1 : 1 ≤ N :=
      Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hN))
    (∀ k : Fin N, ringNormalAmbient hN1 M k ∈ RelativeHyperplane M ∧
      ‖ringNormalAmbient hN1 M k‖ = 1) ∧
    ∀ (hS : ∀ u ∈ ringNormalSet hN1 M, ‖u‖ = 1),
      let W := reflectionSubgroup (ringNormalSet hN1 M) hS
      ActsIrreducibly W ∧
      (Dense (W : Set (OrthGroup (RelativeHyperplane M))) ↔ ¬ IsExceptionalRingMass N M.m) ∧
      (Set.Infinite (W : Set (OrthGroup (RelativeHyperplane M))) ↔ ¬ IsExceptionalRingMass N M.m) := by
  intro hN1
  refine ⟨fun k => ⟨ringNormalAmbient_mem (by omega) M k, ringNormalAmbient_norm (by omega) M k⟩,
    fun hS => ?_⟩
  have hset_eq : ringNormalSet hN1 M = Set.range (ringNormalSub (by omega : 2 ≤ N) M) := by
    ext ⟨v, hv⟩
    simp only [ringNormalSet, Set.mem_ofPred_eq, Set.mem_range, ringNormalSub, Subtype.mk.injEq]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩
  have hW_eq : reflectionSubgroup (ringNormalSet hN1 M) hS = ringReflectionGroup (by omega) M := by
    unfold ringReflectionGroup reflectionSubgroup
    congr 1
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ Set.range (ringNormalSub (by omega : 2 ≤ N) M) := hset_eq ▸ hu
      exact ⟨u, hu', rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ ringNormalSet hN1 M := hset_eq.symm ▸ hu
      exact ⟨u, hu', rfl⟩
  have hirr : ActsIrreducibly (ringReflectionGroup (by omega) M) :=
    ring_reflection_group_irreducible (by omega) M
  have hinf : Set.Infinite (ringReflectionGroup (by omega) M :
      Set (OrthGroup (RelativeHyperplane M))) ↔ ¬ IsExceptionalRingMass N M.m :=
    theorem_1_6_ring_group_classification hCox hN M
  have hdim : 2 ≤ Module.finrank ℝ (RelativeHyperplane M) := by
    have hv_ne : WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k)) ≠ 0 := by
      intro h0
      have hcoord : Real.sqrt (M.m ⟨0, by omega⟩) = 0 := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
      exact (Real.sqrt_pos.mpr (M.pos _)).ne' hcoord
    have hspan : Module.finrank ℝ (ℝ ∙ WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k))) = 1 :=
      finrank_span_singleton hv_ne
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (ℝ ∙ WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k)))
    rw [hspan, finrank_euclideanSpace_fin] at hsum
    change 2 ≤ Module.finrank ℝ (ℝ ∙ WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k)))ᗮ
    omega
  have hdense_iff :
      Dense (reflectionSubgroup (ringNormalSet hN1 M) hS : Set (OrthGroup (RelativeHyperplane M))) ↔
        Set.Infinite (reflectionSubgroup (ringNormalSet hN1 M) hS : Set (OrthGroup (RelativeHyperplane M))) ∧
        ActsIrreducibly (reflectionSubgroup (ringNormalSet hN1 M) hS) :=
    theorem_5_3_reflection_density hdim (ringNormalSet hN1 M) hS
  dsimp only
  rw [hdense_iff, hW_eq]
  refine ⟨hirr, ?_, hinf⟩
  exact ⟨fun h => hinf.mp h.1, fun h => ⟨hinf.mpr h, hirr⟩⟩

end PolyhedralBilliards

end
