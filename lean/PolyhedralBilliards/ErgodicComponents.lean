-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.UniformBilliards
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Corollary 5.6: Ergodic Decomposition of Polyhedral Billiards into Direction Orbits

Proves Corollary 5.6 (`cor:components`):
Let `Q ⊂ ℝ^d` (`d ≥ 2`) be a bounded polytope with connected interior, and let
`K := (facetReflectionGroup Q).topologicalClosure` be the closure of `Γ(Q)` in `O(d)`.
For `σ`-almost every `v ∈ S^{d-1}`, the product probability measure
  `componentMeasure Q v := polytopeProbMeasure Q ⊗ orbitProbMeasure K v`
(supported on `Q × K·v`) is invariant under the specular billiard flow `billiardFlowMap Q`,
and admits a Borel-measurable `MeasurePreservingFlow` `Φ_v` agreeing `componentMeasure Q v`-a.e.
with `billiardFlowMap Q t` for **every** `t ∈ ℝ` simultaneously, which is **ergodic**!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate Topology Classical
open MeasureTheory Set Metric Filter

section OrbitAndComponentMeasure

variable {d : ℕ} {hd : 2 ≤ d}

/-- Closed reflection group `K = closure (Γ(Q)) ≤ O(ℝ^d)`. -/
noncomputable abbrev closedReflectionGroup (Q : BoundedPolytope d hd) :
    Subgroup (OrthGroup (EuclideanVec d)) :=
  (facetReflectionGroup Q).topologicalClosure

/-- Direction orbit `K · v ⊆ S^{d-1}` under a subgroup `K ≤ O(ℝ^d)`. -/
def directionOrbit (K : Subgroup (OrthGroup (EuclideanVec d)))
    (v : Metric.sphere (0 : EuclideanVec d) 1) : Set (Metric.sphere (0 : EuclideanVec d) 1) :=
  { w | ∃ g ∈ K, orthSphereMap g v = w }

/-- Normalized Haar probability measure on a closed subgroup `K ≤ O(ℝ^d)` (using `borel K`). -/
noncomputable def closedSubgroupHaar {K : Subgroup (OrthGroup (EuclideanVec d))}
    (hK : IsClosed (K : Set (OrthGroup (EuclideanVec d)))) :
    @Measure K (borel K) :=
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K hK
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  Measure.haarMeasure K₀

/-- `K`-invariant probability measure on the orbit `K · v ⊆ S^{d-1}`, defined as the pushforward
    of the normalized Haar probability measure on `K` under `g ↦ g · v`. -/
noncomputable def orbitProbMeasure (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    Measure (Metric.sphere (0 : EuclideanVec d) 1) :=
  let K := closedReflectionGroup Q
  letI : MeasurableSpace K := borel K
  Measure.map (fun g : K => orthSphereMap g.1 v)
    (closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure)

/-- Product probability measure `μ_v = Vol_d(Q)⁻¹ dx|_Q ⊗ σ_{K·v}` on `Q × K·v`. -/
noncomputable def componentMeasure (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1) : Measure (BilliardPhase d) :=
  (polytopeProbMeasure Q).prod (orbitProbMeasure Q v)

lemma isProbabilityMeasure_closedSubgroupHaar {K : Subgroup (OrthGroup (EuclideanVec d))}
    (hK : IsClosed (K : Set (OrthGroup (EuclideanVec d)))) :
    @IsProbabilityMeasure K (borel K) (closedSubgroupHaar hK) := by
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K hK
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨by simpa [closedSubgroupHaar, K₀] using Measure.haarMeasure_self (K₀ := K₀)⟩

lemma isProbabilityMeasure_orbitProbMeasure (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    IsProbabilityMeasure (orbitProbMeasure Q v) := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : IsProbabilityMeasure (closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure) :=
    isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  have hcont : Continuous (fun g : K => orthSphereMap g.1 v) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMk continuous_const)
  exact ⟨by
    unfold orbitProbMeasure
    rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma isProbabilityMeasure_componentMeasure (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    IsProbabilityMeasure (componentMeasure Q v) := by
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (orbitProbMeasure Q v) := isProbabilityMeasure_orbitProbMeasure Q v
  unfold componentMeasure
  infer_instance

/-- `orbitProbMeasure Q v` is supported on `directionOrbit (closedReflectionGroup Q) v`. -/
theorem orbitProbMeasure_compl_orbit_eq_zero (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    orbitProbMeasure Q v (directionOrbit (closedReflectionGroup Q) v)ᶜ = 0 := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  have hcont : Continuous (fun g : K => orthSphereMap g.1 v) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMk continuous_const)
  have hcomp_orb : IsCompact (directionOrbit K v) := by
    have heq : directionOrbit K v = (fun g : K => orthSphereMap g.1 v) '' Set.univ := by
      ext w; simp [directionOrbit]
    rw [heq]; exact isCompact_univ.image hcont
  rw [orbitProbMeasure, Measure.map_apply hcont.measurable hcomp_orb.isClosed.measurableSet.compl]
  have hemp : (fun g : K => orthSphereMap g.1 v) ⁻¹' (directionOrbit K v)ᶜ = ∅ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨g.1, g.2, rfl⟩
  rw [hemp, measure_empty]

/-- `orbitProbMeasure Q v` is invariant under every `g ∈ closedReflectionGroup Q`. -/
theorem measurePreserving_orthSphereMap_orbit (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1)
    (g : closedReflectionGroup Q) :
    MeasurePreserving (orthSphereMap g.1) (orbitProbMeasure Q v) (orbitProbMeasure Q v) := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  haveI : μK.IsMulLeftInvariant := by
    let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    exact Measure.isMulLeftInvariant_haarMeasure K₀
  have hcont_act : Continuous (fun k : K => orthSphereMap k.1 v) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMk continuous_const)
  refine ⟨(haar_continuous_orthSphereMap g.1).measurable, ?_⟩
  unfold orbitProbMeasure
  dsimp only
  rw [Measure.map_map (haar_continuous_orthSphereMap g.1).measurable hcont_act.measurable]
  have hcomp : (orthSphereMap g.1 ∘ fun k : K => orthSphereMap k.1 v) =
      (fun k : K => orthSphereMap k.1 v) ∘ (fun k : K => g * k) := by
    ext k; simp [orthSphereMap_mul]
  have hmul_meas : Measurable (fun k : K => g * k) :=
    (continuous_const.mul continuous_id).measurable
  rw [hcomp, ← Measure.map_map hcont_act.measurable hmul_meas]
  exact congrArg (Measure.map (fun k : K => orthSphereMap k.1 v))
    (MeasureTheory.map_mul_left_eq_self μK g)

/-- `orbitProbMeasure Q` depends only on the `K`-orbit of `v`:
    `orbitProbMeasure Q (g · v) = orbitProbMeasure Q v` for every `g ∈ K`. -/
theorem orbitProbMeasure_orthSphereMap (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1)
    (g : closedReflectionGroup Q) :
    orbitProbMeasure Q (orthSphereMap g.1 v) = orbitProbMeasure Q v := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  haveI : μK.IsMulLeftInvariant := by
    let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    exact Measure.isMulLeftInvariant_haarMeasure K₀
  haveI : IsFiniteMeasure μK := by
    letI := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
    infer_instance
  have hcont_act : Continuous (fun k : K => orthSphereMap k.1 v) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMk continuous_const)
  have hcomp : (fun k : K => orthSphereMap k.1 (orthSphereMap g.1 v)) =
      (fun k : K => orthSphereMap k.1 v) ∘ (fun k : K => k * g) := by
    ext k; simp [orthSphereMap_mul]
  have hmul_meas : Measurable (fun k : K => k * g) :=
    (continuous_id.mul continuous_const).measurable
  have hright_eq : Measure.map (fun k : K => k * g) μK = μK := by
    let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    let ν : Measure K := Measure.map (fun k : K => k * g) μK
    haveI : IsProbabilityMeasure μK :=
      isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
    haveI : IsFiniteMeasure ν := ⟨by
      simp only [ν, Measure.map_apply hmul_meas MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top μK Set.univ⟩
    haveI : ν.IsMulLeftInvariant := ⟨fun h => by
      have hL : Measurable (fun k : K => h * k) := (continuous_const.mul continuous_id).measurable
      simp only [ν, Measure.map_map hL hmul_meas]
      have hassoc : ((fun k : K => h * k) ∘ fun k : K => k * g) =
          (fun k : K => k * g) ∘ fun k : K => h * k := funext fun k => (mul_assoc h k g).symm
      rw [hassoc, ← Measure.map_map hmul_meas hL, MeasureTheory.map_mul_left_eq_self μK h]⟩
    haveI : SecondCountableTopology (EuclideanVec d →L[ℝ] EuclideanVec d)ˣ :=
      (Units.isInducing_embedProduct (M := EuclideanVec d →L[ℝ] EuclideanVec d)).secondCountableTopology
    haveI : SecondCountableTopology (OrthGroup (EuclideanVec d)) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    haveI : SecondCountableTopology K :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    have huniq := Measure.haarMeasure_unique ν K₀
    have hν1 : ν K₀ = 1 := by
      simp only [ν, K₀, TopologicalSpace.PositiveCompacts.coe_mk, TopologicalSpace.Compacts.coe_mk,
        Measure.map_apply hmul_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    rw [hν1, one_smul] at huniq
    exact huniq
  unfold orbitProbMeasure
  dsimp only
  rw [hcomp, ← Measure.map_map hcont_act.measurable hmul_meas]
  exact congrArg (Measure.map (fun k : K => orthSphereMap k.1 v)) hright_eq

/-- `componentMeasure Q v` is supported on `Q.carrier ×ˢ directionOrbit (closedReflectionGroup Q) v`. -/
theorem componentMeasure_compl_support_eq_zero (Q : BoundedPolytope d hd)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    componentMeasure Q v (Q.carrier ×ˢ directionOrbit (closedReflectionGroup Q) v)ᶜ = 0 := by
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (orbitProbMeasure Q v) := isProbabilityMeasure_orbitProbMeasure Q v
  have h1 : polytopeProbMeasure Q Q.carrierᶜ = 0 := by
    unfold polytopeProbMeasure
    rw [← restrict_carrier_eq_interior Q, smul_apply, smul_eq_mul,
      Measure.restrict_apply (isCompact_carrier_polytope Q).isClosed.measurableSet.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  have h2 : orbitProbMeasure Q v (directionOrbit (closedReflectionGroup Q) v)ᶜ = 0 :=
    orbitProbMeasure_compl_orbit_eq_zero Q v
  have hsub : (Q.carrier ×ˢ directionOrbit (closedReflectionGroup Q) v)ᶜ ⊆
      (Q.carrierᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (directionOrbit (closedReflectionGroup Q) v)ᶜ) := by
    rintro ⟨x, w⟩ hxw
    by_cases hx : x ∈ Q.carrier
    · right; exact ⟨trivial, fun hw => hxw ⟨hx, hw⟩⟩
    · left; exact ⟨hx, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · simp [componentMeasure, Measure.prod_prod, h1]
  · simp [componentMeasure, Measure.prod_prod, h2]

/-- Disintegration of `billiardMeasure Q` into `componentMeasure Q v` over `v ∈ S^{d-1}`:
    for every measurable set `E`, `∫⁻ v, componentMeasure Q v E dσ(v) = billiardMeasure Q E`. -/
theorem lintegral_componentMeasure (Q : BoundedPolytope d hd) {E : Set (BilliardPhase d)}
    (hE : MeasurableSet E) :
    ∫⁻ v, componentMeasure Q v E ∂(sphereProbMeasure d) = billiardMeasure Q E := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : IsProbabilityMeasure μK := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure (by omega)
  -- Express `componentMeasure Q v E = ∫⁻ g, ∫⁻ x, E.indicator 1 (x, g · v) d(polytopeProbMeasure Q) dμK(g)`.
  have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
  have hcomp_eval : ∀ v, componentMeasure Q v E =
      ∫⁻ g, (∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (x, orthSphereMap g.1 v) ∂(polytopeProbMeasure Q)) ∂μK := by
    intro v
    unfold componentMeasure orbitProbMeasure
    rw [Measure.prod_apply_symm hE]
    have hcont_v : Continuous (fun g : K => orthSphereMap g.1 v) :=
      hcont_act.comp (continuous_id.prodMk continuous_const)
    have hmeas_inner : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
        polytopeProbMeasure Q ((fun x : EuclideanVec d => (x, w)) ⁻¹' E)) :=
      measurable_measure_prodMk_right hE
    rw [lintegral_map hmeas_inner hcont_v.measurable]
    refine lintegral_congr fun g => ?_
    have hpre_m : MeasurableSet ((fun x : EuclideanVec d => (x, orthSphereMap g.1 v)) ⁻¹' E) :=
      hE.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hpre_m]
    rfl
  simp_rw [hcomp_eval]
  -- Swap `∫⁻ v dσ` and `∫⁻ g dμK` by Tonelli!
  have hjoint_meas : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × K =>
      ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (x, orthSphereMap p.2.1 p.1) ∂(polytopeProbMeasure Q)) := by
    have hmeas_ind : Measurable (fun q : (Metric.sphere (0 : EuclideanVec d) 1 × K) × EuclideanVec d =>
        E.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, orthSphereMap q.1.2.1 q.1.1)) :=
      (measurable_const.indicator hE).comp
        (measurable_snd.prodMk (hcont_act.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))
    exact Measurable.lintegral_prod_right' hmeas_ind
  rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
  -- For each `g : K`, `v ↦ g · v` preserves `sphereProbMeasure d`, so the `v`-integral is `billiardMeasure Q E`!
  have hinner : ∀ g : K,
      ∫⁻ v, (∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (x, orthSphereMap g.1 v) ∂(polytopeProbMeasure Q))
        ∂(sphereProbMeasure d) = billiardMeasure Q E := by
    intro g
    have hmp := measurePreserving_orthSphereMap g.1
    have hmeas_f : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
        ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (x, w) ∂(polytopeProbMeasure Q)) := by
      have h1 : Measurable (fun q : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
          E.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, q.1)) :=
        (measurable_const.indicator hE).comp (measurable_snd.prodMk measurable_fst)
      exact Measurable.lintegral_prod_right' h1
    have hch := lintegral_map (μ := sphereProbMeasure d) hmeas_f (haar_continuous_orthSphereMap g.1).measurable
    rw [hmp.map_eq] at hch
    rw [← hch, billiardMeasure_eq_prod, Measure.prod_apply_symm hE]
    refine lintegral_congr fun w => ?_
    have hpre_m : MeasurableSet ((fun x : EuclideanVec d => (x, w)) ⁻¹' E) :=
      hE.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hpre_m]
    rfl
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- Measurability of `v ↦ componentMeasure Q v E` for every measurable set `E`. -/
lemma measurable_componentMeasure_apply (Q : BoundedPolytope d hd) {E : Set (BilliardPhase d)}
    (hE : MeasurableSet E) :
    Measurable (fun v : Metric.sphere (0 : EuclideanVec d) 1 => componentMeasure Q v E) := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K :=
    compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : IsProbabilityMeasure μK :=
    isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
  have heq : (fun v => componentMeasure Q v E) = fun v =>
      ∫⁻ g, (∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (x, orthSphereMap g.1 v) ∂(polytopeProbMeasure Q)) ∂μK := by
    ext v
    letI : IsProbabilityMeasure (orbitProbMeasure Q v) := isProbabilityMeasure_orbitProbMeasure Q v
    unfold componentMeasure orbitProbMeasure
    rw [Measure.prod_apply_symm hE]
    have hcont_v : Continuous (fun g : K => orthSphereMap g.1 v) :=
      hcont_act.comp (continuous_id.prodMk continuous_const)
    rw [lintegral_map (measurable_measure_prodMk_right hE) hcont_v.measurable]
    refine lintegral_congr fun g => ?_
    have hpre_m : MeasurableSet ((fun x : EuclideanVec d => (x, orthSphereMap g.1 v)) ⁻¹' E) :=
      hE.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hpre_m]
    rfl
  rw [heq]
  have hjoint : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × K =>
      ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (x, orthSphereMap p.2.1 p.1) ∂(polytopeProbMeasure Q)) := by
    have h1 : Measurable (fun q : (Metric.sphere (0 : EuclideanVec d) 1 × K) × EuclideanVec d =>
        E.indicator (fun _ => (1 : ℝ≥0∞)) (q.2, orthSphereMap q.1.2.1 q.1.1)) :=
      (measurable_const.indicator hE).comp
        (measurable_snd.prodMk (hcont_act.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))
    exact Measurable.lintegral_prod_right' h1
  exact Measurable.lintegral_prod_right' hjoint

/-- Disintegration for bounded integrable real functions:
    `∫ v, (∫ z, f z d(componentMeasure Q v)) dσ(v) = ∫ z, f z d(billiardMeasure Q)`. -/
theorem integral_componentMeasure (Q : BoundedPolytope d hd) {f : BilliardPhase d → ℝ}
    (hf_meas : Measurable f) (C : ℝ) (hf_bdd : ∀ z, |f z| ≤ C) :
    ∫ v, (∫ z, f z ∂(componentMeasure Q v)) ∂(sphereProbMeasure d) =
      ∫ z, f z ∂(billiardMeasure Q) := by
  let K := closedReflectionGroup Q
  letI : CompactSpace K := compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : IsProbabilityMeasure μK := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure (by omega)
  have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
    continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
  have hcomp_eval : ∀ v, ∫ z, f z ∂(componentMeasure Q v) =
      ∫ g, (∫ x, f (x, orthSphereMap g.1 v) ∂(polytopeProbMeasure Q)) ∂μK := by
    intro v
    unfold componentMeasure orbitProbMeasure
    have hcont_v : Continuous (fun g : K => orthSphereMap g.1 v) :=
      hcont_act.comp (continuous_id.prodMk continuous_const)
    have hf_int_v : Integrable f ((polytopeProbMeasure Q).prod (Measure.map (fun g : K => orthSphereMap g.1 v) μK)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable C
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hf_bdd z)
    rw [integral_prod_symm f hf_int_v]
    have hmeas_w : AEStronglyMeasurable (fun w => ∫ x, f (x, w) ∂(polytopeProbMeasure Q))
        (Measure.map (fun g : K => orthSphereMap g.1 v) μK) :=
      (hf_int_v.integral_prod_right).aestronglyMeasurable
    rw [integral_map hcont_v.measurable.aemeasurable hmeas_w]
  simp_rw [hcomp_eval]
  -- Swap `∫ v dσ` and `∫ g dμK` by Fubini!
  let F : Metric.sphere (0 : EuclideanVec d) 1 × K → ℝ := fun p =>
    ∫ x, f (x, orthSphereMap p.2.1 p.1) ∂(polytopeProbMeasure Q)
  have hF_int : Integrable F ((sphereProbMeasure d).prod μK) := by
    have hF_meas : StronglyMeasurable F := by
      have hmeas_q : StronglyMeasurable (fun q : (Metric.sphere (0 : EuclideanVec d) 1 × K) × EuclideanVec d =>
          f (q.2, orthSphereMap q.1.2.1 q.1.1)) :=
        (hf_meas.comp (measurable_snd.prodMk (hcont_act.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))).stronglyMeasurable
      exact hmeas_q.integral_prod_right
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C (Eventually.of_forall fun p => ?_)
    have hle := norm_integral_le_of_norm_le_const (μ := polytopeProbMeasure Q)
      (f := fun x => f (x, orthSphereMap p.2.1 p.1)) (C := C)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hf_bdd _)
    simpa using hle
  rw [show (∫ v, (∫ g, F (v, g) ∂μK) ∂(sphereProbMeasure d)) =
        ∫ g, (∫ v, F (v, g) ∂(sphereProbMeasure d)) ∂μK from
      (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)]
  have hinner : ∀ g : K, ∫ v, F (v, g) ∂(sphereProbMeasure d) = ∫ z, f z ∂(billiardMeasure Q) := by
    intro g
    have hmp := measurePreserving_orthSphereMap g.1
    have hf_int_Q : Integrable f (billiardMeasure Q) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable C
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hf_bdd z)
    have hmeas_w : AEStronglyMeasurable (fun w => ∫ x, f (x, w) ∂(polytopeProbMeasure Q))
        (sphereProbMeasure d) :=
      (hf_int_Q.integral_prod_right).aestronglyMeasurable
    have hch := integral_map (haar_continuous_orthSphereMap g.1).measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hmeas_w)
    rw [hmp.map_eq] at hch
    rw [show (∫ v, F (v, g) ∂(sphereProbMeasure d)) =
          ∫ w, (∫ x, f (x, w) ∂(polytopeProbMeasure Q)) ∂(sphereProbMeasure d) from hch.symm,
      ← integral_prod_symm f (billiardMeasure_eq_prod Q ▸ hf_int_Q), ← billiardMeasure_eq_prod Q]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

end OrbitAndComponentMeasure

/-! ## Corollary 5.6: Ergodic Components of Polyhedral Billiards -/

section Corollary56

variable {d : ℕ} {hd : 2 ≤ d}

/-- Every regular billiard trajectory stays in the `K`-orbit of its initial velocity. -/
lemma BilliardFlightChain.dir_mem_orbit (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) (t : ℝ) :
    (c.eval Q t).2 ∈ directionOrbit (closedReflectionGroup Q) z.2 := by
  have hall : ∀ k : ℤ, ∃ γ ∈ facetReflectionGroup Q, c.dir k = orthSphereMap γ z.2 := by
    intro k
    have hstep_fwd : ∀ m : ℤ,
        (∃ γ ∈ facetReflectionGroup Q, c.dir m = orthSphereMap γ z.2) →
        ∃ γ ∈ facetReflectionGroup Q, c.dir (m + 1) = orthSphereMap γ z.2 := by
      rintro m ⟨γ, hγ, hm⟩
      have hfac : IsAmbientFacetNormal Q (c.normal (m + 1)) := by
        obtain ⟨hn, hfr, hoff, r, hr, hball⟩ := c.on_facet (m + 1)
        exact ⟨hn, c.offset (m + 1), c.point (m + 1), r, hr, hfr, hoff, hball⟩
      have hrefl : reflOrth (c.normal (m + 1)) hfac.1 ∈ facetReflectionGroup Q :=
        Subgroup.subset_closure ⟨c.normal (m + 1), hfac, rfl⟩
      refine ⟨reflOrth (c.normal (m + 1)) hfac.1 * γ, Subgroup.mul_mem _ hrefl hγ, ?_⟩
      apply Subtype.ext
      rw [c.specular (m + 1), show m + 1 - 1 = m by ring, hm]; rfl
    have hstep_bwd : ∀ m : ℤ,
        (∃ γ ∈ facetReflectionGroup Q, c.dir m = orthSphereMap γ z.2) →
        ∃ γ ∈ facetReflectionGroup Q, c.dir (m - 1) = orthSphereMap γ z.2 := by
      rintro m ⟨γ, hγ, hm⟩
      have hfac : IsAmbientFacetNormal Q (c.normal m) := by
        obtain ⟨hn, hfr, hoff, r, hr, hball⟩ := c.on_facet m
        exact ⟨hn, c.offset m, c.point m, r, hr, hfr, hoff, hball⟩
      have hrefl : reflOrth (c.normal m) hfac.1 ∈ facetReflectionGroup Q :=
        Subgroup.subset_closure ⟨c.normal m, hfac, rfl⟩
      refine ⟨reflOrth (c.normal m) hfac.1 * γ, Subgroup.mul_mem _ hrefl hγ, ?_⟩
      apply Subtype.ext
      have h1 := congrArg (orthApply (reflOrth (c.normal m) hfac.1)) (c.specular m)
      rw [← haar_orthApply_mul, double_reflOrth_mul_self, haar_orthApply_one] at h1
      rw [← h1, hm]; rfl
    induction k using Int.induction_on with
    | zero => exact ⟨1, Subgroup.one_mem _, by rw [orthSphereMap_one, c.start_dir]⟩
    | succ n ih => exact hstep_fwd n ih
    | pred n ih => exact hstep_bwd (-n) ih
  obtain ⟨k, hlo, hhi⟩ := (c.existsUnique_interval Q t).exists
  rw [c.eval_eq_of_interval Q hlo hhi]
  obtain ⟨γ, hγ, hdir⟩ := hall k
  exact ⟨γ, Subgroup.le_topologicalClosure _ hγ, hdir.symm⟩

/-- Dyadic strictly-right rational approximation `q_n(t) := (⌊2^n t⌋ + 1) / 2^n > t` converging to `t` from the right. -/
private noncomputable def rightRatApprox (t : ℝ) (n : ℕ) : ℚ :=
  ((Int.floor (t * (2 ^ n : ℝ)) + 1 : ℤ) : ℚ) / (2 ^ n : ℚ)

private lemma rightRatApprox_gt (t : ℝ) (n : ℕ) : t < (rightRatApprox t n : ℝ) := by
  simp only [rightRatApprox, Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat, Int.cast_add, Int.cast_one]
  have h2 : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [lt_div_iff₀ h2]
  exact Int.lt_floor_add_one (t * (2 ^ n : ℝ))

private lemma tendsto_rightRatApprox (t : ℝ) :
    Tendsto (fun n : ℕ => (rightRatApprox t n : ℝ)) atTop (𝓝[≥] t) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n => (rightRatApprox_gt t n).le⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hgt := rightRatApprox_gt t n
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
  have hle : (rightRatApprox t n : ℝ) - t ≤ 1 / (2 ^ n : ℝ) := by
    simp only [rightRatApprox, Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_one,
      Rat.cast_pow, Rat.cast_ofNat, Int.cast_add, Int.cast_one]
    have h2 : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hfl : (Int.floor (t * (2 ^ n : ℝ)) : ℝ) ≤ t * (2 ^ n : ℝ) := Int.floor_le _
    rw [sub_le_iff_le_add, div_le_iff₀ h2]
    have : (1 / (2 ^ n : ℝ) + t) * (2 ^ n : ℝ) = 1 + t * (2 ^ n : ℝ) := by field_simp [h2.ne']
    linarith
  have hpow : (1 / (2 ^ n : ℝ)) ≤ (1 / 2 : ℝ) ^ N := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  linarith

/-- Two Borel probability measures on `BilliardPhase d` that are supported on `Q.carrier ×ˢ Set.univ`
    and agree on all bounded continuous functions on `BilliardPhase d` are equal. -/
private lemma measure_eq_of_integral_eq_continuous (Q : BoundedPolytope d hd)
    {μ₁ μ₂ : Measure (BilliardPhase d)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : ∀ φ : BoundedContinuousFunction (BilliardPhase d) ℝ, ∫ z, φ z ∂μ₁ = ∫ z, φ z ∂μ₂) :
    μ₁ = μ₂ :=
  MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure h1

/-- **Corollary 5.6 (Ergodic components of the polyhedral billiard flow).**
    For any bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with connected interior, let
    `K := (facetReflectionGroup Q).topologicalClosure ≤ O(d)`.
    For `σ`-almost every `v ∈ S^{d-1}`, the product probability measure `componentMeasure Q v`
    on `Q × K·v` (product of normalized volume on `Q` and the `K`-invariant probability measure
    on `K·v`) admits a Borel-measurable `MeasurePreservingFlow` `Φ_v` agreeing
    `componentMeasure Q v`-a.e. with `billiardFlowMap Q t` for **every** `t ∈ ℝ`, such that:
    1. `componentMeasure Q v (Q.carrier ×ˢ directionOrbit K v)ᶜ = 0`;
    2. `Φ_v.IsErgodic`. -/
theorem corollary_5_6_ergodic_components (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (sphereProbMeasure d) :=
      isProbabilityMeasure_sphereProbMeasure (by omega)
    ∀ᵐ v ∂(sphereProbMeasure d),
      letI : IsProbabilityMeasure (componentMeasure Q v) :=
        isProbabilityMeasure_componentMeasure Q v
      componentMeasure Q v (Q.carrier ×ˢ directionOrbit (closedReflectionGroup Q) v)ᶜ = 0 ∧
      ∃ Φ_v : MeasurePreservingFlow (BilliardPhase d) (componentMeasure Q v),
        (∀ t : ℝ, Φ_v.flow t =ᵐ[componentMeasure Q v] billiardFlowMap Q t) ∧
        Φ_v.IsErgodic := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure (by omega)
  let K := closedReflectionGroup Q
  letI : CompactSpace K :=
    compactSpace_closedSubgroup_orthGroup K (facetReflectionGroup Q).isClosed_topologicalClosure
  letI : CompactSpace Q.carrier := isCompact_iff_compactSpace.mp (isCompact_carrier_polytope Q)
  obtain ⟨Φ_Q, hstrong, hagree, hno_nz, hE0⟩ := exists_strong_billiard_flow Q
  have hshift := billiardFlowMap_ae_shift_nat Q Φ_Q hagree
  -- Define the full-`billiardMeasure Q` set `Ω_rat` where `z` has a flight chain and `Φ_Q.flow q z = billiardFlowMap Q q z` for all `q : ℚ`.
  have hΩ_ae : ∀ᵐ z ∂(billiardMeasure Q),
      Nonempty (BilliardFlightChain Q z) ∧
      ∀ q : ℚ, Φ_Q.flow (q : ℝ) z = billiardFlowMap Q (q : ℝ) z := by
    filter_upwards [billiard_flights_ae Q, ae_all_iff.mpr fun q : ℚ => hagree (q : ℝ)] with z h1 h2
    exact ⟨h1, h2⟩
  -- Pick a measurable superset `N_rat` of `Ω_ratᶜ` with `billiardMeasure Q N_rat = 0`.
  obtain ⟨N_rat, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hΩ_ae)
  have hN_comp_ae : ∀ᵐ v ∂(sphereProbMeasure d), componentMeasure Q v N_rat = 0 := by
    have hlint : ∫⁻ v, componentMeasure Q v N_rat ∂(sphereProbMeasure d) = 0 := by
      rw [lintegral_componentMeasure Q hN_meas, hN_null]
    exact (lintegral_eq_zero_iff (measurable_componentMeasure_apply Q hN_meas)).mp hlint
  -- Define the Borel-measurable right-limit flow `Φ_lim t z` from `Φ_Q` at rationals `rightRatApprox t n ↓ t`!
  haveI : Nonempty (BilliardPhase d) :=
    ⟨(0, ⟨stdBasisVec ⟨0, by omega⟩, by simp [stdBasisVec]⟩)⟩
  let Φ_lim : ℝ → BilliardPhase d → BilliardPhase d := fun t z =>
    if t = 0 then z
    else if z ∈ N_rat then z
    else limUnder atTop (fun n : ℕ => Φ_Q.flow (rightRatApprox t n : ℝ) z)
  have hΦ_lim_meas : ∀ t : ℝ, Measurable (Φ_lim t) := fun t => by
    dsimp only [Φ_lim]
    split_ifs with ht0
    · exact measurable_id
    · let fseq : ℕ → BilliardPhase d → BilliardPhase d := fun n z =>
        if z ∈ N_rat then z else Φ_Q.flow (rightRatApprox t n : ℝ) z
      have hfseq_meas : ∀ n, Measurable (fseq n) := fun n =>
        Measurable.ite hN_meas measurable_id (Φ_Q.measurable_flow (rightRatApprox t n : ℝ))
      refine measurable_of_tendsto_metrizable hfseq_meas (tendsto_pi_nhds.mpr fun z => ?_)
      by_cases hz : z ∈ N_rat
      · simp [fseq, hz]
      · simp only [fseq, hz, ↓reduceIte]
        have hnot : ¬ (¬ (Nonempty (BilliardFlightChain Q z) ∧
            ∀ q : ℚ, Φ_Q.flow (q : ℝ) z = billiardFlowMap Q (q : ℝ) z)) :=
          fun h => hz (hN_sub h)
        push Not at hnot
        rcases hnot with ⟨⟨c⟩, hzq⟩
        have hseq_eq : (fun n : ℕ => Φ_Q.flow (rightRatApprox t n : ℝ) z) =
            fun n : ℕ => c.eval Q (rightRatApprox t n : ℝ) :=
          funext fun n => by rw [hzq (rightRatApprox t n), billiardFlowMap_eq_eval Q c]
        have htend : Tendsto (fun n : ℕ => Φ_Q.flow (rightRatApprox t n : ℝ) z) atTop (𝓝 (c.eval Q t)) := by
          rw [hseq_eq]
          exact (c.rightContinuous_eval Q t).comp (tendsto_rightRatApprox t)
        rw [htend.limUnder_eq]
        exact htend
  -- Step 1: Countable dense family `D` of `C(Q.carrier × S^{d-1}, ℝ)`!
  let CompSpace := Q.carrier × Metric.sphere (0 : EuclideanVec d) 1
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(CompSpace, ℝ)
  let extFn : C(CompSpace, ℝ) → BilliardPhase d → ℝ := fun ψ z =>
    if h : z.1 ∈ Q.carrier then ψ (⟨z.1, h⟩, z.2) else 0
  have hext_meas : ∀ ψ : C(CompSpace, ℝ), Measurable (extFn ψ) := fun ψ => by
    have hcl : IsClosed (Q.carrier ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
      (isCompact_carrier_polytope Q).isClosed.prod isClosed_univ
    refine measurable_of_isOpen fun U hU => ?_
    let S_dom : Set (BilliardPhase d) := Q.carrier ×ˢ Set.univ
    let proj : S_dom → CompSpace := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
    have hproj_cont : Continuous proj :=
      ((continuous_fst.comp continuous_subtypeVal).subtype_mk fun p => p.2.1).prodMk
        (continuous_snd.comp continuous_subtypeVal)
    have hpre : extFn ψ ⁻¹' U =
        (Subtype.val '' ((ψ ∘ proj) ⁻¹' U)) ∪ (S_domᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
      ext z
      by_cases hz : z.1 ∈ Q.carrier
      · have hmem : z ∈ S_dom := ⟨hz, trivial⟩
        simp only [Set.mem_preimage, extFn, hz, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Set.mem_inter_iff, Set.mem_compl_iff, hmem, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => ⟨⟨z, hmem⟩, h, rfl⟩, fun ⟨⟨z', _⟩, h, heq⟩ => heq ▸ h⟩
      · have hmem : z ∉ S_dom := fun h => hz h.1
        simp only [Set.mem_preimage, extFn, hz, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Set.mem_inter_iff, Set.mem_compl_iff, hmem, not_false_eq_true, true_and]
        constructor
        · intro h; right; simp [h]
        · rintro (⟨⟨z', hz'⟩, _, rfl⟩ | h)
          · exact absurd hz' hmem
          · split_ifs at h with h0; exact h0; exact absurd h (Set.notMem_empty _)
    rw [hpre]
    refine MeasurableSet.union ?_ (hcl.measurableSet.compl.inter (by split_ifs <;> simp))
    exact (MeasurableEmbedding.subtypeVal hcl.measurableSet).measurableSet_image.mpr
      (hU.preimage (ψ.continuous.comp hproj_cont)).measurableSet
  have hext_bdd : ∀ (ψ : C(CompSpace, ℝ)) (z : BilliardPhase d), |extFn ψ z| ≤ ‖ψ‖ := fun ψ z => by
    dsimp only [extFn]
    split_ifs with h
    · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ (⟨z.1, h⟩, z.2)
    · simpa using norm_nonneg ψ
  -- Step 2: For every `ψ ∈ C(CompSpace, ℝ)` and every `q : ℚ`,
  -- `∫ z, extFn ψ (billiardFlowMap Q q z) d(componentMeasure Q v) = ∫ z, extFn ψ z d(componentMeasure Q v)` for `σ`-a.e. `v`!
  have hinv_single : ∀ (ψ : C(CompSpace, ℝ)) (q : ℚ),
      ∀ᵐ v ∂(sphereProbMeasure d),
        ∫ z, extFn ψ (Φ_Q.flow (q : ℝ) z) ∂(componentMeasure Q v) =
          ∫ z, extFn ψ z ∂(componentMeasure Q v) := by
    intro ψ q
    let a : Metric.sphere (0 : EuclideanVec d) 1 → ℝ := fun v =>
      ∫ z, extFn ψ (Φ_Q.flow (q : ℝ) z) ∂(componentMeasure Q v)
    let b : Metric.sphere (0 : EuclideanVec d) 1 → ℝ := fun v =>
      ∫ z, extFn ψ z ∂(componentMeasure Q v)
    -- Show `a` and `b` are `K`-invariant, bounded, measurable, and have the same integral against every `K`-invariant bounded function `η`!
    -- Even simpler: take `η(v) := a v - b v` itself! It is `K`-invariant and bounded, so `∫ (a v - b v)^2 dσ(v) = ∫ η(v) * (a v - b v) dσ(v) = 0`!
    have hK_inv_a : ∀ g : K, ∀ v, a (orthSphereMap g.1 v) = a v := fun g v => by
      simp only [a, componentMeasure, orbitProbMeasure_orthSphereMap Q v g]
    have hK_inv_b : ∀ g : K, ∀ v, b (orthSphereMap g.1 v) = b v := fun g v => by
      simp only [b, componentMeasure, orbitProbMeasure_orthSphereMap Q v g]
    have ha_meas : Measurable a := by
      letI : MeasurableSpace K := borel K
      letI : BorelSpace K := ⟨rfl⟩
      let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      letI : IsProbabilityMeasure μK := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
        continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
      have heq : a = fun v => ∫ g, (∫ x, extFn ψ (Φ_Q.flow (q : ℝ) (x, orthSphereMap g.1 v)) ∂(polytopeProbMeasure Q)) ∂μK := by
        ext v
        dsimp only [a, componentMeasure, orbitProbMeasure]
        have hcont_v : Continuous (fun g : K => orthSphereMap g.1 v) :=
          hcont_act.comp (continuous_id.prodMk continuous_const)
        have hint : Integrable (fun z => extFn ψ (Φ_Q.flow (q : ℝ) z))
            ((polytopeProbMeasure Q).prod (Measure.map (fun g : K => orthSphereMap g.1 v) μK)) :=
          Integrable.of_bound ((hext_meas ψ).comp (Φ_Q.measurable_flow (q : ℝ))).aestronglyMeasurable ‖ψ‖
            (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
        rw [integral_prod_symm _ hint]
        exact integral_map hcont_v.measurable.aemeasurable hint.integral_prod_right.aestronglyMeasurable
      rw [heq]
      have hm1 : StronglyMeasurable (fun q' : (Metric.sphere (0 : EuclideanVec d) 1 × K) × EuclideanVec d =>
          extFn ψ (Φ_Q.flow (q : ℝ) (q'.2, orthSphereMap q'.1.2.1 q'.1.1))) :=
        ((hext_meas ψ).comp ((Φ_Q.measurable_flow (q : ℝ)).comp
          (measurable_snd.prodMk (hcont_act.measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))))).stronglyMeasurable
      exact hm1.integral_prod_right.integral_prod_right.measurable
    have hb_meas : Measurable b := by
      letI : MeasurableSpace K := borel K
      letI : BorelSpace K := ⟨rfl⟩
      let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      letI : IsProbabilityMeasure μK := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
        continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
      have heq : b = fun v => ∫ g, (∫ x, extFn ψ (x, orthSphereMap g.1 v) ∂(polytopeProbMeasure Q)) ∂μK := by
        ext v
        dsimp only [b, componentMeasure, orbitProbMeasure]
        have hcont_v : Continuous (fun g : K => orthSphereMap g.1 v) :=
          hcont_act.comp (continuous_id.prodMk continuous_const)
        have hint : Integrable (extFn ψ)
            ((polytopeProbMeasure Q).prod (Measure.map (fun g : K => orthSphereMap g.1 v) μK)) :=
          Integrable.of_bound (hext_meas ψ).aestronglyMeasurable ‖ψ‖
            (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
        rw [integral_prod_symm _ hint]
        exact integral_map hcont_v.measurable.aemeasurable hint.integral_prod_right.aestronglyMeasurable
      rw [heq]
      have hm1 : StronglyMeasurable (fun q' : (Metric.sphere (0 : EuclideanVec d) 1 × K) × EuclideanVec d =>
          extFn ψ (q'.2, orthSphereMap q'.1.2.1 q'.1.1)) :=
        ((hext_meas ψ).comp (measurable_snd.prodMk (hcont_act.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))).stronglyMeasurable
      exact hm1.integral_prod_right.integral_prod_right.measurable
    have ha_bdd : ∀ v, |a v| ≤ ‖ψ‖ := fun v => by
      letI := isProbabilityMeasure_componentMeasure Q v
      have hle := norm_integral_le_of_norm_le_const (μ := componentMeasure Q v)
        (f := fun z => extFn ψ (Φ_Q.flow (q : ℝ) z)) (C := ‖ψ‖)
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
      simpa [Real.norm_eq_abs] using hle
    have hb_bdd : ∀ v, |b v| ≤ ‖ψ‖ := fun v => by
      letI := isProbabilityMeasure_componentMeasure Q v
      have hle := norm_integral_le_of_norm_le_const (μ := componentMeasure Q v)
        (f := extFn ψ) (C := ‖ψ‖)
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
      simpa [Real.norm_eq_abs] using hle
    let η : Metric.sphere (0 : EuclideanVec d) 1 → ℝ := fun v => a v - b v
    have hη_meas : Measurable η := ha_meas.sub hb_meas
    have hη_bdd : ∀ v, |η v| ≤ 2 * ‖ψ‖ := fun v => by
      calc |a v - b v| ≤ |a v| + |b v| := abs_sub _ _
        _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (ha_bdd v) (hb_bdd v)
        _ = 2 * ‖ψ‖ := by ring
    have hη_K : ∀ g : K, ∀ v, η (orthSphereMap g.1 v) = η v := fun g v => by
      simp only [η, hK_inv_a g v, hK_inv_b g v]
    -- Show `∫ v, η v * a v dσ(v) = ∫ v, η v * b v dσ(v)` via disintegration + `Φ_Q.measurePreserving q`!
    have hpull_a : ∀ v, η v * a v = ∫ z, η z.2 * extFn ψ (Φ_Q.flow (q : ℝ) z) ∂(componentMeasure Q v) := by
      intro v
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have hsupp : ∀ᵐ z ∂(componentMeasure Q v), z.2 ∈ directionOrbit K v := by
        have h1 := componentMeasure_compl_support_eq_zero Q v
        have h2 : ∀ᵐ z ∂(componentMeasure Q v), z ∈ Q.carrier ×ˢ directionOrbit K v :=
          ae_iff.mpr h1
        exact h2.mono fun z hz => hz.2
      filter_upwards [hsupp] with z ⟨g, hg, hgv⟩
      rw [← hgv, hη_K ⟨g, hg⟩ v]
    have hpull_b : ∀ v, η v * b v = ∫ z, η z.2 * extFn ψ z ∂(componentMeasure Q v) := by
      intro v
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have hsupp : ∀ᵐ z ∂(componentMeasure Q v), z.2 ∈ directionOrbit K v := by
        have h1 := componentMeasure_compl_support_eq_zero Q v
        have h2 : ∀ᵐ z ∂(componentMeasure Q v), z ∈ Q.carrier ×ˢ directionOrbit K v :=
          ae_iff.mpr h1
        exact h2.mono fun z hz => hz.2
      filter_upwards [hsupp] with z ⟨g, hg, hgv⟩
      rw [← hgv, hη_K ⟨g, hg⟩ v]
    have hint_eq : ∫ v, η v * a v ∂(sphereProbMeasure d) = ∫ v, η v * b v ∂(sphereProbMeasure d) := by
      simp_rw [hpull_a, hpull_b]
      rw [integral_componentMeasure Q (f := fun z => η z.2 * extFn ψ (Φ_Q.flow (q : ℝ) z))
            ((hη_meas.comp measurable_snd).mul
              ((hext_meas ψ).comp (Φ_Q.measurable_flow (q : ℝ)))) (2 * ‖ψ‖ * ‖ψ‖) (fun z => by
            rw [abs_mul]; exact mul_le_mul (hη_bdd _) (hext_bdd ψ _) (abs_nonneg _) (by positivity)),
          integral_componentMeasure Q (f := fun z => η z.2 * extFn ψ z)
            ((hη_meas.comp measurable_snd).mul (hext_meas ψ))
            (2 * ‖ψ‖ * ‖ψ‖) (fun z => by
            rw [abs_mul]; exact mul_le_mul (hη_bdd _) (hext_bdd ψ _) (abs_nonneg _) (by positivity))]
      -- On `billiardMeasure Q`-a.e. `z`, `η (Φ_Q.flow q z).2 = η z.2` (by `BilliardFlightChain.dir_mem_orbit` + `hagree q`)!
      have hη_flow : ∀ᵐ z ∂(billiardMeasure Q), η (Φ_Q.flow (q : ℝ) z).2 = η z.2 := by
        filter_upwards [billiard_flights_ae Q, hagree (q : ℝ)] with z ⟨c⟩ hzq
        rw [hzq, billiardFlowMap_eq_eval Q c (q : ℝ)]
        obtain ⟨g, hg, hgv⟩ := c.dir_mem_orbit Q (q : ℝ)
        rw [← hgv, hη_K ⟨g, hg⟩ z.2]
      have hcongr : ∫ z, η z.2 * extFn ψ (Φ_Q.flow (q : ℝ) z) ∂(billiardMeasure Q) =
          ∫ z, η (Φ_Q.flow (q : ℝ) z).2 * extFn ψ (Φ_Q.flow (q : ℝ) z) ∂(billiardMeasure Q) := by
        refine integral_congr_ae ?_
        filter_upwards [hη_flow] with z hz; rw [hz]
      rw [hcongr]
      have hmp := Φ_Q.measurePreserving (q : ℝ)
      have hmeas_g : AEStronglyMeasurable (fun z : BilliardPhase d => η z.2 * extFn ψ z) (billiardMeasure Q) :=
        ((hη_meas.comp measurable_snd).mul (hext_meas ψ)).aestronglyMeasurable
      have hch := integral_map (Φ_Q.measurable_flow (q : ℝ)).aemeasurable (hmp.map_eq.symm ▸ hmeas_g)
      rw [hmp.map_eq] at hch
      exact hch.symm
    have hsq0 : ∫ v, η v * η v ∂(sphereProbMeasure d) = 0 := by
      have hsub : (fun v => η v * η v) = fun v => η v * a v - η v * b v := by
        ext v; simp only [η]; ring
      have ha_int : Integrable (fun v => η v * a v) (sphereProbMeasure d) :=
        Integrable.of_bound (hη_meas.mul ha_meas).aestronglyMeasurable (2 * ‖ψ‖ * ‖ψ‖)
          (Eventually.of_forall fun v => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hη_bdd v) (ha_bdd v) (abs_nonneg _) (by positivity))
      have hb_int : Integrable (fun v => η v * b v) (sphereProbMeasure d) :=
        Integrable.of_bound (hη_meas.mul hb_meas).aestronglyMeasurable (2 * ‖ψ‖ * ‖ψ‖)
          (Eventually.of_forall fun v => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hη_bdd v) (hb_bdd v) (abs_nonneg _) (by positivity))
      rw [hsub, integral_sub ha_int hb_int, hint_eq, sub_self]
    have hη_sq_int : Integrable (fun v => η v * η v) (sphereProbMeasure d) :=
      Integrable.of_bound (hη_meas.mul hη_meas).aestronglyMeasurable ((2 * ‖ψ‖) * (2 * ‖ψ‖))
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hη_bdd v) (hη_bdd v) (abs_nonneg _) (by positivity))
    have hη0 : (fun v => η v * η v) =ᵐ[sphereProbMeasure d] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun v => mul_self_nonneg (η v)) hη_sq_int).mp hsq0
    filter_upwards [hη0] with v hv
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hv)
  -- Step 3: For every `ψ ∈ D`, prove continuous-time Birkhoff on `(Q × S^{d-1}, billiardMeasure Q)`
  -- converges a.e. to `g_ψ(z) := ∫ w, extFn ψ w d(componentMeasure Q z.2)`!
  have hbirk_single : ∀ ψ : C(CompSpace, ℝ),
      ∀ᵐ z ∂(billiardMeasure Q),
        Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, extFn ψ (billiardFlowMap Q t z))
          atTop (𝓝 (∫ w, extFn ψ w ∂(componentMeasure Q z.2))) := by
    intro ψ
    let F : BilliardPhase d → ℝ := extFn ψ
    let g : BilliardPhase d → ℝ := fun z => ∫ w, extFn ψ w ∂(componentMeasure Q z.2)
    let γ : ℝ → BilliardPhase d → ℝ := fun t z => extFn ψ (billiardFlowMap Q t z)
    have hg_K : ∀ (k : K) (v : Metric.sphere (0 : EuclideanVec d) 1),
        (∫ w, extFn ψ w ∂(componentMeasure Q (orthSphereMap k.1 v))) =
          ∫ w, extFn ψ w ∂(componentMeasure Q v) := fun k v => by
      simp only [componentMeasure, orbitProbMeasure_orthSphereMap Q v k]
    have hg_meas : Measurable g := by
      letI : MeasurableSpace K := borel K
      letI : BorelSpace K := ⟨rfl⟩
      let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      letI : IsProbabilityMeasure μK := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
        continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
      have hbase_meas : Measurable (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
          ∫ w, extFn ψ w ∂(componentMeasure Q v)) := by
        have heq : (fun v => ∫ w, extFn ψ w ∂(componentMeasure Q v)) =
            fun v => ∫ k, (∫ x, extFn ψ (x, orthSphereMap k.1 v) ∂(polytopeProbMeasure Q)) ∂μK := by
          ext v
          unfold componentMeasure orbitProbMeasure
          have hcont_v : Continuous (fun k : K => orthSphereMap k.1 v) :=
            hcont_act.comp (continuous_id.prodMk continuous_const)
          have hint : Integrable (extFn ψ)
              ((polytopeProbMeasure Q).prod (Measure.map (fun k : K => orthSphereMap k.1 v) μK)) :=
            Integrable.of_bound (hext_meas ψ).aestronglyMeasurable ‖ψ‖
              (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
          rw [integral_prod_symm _ hint]
          exact integral_map hcont_v.measurable.aemeasurable hint.integral_prod_right.aestronglyMeasurable
        rw [heq]
        have hm1 : StronglyMeasurable (fun q' : (Metric.sphere (0 : EuclideanVec d) 1 × K) × EuclideanVec d =>
            extFn ψ (q'.2, orthSphereMap q'.1.2.1 q'.1.1)) :=
          ((hext_meas ψ).comp (measurable_snd.prodMk (hcont_act.measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))).stronglyMeasurable
        exact hm1.integral_prod_right.integral_prod_right.measurable
      exact hbase_meas.comp measurable_snd
    have hg_bdd : ∀ z, ‖g z‖ ≤ ‖ψ‖ := fun z => by
      letI := isProbabilityMeasure_componentMeasure Q z.2
      have hle := norm_integral_le_of_norm_le_const (μ := componentMeasure Q z.2)
        (f := extFn ψ) (C := ‖ψ‖)
        (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hext_bdd ψ w)
      simpa using hle
    have hg_lp : MemLp g 2 (billiardMeasure Q) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable ‖ψ‖ (Eventually.of_forall hg_bdd)
    have hg_inv : ∀ t : ℝ, (g ∘ Φ_Q.flow t) =ᵐ[billiardMeasure Q] g := fun t => by
      filter_upwards [billiard_flights_ae Q, hagree t] with z ⟨c⟩ hzt
      change g (Φ_Q.flow t z) = g z
      rw [hzt, billiardFlowMap_eq_eval Q c t]
      obtain ⟨k, hk, hkv⟩ := c.dir_mem_orbit Q t
      simp only [g, ← hkv, hg_K ⟨k, hk⟩ z.2]
    -- Orthogonality of `F - g` to every `h ∈ Φ_Q.eigenspace 0`!
    have horth : ∀ h : Lp ℂ 2 (billiardMeasure Q), h ∈ Φ_Q.eigenspace 0 →
        ∫ z, ((F z - g z : ℝ) : ℂ) * conj (h z) ∂(billiardMeasure Q) = 0 := by
      intro h hh
      obtain ⟨c, hc_inv, hhc⟩ := (hE0 h).mp hh
      have hc_K : c ∈ sphereInvariantSubspace d K := by
        have hd1 : 1 ≤ d := by omega
        dsimp only [K, closedReflectionGroup]
        rw [← sphereInvariantSubspace_topologicalClosure hd1]
        exact hc_inv
      -- Express `∫ ((F z - g z) : ℂ) * conj (c z.2) dμ_Q` via Haar averaging over `K`!
      letI : MeasurableSpace K := borel K
      letI : BorelSpace K := ⟨rfl⟩
      let μK := closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      letI : IsProbabilityMeasure μK := isProbabilityMeasure_closedSubgroupHaar (facetReflectionGroup Q).isClosed_topologicalClosure
      have hcont_act : Continuous (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => orthSphereMap p.1.1 p.2) :=
        continuous_orthSphereMap_uncurry.comp (continuous_subtypeVal.prodMap continuous_id)
      have hcongr : ∫ z, ((F z - g z : ℝ) : ℂ) * conj (h z) ∂(billiardMeasure Q) =
          ∫ z, ((F z - g z : ℝ) : ℂ) * conj (c z.2) ∂(billiardMeasure Q) := by
        refine integral_congr_ae ?_
        filter_upwards [hhc] with z hz; rw [hz]
      rw [hcongr]
      -- Compute `∫_Q (F (x, v) - g (x, v)) dx` integrated against `conj (c v) dσ(v)`!
      -- Notice `∫_v (∫_x F (x, v) dx) conj (c v) dσ(v) = ∫_k ∫_v (∫_x F (x, k v) dx) conj (c (k v)) dσ(v) dμK(k)`
      -- `= ∫_v (∫_k ∫_x F (x, k v) dx dμK(k)) conj (c v) dσ(v) = ∫_v g (·, v) conj (c v) dσ(v)`!
      let f_sp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun v =>
        ((∫ x, F (x, v) ∂(polytopeProbMeasure Q) : ℝ) : ℂ)
      let g_sp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun v =>
        ((∫ w, F w ∂(componentMeasure Q v) : ℝ) : ℂ)
      have hmp_snd_Q : MeasurePreserving Prod.snd (billiardMeasure Q) (sphereProbMeasure d) := by
        rw [billiardMeasure_eq_prod Q]
        exact MeasureTheory.measurePreserving_snd
      have hc_int : Integrable (fun z : BilliardPhase d => conj (c z.2)) (billiardMeasure Q) :=
        (((Lp.memLp c).comp_measurePreserving hmp_snd_Q).integrable one_le_two).norm.mono'
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable c).comp_quasiMeasurePreserving hmp_snd_Q.quasiMeasurePreserving))
          (Eventually.of_forall fun _ => by simp)
      have hF_int : Integrable (fun z : BilliardPhase d => ((F z : ℝ) : ℂ) * conj (c z.2)) (billiardMeasure Q) := by
        exact (hc_int.norm.const_mul ‖ψ‖).mono'
          ((Complex.continuous_ofReal.measurable.comp (hext_meas ψ)).aestronglyMeasurable.mul
            hc_int.aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hext_bdd ψ z) (norm_nonneg _))
      have hg_int : Integrable (fun z : BilliardPhase d => ((g z : ℝ) : ℂ) * conj (c z.2)) (billiardMeasure Q) := by
        exact (hc_int.norm.const_mul ‖ψ‖).mono'
          ((Complex.continuous_ofReal.measurable.comp hg_meas).aestronglyMeasurable.mul
            hc_int.aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (hg_bdd z) (norm_nonneg _))
      have hsplit_sub : ∫ z, ((F z - g z : ℝ) : ℂ) * conj (c z.2) ∂(billiardMeasure Q) =
          (∫ z, ((F z : ℝ) : ℂ) * conj (c z.2) ∂(billiardMeasure Q)) -
          (∫ z, ((g z : ℝ) : ℂ) * conj (c z.2) ∂(billiardMeasure Q)) := by
        have : (fun z : BilliardPhase d => ((F z - g z : ℝ) : ℂ) * conj (c z.2)) =
            fun z => ((F z : ℝ) : ℂ) * conj (c z.2) - ((g z : ℝ) : ℂ) * conj (c z.2) := by
          ext z; push_cast; ring
        rw [this, integral_sub hF_int hg_int]
      rw [hsplit_sub, sub_eq_zero]
      -- Simplify LHS to `∫ v, f_sp v * conj (c v) dσ` and RHS to `∫ v, g_sp v * conj (c v) dσ`!
      have hF_int_p : Integrable (fun z : BilliardPhase d => ((F z : ℝ) : ℂ) * conj (c z.2))
          ((polytopeProbMeasure Q).prod (sphereProbMeasure d)) := billiardMeasure_eq_prod Q ▸ hF_int
      have hg_int_p : Integrable (fun z : BilliardPhase d => ((g z : ℝ) : ℂ) * conj (c z.2))
          ((polytopeProbMeasure Q).prod (sphereProbMeasure d)) := billiardMeasure_eq_prod Q ▸ hg_int
      have hLHS : ∫ z, ((F z : ℝ) : ℂ) * conj (c z.2) ∂(billiardMeasure Q) =
          ∫ v, f_sp v * conj (c v) ∂(sphereProbMeasure d) := by
        rw [billiardMeasure_eq_prod, integral_prod_symm _ hF_int_p]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [integral_mul_const]
        exact congrArg (· * conj (c v)) (integral_ofReal (f := fun x => F (x, v)))
      have hRHS : ∫ z, ((g z : ℝ) : ℂ) * conj (c z.2) ∂(billiardMeasure Q) =
          ∫ v, g_sp v * conj (c v) ∂(sphereProbMeasure d) := by
        rw [billiardMeasure_eq_prod, integral_prod_symm _ hg_int_p]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only [g, g_sp, F, integral_const, probReal_univ, one_smul]
      rw [hLHS, hRHS]
      -- Now average LHS over `k ∈ K` using `measurePreserving_orthSphereMap k.1` and `hc_K k.1 k.2`!
      have hk_eq : ∀ k : K, ∫ v, f_sp v * conj (c v) ∂(sphereProbMeasure d) =
          ∫ v, f_sp (orthSphereMap k.1 v) * conj (c v) ∂(sphereProbMeasure d) := fun k => by
        have hmp := measurePreserving_orthSphereMap k.1
        have hf_sp_int : Integrable (fun v => f_sp v * conj (c v)) (sphereProbMeasure d) := by
          have := hF_int_p.integral_prod_right
          refine this.congr (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [integral_mul_const]
          exact congrArg (· * conj (c v)) (integral_ofReal (f := fun x => F (x, v)))
        have hch := integral_map (haar_continuous_orthSphereMap k.1).measurable.aemeasurable
          (f := fun v => f_sp v * conj (c v))
          (by rw [hmp.map_eq]; exact hf_sp_int.aestronglyMeasurable)
        rw [hmp.map_eq] at hch
        rw [hch]
        refine integral_congr_ae ?_
        filter_upwards [hc_K k.1 k.2] with v hv
        rw [hv]
      have havg_LHS : ∫ v, f_sp v * conj (c v) ∂(sphereProbMeasure d) =
          ∫ k, (∫ v, f_sp (orthSphereMap k.1 v) * conj (c v) ∂(sphereProbMeasure d)) ∂μK := by
        have : (fun k : K => ∫ v, f_sp (orthSphereMap k.1 v) * conj (c v) ∂(sphereProbMeasure d)) =
            fun _ => ∫ v, f_sp v * conj (c v) ∂(sphereProbMeasure d) := funext fun k => (hk_eq k).symm
        rw [this, integral_const, probReal_univ, one_smul]
      rw [havg_LHS]
      -- Swap `∫ k dμK` and `∫ v dσ` by Fubini!
      have hprod_int : Integrable (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 =>
          f_sp (orthSphereMap p.1.1 p.2) * conj (c p.2)) (μK.prod (sphereProbMeasure d)) := by
        have hf_sp_meas : StronglyMeasurable f_sp := by
          have hm : StronglyMeasurable (Function.uncurry fun (v : Metric.sphere (0 : EuclideanVec d) 1)
              (x : EuclideanVec d) => ((F (x, v) : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.measurable.comp ((hext_meas ψ).comp (measurable_snd.prodMk measurable_fst))).stronglyMeasurable
          have heq_f : f_sp = fun v => ∫ x, ((F (x, v) : ℝ) : ℂ) ∂(polytopeProbMeasure Q) :=
            funext fun v => integral_ofReal.symm
          rw [heq_f]
          exact hm.integral_prod_right
        have hc_meas : AEStronglyMeasurable (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => conj (c p.2))
            (μK.prod (sphereProbMeasure d)) :=
          Complex.conjCLE.continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable c).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        have hc_int_p : Integrable (fun p : K × Metric.sphere (0 : EuclideanVec d) 1 => conj (c p.2))
            (μK.prod (sphereProbMeasure d)) :=
          (((Lp.memLp c).comp_measurePreserving MeasureTheory.measurePreserving_snd).integrable one_le_two).norm.mono'
            hc_meas (Eventually.of_forall fun _ => by simp)
        refine (hc_int_p.norm.const_mul ‖ψ‖).mono'
          ((hf_sp_meas.comp_measurable hcont_act.measurable).aestronglyMeasurable.mul hc_meas)
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [show ‖f_sp (orthSphereMap p.1.1 p.2)‖ = ‖∫ x, F (x, orthSphereMap p.1.1 p.2) ∂(polytopeProbMeasure Q)‖ from
          Complex.norm_real _]
        have hle := norm_integral_le_of_norm_le_const (μ := polytopeProbMeasure Q)
          (f := fun x => F (x, orthSphereMap p.1.1 p.2)) (C := ‖ψ‖)
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
        simpa using hle
      rw [(integral_prod _ hprod_int).symm, integral_prod_symm _ hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [integral_mul_const]
      congr 1
      -- Show `∫ k, f_sp (k · v) dμK = g_sp v`!
      have hg_sp_eq : ∫ k, f_sp (orthSphereMap k.1 v) ∂μK = g_sp v := by
        simp only [f_sp, g_sp]
        refine (integral_ofReal (f := fun k : (facetReflectionGroup Q).topologicalClosure =>
          ∫ x, F (x, orthSphereMap k.1 v) ∂(polytopeProbMeasure Q))).trans ?_
        congr 1
        unfold componentMeasure orbitProbMeasure
        have hcont_v : Continuous (fun k : K => orthSphereMap k.1 v) :=
          hcont_act.comp (continuous_id.prodMk continuous_const)
        have hint : Integrable F ((polytopeProbMeasure Q).prod (Measure.map (fun k : K => orthSphereMap k.1 v) μK)) :=
          Integrable.of_bound (hext_meas ψ).aestronglyMeasurable ‖ψ‖
            (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ z)
        rw [integral_prod_symm F hint]
        exact (integral_map hcont_v.measurable.aemeasurable hint.integral_prod_right.aestronglyMeasurable).symm
      exact hg_sp_eq
    have hγ_rc : ∀ᵐ z ∂(billiardMeasure Q), ∀ s ≥ (0 : ℝ),
        Tendsto (fun u => γ u z) (𝓝[≥] s) (𝓝 (γ s z)) := by
      filter_upwards [billiard_flights_ae Q] with z ⟨c⟩ s _
      have heq : (fun u => γ u z) = fun u => ψ (⟨(c.eval Q u).1, c.eval_mem_carrier Q u⟩, (c.eval Q u).2) := by
        ext u; simp [γ, extFn, billiardFlowMap_eq_eval Q c u, c.eval_mem_carrier Q u]
      have heq_s : γ s z = ψ (⟨(c.eval Q s).1, c.eval_mem_carrier Q s⟩, (c.eval Q s).2) := by
        simp [γ, extFn, billiardFlowMap_eq_eval Q c s, c.eval_mem_carrier Q s]
      rw [heq, heq_s]
      have hrc := c.rightContinuous_eval Q s
      have hcont_sub : Tendsto (fun u => (⟨(c.eval Q u).1, c.eval_mem_carrier Q u⟩, (c.eval Q u).2) : ℝ → CompSpace)
          (𝓝[≥] s) (𝓝 (⟨(c.eval Q s).1, c.eval_mem_carrier Q s⟩, (c.eval Q s).2)) := by
        refine Tendsto.prodMk_nhds ?_ (continuous_snd.continuousAt.tendsto.comp hrc)
        rw [tendsto_subtype_rng]
        exact continuous_fst.continuousAt.tendsto.comp hrc
      exact (ψ.continuous.continuousAt.tendsto).comp hcont_sub
    have hγ_int : ∀ᵐ z ∂(billiardMeasure Q), ∀ T ≥ (0 : ℝ),
        IntervalIntegrable (fun t => γ t z) volume 0 T := by
      filter_upwards [billiard_flights_ae Q] with z ⟨c⟩ T _
      have heq : (fun u => γ u z) = fun u => extFn ψ (c.eval Q u) := by
        ext u; simp [γ, billiardFlowMap_eq_eval Q c u]
      rw [heq]
      have hcontOn : ContinuousOn (extFn ψ) (Q.carrier ×ˢ Set.univ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : ((Q.carrier ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))).domRestrict (extFn ψ)) =
            ψ ∘ (fun p => (⟨p.1.1, p.2.1⟩, p.1.2)) := by
          ext ⟨⟨x, w⟩, hx, _⟩; simp [extFn, hx]
        rw [hcomp]
        exact ψ.continuous.comp (((continuous_fst.comp continuous_subtypeVal).subtype_mk fun p => p.2.1).prodMk
          (continuous_snd.comp continuous_subtypeVal))
      exact c.intervalIntegrable_comp Q hcontOn 0 T
    have hγ_ae : ∀ t : ℝ, (fun z => γ t z) =ᵐ[billiardMeasure Q] (fun z => F (Φ_Q.flow t z)) := fun t => by
      filter_upwards [hagree t] with z hz; simp [γ, F, hz]
    have hγ_shift : ∀ᵐ z ∂(billiardMeasure Q), ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        γ ((n : ℝ) + s) z = γ s ((Φ_Q.flow 1)^[n] z) := by
      filter_upwards [hshift] with z ⟨_, _, hsh⟩ n s _
      simp only [γ, hsh n s]
    exact tendsto_timeAvg_of_no_nonzero_eig Φ_Q hstrong hno_nz F g γ ‖ψ‖ (norm_nonneg ψ)
      (hext_meas ψ).aestronglyMeasurable (Eventually.of_forall fun z => hext_bdd ψ z)
      hg_lp hg_inv horth (Eventually.of_forall fun z t _ => hext_bdd ψ _) hγ_rc hγ_int hγ_ae hγ_shift
  -- Lift the countable Birkhoff good set on `billiardMeasure Q` to `σ`-a.e. `v` via disintegration!
  have hbirk_all_D : ∀ᵐ z ∂(billiardMeasure Q), ∀ ψ ∈ D,
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, extFn ψ (billiardFlowMap Q t z))
        atTop (𝓝 (∫ w, extFn ψ w ∂(componentMeasure Q z.2))) :=
    (ae_ball_iff hD_count).mpr fun ψ _ => hbirk_single ψ
  obtain ⟨N_birk, hNb_sub, hNb_meas, hNb_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hbirk_all_D)
  have hNb_comp_ae : ∀ᵐ v ∂(sphereProbMeasure d), componentMeasure Q v N_birk = 0 := by
    have hlint : ∫⁻ v, componentMeasure Q v N_birk ∂(sphereProbMeasure d) = 0 := by
      rw [lintegral_componentMeasure Q hNb_meas, hNb_null]
    exact (lintegral_eq_zero_iff (measurable_componentMeasure_apply Q hNb_meas)).mp hlint
  -- Intersect all countable `σ`-full-measure conditions!
  have hinv_all : ∀ᵐ v ∂(sphereProbMeasure d), ∀ ψ ∈ D, ∀ q : ℚ,
      ∫ z, extFn ψ (Φ_Q.flow (q : ℝ) z) ∂(componentMeasure Q v) =
        ∫ z, extFn ψ z ∂(componentMeasure Q v) :=
    (ae_ball_iff hD_count).mpr fun ψ _ => ae_all_iff.mpr fun q => hinv_single ψ q
  filter_upwards [hN_comp_ae, hNb_comp_ae, hinv_all] with v hv_rat hv_birk hv_inv
  letI : IsProbabilityMeasure (componentMeasure Q v) := isProbabilityMeasure_componentMeasure Q v
  refine ⟨componentMeasure_compl_support_eq_zero Q v, ?_⟩
  -- For this `v`, `Φ_lim t =ᵐ[componentMeasure Q v] billiardFlowMap Q t` for ALL `t : ℝ`!
  have hΩ_v : ∀ᵐ z ∂(componentMeasure Q v),
      Nonempty (BilliardFlightChain Q z) ∧
      ∀ q : ℚ, Φ_Q.flow (q : ℝ) z = billiardFlowMap Q (q : ℝ) z := by
    have hnot : ∀ᵐ z ∂(componentMeasure Q v), z ∉ N_rat := ae_iff.mpr (by simpa using hv_rat)
    filter_upwards [hnot] with z hz
    by_contra h
    exact hz (hN_sub h)
  have hΦ_lim_ae : ∀ t : ℝ, Φ_lim t =ᵐ[componentMeasure Q v] billiardFlowMap Q t := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      filter_upwards with z
      simp [Φ_lim, billiardFlowMap_zero]
    · have hnotN : ∀ᵐ z ∂(componentMeasure Q v), z ∉ N_rat := ae_iff.mpr (by simpa using hv_rat)
      filter_upwards [hΩ_v, hnotN] with z ⟨⟨c⟩, hzq⟩ hznot
      simp only [Φ_lim, ht0, hznot, ↓reduceIte]
      have hseq_eq : (fun n : ℕ => Φ_Q.flow (rightRatApprox t n : ℝ) z) =
          fun n : ℕ => c.eval Q (rightRatApprox t n : ℝ) :=
        funext fun n => by rw [hzq (rightRatApprox t n), billiardFlowMap_eq_eval Q c]
      rw [hseq_eq, billiardFlowMap_eq_eval Q c t]
      exact ((c.rightContinuous_eval Q t).comp (tendsto_rightRatApprox t)).limUnder_eq
  -- Prove `MeasurePreserving (Φ_lim t) (componentMeasure Q v) (componentMeasure Q v)` for ALL `t : ℝ`!
  have hΦ_lim_mp : ∀ t : ℝ, MeasurePreserving (Φ_lim t) (componentMeasure Q v) (componentMeasure Q v) := by
    intro t
    refine ⟨hΦ_lim_meas t, ?_⟩
    -- First show `∫ extFn ψ (Φ_lim t z) dμ_v = ∫ extFn ψ z dμ_v` for every `ψ ∈ D`, using `q_n ↓ t` + DCT!
    have hint_D : ∀ ψ ∈ D, ∫ z, extFn ψ (Φ_lim t z) ∂(componentMeasure Q v) =
        ∫ z, extFn ψ z ∂(componentMeasure Q v) := by
      intro ψ hψD
      have hseq_int : ∀ n : ℕ, ∫ z, extFn ψ (Φ_Q.flow (rightRatApprox t n : ℝ) z) ∂(componentMeasure Q v) =
          ∫ z, extFn ψ z ∂(componentMeasure Q v) := fun n => hv_inv ψ hψD (rightRatApprox t n)
      have htend : Tendsto (fun n : ℕ => ∫ z, extFn ψ (Φ_Q.flow (rightRatApprox t n : ℝ) z) ∂(componentMeasure Q v))
          atTop (𝓝 (∫ z, extFn ψ (Φ_lim t z) ∂(componentMeasure Q v))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖)
          (fun n => ((hext_meas ψ).comp (Φ_Q.measurable_flow _)).aestronglyMeasurable)
          (integrable_const ‖ψ‖)
          (fun n => Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _) ?_
        filter_upwards [hΩ_v, hΦ_lim_ae t] with z ⟨⟨c⟩, hzq⟩ hzlim
        rw [hzlim, billiardFlowMap_eq_eval Q c t]
        have hseq_eq : (fun n : ℕ => extFn ψ (Φ_Q.flow (rightRatApprox t n : ℝ) z)) =
            fun n : ℕ => ψ (⟨(c.eval Q (rightRatApprox t n : ℝ)).1, c.eval_mem_carrier Q _⟩,
              (c.eval Q (rightRatApprox t n : ℝ)).2) := by
          ext n; rw [hzq (rightRatApprox t n), billiardFlowMap_eq_eval Q c]; simp [extFn, c.eval_mem_carrier Q]
        rw [hseq_eq]
        simp only [extFn, c.eval_mem_carrier Q t, ↓reduceDIte]
        have hrc := (c.rightContinuous_eval Q t).comp (tendsto_rightRatApprox t)
        have hsub : Tendsto (fun n => (⟨(c.eval Q (rightRatApprox t n : ℝ)).1, c.eval_mem_carrier Q _⟩,
            (c.eval Q (rightRatApprox t n : ℝ)).2) : ℕ → CompSpace)
            atTop (𝓝 (⟨(c.eval Q t).1, c.eval_mem_carrier Q t⟩, (c.eval Q t).2)) := by
          refine Tendsto.prodMk_nhds ?_ (continuous_snd.continuousAt.tendsto.comp hrc)
          rw [tendsto_subtype_rng]
          exact continuous_fst.continuousAt.tendsto.comp hrc
        exact (ψ.continuous.continuousAt.tendsto).comp hsub
      have hconst : Tendsto (fun n : ℕ => ∫ z, extFn ψ (Φ_Q.flow (rightRatApprox t n : ℝ) z) ∂(componentMeasure Q v))
          atTop (𝓝 (∫ z, extFn ψ z ∂(componentMeasure Q v))) := by
        simpa [hseq_int] using tendsto_const_nhds
      exact tendsto_nhds_unique htend hconst
    -- Extend from `D` to ALL `BoundedContinuousFunction (BilliardPhase d) ℝ` by uniform approximation on `Q.carrier × S^{d-1}`!
    haveI : IsProbabilityMeasure (Measure.map (Φ_lim t) (componentMeasure Q v)) := ⟨by
      rw [Measure.map_apply (hΦ_lim_meas t) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine measure_eq_of_integral_eq_continuous Q fun φ => ?_
    rw [integral_map (hΦ_lim_meas t).aemeasurable φ.continuous.aestronglyMeasurable]
    let φC : C(CompSpace, ℝ) := ⟨fun p => φ (p.1.1, p.2),
      φ.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)⟩
    have hmem_z : ∀ᵐ z ∂(componentMeasure Q v), z.1 ∈ Q.carrier := by
      have hsupp : ∀ᵐ z ∂(componentMeasure Q v), z ∈ Q.carrier ×ˢ directionOrbit K v :=
        ae_iff.mpr (componentMeasure_compl_support_eq_zero Q v)
      exact hsupp.mono fun z hz => hz.1
    have hmem_tz : ∀ᵐ z ∂(componentMeasure Q v), (Φ_lim t z).1 ∈ Q.carrier := by
      filter_upwards [hΩ_v, hΦ_lim_ae t] with z ⟨⟨c⟩, _⟩ hzt
      rw [hzt, billiardFlowMap_eq_eval Q c t]
      exact c.eval_mem_carrier Q t
    -- Show `|∫ φ (Φ_lim t z) - ∫ φ z| < ε` for every `ε > 0`!
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨ψ, hψD, hψ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense φC) (ε / 2) (half_pos hε)
    have hpt : ∀ p : CompSpace, |φ (p.1.1, p.2) - ψ p| ≤ ε / 2 := fun p => by
      have h1 : dist (φC p) (ψ p) ≤ dist φC ψ := ContinuousMap.dist_apply_le_dist p
      rw [Real.dist_eq] at h1; exact (h1.trans hψ_dist.le)
    have hd1 : |(∫ z, φ (Φ_lim t z) ∂(componentMeasure Q v)) - (∫ z, extFn ψ (Φ_lim t z) ∂(componentMeasure Q v))| ≤ ε / 2 := by
      have hi1 : Integrable (fun z => φ (Φ_lim t z)) (componentMeasure Q v) :=
        Integrable.of_bound (φ.continuous.measurable.comp (hΦ_lim_meas t)).aestronglyMeasurable ‖φ‖
          (Eventually.of_forall fun z => φ.norm_coe_le_norm _)
      have hi2 : Integrable (fun z => extFn ψ (Φ_lim t z)) (componentMeasure Q v) :=
        Integrable.of_bound ((hext_meas ψ).comp (hΦ_lim_meas t)).aestronglyMeasurable ‖ψ‖
          (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ _)
      rw [← integral_sub hi1 hi2]
      have hle := norm_integral_le_of_norm_le_const (μ := componentMeasure Q v)
        (f := fun z => φ (Φ_lim t z) - extFn ψ (Φ_lim t z)) (C := ε / 2) (by
          filter_upwards [hmem_tz] with z hz
          simpa [Real.norm_eq_abs, extFn, hz] using hpt (⟨(Φ_lim t z).1, hz⟩, (Φ_lim t z).2))
      simpa [Real.norm_eq_abs] using hle
    have hd2 : |(∫ z, φ z ∂(componentMeasure Q v)) - (∫ z, extFn ψ z ∂(componentMeasure Q v))| ≤ ε / 2 := by
      have hi1 : Integrable φ (componentMeasure Q v) :=
        Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
          (Eventually.of_forall fun z => φ.norm_coe_le_norm z)
      have hi2 : Integrable (extFn ψ) (componentMeasure Q v) :=
        Integrable.of_bound (hext_meas ψ).aestronglyMeasurable ‖ψ‖
          (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ z)
      rw [← integral_sub hi1 hi2]
      have hle := norm_integral_le_of_norm_le_const (μ := componentMeasure Q v)
        (f := fun z => φ z - extFn ψ z) (C := ε / 2) (by
          filter_upwards [hmem_z] with z hz
          simpa [Real.norm_eq_abs, extFn, hz] using hpt (⟨z.1, hz⟩, z.2))
      simpa [Real.norm_eq_abs] using hle
    rw [Real.dist_eq]
    have htri : (∫ z, φ (Φ_lim t z) ∂(componentMeasure Q v)) - (∫ z, φ z ∂(componentMeasure Q v)) =
        ((∫ z, φ (Φ_lim t z) ∂(componentMeasure Q v)) - (∫ z, extFn ψ (Φ_lim t z) ∂(componentMeasure Q v))) -
        ((∫ z, φ z ∂(componentMeasure Q v)) - (∫ z, extFn ψ z ∂(componentMeasure Q v))) := by
      rw [hint_D ψ hψD]; ring
    rw [htri]
    calc _ ≤ |(∫ z, φ (Φ_lim t z) ∂(componentMeasure Q v)) - (∫ z, extFn ψ (Φ_lim t z) ∂(componentMeasure Q v))| +
             |(∫ z, φ z ∂(componentMeasure Q v)) - (∫ z, extFn ψ z ∂(componentMeasure Q v))| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hd1 hd2
      _ = ε := add_halves ε
  -- Prove `Φ_lim (s + t) =ᵐ[componentMeasure Q v] Φ_lim s ∘ Φ_lim t`!
  have hΦ_lim_add : ∀ s t : ℝ, (fun z => Φ_lim (s + t) z) =ᵐ[componentMeasure Q v] (fun z => Φ_lim s (Φ_lim t z)) := by
    intro s t
    have hint_v : ∀ᵐ z ∂(componentMeasure Q v), z.1 ∈ interior Q.carrier := by
      unfold componentMeasure
      exact Measure.quasiMeasurePreserving_fst.ae
        (Measure.ae_smul_measure (ae_restrict_mem isOpen_interior.measurableSet) _)
    have hint_tv : ∀ᵐ z ∂(componentMeasure Q v), (Φ_lim t z).1 ∈ interior Q.carrier :=
      (hΦ_lim_mp t).quasiMeasurePreserving.ae hint_v
    have hcomp_s : ∀ᵐ z ∂(componentMeasure Q v), Φ_lim s (Φ_lim t z) = billiardFlowMap Q s (Φ_lim t z) :=
      (hΦ_lim_mp t).quasiMeasurePreserving.ae (hΦ_lim_ae s)
    filter_upwards [hΩ_v, hΦ_lim_ae (s + t), hΦ_lim_ae t, hcomp_s, hint_tv] with z ⟨⟨c⟩, _⟩ hst ht hcs hint_t
    rw [hst, hcs, ht]
    refine billiardFlowMap_add Q c s t fun k htk => ?_
    have hev : (billiardFlowMap Q t z).1 = c.point k := by
      rw [billiardFlowMap_eq_eval Q c t, htk,
        c.eval_eq_of_interval Q le_rfl (c.strictMono_time (lt_add_one k))]
      simp
    rw [ht, hev] at hint_t
    exact (c.on_facet k).2.1.2 hint_t
  let Φ_v : MeasurePreservingFlow (BilliardPhase d) (componentMeasure Q v) :=
    { flow := Φ_lim
      measurable_flow := hΦ_lim_meas
      measurePreserving := hΦ_lim_mp
      flow_zero := fun z => by simp [Φ_lim]
      flow_add := hΦ_lim_add }
  refine ⟨Φ_v, hΦ_lim_ae, ?_⟩
  -- Step 4: Prove `Φ_v.IsErgodic`!
  intro A hAm hAinv
  -- For every `ψ ∈ D`, show `∫ z in A, extFn ψ z dμ_v = (μ_v.real A) * ∫ z, extFn ψ z dμ_v`!
  have hA_eq_D : ∀ ψ ∈ D,
      ∫ z in A, extFn ψ z ∂(componentMeasure Q v) =
        (componentMeasure Q v).real A * ∫ z, extFn ψ z ∂(componentMeasure Q v) := by
    intro ψ hψD
    -- By Birkhoff on `N_birkᶜ` (full `μ_v`-measure!) and `z.2 ∈ K · v` (so `componentMeasure Q z.2 = componentMeasure Q v`),
    -- `T⁻¹ ∫_0^T extFn ψ (billiardFlowMap Q t z) dt → ∫ w, extFn ψ w dμ_v` for `μ_v`-a.e. `z`!
    have hmean_ae : ∀ᵐ z ∂(componentMeasure Q v),
        Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, extFn ψ (billiardFlowMap Q t z))
          atTop (𝓝 (∫ w, extFn ψ w ∂(componentMeasure Q v))) := by
      have hnot : ∀ᵐ z ∂(componentMeasure Q v), z ∉ N_birk := ae_iff.mpr (by simpa using hv_birk)
      have hsupp : ∀ᵐ z ∂(componentMeasure Q v), z.2 ∈ directionOrbit K v := by
        have h1 : ∀ᵐ z ∂(componentMeasure Q v), z ∈ Q.carrier ×ˢ directionOrbit K v :=
          ae_iff.mpr (componentMeasure_compl_support_eq_zero Q v)
        exact h1.mono fun z hz => hz.2
      filter_upwards [hnot, hsupp] with z hnb ⟨g, hg, hgv⟩
      have hgood : ∀ ψ' ∈ D, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, extFn ψ' (billiardFlowMap Q t z))
          atTop (𝓝 (∫ w, extFn ψ' w ∂(componentMeasure Q z.2))) := by
        by_contra h; exact hnb (hNb_sub h)
      have hlim := hgood ψ hψD
      have hcomp_eq : componentMeasure Q z.2 = componentMeasure Q v := by
        rw [← hgv]; simp only [componentMeasure, orbitProbMeasure_orthSphereMap Q v ⟨g, hg⟩]
      rwa [hcomp_eq] at hlim
    -- Integrate over `A` as `T = (n + 1 : ℕ) → ∞` using Dominated Convergence + Fubini!
    have havg_const : ∀ T : ℝ, 0 < T →
        ∫ z in A, (T⁻¹ * ∫ t in (0 : ℝ)..T, extFn ψ (billiardFlowMap Q t z)) ∂(componentMeasure Q v) =
          ∫ z in A, extFn ψ z ∂(componentMeasure Q v) := by
      intro T hT
      -- By Fubini on `[0, T] × A` (via `aestronglyMeasurable_prod_of_rightContinuous` on `μ_v`!):
      have hrc_v : ∀ᵐ z ∂(componentMeasure Q v), ∀ s ∈ Set.Icc (0 : ℝ) T,
          Tendsto (fun u => extFn ψ (billiardFlowMap Q u z)) (𝓝[≥] s) (𝓝 (extFn ψ (billiardFlowMap Q s z))) := by
        filter_upwards [hΩ_v] with z ⟨⟨c⟩, _⟩ s _
        have heq : (fun u => extFn ψ (billiardFlowMap Q u z)) =
            fun u => ψ (⟨(c.eval Q u).1, c.eval_mem_carrier Q u⟩, (c.eval Q u).2) := by
          ext u; simp [extFn, billiardFlowMap_eq_eval Q c u, c.eval_mem_carrier Q u]
        have heq_s : extFn ψ (billiardFlowMap Q s z) =
            ψ (⟨(c.eval Q s).1, c.eval_mem_carrier Q s⟩, (c.eval Q s).2) := by
          simp [extFn, billiardFlowMap_eq_eval Q c s, c.eval_mem_carrier Q s]
        rw [heq, heq_s]
        have hrc := c.rightContinuous_eval Q s
        have hsub : Tendsto (fun u => (⟨(c.eval Q u).1, c.eval_mem_carrier Q u⟩, (c.eval Q u).2) : ℝ → CompSpace)
            (𝓝[≥] s) (𝓝 (⟨(c.eval Q s).1, c.eval_mem_carrier Q s⟩, (c.eval Q s).2)) := by
          refine Tendsto.prodMk_nhds ?_ (continuous_snd.continuousAt.tendsto.comp hrc)
          rw [tendsto_subtype_rng]
          exact continuous_fst.continuousAt.tendsto.comp hrc
        exact (ψ.continuous.continuousAt.tendsto).comp hsub
      -- Rescale `t = T * s` (`s ∈ [0, 1]`) so we can reuse `aestronglyMeasurable_prod_of_rightContinuous` directly!
      let γT : ℝ → BilliardPhase d → ℝ := fun s z => extFn ψ (billiardFlowMap Q (T * s) z)
      have hγT_meas : ∀ s : ℝ, AEStronglyMeasurable (γT s) (componentMeasure Q v) := fun s =>
        (((hext_meas ψ).comp (hΦ_lim_meas (T * s))).aestronglyMeasurable).congr
          ((hΦ_lim_ae (T * s)).mono fun z hz => by simp [γT, hz])
      have hγT_rc : ∀ᵐ z ∂(componentMeasure Q v), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun u => γT u z) (𝓝[≥] s) (𝓝 (γT s z)) := by
        filter_upwards [hrc_v] with z hz s hs
        have hTmul : Tendsto (fun u : ℝ => T * u) (𝓝[≥] s) (𝓝[≥] (T * s)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨((continuous_const.mul continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun u hu => mul_le_mul_of_nonneg_left hu hT.le⟩
        exact (hz (T * s) ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩).comp hTmul
      have hprod_meas := aestronglyMeasurable_prod_of_rightContinuous γT hγT_meas hγT_rc
      have hprod_int : Integrable (fun p : ℝ × BilliardPhase d => A.indicator (fun _ => (1 : ℝ)) p.2 * γT p.1 p.2)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (componentMeasure Q v)) := by
        refine Integrable.of_bound
          (((measurable_const.indicator hAm).comp measurable_snd).aestronglyMeasurable.mul hprod_meas) ‖ψ‖
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hp : p.2 ∈ A
        · simp only [Set.indicator_of_mem hp, abs_one, one_mul]
          exact hext_bdd ψ _
        · simp [hp, norm_nonneg ψ]
      have hrescale : ∀ z, T⁻¹ * ∫ t in (0 : ℝ)..T, extFn ψ (billiardFlowMap Q t z) =
          ∫ s in Set.Icc (0 : ℝ) 1, γT s z := fun z => by
        have hsub := intervalIntegral.integral_comp_mul_left (fun t => extFn ψ (billiardFlowMap Q t z))
          (a := (0 : ℝ)) (b := 1) hT.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hsub
        rw [← hsub, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      simp_rw [hrescale]
      rw [← integral_indicator hAm]
      have hrew : ∫ z, A.indicator (fun z => ∫ s in Set.Icc (0 : ℝ) 1, γT s z) z ∂(componentMeasure Q v) =
          ∫ z, (∫ s in Set.Icc (0 : ℝ) 1, A.indicator (fun _ => (1 : ℝ)) z * γT s z) ∂(componentMeasure Q v) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ A <;> simp [hz]
      rw [hrew, (integral_prod_symm _ hprod_int).symm, integral_prod _ hprod_int]
      have hslice : ∀ s : ℝ, ∫ z, A.indicator (fun _ => (1 : ℝ)) z * γT s z ∂(componentMeasure Q v) =
          ∫ z in A, extFn ψ z ∂(componentMeasure Q v) := fun s => by
        have h1 : ∫ z, A.indicator (fun _ => (1 : ℝ)) z * γT s z ∂(componentMeasure Q v) =
            ∫ z, A.indicator (fun _ => (1 : ℝ)) (Φ_lim (T * s) z) * extFn ψ (Φ_lim (T * s) z) ∂(componentMeasure Q v) := by
          refine integral_congr_ae ?_
          have hAeq : (Φ_lim (T * s) ⁻¹' A : Set (BilliardPhase d)) =ᵐ[componentMeasure Q v] A := hAinv (T * s)
          filter_upwards [hΦ_lim_ae (T * s), hAeq] with z hzf hza
          have hiff : Φ_lim (T * s) z ∈ A ↔ z ∈ A := hza
          rw [show γT s z = extFn ψ (Φ_lim (T * s) z) from by simp [γT, hzf]]
          by_cases hz : z ∈ A
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hiff.mpr hz)]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hiff.mp hz)]
        rw [h1]
        have hmp := hΦ_lim_mp (T * s)
        have hm : AEStronglyMeasurable (fun z => A.indicator (fun _ => (1 : ℝ)) z * extFn ψ z)
            (componentMeasure Q v) :=
          ((measurable_const.indicator hAm).mul (hext_meas ψ)).aestronglyMeasurable
        have hch := integral_map (hΦ_lim_meas (T * s)).aemeasurable (hmp.map_eq.symm ▸ hm)
        rw [hmp.map_eq] at hch
        rw [← hch, ← integral_indicator hAm]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ A <;> simp [hz]
      simp_rw [hslice]
      rw [setIntegral_const, smul_eq_mul]
      simp
    -- Now pass `n → ∞` (`T = n + 1`) by Dominated Convergence!
    have htend_n : Tendsto (fun n : ℕ =>
        ∫ z in A, (((n + 1 : ℕ) : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), extFn ψ (billiardFlowMap Q t z))
          ∂(componentMeasure Q v))
        atTop (𝓝 (∫ _z in A, (∫ w, extFn ψ w ∂(componentMeasure Q v)) ∂(componentMeasure Q v))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖)
        (fun n => ?_) (integrableOn_const (measure_ne_top _ _))
        (fun n => ?_) ?_
      · -- Measurability via `hrescale`!
        let T : ℝ := ((n + 1 : ℕ) : ℝ)
        have hT : 0 < T := by positivity
        let γT : ℝ → BilliardPhase d → ℝ := fun s z => extFn ψ (billiardFlowMap Q (T * s) z)
        have hγT_meas : ∀ s : ℝ, AEStronglyMeasurable (γT s) (componentMeasure Q v) := fun s =>
          (((hext_meas ψ).comp (hΦ_lim_meas (T * s))).aestronglyMeasurable).congr
            ((hΦ_lim_ae (T * s)).mono fun z hz => by simp [γT, hz])
        have hγT_rc : ∀ᵐ z ∂(componentMeasure Q v), ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Tendsto (fun u => γT u z) (𝓝[≥] s) (𝓝 (γT s z)) := by
          filter_upwards [hΩ_v] with z ⟨⟨c⟩, _⟩ s hs
          have hTmul : Tendsto (fun u : ℝ => T * u) (𝓝[≥] s) (𝓝[≥] (T * s)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨((continuous_const.mul continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun u hu => mul_le_mul_of_nonneg_left hu hT.le⟩
          have heq : (fun u => γT u z) = fun u => ψ (⟨(c.eval Q (T * u)).1, c.eval_mem_carrier Q _⟩, (c.eval Q (T * u)).2) := by
            ext u; simp [γT, extFn, billiardFlowMap_eq_eval Q c, c.eval_mem_carrier Q]
          have heq_s : γT s z = ψ (⟨(c.eval Q (T * s)).1, c.eval_mem_carrier Q _⟩, (c.eval Q (T * s)).2) := by
            simp [γT, extFn, billiardFlowMap_eq_eval Q c, c.eval_mem_carrier Q]
          rw [heq, heq_s]
          have hrc := (c.rightContinuous_eval Q (T * s)).comp hTmul
          have hsub : Tendsto (fun u => (⟨(c.eval Q (T * u)).1, c.eval_mem_carrier Q _⟩, (c.eval Q (T * u)).2) : ℝ → CompSpace)
              (𝓝[≥] s) (𝓝 (⟨(c.eval Q (T * s)).1, c.eval_mem_carrier Q _⟩, (c.eval Q (T * s)).2)) := by
            refine Tendsto.prodMk_nhds ?_ (continuous_snd.continuousAt.tendsto.comp hrc)
            rw [tendsto_subtype_rng]
            exact continuous_fst.continuousAt.tendsto.comp hrc
          exact (ψ.continuous.continuousAt.tendsto).comp hsub
        have hprod_int : Integrable (Function.uncurry γT)
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (componentMeasure Q v)) :=
          Integrable.of_bound (aestronglyMeasurable_prod_of_rightContinuous γT hγT_meas hγT_rc) ‖ψ‖
            (Eventually.of_forall fun p => by simpa [Function.uncurry, γT, Real.norm_eq_abs] using hext_bdd ψ _)
        refine (hprod_int.integral_prod_right.aestronglyMeasurable.restrict).congr
          (Eventually.of_forall fun z => ?_)
        dsimp only [Function.uncurry, γT]
        have hsub := intervalIntegral.integral_comp_mul_left (fun t => extFn ψ (billiardFlowMap Q t z))
          (a := (0 : ℝ)) (b := 1) hT.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hsub
        rw [← hsub, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      · refine Eventually.of_forall fun z => ?_
        have hT : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
          (b := ((n + 1 : ℕ) : ℝ)) (f := fun t => extFn ψ (billiardFlowMap Q t z)) (C := ‖ψ‖)
          fun t _ => by simpa [Real.norm_eq_abs] using hext_bdd ψ _
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hle
        calc (((n + 1 : ℕ) : ℝ))⁻¹ * |∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), extFn ψ (billiardFlowMap Q t z)|
            ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * (‖ψ‖ * ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)
          _ = ‖ψ‖ := by field_simp [hT.ne']
      · filter_upwards [ae_restrict_of_ae hmean_ae] with z hz
        exact hz.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hconst_n : Tendsto (fun n : ℕ =>
        ∫ z in A, (((n + 1 : ℕ) : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), extFn ψ (billiardFlowMap Q t z))
          ∂(componentMeasure Q v))
        atTop (𝓝 (∫ z in A, extFn ψ z ∂(componentMeasure Q v))) := by
      have heq : ∀ n : ℕ,
          ∫ z in A, (((n + 1 : ℕ) : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), extFn ψ (billiardFlowMap Q t z))
            ∂(componentMeasure Q v) = ∫ z in A, extFn ψ z ∂(componentMeasure Q v) := fun n =>
        havg_const ((n + 1 : ℕ) : ℝ) (by positivity)
      simp_rw [heq]
      exact tendsto_const_nhds
    have hres := tendsto_nhds_unique hconst_n htend_n
    rw [setIntegral_const, smul_eq_mul] at hres
    exact hres
  -- Extend `∫_A f dμ_v = μ_v.real A * ∫ f dμ_v` from `ψ ∈ D` to ALL `BoundedContinuousFunction`, hence to `1_A`!
  -- Wait: use `measure_eq_of_integral_eq_continuous` on the two finite measures `μ_v.restrict A` and `(μ_v A) • μ_v`!
  have hmeas_eq : (componentMeasure Q v).restrict A =
      (componentMeasure Q v A) • (componentMeasure Q v) := by
    -- If `μ_v A = 0`, both sides are `0`!
    by_cases hA0 : componentMeasure Q v A = 0
    · rw [Measure.restrict_eq_zero.mpr hA0, hA0, zero_smul]
    · -- Normalize both sides to probability measures and apply `measure_eq_of_integral_eq_continuous`!
      have hA_ne_top : componentMeasure Q v A ≠ ⊤ := measure_ne_top _ _
      let μ₁ : Measure (BilliardPhase d) := (componentMeasure Q v A)⁻¹ • (componentMeasure Q v).restrict A
      haveI : IsProbabilityMeasure μ₁ := ⟨by
        simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        exact ENNReal.inv_mul_cancel hA0 hA_ne_top⟩
      have hμ₁_eq : μ₁ = componentMeasure Q v := by
        refine measure_eq_of_integral_eq_continuous Q fun φ => ?_
        simp only [μ₁, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
        -- Show `∫_A φ dμ_v = μ_v.real A * ∫ φ dμ_v` by approximating `φ` on `CompSpace` by `ψ ∈ D`!
        let φC : C(CompSpace, ℝ) := ⟨fun p => φ (p.1.1, p.2),
          φ.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)⟩
        have hmem_z : ∀ᵐ z ∂(componentMeasure Q v), z.1 ∈ Q.carrier := by
          have hsupp : ∀ᵐ z ∂(componentMeasure Q v), z ∈ Q.carrier ×ˢ directionOrbit K v :=
            ae_iff.mpr (componentMeasure_compl_support_eq_zero Q v)
          exact hsupp.mono fun z hz => hz.1
        have hA_phi : ∫ z in A, φ z ∂(componentMeasure Q v) =
            (componentMeasure Q v).real A * ∫ z, φ z ∂(componentMeasure Q v) := by
          refine eq_of_forall_dist_le fun ε hε => ?_
          obtain ⟨ψ, hψD, hψ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense φC) (ε / 2) (half_pos hε)
          have hpt : ∀ p : CompSpace, |φ (p.1.1, p.2) - ψ p| ≤ ε / 2 := fun p => by
            have h1 : dist (φC p) (ψ p) ≤ dist φC ψ := ContinuousMap.dist_apply_le_dist p
            rw [Real.dist_eq] at h1; exact h1.trans hψ_dist.le
          have hi1 : Integrable φ (componentMeasure Q v) :=
            Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖ (Eventually.of_forall fun z => φ.norm_coe_le_norm z)
          have hi2 : Integrable (extFn ψ) (componentMeasure Q v) :=
            Integrable.of_bound (hext_meas ψ).aestronglyMeasurable ‖ψ‖
              (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hext_bdd ψ z)
          have hd1 : |(∫ z in A, φ z ∂(componentMeasure Q v)) - (∫ z in A, extFn ψ z ∂(componentMeasure Q v))| ≤ ε / 2 := by
            rw [← integral_sub hi1.integrableOn hi2.integrableOn]
            have hle := norm_integral_le_of_norm_le_const (μ := (componentMeasure Q v).restrict A)
              (f := fun z => φ z - extFn ψ z) (C := ε / 2) (by
                filter_upwards [ae_restrict_of_ae hmem_z] with z hz
                simpa [Real.norm_eq_abs, extFn, hz] using hpt (⟨z.1, hz⟩, z.2))
            have hA_le1 : (componentMeasure Q v).real A ≤ 1 := by
              rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)).trans (by simp)
            rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ] at hle
            rw [measureReal_def] at hA_le1
            exact le_trans hle (by nlinarith)
          have hd2 : |(∫ z, φ z ∂(componentMeasure Q v)) - (∫ z, extFn ψ z ∂(componentMeasure Q v))| ≤ ε / 2 := by
            rw [← integral_sub hi1 hi2]
            have hle := norm_integral_le_of_norm_le_const (μ := componentMeasure Q v)
              (f := fun z => φ z - extFn ψ z) (C := ε / 2) (by
                filter_upwards [hmem_z] with z hz
                simpa [Real.norm_eq_abs, extFn, hz] using hpt (⟨z.1, hz⟩, z.2))
            simpa [Real.norm_eq_abs] using hle
          have hA_le1 : (componentMeasure Q v).real A ≤ 1 := by
            rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)).trans (by simp)
          have hA_nonneg : 0 ≤ (componentMeasure Q v).real A := measureReal_nonneg
          rw [Real.dist_eq]
          have hsplit : (∫ z in A, φ z ∂(componentMeasure Q v)) - (componentMeasure Q v).real A * ∫ z, φ z ∂(componentMeasure Q v) =
              ((∫ z in A, φ z ∂(componentMeasure Q v)) - (∫ z in A, extFn ψ z ∂(componentMeasure Q v))) -
              (componentMeasure Q v).real A * ((∫ z, φ z ∂(componentMeasure Q v)) - (∫ z, extFn ψ z ∂(componentMeasure Q v))) := by
            rw [hA_eq_D ψ hψD]; ring
          rw [hsplit]
          calc _ ≤ |(∫ z in A, φ z ∂(componentMeasure Q v)) - (∫ z in A, extFn ψ z ∂(componentMeasure Q v))| +
                   |(componentMeasure Q v).real A * ((∫ z, φ z ∂(componentMeasure Q v)) - (∫ z, extFn ψ z ∂(componentMeasure Q v)))| :=
                abs_sub _ _
            _ ≤ ε / 2 + (componentMeasure Q v).real A * (ε / 2) := by
                rw [abs_mul, abs_of_nonneg hA_nonneg]
                exact add_le_add hd1 (mul_le_mul_of_nonneg_left hd2 hA_nonneg)
            _ ≤ ε / 2 + 1 * (ε / 2) := by nlinarith
            _ = ε := by ring
        rw [hA_phi, measureReal_def, ← mul_assoc,
          inv_mul_cancel₀ (ENNReal.toReal_pos hA0 hA_ne_top).ne', one_mul]
      calc (componentMeasure Q v).restrict A
          = (componentMeasure Q v A) • μ₁ := by
            simp only [μ₁, smul_smul, ENNReal.mul_inv_cancel hA0 hA_ne_top, one_smul]
        _ = (componentMeasure Q v A) • (componentMeasure Q v) := by rw [hμ₁_eq]
  -- Evaluate `hmeas_eq` at `A`: `μ_v A = (μ_v A) * (μ_v A)`!
  have hself : componentMeasure Q v A = componentMeasure Q v A * componentMeasure Q v A := by
    have h1 := congrArg (fun m : Measure (BilliardPhase d) => m A) hmeas_eq
    simpa [Measure.restrict_apply hAm, smul_apply, smul_eq_mul] using h1
  by_cases hA0 : componentMeasure Q v A = 0
  · exact Or.inl hA0
  · right
    have hA1 : componentMeasure Q v A = 1 := by
      have hne_top : componentMeasure Q v A ≠ ⊤ := measure_ne_top _ _
      have hto := congrArg ENNReal.toReal hself
      rw [ENNReal.toReal_mul] at hto
      have hpos : 0 < (componentMeasure Q v A).toReal := ENNReal.toReal_pos hA0 hne_top
      have h1 : (componentMeasure Q v A).toReal = 1 := by nlinarith
      exact (ENNReal.toReal_eq_one_iff _).mp h1
    have hsum := measure_add_measure_compl (μ := componentMeasure Q v) hAm
    rw [hA1, measure_univ] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)

end Corollary56

end PolyhedralBilliards
end
