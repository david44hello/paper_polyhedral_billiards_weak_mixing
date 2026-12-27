-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.BirkhoffErgodic
public import PolyhedralBilliards.MainResults
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorem 1.1: Uniform Distribution of Almost Every Polyhedral Billiard Orbit

Proves Theorem 1.1 (`thm:uniform`): for every bounded Euclidean polytope
`Q ⊂ ℝ^d` (`d ≥ 2`) with connected interior (convex or not), almost every initial state
`z ∈ Q × S^{d-1}` admits a complete nonsingular specular trajectory (`BilliardFlightChain Q z`)
whose positions `(billiardFlowMap Q t z).1` are uniformly distributed in `Q` for **all**
continuous functions on `Q` simultaneously:
  `lim_{T → ∞} T⁻¹ ∫_0^T φ((billiardFlowMap Q t z).1) dt = Vol_d(Q)⁻¹ ∫_Q φ(y) dy`.

Also exports shared polytope & specular-flow lemmas used by Corollaries 1.4, 5.5, and 5.6:
- `volume_frontier_polytope_eq_zero`, `volume_carrier_eq_interior`
- `BilliardFlightChain.continuous_pos`, `BilliardFlightChain.eval_mem_carrier`
- `billiardFlowMap_ae_shift_nat`
- `exists_strong_billiard_flow` (strongly continuous `Φ_Q` agreeing a.e. with `billiardFlowMap Q`
  with the full Theorem 1.3 spectral description)
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate Topology Classical
open MeasureTheory Set Metric Filter

section PolytopeVolumeAndContinuity

variable {d : ℕ} {hd : 2 ≤ d}

/-- The carrier of a `BoundedPolytope` is compact. -/
lemma isCompact_carrier_polytope (Q : BoundedPolytope d hd) : IsCompact Q.carrier := by
  rw [Q.carrier_eq]
  refine Q.simplices.finite_toSet.isCompact_biUnion fun s _ => ?_
  exact (Set.finite_range s.points).isCompact_convexHull (𝕜 := ℝ)

/-- The frontier of a `BoundedPolytope` has Lebesgue measure zero. -/
theorem volume_frontier_polytope_eq_zero (Q : BoundedPolytope d hd) :
    volume (frontier Q.carrier) = 0 := by
  have hsub : frontier Q.carrier ⊆
      ⋃ s ∈ Q.simplices, frontier (convexHull ℝ (Set.range s.points)) := by
    intro x hx
    rw [Q.carrier_eq] at hx
    have hcl : x ∈ ⋃ s ∈ Q.simplices, closure (convexHull ℝ (Set.range s.points)) := by
      have heq : closure (⋃ s ∈ Q.simplices, convexHull ℝ (Set.range s.points)) =
          ⋃ s ∈ Q.simplices, closure (convexHull ℝ (Set.range s.points)) :=
        Q.simplices.finite_toSet.closure_biUnion (f := fun s => convexHull ℝ (Set.range s.points))
      exact heq ▸ hx.1
    rcases Set.mem_iUnion₂.mp hcl with ⟨s, hs, hxs⟩
    refine Set.mem_iUnion₂.mpr ⟨s, hs, hxs, fun hint => hx.2 ?_⟩
    exact interior_mono (Set.subset_biUnion_of_mem hs) hint
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff Q.simplices.countable_toSet).mpr fun s _ => ?_
  exact (convex_convexHull ℝ (Set.range s.points)).addHaar_frontier (μ := volume)

/-- The Lebesgue measure of `Q.carrier` equals the Lebesgue measure of `interior Q.carrier`. -/
theorem volume_carrier_eq_interior (Q : BoundedPolytope d hd) :
    volume Q.carrier = volume (interior Q.carrier) := by
  have hcl : IsClosed Q.carrier := (isCompact_carrier_polytope Q).isClosed
  have hsplit : Q.carrier = interior Q.carrier ∪ frontier Q.carrier := by
    rw [frontier, hcl.closure_eq]
    exact (Set.union_diff_cancel interior_subset).symm
  have hdisj : Disjoint (interior Q.carrier) (frontier Q.carrier) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  conv_lhs => rw [hsplit]
  rw [measure_union hdisj isClosed_frontier.measurableSet,
    volume_frontier_polytope_eq_zero Q, add_zero]

/-- `volume.restrict Q.carrier = volume.restrict (interior Q.carrier)`. -/
theorem restrict_carrier_eq_interior (Q : BoundedPolytope d hd) :
    (volume : Measure (EuclideanVec d)).restrict Q.carrier =
      (volume : Measure (EuclideanVec d)).restrict (interior Q.carrier) := by
  have hcl : IsClosed Q.carrier := (isCompact_carrier_polytope Q).isClosed
  have hdiff : Q.carrier \ interior Q.carrier = frontier Q.carrier := by
    rw [frontier, hcl.closure_eq]
  have hnull : volume (Q.carrier \ interior Q.carrier) = 0 := by
    rw [hdiff]; exact volume_frontier_polytope_eq_zero Q
  exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hnull, by simp [Set.diff_eq_empty.mpr interior_subset]⟩)

/-- Normalized spatial probability measure `Vol_d(Q)⁻¹ dx|_Q`. -/
noncomputable def polytopeProbMeasure (Q : BoundedPolytope d hd) : Measure (EuclideanVec d) :=
  (volume (interior Q.carrier))⁻¹ • (volume.restrict (interior Q.carrier))

lemma isProbabilityMeasure_polytopeProbMeasure (Q : BoundedPolytope d hd) :
    IsProbabilityMeasure (polytopeProbMeasure Q) := by
  have hlt_top : volume (interior Q.carrier) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) (isCompact_carrier_polytope Q).measure_lt_top
  have hne_zero : volume (interior Q.carrier) ≠ 0 :=
    isOpen_interior.measure_ne_zero volume Q.nonempty_interior
  constructor
  simp only [polytopeProbMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hne_zero hlt_top.ne

lemma billiardMeasure_eq_prod (Q : BoundedPolytope d hd) :
    billiardMeasure Q = (polytopeProbMeasure Q).prod (sphereProbMeasure d) := rfl

lemma volume_carrier_pos (Q : BoundedPolytope d hd) : 0 < (volume Q.carrier).toReal := by
  rw [volume_carrier_eq_interior Q]
  have hne : volume (interior Q.carrier) ≠ 0 :=
    isOpen_interior.measure_ne_zero volume Q.nonempty_interior
  have hlt : volume (interior Q.carrier) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) (isCompact_carrier_polytope Q).measure_lt_top
  exact ENNReal.toReal_pos hne hlt.ne

lemma integral_polytopeProbMeasure (Q : BoundedPolytope d hd) (φ : EuclideanVec d → ℝ) :
    ∫ y, φ y ∂(polytopeProbMeasure Q) = (volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, φ y := by
  unfold polytopeProbMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← volume_carrier_eq_interior Q,
    ← restrict_carrier_eq_interior Q]

/-- Every point along a complete specular flight chain lies in `Q.carrier`. -/
theorem BilliardFlightChain.eval_mem_carrier (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) (t : ℝ) :
    (c.eval Q t).1 ∈ Q.carrier := by
  obtain ⟨k, hlo, hhi⟩ := (c.existsUnique_interval Q t).exists
  rw [c.eval_eq_of_interval Q hlo hhi]
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · simp only [sub_self, zero_smul, add_zero]
    exact (isCompact_carrier_polytope Q).isClosed.closure_eq ▸ (c.on_facet k).2.1.1
  · exact interior_subset (c.inside k t hlt hhi)

/-- The position `t ↦ (c.eval Q t).1` along any complete specular flight chain is continuous on `ℝ`. -/
theorem BilliardFlightChain.continuous_pos (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) :
    Continuous (fun t : ℝ => (c.eval Q t).1) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨k, hlo, hhi⟩ := (c.existsUnique_interval Q t₀).exists
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · -- `t₀ = c.time k`: glue left limit on `(c.time (k - 1), c.time k]` and right limit on `[c.time k, c.time (k + 1))`.
    have hprev : c.time (k - 1) < c.time k := c.strictMono_time (sub_one_lt k)
    have hcont_right : ContinuousWithinAt (fun t : ℝ => (c.eval Q t).1) (Set.Ici (c.time k)) (c.time k) := by
      have hlin : ContinuousWithinAt
          (fun t : ℝ => c.point k + (t - c.time k) • (c.dir k).1) (Set.Ici (c.time k)) (c.time k) :=
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).continuousWithinAt
      refine hlin.congr_of_eventuallyEq ?_ (by rw [c.eval_eq_of_interval Q le_rfl hhi])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin] with t ht1 ht2
      rw [c.eval_eq_of_interval Q ht2 ht1]
    have hcont_left : ContinuousWithinAt (fun t : ℝ => (c.eval Q t).1) (Set.Iic (c.time k)) (c.time k) := by
      have hlin : ContinuousWithinAt
          (fun t : ℝ => c.point (k - 1) + (t - c.time (k - 1)) • (c.dir (k - 1)).1)
          (Set.Iic (c.time k)) (c.time k) :=
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).continuousWithinAt
      have hval_k : (c.eval Q (c.time k)).1 =
          c.point (k - 1) + (c.time k - c.time (k - 1)) • (c.dir (k - 1)).1 := by
        rw [c.eval_eq_of_interval Q le_rfl hhi]
        simp only [sub_self, zero_smul, add_zero]
        have hfl := c.flight (k - 1)
        have hadd : k - 1 + 1 = k := by ring
        rw [hadd] at hfl
        exact hfl
      refine hlin.congr_of_eventuallyEq ?_ hval_k
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hprev), self_mem_nhdsWithin] with t ht1 ht2
      rcases eq_or_lt_of_le ht2 with rfl | htlt
      · exact hval_k
      · have hadd : k - 1 + 1 = k := by ring
        rw [c.eval_eq_of_interval Q (le_of_lt ht1) (hadd.symm ▸ htlt)]
    exact continuousAt_iff_continuous_left_right.mpr ⟨hcont_left, hcont_right⟩
  · -- `c.time k < t₀ < c.time (k + 1)`: locally affine on `(c.time k, c.time (k + 1))`.
    have hlin : ContinuousAt (fun t : ℝ => c.point k + (t - c.time k) • (c.dir k).1) t₀ :=
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).continuousAt
    refine hlin.congr ?_
    filter_upwards [Ioo_mem_nhds hlt hhi] with t ht
    rw [c.eval_eq_of_interval Q ht.1.le ht.2]

/-- The full phase-space trajectory `t ↦ billiardFlowMap Q t z` is right-continuous at every `t₀`
    for every regular `z ∈ RegularBilliardSet Q`. -/
theorem BilliardFlightChain.rightContinuous_eval (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) (t₀ : ℝ) :
    Tendsto (fun t : ℝ => c.eval Q t) (𝓝[≥] t₀) (𝓝 (c.eval Q t₀)) := by
  obtain ⟨k, hlo, hhi⟩ := (c.existsUnique_interval Q t₀).exists
  have hlin : Tendsto (fun t : ℝ => (c.point k + (t - c.time k) • (c.dir k).1, c.dir k))
      (𝓝[≥] t₀) (𝓝 (c.eval Q t₀)) := by
    rw [c.eval_eq_of_interval Q hlo hhi]
    exact (((continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).prodMk
      continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine hlin.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhi), self_mem_nhdsWithin] with t ht1 ht2
  exact (c.eval_eq_of_interval Q (le_trans hlo ht2) ht1).symm

/-- For every `z` with a flight chain `c`, `t ↦ φ (billiardFlowMap Q t z)` is interval-integrable
    on every `[a, b]` for every continuous `φ : BilliardPhase d → ℝ` (piecewise continuous with
    finitely many jumps). -/
theorem BilliardFlightChain.intervalIntegrable_comp (Q : BoundedPolytope d hd) {z : BilliardPhase d}
    (c : BilliardFlightChain Q z) {φ : BilliardPhase d → ℝ}
    (hφ : ContinuousOn φ (Q.carrier ×ˢ Set.univ)) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => φ (c.eval Q t)) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  obtain ⟨k₁, hk₁⟩ := c.unbounded_below a
  obtain ⟨k₂, hk₂⟩ := c.unbounded_above b
  have hk₁₂ : k₁ < k₂ := c.strictMono_time.lt_iff_lt.mp (lt_of_lt_of_le hk₁ (le_trans hab hk₂.le))
  -- Prove interval integrability on `[c.time k₁, c.time (k₁ + n)]` by induction on `n : ℕ`.
  have hstep : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ => φ (c.eval Q t)) volume (c.time k) (c.time (k + 1)) := by
    intro k
    let f_k : ℝ → BilliardPhase d := fun t => (c.point k + (t - c.time k) • (c.dir k).1, c.dir k)
    have hf_cont : Continuous f_k :=
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).prodMk
        continuous_const
    have hf_mem : ∀ t ∈ Set.Icc (c.time k) (c.time (k + 1)), (f_k t).1 ∈ Q.carrier := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · simp only [f_k, sub_self, zero_smul, add_zero]
        exact (isCompact_carrier_polytope Q).isClosed.closure_eq ▸ (c.on_facet k).2.1.1
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · simp only [f_k, ← c.flight k]
          exact (isCompact_carrier_polytope Q).isClosed.closure_eq ▸ (c.on_facet (k + 1)).2.1.1
        · exact interior_subset (c.inside k t h1 h2)
    have hcont_comp : ContinuousOn (fun t => φ (f_k t)) (Set.Icc (c.time k) (c.time (k + 1))) :=
      hφ.comp hf_cont.continuousOn fun t ht => ⟨hf_mem t ht, Set.mem_univ _⟩
    have hint_fk : IntervalIntegrable (fun t => φ (f_k t)) volume (c.time k) (c.time (k + 1)) :=
      hcont_comp.intervalIntegrable_of_Icc (c.strictMono_time (lt_add_one k)).le
    refine hint_fk.congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ c.time (k + 1) := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t hne_t ht_mem
    rw [Set.uIoc_of_le (c.strictMono_time (lt_add_one k)).le] at ht_mem
    have hlt : t < c.time (k + 1) := lt_of_le_of_ne ht_mem.2 hne_t
    rw [c.eval_eq_of_interval Q ht_mem.1.le hlt]
  have hind : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => φ (c.eval Q t)) volume
      (c.time k₁) (c.time (k₁ + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : k₁ + (n + 1 : ℕ) = (k₁ + n) + 1 := by omega
      rw [hcast]
      exact ih.trans (hstep (k₁ + n))
  let n : ℕ := (k₂ - k₁).toNat
  have hn : k₁ + n = k₂ := by omega
  have hbig := hind n
  rw [hn] at hbig
  refine hbig.mono_set ?_
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (c.strictMono_time hk₁₂).le]
  exact Set.Icc_subset_Icc hk₁.le hk₂.le

end PolytopeVolumeAndContinuity

/-! ## Strongly Continuous Billiard Flow and Integer-Shift Compatibility -/

section StrongBilliardFlow

variable {d : ℕ} {hd : 2 ≤ d}

/-- `theorem_1_3_polytope_spectrum` together with strong continuity of the Koopman group `Φ_Q`
    (inherited isometrically from the double `M = D(Q)` via `lpPullback π hπ`). -/
theorem exists_strong_billiard_flow (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q),
      Φ_Q.StronglyContinuousKoopman ∧
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      (∀ lam : ℝ, lam ≠ 0 → Φ_Q.eigenspace lam = ⊥) ∧
      (∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 ↔
        ∃ c ∈ sphereInvariantSubspace d (facetReflectionGroup Q),
          g =ᵐ[billiardMeasure Q] fun p => c p.2) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  obtain ⟨M, _, ν, hν, Φ_M, Φ_Q, π, hπ, hcomm, x₀, c₀, hc₀, hx₀, hol, dev, r₀,
    hν_chart, hstrong_M, hflow_reg, hSO, _, hdeck, hdev_loc, hc₀_pre, hbase1, hc₀_tgt, hπ_c₀, hagree,
    hr₀_mem, hr₀_det, hhol, hdeck_char⟩ := general_polytope_double_prop_2_6_canonical Q
  have hstrong_Q : Φ_Q.StronglyContinuousKoopman := by
    intro g
    have hcont_M := hstrong_M (MeasurePreservingFlow.lpPullback π hπ g)
    have hisom : Isometry (MeasurePreservingFlow.lpPullback π hπ) :=
      (MeasurePreservingFlow.lpPullback π hπ).isometry
    have heq : (fun t => MeasurePreservingFlow.lpPullback π hπ (Φ_Q.koopmanOp t g)) =
        fun t => Φ_M.koopmanOp t (MeasurePreservingFlow.lpPullback π hπ g) :=
      funext fun t => (MeasurePreservingFlow.koopmanOp_lpPullback Φ_M Φ_Q π hπ hcomm t g).symm
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_M.continuousAt ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [← hisom.dist_eq, congrFun heq t, congrFun heq t₀]
    exact hball ht
  have hne := flatBounds M
  have h12a_M : ∀ (lam : ℝ) (f : Lp ℂ 2 ν), f ∈ Φ_M.eigenspace lam → HasLocalPlaneWave M lam f :=
    proposition_4_1_flat_cone d hd M hne ν hν Φ_M hν_chart hstrong_M hflow_reg
  obtain ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line, _⟩ := hflow_reg
  have hgeo := exists_isFlatGeodesic_of_flow_straight M Φ_M
    ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line⟩
  have hnonzero_M : ∀ lam : ℝ, lam ≠ 0 → Φ_M.eigenspace lam = ⊥ :=
    theorem_1_2_b_nonzero M hne Φ_M hν_chart hgeo h12a_M
  obtain ⟨e₀, he₀⟩ := theorem_1_2_b_zero_canonical M hne Φ_M hν_chart
    ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line⟩ x₀ c₀ hc₀ hx₀ hol dev hSO hdeck hdev_loc
    hc₀_pre hbase1 (h12a_M 0)
  have hhol' : holonomyLinearSubgroup hol =
      orientPreservingSubgroup (facetReflectionGroup Q) := hhol
  have hspace : sphereInvariantSubspace d (holonomyLinearSubgroup hol) = sphereInvariantSubspace d
      (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure := by
    rw [hhol']
    exact sphereInvariantSubspace_topologicalClosure (by omega) _
  let e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d
      (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure :=
    e₀.trans (LinearIsometryEquiv.ofEq _ _ hspace)
  have he_M : ∀ f : Φ_M.eigenspace 0, ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c₀.source),
      f.1 z = (e_M f).1 (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2 := he₀
  have h_deck := hdeck_char e_M he_M
  let pb := MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0
  have hdir_meas : ∀ c : Lp ℂ 2 (sphereProbMeasure d),
      AEStronglyMeasurable (fun p : BilliardPhase d => c p.2) (billiardMeasure Q) := fun c =>
    (Lp.aestronglyMeasurable c).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hdir : ∀ g : Φ_Q.eigenspace 0,
      g.1 =ᵐ[billiardMeasure Q] fun p => (e_M (pb g)).1 p.2 := by
    intro g
    refine ae_eq_billiard_of_ae_eq_chart M hne hν_chart Q c₀ hc₀ hc₀_tgt hπ hπ_c₀
      (Lp.aestronglyMeasurable g.1) (hdir_meas _) ?_
    have hpull : ((pb g).1 : UnitTangent M → ℂ) =ᵐ[ν] fun z => g.1 (π z) :=
      Lp.coeFn_compMeasurePreserving g.1 hπ
    filter_upwards [hpull, he_M (pb g)] with z h1 h2 hz
    rw [← h1, h2 hz, hπ_c₀ z hz]
  have hprecise : ∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 ↔
      ∃ c ∈ sphereInvariantSubspace d (facetReflectionGroup Q),
        g =ᵐ[billiardMeasure Q] fun p => c p.2 := by
    intro g
    constructor
    · intro hg
      refine ⟨(e_M (pb ⟨g, hg⟩)).1, ?_, hdir ⟨g, hg⟩⟩
      exact isSphereInvariant_of_orientPreserving_and_refl (facetReflectionGroup Q) hr₀_mem hr₀_det
        (fun h hh => (e_M (pb ⟨g, hg⟩)).2 h (Subgroup.le_topologicalClosure _ hh))
        ((h_deck (pb ⟨g, hg⟩)).mp ⟨⟨g, hg⟩, rfl⟩)
    · rintro ⟨c, hc, hgc⟩
      have hcG : c ∈ sphereInvariantSubspace d
          (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure :=
        isSphereInvariant_topologicalClosure (by omega) _ fun h hh => hc h hh.1
      have hef : e_M (e_M.symm ⟨c, hcG⟩) = ⟨c, hcG⟩ := e_M.apply_symm_apply _
      obtain ⟨g', hg'⟩ := (h_deck (e_M.symm ⟨c, hcG⟩)).mpr (by rw [hef]; exact hc r₀ hr₀_mem)
      have hg'_dir : g'.1 =ᵐ[billiardMeasure Q] fun p => c p.2 := by
        have h1 := hdir g'
        rw [show pb g' = e_M.symm ⟨c, hcG⟩ from hg', hef] at h1
        exact h1
      have hgg' : g = g'.1 := Lp.ext (hgc.trans hg'_dir.symm)
      rw [hgg']
      exact g'.2
  have h13a := theorem_1_3_a_from_double Q Φ_M Φ_Q π hπ hcomm r₀ hr₀_mem hr₀_det hnonzero_M e_M h_deck
  exact ⟨Φ_Q, hstrong_Q, hagree, h13a.1, hprecise⟩

/-- For any fixed time `t`, almost no billiard state has `t` as a collision time. -/
lemma billiardFlowMap_ae_not_collision_time (Q : BoundedPolytope d hd)
    [IsProbabilityMeasure (billiardMeasure Q)]
    (Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q))
    (hagree : ∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t)
    (t : ℝ) :
    ∀ᵐ z ∂(billiardMeasure Q), ∀ (c : BilliardFlightChain Q z) (k : ℤ), t ≠ c.time k := by
  have hint_full : ∀ᵐ z ∂(billiardMeasure Q), z.1 ∈ interior Q.carrier := by
    rw [billiardMeasure_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_smul_measure (ae_restrict_mem isOpen_interior.measurableSet) _)
  have hint_t : ∀ᵐ z ∂(billiardMeasure Q), (Φ_Q.flow t z).1 ∈ interior Q.carrier :=
    (Φ_Q.measurePreserving t).quasiMeasurePreserving.ae hint_full
  filter_upwards [hagree t, hint_t] with z hzt hint c k htk
  have heval : (billiardFlowMap Q t z).1 = c.point k := by
    rw [billiardFlowMap_eq_eval Q c t, htk,
      c.eval_eq_of_interval Q le_rfl (c.strictMono_time (lt_add_one k))]
    simp
  rw [hzt, heval] at hint
  exact (c.on_facet k).2.1.2 hint

/-- Almost every billiard state `z` admits a complete specular flight chain with no integer
    collision times and satisfies `billiardFlowMap Q (n + s) z = billiardFlowMap Q s ((Φ_Q.flow 1)^[n] z)`
    for all `n : ℕ` and all `s : ℝ`. -/
theorem billiardFlowMap_ae_shift_nat (Q : BoundedPolytope d hd)
    [IsProbabilityMeasure (billiardMeasure Q)]
    (Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q))
    (hagree : ∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) :
    ∀ᵐ z ∂(billiardMeasure Q),
      Nonempty (BilliardFlightChain Q z) ∧
      (∀ (c : BilliardFlightChain Q z) (n : ℕ) (k : ℤ), (n : ℝ) ≠ c.time k) ∧
      (∀ (n : ℕ) (s : ℝ),
        billiardFlowMap Q ((n : ℝ) + s) z = billiardFlowMap Q s ((Φ_Q.flow 1)^[n] z)) := by
  have hno_nat : ∀ᵐ z ∂(billiardMeasure Q),
      ∀ (n : ℕ) (c : BilliardFlightChain Q z) (k : ℤ), (n : ℝ) ≠ c.time k :=
    ae_all_iff.mpr fun n => billiardFlowMap_ae_not_collision_time Q Φ_Q hagree (n : ℝ)
  have hiter_eq : ∀ n : ℕ,
      (fun z => (Φ_Q.flow 1)^[n] z) =ᵐ[billiardMeasure Q] (fun z => billiardFlowMap Q (n : ℝ) z) := by
    intro n
    induction n with
    | zero =>
      filter_upwards with z
      simp [billiardFlowMap_zero]
    | succ n ih =>
      have h1 := (Φ_Q.measurePreserving 1).quasiMeasurePreserving.ae ih
      have h2 := hagree 1
      have h3 := billiard_flights_ae Q
      have h4 := billiardFlowMap_ae_not_collision_time Q Φ_Q hagree 1
      filter_upwards [h1, h2, h3, h4] with z hz1 hz2 ⟨c⟩ hnc1
      rw [Function.iterate_succ_apply, hz1, hz2,
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        billiardFlowMap_add Q c (n : ℝ) 1 (hnc1 c)]
  filter_upwards [billiard_flights_ae Q, hno_nat, ae_all_iff.mpr hiter_eq] with z ⟨c⟩ hnc hiter
  refine ⟨⟨c⟩, fun c' n k => hnc n c' k, fun n s => ?_⟩
  rw [hiter n, add_comm (n : ℝ) s]
  exact billiardFlowMap_add Q c s (n : ℝ) (hnc n c)

end StrongBilliardFlow

/-! ## Theorem 1.1: Uniform Distribution of Almost Every Polyhedral Billiard Orbit -/

section Theorem11

variable {d : ℕ} {hd : 2 ≤ d}

/-- **Theorem 1.1 (Uniform distribution of almost every polyhedral billiard orbit).**
    For any bounded polytope `Q ⊂ ℝ^d` (`d ≥ 2`) with connected interior (convex or not),
    almost every initial state `z` admits a complete nonsingular specular trajectory whose
    positions are uniformly distributed in `Q` for every continuous function `φ` on `Q`
    simultaneously. -/
theorem theorem_1_1_uniform_distribution (Q : BoundedPolytope d hd) :
    ∀ᵐ z ∂(billiardMeasure Q),
      Nonempty (BilliardFlightChain Q z) ∧
      ∀ (φ : EuclideanVec d → ℝ), ContinuousOn φ Q.carrier →
        Tendsto
          (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, φ (billiardFlowMap Q t z).1)
          atTop
          (𝓝 ((volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, φ y)) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  letI : IsProbabilityMeasure (polytopeProbMeasure Q) := isProbabilityMeasure_polytopeProbMeasure Q
  letI : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure (by omega)
  letI : CompactSpace Q.carrier := isCompact_iff_compactSpace.mp (isCompact_carrier_polytope Q)
  obtain ⟨Φ_Q, hstrong, hagree, hno_nz, hE0⟩ := exists_strong_billiard_flow Q
  have hshift := billiardFlowMap_ae_shift_nat Q Φ_Q hagree
  -- Choose a countable dense family `D ⊆ C(Q.carrier, ℝ)`.
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(Q.carrier, ℝ)
  -- For each `ψ ∈ C(Q.carrier, ℝ)`, prove a.e. convergence of time averages to the spatial mean!
  have hsingle : ∀ ψ : C(Q.carrier, ℝ),
      ∀ᵐ z ∂(billiardMeasure Q),
        Tendsto (fun T : ℝ =>
            T⁻¹ * ∫ t in (0 : ℝ)..T,
              (if h : (billiardFlowMap Q t z).1 ∈ Q.carrier then ψ ⟨_, h⟩ else 0))
          atTop
          (𝓝 ((volume Q.carrier).toReal⁻¹ *
            ∫ y in Q.carrier, (if h : y ∈ Q.carrier then ψ ⟨y, h⟩ else 0))) := by
    intro ψ
    let φ : EuclideanVec d → ℝ := fun y => if h : y ∈ Q.carrier then ψ ⟨y, h⟩ else 0
    have hφ_contOn : ContinuousOn φ Q.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : Q.carrier.domRestrict φ = ψ := by
        funext ⟨y, hy⟩; simp [φ, hy]
      rw [hres]
      exact ψ.continuous
    have hφ_meas : Measurable φ := by
      have hcl : IsClosed Q.carrier := (isCompact_carrier_polytope Q).isClosed
      refine measurable_of_isOpen fun U hU => ?_
      have hsplit : φ ⁻¹' U = (Subtype.val '' (ψ ⁻¹' U)) ∪ (Q.carrierᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
        ext y
        by_cases hy : y ∈ Q.carrier
        · simp only [Set.mem_preimage, φ, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
          exact ⟨fun h => ⟨⟨y, hy⟩, h, rfl⟩, fun ⟨⟨y', _⟩, h, heq⟩ => heq ▸ h⟩
        · simp only [Set.mem_preimage, φ, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
          constructor
          · intro h; right; simp [h]
          · rintro (⟨⟨y', hy'⟩, _, rfl⟩ | h)
            · exact absurd hy' hy
            · split_ifs at h with h0; exact h0; exact absurd h (Set.notMem_empty _)
      rw [hsplit]
      refine MeasurableSet.union ?_ (hcl.measurableSet.compl.inter (by split_ifs <;> simp))
      exact (MeasurableEmbedding.subtype_coe hcl.measurableSet).measurableSet_image.mpr
        (hU.preimage ψ.continuous).measurableSet
    set C : ℝ := ‖ψ‖
    have hC : 0 ≤ C := norm_nonneg ψ
    have hφ_bdd : ∀ y, |φ y| ≤ C := fun y => by
      dsimp only [φ]
      split_ifs with hy
      · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ ⟨y, hy⟩
      · simpa using hC
    set mean : ℝ := (volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, φ y
    have hmean_eq : mean = ∫ y, φ y ∂(polytopeProbMeasure Q) := (integral_polytopeProbMeasure Q φ).symm
    let F : BilliardPhase d → ℝ := fun z => φ z.1
    let g : BilliardPhase d → ℝ := fun _ => mean
    let γ : ℝ → BilliardPhase d → ℝ := fun t z => φ (billiardFlowMap Q t z).1
    have hF_meas : AEStronglyMeasurable F (billiardMeasure Q) :=
      (hφ_meas.comp measurable_fst).aestronglyMeasurable
    have hF_bdd : ∀ᵐ z ∂(billiardMeasure Q), |F z| ≤ C := Eventually.of_forall fun z => hφ_bdd z.1
    have hg_lp : MemLp g 2 (billiardMeasure Q) := memLp_const mean
    have hg_inv : ∀ t : ℝ, (g ∘ Φ_Q.flow t) =ᵐ[billiardMeasure Q] g := fun _ => EventuallyEq.rfl
    -- Orthogonality of `F - mean` to `Φ_Q.eigenspace 0` (by `hE0` + Fubini!).
    have horth : ∀ h : Lp ℂ 2 (billiardMeasure Q), h ∈ Φ_Q.eigenspace 0 →
        ∫ z, ((F z - g z : ℝ) : ℂ) * conj (h z) ∂(billiardMeasure Q) = 0 := by
      intro h hh
      obtain ⟨c, _, hhc⟩ := (hE0 h).mp hh
      have hcongr : ∫ z, ((F z - g z : ℝ) : ℂ) * conj (h z) ∂(billiardMeasure Q) =
          ∫ z, ((φ z.1 - mean : ℝ) : ℂ) * conj (c z.2) ∂((polytopeProbMeasure Q).prod (sphereProbMeasure d)) := by
        rw [← billiardMeasure_eq_prod]
        refine integral_congr_ae ?_
        filter_upwards [hhc] with z hz
        rw [hz]
      rw [hcongr, integral_prod_mul (f := fun y : EuclideanVec d => ((φ y - mean : ℝ) : ℂ))
        (g := fun v : Metric.sphere (0 : EuclideanVec d) 1 => conj (c v))]
      have hfirst0 : ∫ y, ((φ y - mean : ℝ) : ℂ) ∂(polytopeProbMeasure Q) = 0 := by
        have hint_φ : Integrable φ (polytopeProbMeasure Q) :=
          Integrable.of_bound hφ_meas.aestronglyMeasurable C
            (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hφ_bdd y)
        have hre : ∫ y, (φ y - mean) ∂(polytopeProbMeasure Q) = 0 := by
          rw [integral_sub hint_φ (integrable_const mean), integral_const, probReal_univ, one_smul,
            hmean_eq, sub_self]
        have hlift : ∫ y, ((φ y - mean : ℝ) : ℂ) ∂(polytopeProbMeasure Q) =
            ((∫ y, (φ y - mean) ∂(polytopeProbMeasure Q) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hint_φ.sub (integrable_const mean))
        rw [hlift, hre, Complex.ofReal_zero]
      rw [hfirst0, zero_mul]
    have hγ_bdd : ∀ᵐ z ∂(billiardMeasure Q), ∀ t ≥ (0 : ℝ), |γ t z| ≤ C :=
      Eventually.of_forall fun z t _ => hφ_bdd _
    have hγ_rc : ∀ᵐ z ∂(billiardMeasure Q), ∀ s ≥ (0 : ℝ),
        Tendsto (fun u => γ u z) (𝓝[≥] s) (𝓝 (γ s z)) := by
      filter_upwards [billiard_flights_ae Q] with z ⟨c⟩ s _
      have hcont : Continuous (fun u : ℝ => γ u z) := by
        have hpos_eq : (fun u : ℝ => γ u z) = fun u => φ (c.eval Q u).1 := by
          ext u; simp [γ, billiardFlowMap_eq_eval Q c u]
        rw [hpos_eq]
        exact hφ_contOn.comp_continuous (c.continuous_pos Q) (c.eval_mem_carrier Q)
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hγ_int : ∀ᵐ z ∂(billiardMeasure Q), ∀ T ≥ (0 : ℝ),
        IntervalIntegrable (fun t => γ t z) volume 0 T := by
      filter_upwards [billiard_flights_ae Q] with z ⟨c⟩ T _
      have hpos_eq : (fun u : ℝ => γ u z) = fun u => φ (c.eval Q u).1 := by
        ext u; simp [γ, billiardFlowMap_eq_eval Q c u]
      rw [hpos_eq]
      exact (hφ_contOn.comp_continuous (c.continuous_pos Q) (c.eval_mem_carrier Q)).intervalIntegrable 0 T
    have hγ_ae : ∀ t : ℝ, (fun z => γ t z) =ᵐ[billiardMeasure Q] (fun z => F (Φ_Q.flow t z)) := by
      intro t
      filter_upwards [hagree t] with z hz
      simp [γ, F, hz]
    have hγ_shift : ∀ᵐ z ∂(billiardMeasure Q), ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        γ ((n : ℝ) + s) z = γ s ((Φ_Q.flow 1)^[n] z) := by
      filter_upwards [hshift] with z ⟨_, _, hsh⟩ n s _
      simp only [γ, hsh n s]
    exact tendsto_timeAvg_of_no_nonzero_eig Φ_Q hstrong hno_nz F g γ C hC
      hF_meas hF_bdd hg_lp hg_inv horth hγ_bdd hγ_rc hγ_int hγ_ae hγ_shift
  -- Intersect over the countable dense family `D` and the regular set.
  have hall_D : ∀ᵐ z ∂(billiardMeasure Q), ∀ ψ ∈ D,
      Tendsto (fun T : ℝ =>
          T⁻¹ * ∫ t in (0 : ℝ)..T,
            (if h : (billiardFlowMap Q t z).1 ∈ Q.carrier then ψ ⟨_, h⟩ else 0))
        atTop
        (𝓝 ((volume Q.carrier).toReal⁻¹ *
          ∫ y in Q.carrier, (if h : y ∈ Q.carrier then ψ ⟨y, h⟩ else 0))) :=
    (ae_ball_iff hD_count).mpr fun ψ _ => hsingle ψ
  filter_upwards [billiard_flights_ae Q, hall_D] with z ⟨c⟩ hzD
  refine ⟨⟨c⟩, fun φ hφ => ?_⟩
  let fC : C(Q.carrier, ℝ) := ⟨Q.carrier.domRestrict φ, continuousOn_iff_continuous_domRestrict.mp hφ⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψD, hψ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense fC) (ε / 3) (by positivity)
  have hdiff_pt : ∀ y (hy : y ∈ Q.carrier), |φ y - ψ ⟨y, hy⟩| < ε / 3 := fun y hy => by
    have h1 : dist (fC ⟨y, hy⟩) (ψ ⟨y, hy⟩) ≤ dist fC ψ :=
      ContinuousMap.dist_apply_le_dist (⟨y, hy⟩ : Q.carrier)
    have h2 : dist (fC ⟨y, hy⟩) (ψ ⟨y, hy⟩) = |φ y - ψ ⟨y, hy⟩| := by
      simp [fC, Real.dist_eq]
    linarith
  have hmean_diff : |((volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, φ y) -
      ((volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, (if h : y ∈ Q.carrier then ψ ⟨y, h⟩ else 0))| ≤
      ε / 3 := by
    let ψext : EuclideanVec d → ℝ := fun y => if h : y ∈ Q.carrier then ψ ⟨y, h⟩ else 0
    rw [← integral_polytopeProbMeasure Q φ, ← integral_polytopeProbMeasure Q ψext]
    have hint1 : Integrable φ (polytopeProbMeasure Q) := by
      have hint_cc : IntegrableOn φ Q.carrier volume :=
        hφ.integrableOn_compact (isCompact_carrier_polytope Q)
      unfold polytopeProbMeasure
      rw [← restrict_carrier_eq_interior Q]
      exact hint_cc.smul_measure (ENNReal.inv_ne_top.mpr (isOpen_interior.measure_ne_zero volume Q.nonempty_interior))
    have hint2 : Integrable ψext (polytopeProbMeasure Q) := by
      have hcont2 : ContinuousOn ψext Q.carrier := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : Q.carrier.domRestrict ψext = ψ := by funext ⟨y, hy⟩; simp [ψext, hy]
        rw [this]; exact ψ.continuous
      have hint_cc : IntegrableOn ψext Q.carrier volume :=
        hcont2.integrableOn_compact (isCompact_carrier_polytope Q)
      unfold polytopeProbMeasure
      rw [← restrict_carrier_eq_interior Q]
      exact hint_cc.smul_measure (ENNReal.inv_ne_top.mpr (isOpen_interior.measure_ne_zero volume Q.nonempty_interior))
    rw [← integral_sub hint1 hint2]
    have hnorm := norm_integral_le_of_norm_le_const (μ := polytopeProbMeasure Q)
      (f := fun y => φ y - ψext y) (C := ε / 3) (by
        have hmem : ∀ᵐ y ∂(polytopeProbMeasure Q), y ∈ Q.carrier := by
          unfold polytopeProbMeasure
          rw [← restrict_carrier_eq_interior Q]
          exact Measure.ae_smul_measure (ae_restrict_mem (isCompact_carrier_polytope Q).isClosed.measurableSet) _
        filter_upwards [hmem] with y hy
        simpa [Real.norm_eq_abs, ψext, hy] using (hdiff_pt y hy).le)
    simpa [Real.norm_eq_abs] using hnorm
  filter_upwards [Metric.tendsto_nhds.mp (hzD ψ hψD) (ε / 3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with T hTψ hT_pos
  let ψext : EuclideanVec d → ℝ := fun y => if h : y ∈ Q.carrier then ψ ⟨y, h⟩ else 0
  have hcont_φ : Continuous (fun t : ℝ => φ (billiardFlowMap Q t z).1) := by
    have heq : (fun t : ℝ => φ (billiardFlowMap Q t z).1) = fun t => φ (c.eval Q t).1 := by
      ext t; simp [billiardFlowMap_eq_eval Q c t]
    rw [heq]
    exact hφ.comp_continuous (c.continuous_pos Q) (c.eval_mem_carrier Q)
  have hcont_ψ : Continuous (fun t : ℝ => ψext (billiardFlowMap Q t z).1) := by
    have heq : (fun t : ℝ => ψext (billiardFlowMap Q t z).1) = fun t => ψ ⟨(c.eval Q t).1, c.eval_mem_carrier Q t⟩ := by
      ext t; simp [ψext, billiardFlowMap_eq_eval Q c t, c.eval_mem_carrier Q t]
    rw [heq]
    exact ψ.continuous.comp ((c.continuous_pos Q).subtype_mk (c.eval_mem_carrier Q))
  have havg_diff : |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (billiardFlowMap Q t z).1) -
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (billiardFlowMap Q t z).1)| ≤ ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_φ.intervalIntegrable 0 T)
      (hcont_ψ.intervalIntegrable 0 T), abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun t => φ (billiardFlowMap Q t z).1 - ψext (billiardFlowMap Q t z).1) (C := ε / 3)
      fun t _ => by
        have hmem : (billiardFlowMap Q t z).1 ∈ Q.carrier := by
          rw [billiardFlowMap_eq_eval Q c t]; exact c.eval_mem_carrier Q t
        simpa [Real.norm_eq_abs, ψext, hmem] using (hdiff_pt _ hmem).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hle
    calc T⁻¹ * |∫ t in (0 : ℝ)..T, (φ (billiardFlowMap Q t z).1 - ψext (billiardFlowMap Q t z).1)|
        ≤ T⁻¹ * (ε / 3 * T) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT_pos.le)
      _ = ε / 3 := by field_simp [hT_pos.ne']
  rw [Real.dist_eq] at hTψ ⊢
  set mφ : ℝ := (volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, φ y
  set mψ : ℝ := (volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, ψext y
  calc |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (billiardFlowMap Q t z).1) - mφ|
      = |((T⁻¹ * ∫ t in (0 : ℝ)..T, φ (billiardFlowMap Q t z).1) -
            (T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (billiardFlowMap Q t z).1)) +
          ((T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (billiardFlowMap Q t z).1) - mψ) +
          (mψ - mφ)| := by ring_nf
    _ ≤ |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (billiardFlowMap Q t z).1) -
            (T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (billiardFlowMap Q t z).1)| +
        |(T⁻¹ * ∫ t in (0 : ℝ)..T, ψext (billiardFlowMap Q t z).1) - mψ| +
        |mψ - mφ| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [abs_sub_comm mψ mφ]
      linarith
    _ = ε := by ring

/-- **Center-of-mass specialization of Theorem 1.1.**
    For almost every initial state, the time average of every coordinate of the billiard position
    converges to the corresponding coordinate of the center of mass of `Q`. -/
theorem theorem_1_1_center_of_mass (Q : BoundedPolytope d hd) :
    ∀ᵐ z ∂(billiardMeasure Q),
      Nonempty (BilliardFlightChain Q z) ∧
      ∀ i : Fin d,
        Tendsto
          (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (billiardFlowMap Q t z).1 i)
          atTop
          (𝓝 ((volume Q.carrier).toReal⁻¹ * ∫ y in Q.carrier, y i)) := by
  filter_upwards [theorem_1_1_uniform_distribution Q] with z ⟨hchain, hunif⟩
  refine ⟨hchain, fun i => hunif (fun y => y i) ?_⟩
  exact (EuclideanSpace.proj i).continuous.continuousOn

end Theorem11

end PolyhedralBilliards
end
