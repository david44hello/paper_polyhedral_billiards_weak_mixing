-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovSystem
public import PolyhedralBilliards.Theorem12bc
public import PolyhedralBilliards.LocalPlaneWave

/-!
# From a global weak gradient to the local plane-wave form (last chart step of Theorem 1.2(a))

If `f ∈ L²(SM°)` has weak spatial gradient `G` with `v · G = i λ f` and
`∇^⊥ f = 0`, then `f(y, v) = c_B(v) exp(i λ ⟪y, v⟫)` on every chart ball.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology
open MeasureTheory Set Metric Filter

section GradientPlaneWave

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-! ### Local plane waves from a weak gradient -/

/-- The chart pullback of `f ∈ L²(ν)` is in `L²` on every ball contained in the chart target. -/
lemma chartPullbackFn_memLp_ball {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (f : Lp ℂ 2 ν) {y₀ : EuclideanVec d} {r : ℝ} (hball : Metric.ball y₀ r ⊆ c.target) :
    MemLp (chartPullbackFn M c hc f) 2
      ((volume.restrict (Metric.ball y₀ r)).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  exact (chartPullbackFn_memLp M hne hν_chart c hc f).mono_measure
    (Measure.prod_mono (Measure.restrict_mono hball le_rfl) le_rfl)

/-- **Last chart step of Theorem 1.2(a).** If `f ∈ L²(SM°)` has weak spatial gradient `G` with
    `v · G = i λ f` and vanishing transverse part, then `f` is a local plane wave. -/
theorem hasLocalPlaneWave_of_hasWeakGrad {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {lam : ℝ} {f : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (hgrad : HasWeakGrad M f G)
    (hX : vecGeodesicX M G = (Complex.I * (lam : ℂ)) • f)
    (hperp : vecGradPerp M G = 0) :
    HasLocalPlaneWave M lam f := by
  intro c hc y₀ r hr hball
  obtain ⟨c_B, hc_B, hrep⟩ := exists_plane_wave_of_hasDistGradPlaneWave (by omega)
    Metric.isOpen_ball ((convex_ball y₀ r).isConnected (Metric.nonempty_ball.mpr hr))
    measure_ball_lt_top (chartPullbackFn_memLp_ball M hne hν_chart c hc f hball)
    (hasDistGradPlaneWave_of_hasWeakGrad M hne hν_chart hgrad hperp hX c hc _ Metric.isOpen_ball hball)
  refine ⟨c_B, hc_B, ?_⟩
  filter_upwards [hrep] with p hp hy
  rw [← hp, chartPullbackFn, dite_eq_left hy]
  rfl

/-- The same coefficient works on a whole connected chart. -/
theorem connected_chart_wave {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hb : FlatBounds M)
    (hchart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {lam : ℝ} {f : Lp ℂ 2 ν} {V : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (hw : HasWeakGrad M f V) (hx : vecGeodesicX M V = (Complex.I * (lam:ℂ)) • f)
    (hp : vecGradPerp M V = 0)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (hconn : IsConnected c.source) :
    ∃ b : Metric.sphere (0 : EuclideanVec d) 1 → ℂ, MemLp b 2 (sphereProbMeasure d) ∧
      ∀ᵐ p ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
        chartPullbackFn M c hc f p =
          b p.2 * Complex.exp (Complex.I * (lam:ℂ) * (⟪p.1, p.2.1⟫_ℝ:ℂ)) := by
  have him : c.toFun '' c.source = c.target := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr c.mapsTo) ?_
    exact fun y hy => ⟨c.invFun y, c.invMapsTo hy, c.right_inv y hy⟩
  have ht : IsConnected c.target := him ▸ hconn.image c.toFun c.continuousOn_toFun
  have hv : volume c.target < ⊤ := by
    have h := M.vol_chart c hc c.source c.isOpen_source.measurableSet subset_rfl
    rw [him] at h
    exact h ▸ lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hb.1
  have : NeZero d := neZero_of_two_le hd
  exact exists_plane_wave_of_hasDistGradPlaneWave (by omega) c.isOpen_target ht hv
    (chartPullbackFn_memLp M hb hchart c hc f)
    (hasDistGradPlaneWave_of_hasWeakGrad M hb hchart hw hp hx c hc _ c.isOpen_target subset_rfl)

end GradientPlaneWave

end PolyhedralBilliards

