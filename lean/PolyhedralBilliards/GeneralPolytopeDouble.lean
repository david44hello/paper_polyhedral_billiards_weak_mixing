-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.UnitTangentFlow
public import PolyhedralBilliards.DevelopingHolonomy
public import PolyhedralBilliards.BilliardFlow
public import PolyhedralBilliards.PolytopeDouble
public import PolyhedralBilliards.EuclideanDouble
public import PolyhedralBilliards.DoubleHolonomy
public import PolyhedralBilliards.DoubleDynamics

/-!
# Proposition 2.6 in Full Generality: Oriented Metric Double `D(Q)` of Any Bounded Polytope

Proves Proposition 2.6 for an ARBITRARY bounded Euclidean polytope `Q : BoundedPolytope d hd`
(`d ≥ 2`, allowing nonconvex polytopes, polytopal cavities, and codimension `≥ 2` boundary
self-contacts) using finite hyperplane/great-sphere arrangement sign-cell decompositions,
intrinsic path-metric completion `Q̂`, inductive spherical doubling on `S^k` (`k = 1, ..., d - 1`),
and oriented flat Euclidean doubling `D(Q)`!

This directly closes **Theorem 1.3(a)–(b)** for ALL `BoundedPolytope d hd` without any convexity
restriction!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric

section GeneralPolytopeDouble

variable {d : ℕ} {hd : 2 ≤ d}

/-- The `+`-sheet chart domain `B.c₀.source` is preconnected (continuous image of `interior Q.carrier`). -/
lemma PolytopeDoubleData.isPreconnected_c₀_source {k : ℕ}
    (Q : BoundedPolytope (k + 2) (by omega)) (B : PolytopeDoubleData Q) :
    IsPreconnected B.c₀.source := by
  have him : B.c₀.invFun '' B.c₀.target = B.c₀.source := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact B.c₀.invMapsTo hy
    · intro hx; exact ⟨B.c₀.toFun x, B.c₀.mapsTo hx, B.c₀.left_inv x hx⟩
  have hpre : IsPreconnected B.c₀.target := by
    rw [B.hc₀_tgt]; exact (polytopeOpenDomain Q).isConnected_U.isPreconnected
  rw [← him]
  exact IsPreconnected.image hpre _ B.c₀.continuousOn_invFun

/-- **Proposition 2.6 (General Bounded Euclidean Polytope `Q ⊂ ℝ^d`, `d ≥ 2`):**
    Constructs the oriented metric double `M : FlatConeMfd d hd` (`Σ ≠ ∅`), its canonical
    Liouville geodesic flow `(ν, Φ_M)`, its canonical developing map `(hol, dev)` based at
    `x₀ ∈ int(Q^+)` (with `+`-sheet chart `c₀` mapping `int(Q^+)` onto `interior Q.carrier`),
    the `MeasurePreservingFlow` `Φ_Q` agreeing `μ_Q`-a.e. with `billiardFlowMap Q`, and the
    `2`-to-`1` measure-preserving folding map `π : UnitTangent M → BilliardPhase d` intertwining
    `Φ_M` with `Φ_Q`, with `Hol(M°) = Γ^+(Q)` and the canonical deck-involution characterization
    of `π^*(E_0(Φ_Q))`! -/
theorem general_polytope_double_prop_2_6_canonical (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ (M : FlatConeMfd d hd) (hne : M.core.Sigma.Nonempty)
      (ν : Measure (UnitTangent M)) (_ : IsProbabilityMeasure ν)
      (Φ_M : MeasurePreservingFlow (UnitTangent M) ν)
      (Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q))
      (π : UnitTangent M → BilliardPhase d)
      (hπ : MeasurePreserving π ν (billiardMeasure Q))
      (hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[ν] Φ_Q.flow t ∘ π)
      (x₀ : MReg M) (c₀ : FlatChart M.core.Carrier M.core.Sigma d)
      (hc₀ : c₀ ∈ M.charts) (hx₀ : x₀.1 ∈ c₀.source)
      (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
      (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
      (r₀ : OrthGroup (EuclideanVec d)),
      -- (1) Canonical Liouville chart formula, strong continuity, complete straight-line geodesics,
      --     and bad-set estimate on `M`
      (∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
        MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
        ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
              (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
          (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) ∧
      Φ_M.StronglyContinuousKoopman ∧
      (∃ ℛ : Set (UnitTangent M),
        MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ_M.flow t ⁻¹' ℛ = ℛ) ∧
        (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
          (h₀ : (utProj M (Φ_M.flow t₀ z)).1 ∈ c.source),
          ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
            ∃ (ht : (utProj M (Φ_M.flow t z)).1 ∈ c.source),
              let v₀ := (utChartEquiv M c hc ⟨Φ_M.flow t₀ z, h₀⟩).2
              c.toFun (utProj M (Φ_M.flow t z)).1 =
                c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
              (utChartEquiv M c hc ⟨Φ_M.flow t z, ht⟩).2 = v₀) ∧
        (∃ C_bad : ℝ, 0 < C_bad ∧ ∀ T > 0, ∀ Λ > 0, ∀ ε > 0,
          ν { z | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ_M.flow t z)) ≤ Λ * ε } ≤
            ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)))) ∧
      -- (2) Canonical developing map & affine holonomy on `M`
      (∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d)) ∧
      dev (ucBase x₀) = c₀.toFun x₀.1 ∧
      (∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z)) ∧
      (∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
        c ∈ M.charts → (ucProj z).1 ∈ c.source →
        ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
          g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
          Metric.ball (ucProj z).1 r ⊆ c.source ∧
          (∀ (y : MReg M) (α : Path (ucProj z) y),
            (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
            dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1))) ∧
      -- (2') `int(Q^+)` is preconnected and `dev` is normalized to `c₀` at the basepoint
      IsPreconnected c₀.source ∧
      HasDevChartAff dev (ucBase x₀) c₀ 1 ∧
      -- (2'') `c₀` maps onto `interior Q`, and the folding map is `c₀` itself on `int(Q^+)`
      c₀.target = interior Q.carrier ∧
      (∀ (z : UnitTangent M) (hz : (utProj M z).1 ∈ c₀.source),
        π z = (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2)) ∧
      -- (3) `Φ_Q` agrees a.e. with `billiardFlowMap Q`
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      -- (4) `r₀ ∈ Γ(Q)` has determinant `-1` and `Hol(M°) = Γ^+(Q)`
      r₀ ∈ facetReflectionGroup Q ∧ orthDet r₀ = -1 ∧
      (Subgroup.map ((AffOrth.linearProj d).comp hol) ⊤ =
        orientPreservingSubgroup (facetReflectionGroup Q)) ∧
      -- (5) Canonical deck-involution characterization for any parallel-extension map `e_M`
      --     agreeing with chart `c₀` (`int(Q^+)`) on `E_0(Φ_M)`
      (∀ (e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ]
          sphereInvariantSubspace d (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure),
        (∀ f : Φ_M.eigenspace 0,
          ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c₀.source),
            f.1 z = (e_M f).1 (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) →
        (∀ f : Φ_M.eigenspace 0,
          (∃ g : Φ_Q.eigenspace 0,
            MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0 g = f) ↔
          ∀ᵐ v ∂(sphereProbMeasure d), (e_M f).1 (orthSphereMap r₀ v) = (e_M f).1 v)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  -- Step 1: Construct the oriented Euclidean double `M = D(Q)` (Proposition 2.6(a)).
  obtain ⟨B⟩ := exists_polytope_double_data Q
  let M := B.toFlatConeMfd
  -- Step 2: Obtain the canonical Liouville measure `ν` and geodesic flow `Φ_M` on `UnitTangent M`.
  obtain ⟨ν, hν_prob, Φ_M, hν_chart, hΦ_strong, ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line, hbad⟩ :=
    exists_liouville_and_geodesic_flow M (flatBounds M)
  -- Step 3: Pick basepoint `x₀ ∈ int(Q^+) = B.c₀.source` and construct normalized `(hol, dev)`.
  obtain ⟨y₀, hy₀⟩ := Q.nonempty_interior
  let x₀ : MReg M := ⟨B.c₀.invFun y₀, Set.disjoint_left.mp B.c₀.disjoint_sigma (B.c₀.invMapsTo (B.hc₀_tgt.symm ▸ hy₀))⟩
  have hx₀ : x₀.1 ∈ B.c₀.source := B.c₀.invMapsTo (B.hc₀_tgt.symm ▸ hy₀)
  obtain ⟨hol, dev, hSO, hbase, hdeck, hdev_loc, hbase1⟩ :=
    exists_normalized_developing_and_holonomy M x₀ B.c₀ B.hc₀ hx₀
  -- Step 4: Identify linear holonomy `Hol(M°) = Γ^+(Q)`.
  have hhol_eq : Subgroup.map ((AffOrth.linearProj (k + 2)).comp hol) ⊤ =
      orientPreservingSubgroup (facetReflectionGroup Q) :=
    double_holonomy_eq_orientPreserving (d := k + 2) Q B x₀ hx₀ hol dev hSO hdeck hdev_loc hbase1
  -- Step 5: Construct folding factor `π`, billiard flow `Φ_Q`, and prove deck-involution characterization.
  obtain ⟨Φ_Q, π, hπ, hcomm, hflowQ_billiard, _, hπ_c₀, hdeck_char⟩ :=
    polytope_double_dynamics_canonical Q B ν Φ_M hν_chart ℛ hℛ_meas hℛ_null hℛ_inv hℛ_line
  -- Step 6: Package all witnesses and conjuncts!
  let r₀ : OrthGroup (EuclideanVec (k + 2)) := reflOrth B.n₀ B.hn₀
  have hr₀_mem : r₀ ∈ facetReflectionGroup Q := Subgroup.subset_closure ⟨B.n₀, B.hn₀_facet, rfl⟩
  have hr₀_det : orthDet r₀ = -1 := reflOrth_det_neg_one B.hn₀
  refine ⟨M, B.hSigma_ne, ν, hν_prob, Φ_M, Φ_Q, π, hπ, hcomm, x₀, B.c₀, B.hc₀, hx₀, hol, dev, r₀,
    hν_chart, hΦ_strong, ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line, hbad⟩,
    hSO, hbase, hdeck, ?_, 
    PolytopeDoubleData.isPreconnected_c₀_source (d := k + 2) Q B, hbase1,
    B.hc₀_tgt, hπ_c₀, hflowQ_billiard, hr₀_mem, hr₀_det, hhol_eq, hdeck_char⟩
  intro z c hc hzc
  obtain ⟨g, hg_SO, r, hr, hsub, heq⟩ := hdev_loc z c hc hzc
  exact ⟨r, g, hr, hg_SO, hsub, heq⟩

/-- Proposition 2.6 in its original form (projection of the canonical version). -/
theorem general_polytope_double_prop_2_6 (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ (M : FlatConeMfd d hd) (hne : M.core.Sigma.Nonempty)
      (ν : Measure (UnitTangent M)) (_ : IsProbabilityMeasure ν)
      (Φ_M : MeasurePreservingFlow (UnitTangent M) ν)
      (Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q))
      (π : UnitTangent M → BilliardPhase d)
      (hπ : MeasurePreserving π ν (billiardMeasure Q))
      (hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[ν] Φ_Q.flow t ∘ π)
      (x₀ : MReg M) (c₀ : FlatChart M.core.Carrier M.core.Sigma d)
      (hc₀ : c₀ ∈ M.charts) (hx₀ : x₀.1 ∈ c₀.source)
      (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
      (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
      (r₀ : OrthGroup (EuclideanVec d)),
      -- (1) Canonical Liouville chart formula, strong continuity, complete straight-line geodesics,
      --     and bad-set estimate on `M`
      (∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
        MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
        ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
              (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
          (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) ∧
      Φ_M.StronglyContinuousKoopman ∧
      (∃ ℛ : Set (UnitTangent M),
        MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ_M.flow t ⁻¹' ℛ = ℛ) ∧
        (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
          (h₀ : (utProj M (Φ_M.flow t₀ z)).1 ∈ c.source),
          ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
            ∃ (ht : (utProj M (Φ_M.flow t z)).1 ∈ c.source),
              let v₀ := (utChartEquiv M c hc ⟨Φ_M.flow t₀ z, h₀⟩).2
              c.toFun (utProj M (Φ_M.flow t z)).1 =
                c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
              (utChartEquiv M c hc ⟨Φ_M.flow t z, ht⟩).2 = v₀) ∧
        (∃ C_bad : ℝ, 0 < C_bad ∧ ∀ T > 0, ∀ Λ > 0, ∀ ε > 0,
          ν { z | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ_M.flow t z)) ≤ Λ * ε } ≤
            ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)))) ∧
      -- (2) Canonical developing map & affine holonomy on `M`
      (∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d)) ∧
      dev (ucBase x₀) = c₀.toFun x₀.1 ∧
      (∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z)) ∧
      (∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
        c ∈ M.charts → (ucProj z).1 ∈ c.source →
        ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
          g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
          Metric.ball (ucProj z).1 r ⊆ c.source ∧
          (∀ (y : MReg M) (α : Path (ucProj z) y),
            (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
            dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1))) ∧
      -- (3) `Φ_Q` agrees a.e. with `billiardFlowMap Q`
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      -- (4) `r₀ ∈ Γ(Q)` has determinant `-1` and `Hol(M°) = Γ^+(Q)`
      r₀ ∈ facetReflectionGroup Q ∧ orthDet r₀ = -1 ∧
      (Subgroup.map ((AffOrth.linearProj d).comp hol) ⊤ =
        orientPreservingSubgroup (facetReflectionGroup Q)) ∧
      -- (5) Canonical deck-involution characterization for any parallel-extension map `e_M`
      --     agreeing with chart `c₀` (`int(Q^+)`) on `E_0(Φ_M)`
      (∀ (e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ]
          sphereInvariantSubspace d (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure),
        (∀ f : Φ_M.eigenspace 0,
          ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c₀.source),
            f.1 z = (e_M f).1 (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) →
        (∀ f : Φ_M.eigenspace 0,
          (∃ g : Φ_Q.eigenspace 0,
            MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0 g = f) ↔
          ∀ᵐ v ∂(sphereProbMeasure d), (e_M f).1 (orthSphereMap r₀ v) = (e_M f).1 v)) := by
  obtain ⟨M, hne, ν, hν, Φ_M, Φ_Q, π, hπ, hcomm, x₀, c₀, hc₀, hx₀, hol, dev, r₀,
    h1, h2, h3, h4, h5, h6, h7, _, _, _, _, h8, h9, h10, h11, h12⟩ :=
    general_polytope_double_prop_2_6_canonical Q
  exact ⟨M, hne, ν, hν, Φ_M, Φ_Q, π, hπ, hcomm, x₀, c₀, hc₀, hx₀, hol, dev, r₀,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end GeneralPolytopeDouble

end PolyhedralBilliards

end
