-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SpectralGradient
public import PolyhedralBilliards.GradientPlaneWave
public import PolyhedralBilliards.CanonicalDouble
public import PolyhedralBilliards.HardPointGasFull
public import PolyhedralBilliards.CoxeterClassification

@[expose] public section
namespace PolyhedralBilliards
open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

/-- Proposition 4.1. Transverse spectral rigidity on a compact connected oriented
    flat cone manifold with connected regular part, in dimension at least two. -/
theorem proposition_4_1_flat_cone (d : ℕ) (hd : 2 ≤ d) : Theorem12aStatement d hd := by
  intro M hb ν hν Φ hchart hstrong hreg lam f hf
  obtain ⟨V,hw,hx,hp⟩ := eigenfunction_hasWeakGrad M hb hchart Φ hstrong hreg lam f hf
  exact hasLocalPlaneWave_of_hasWeakGrad M hb hchart hw hx hp

/-- Theorem 1.8. Eigenfunctions and weak mixing on a compact connected oriented
    flat cone manifold with connected regular part, in dimension at least two. -/
theorem theorem_1_8_flat_cone {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd) :
    ∃ (ν : Measure (UnitTangent M)) (_ : IsProbabilityMeasure ν)
      (Φ : MeasurePreservingFlow (UnitTangent M) ν),
      -- (1) Chart product formula for `ν`
      (∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
        MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
        ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
              (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
          (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) ∧
      -- (2) Strong continuity of the Koopman group `U_t` on `L²(SM°, ν)`
      Φ.StronglyContinuousKoopman ∧
      -- (3) Complete straight-line geodesics on a `ν`-full-measure invariant set `ℛ`
      --     and (4) singular-avoidance bad-set estimate (Lemma 2.3(a), eq. (2.1))
      (∃ ℛ : Set (UnitTangent M),
        MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧
        (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
        (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
          (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
          ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
            ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
              let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
              c.toFun (utProj M (Φ.flow t z)).1 =
                c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
              (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀) ∧
        (∃ C_bad : ℝ, 0 < C_bad ∧ ∀ T > 0, ∀ Λ > 0, ∀ ε > 0,
          ν { z | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * ε } ≤
            ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2)))) ∧
      (∀ (lam : ℝ) (f : Lp ℂ 2 ν), f ∈ Φ.eigenspace lam →
        HasLocalPlaneWave M lam f ∧
        (∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts),
          IsConnected c.source →
          ∃ b : Metric.sphere (0 : EuclideanVec d) 1 → ℂ, MemLp b 2 (sphereProbMeasure d) ∧
            ∀ᵐ p ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
              chartPullbackFn M c hc f p =
                b p.2 * Complex.exp (Complex.I * (lam:ℂ) * (⟪p.1, p.2.1⟫_ℝ:ℂ))) ∧
        ∃ V : Lp (EuclideanSpace ℂ (Fin d)) 2 ν, HasWeakGrad M f V ∧
          vecGeodesicX M V = (Complex.I * (lam:ℂ)) • f ∧ vecGradPerp M V = 0) ∧
      (∀ lam : ℝ, lam ≠ 0 → Φ.eigenspace lam = ⊥) ∧
      ∀ (x₀ : MReg M) (c₀ : FlatChart M.core.Carrier M.core.Sigma d)
        (hc₀ : c₀ ∈ M.charts), x₀.1 ∈ c₀.source →
      ∃ (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
        (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
        (e : Φ.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (holonomyLinearSubgroup hol)),
        (∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d)) ∧
        (∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z)) ∧
        (∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
          c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ g, HasDevChartAff dev z c g) ∧
        HasDevChartAff dev (ucBase x₀) c₀ 1 ∧
        (∀ f : Φ.eigenspace 0,
          ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d)
            (hc : c ∈ M.charts) (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g →
            ∀ (ρ : ℝ), 0 < ρ → Metric.ball (c.toFun (ucProj z).1) ρ ⊆ c.target →
              c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ ⊆ Metric.ball (ucProj z).1 r →
              ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d)),
                ∀ hy : p.1 ∈ c.target,
                  f.1 (utOfChart M c hc p.1 hy p.2) = (e f).1 (orthSphereMap g.rot p.2)) ∧
        (Φ.IsWeaklyMixing ↔ Φ.IsErgodic) ∧
        (Φ.IsErgodic ↔ ActsTransitivelyOnSphere (holonomyLinearSubgroup hol).topologicalClosure) := by
  have hb := flatBounds M
  obtain ⟨ν, hν, Φ, hchart, hstrong, hreg⟩ := exists_liouville_and_geodesic_flow M hb
  have hwave : ∀ (lam : ℝ) (f : Lp ℂ 2 ν), f ∈ Φ.eigenspace lam → HasLocalPlaneWave M lam f :=
    proposition_4_1_flat_cone d hd M hb ν hν Φ hchart hstrong hreg
  obtain ⟨ℛ,hm,hn,hi,hl,hbad⟩ := hreg
  have hgeo := exists_isFlatGeodesic_of_flow_straight M Φ ⟨ℛ,hm,hn,hi,hl⟩
  have hnz := theorem_1_2_b_nonzero M hb Φ hchart hgeo hwave
  refine ⟨ν,hν,Φ,hchart,hstrong,⟨ℛ,hm,hn,hi,hl,hbad⟩,?_,hnz,?_⟩
  · intro lam f hf
    obtain ⟨V,hw,hx,hp⟩ := eigenfunction_hasWeakGrad M hb hchart Φ hstrong
      ⟨ℛ,hm,hn,hi,hl,hbad⟩ lam f hf
    exact ⟨hwave lam f hf, connected_chart_wave M hb hchart hw hx hp, V, hw, hx, hp⟩
  intro x₀ c₀ hc₀ hx₀
  obtain ⟨hol,dev,hSO,hbase,hdeck,hloc,hbase1⟩ :=
    exists_normalized_developing_and_holonomy M x₀ c₀ hc₀ hx₀
  have hloc' : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source →
      ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
        g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧ Metric.ball (ucProj z).1 r ⊆ c.source ∧
        (∀ (y : MReg M) (α : Path (ucProj z) y),
          (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
          dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)) := by
    intro z c hc hz
    obtain ⟨g,hrot,r,hr,hsub,heq⟩ := hloc z c hc hz
    exact ⟨r,g,hr,hrot,hsub,heq⟩
  obtain ⟨e,he⟩ := theorem_1_2_b_zero_profile M hb Φ hchart
    ⟨ℛ,hm,hn,hi,hl⟩ x₀ hol dev hSO hdeck hloc' (hwave 0)
  exact ⟨hol,dev,e,hSO,hdeck,hloc,hbase1,he,
    theorem_1_2_c M Φ hstrong x₀ hol hnz ⟨e⟩⟩

/-- Combined spectral and weak-mixing characterization for a bounded Euclidean polytope
    with connected nonempty interior in dimension at least two (Theorems 1.2 and 1.3). -/
theorem billiards_spectral_and_wm {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q),
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      ((∀ lam : ℝ, lam ≠ 0 → Φ_Q.eigenspace lam = ⊥) ∧
        (∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 ↔
          ∃ c ∈ sphereInvariantSubspace d (facetReflectionGroup Q),
            g =ᵐ[billiardMeasure Q] fun p => c p.2) ∧
        Nonempty (Φ_Q.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (facetReflectionGroup Q))) ∧
      ((Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
        (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d)))) ∧
        (Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ↔
          Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ∧
          ActsIrreducibly (facetReflectionGroup Q))) := by
  exact theorem_1_3_of_theorem_1_2_a (proposition_4_1_flat_cone d hd) Q

/-- Theorem 1.2. Weak mixing and ergodicity criterion for a bounded Euclidean polytope
    with connected nonempty interior in dimension at least two. No convexity is assumed. -/
theorem theorem_1_2_polytope_wm {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q),
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      (Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
      (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d)))) ∧
      (Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ↔
        Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ∧
        ActsIrreducibly (facetReflectionGroup Q)) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  obtain ⟨Φ_Q, hagree, _, hwm⟩ := billiards_spectral_and_wm Q
  exact ⟨Φ_Q, hagree, hwm⟩

/-- Theorem 1.3. Complete L² eigenfunction classification for the billiard flow in a bounded
    Euclidean polytope with connected nonempty interior in dimension at least two. -/
theorem theorem_1_3_polytope_spectrum {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q),
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      (∀ lam : ℝ, lam ≠ 0 → Φ_Q.eigenspace lam = ⊥) ∧
      (∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 ↔
        ∃ c ∈ sphereInvariantSubspace d (facetReflectionGroup Q),
          g =ᵐ[billiardMeasure Q] fun p => c p.2) ∧
      Nonempty (Φ_Q.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (facetReflectionGroup Q)) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  obtain ⟨Φ_Q, hagree, hspec, _⟩ := billiards_spectral_and_wm Q
  exact ⟨Φ_Q, hagree, hspec⟩

/-- Theorem 1.5. Interval dynamics for at least three positive masses at positive energy. -/
theorem theorem_1_5_interval_gas {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    letI : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
      intervalGasMeasurableSpace M hE
    let μ_gas := intervalGasMeasure (by omega) M hE
    ∃ (_ : IsProbabilityMeasure μ_gas)
      (Φ_gas : MeasurePreservingFlow ((Fin N → ℝ) × PhysicalEnergyShell M E) μ_gas),
      (∀ t : ℝ, Φ_gas.flow t =ᵐ[μ_gas] intervalGasFlowMap (by omega) M hE t) ∧
      (Φ_gas.IsWeaklyMixing ↔ Φ_gas.IsErgodic) ∧
      (Φ_gas.IsErgodic ↔ ¬ IsExceptionalIntervalMass N M.m) := by
  letI := billiardMeasure_isProbabilityMeasure (intervalPolytope M (by omega))
  obtain ⟨Φ,hΦ,_,hw,hdense,_⟩ := billiards_spectral_and_wm (intervalPolytope M (by omega))
  exact intervalGas_ergodic_wm_iff hN M hE Φ hΦ ⟨hw,hdense⟩
    reflectionNormalAlternatives_of_classification

/-- Corollary 1.6. At least three particles of alternating distinct positive masses in the
    interval at positive energy. -/
theorem corollary_1_6_diatomic_gas {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E)
    (hAlt : IsAlternatingDiatomic M.m) :
    letI : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
      intervalGasMeasurableSpace M hE
    let μ_gas := intervalGasMeasure (by omega) M hE
    ∃ (_ : IsProbabilityMeasure μ_gas)
      (Φ_gas : MeasurePreservingFlow ((Fin N → ℝ) × PhysicalEnergyShell M E) μ_gas),
      (∀ t : ℝ, Φ_gas.flow t =ᵐ[μ_gas] intervalGasFlowMap (by omega) M hE t) ∧
      Φ_gas.IsErgodic ∧ Φ_gas.IsWeaklyMixing := by
  letI := billiardMeasure_isProbabilityMeasure (intervalPolytope M (by omega))
  obtain ⟨Φ,hΦ,_,hw,hdense,_⟩ := billiards_spectral_and_wm (intervalPolytope M (by omega))
  exact diatomicGas_ergodic_and_wm hN M hE hAlt Φ hΦ ⟨hw,hdense⟩
    reflectionNormalAlternatives_of_classification

/-- Theorem 1.7. Ring dynamics for at least four positive masses at zero momentum and positive
    relative energy. -/
theorem theorem_1_7_ring_gas {N : ℕ} (hN : 4 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    letI : MeasurableSpace (RingPositionGauge M × RingVelocityShell M E) :=
      ringGasMeasurableSpace (by omega) M hE
    let μ_ring := ringGasMeasure (by omega) M hE
    ∃ (_ : IsProbabilityMeasure μ_ring)
      (Φ_ring : MeasurePreservingFlow (RingPositionGauge M × RingVelocityShell M E) μ_ring),
      (∀ t : ℝ, Φ_ring.flow t =ᵐ[μ_ring] ringGasFlowMap (by omega) M hE t) ∧
      (Φ_ring.IsWeaklyMixing ↔ Φ_ring.IsErgodic) ∧
      (Φ_ring.IsErgodic ↔ ¬ IsExceptionalRingMass N M.m) := by
  letI := billiardMeasure_isProbabilityMeasure (ringPolytope M (by omega))
  obtain ⟨Φ,hΦ,_,hw,hdense,_⟩ := billiards_spectral_and_wm (ringPolytope M (by omega))
  exact ringGas_ergodic_wm_iff hN M hE Φ hΦ ⟨hw,hdense⟩
    reflectionNormalAlternatives_of_classification

/-- Theorem 5.4. Density criterion for subgroups of `O(E)` generated by hyperplane reflections
    in finite real dimension at least two. -/
theorem theorem_5_4_reflection_density
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (S : Set E) (hS : ∀ u ∈ S, ‖u‖ = 1) :
    Dense (reflectionSubgroup S hS : Set (OrthGroup E)) ↔
      Set.Infinite (reflectionSubgroup S hS : Set (OrthGroup E)) ∧
      ActsIrreducibly (reflectionSubgroup S hS) :=
  theorem_5_3_reflection_density hdim S hS

end PolyhedralBilliards
end

