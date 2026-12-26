-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Theorem12bc
public import PolyhedralBilliards.GeneralPolytopeDouble
public import PolyhedralBilliards.ReflectionDensity

/-!
# Theorem 1.3(a)–(b) for every bounded polytope, from Theorem 1.2(a) alone

The oriented metric double `M = D(Q)` of Proposition 2.6 (canonical version: preconnected `+`-sheet
chart `c₀` and developing map normalized to `c₀`), the canonical identification
`E_0(Φ_M) ≃ L²(S^{d-1}, σ)^{Hol(M°)}` of Theorem 1.2(b), Theorem 1.2(c) and Theorem 5.3 give
Theorem 1.3 for an ARBITRARY `Q : BoundedPolytope d hd`. The only hypothesis is Theorem 1.2(a).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

section CanonicalDouble

variable {d : ℕ} {hd : 2 ≤ d}

/-- The statement of **Theorem 1.2(a)** on all compact oriented flat polyhedral cone `d`-manifolds
    including smooth ones. Every `L²` eigenfunction of the canonical geodesic flow is a local plane wave. -/
def Theorem12aStatement (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (M : FlatConeMfd d hd) (_hne : FlatBounds M)
    (ν : Measure (UnitTangent M)) (_ : IsProbabilityMeasure ν)
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (_hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (_hstrong : Φ.StronglyContinuousKoopman)
    (_hflow_reg : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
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
          ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2))))
    (lam : ℝ) (f : Lp ℂ 2 ν) (_hf : f ∈ Φ.eigenspace lam),
    ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (y₀ : EuclideanVec d) (r : ℝ), 0 < r → Metric.ball y₀ r ⊆ c.target →
      ∃ c_B : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
        MemLp c_B 2 (sphereProbMeasure d) ∧
        ∀ᵐ p ∂((volume.restrict (Metric.ball y₀ r)).prod (sphereProbMeasure d)),
          ∀ (hy : p.1 ∈ c.target),
            f (utMk M c hc ⟨c.invFun p.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
                (c.invMapsTo hy) p.2) =
              c_B p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))

/-- `L²(S^{d-1}, σ)^Γ = L²(S^{d-1}, σ)^{clos Γ}` as subspaces. -/
lemma sphereInvariantSubspace_topologicalClosure (hd1 : 1 ≤ d)
    (Γ : Subgroup (OrthGroup (EuclideanVec d))) :
    sphereInvariantSubspace d Γ = sphereInvariantSubspace d Γ.topologicalClosure := by
  refine le_antisymm (fun c hc => ?_) (fun c hc => ?_)
  · exact isSphereInvariant_topologicalClosure hd1 Γ hc
  · exact fun g hg => hc g (Subgroup.le_topologicalClosure Γ hg)

/-- Two functions on `Q × S^{d-1}` agree `μ_Q`-a.e. as soon as their pullbacks by the folding map agree
    `ν`-a.e. over `int(Q^+) = c₀.source`. -/
lemma ae_eq_billiard_of_ae_eq_chart (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (Q : BoundedPolytope d hd) (c₀ : FlatChart M.core.Carrier M.core.Sigma d) (hc₀ : c₀ ∈ M.charts)
    (hc₀_tgt : c₀.target = interior Q.carrier)
    {π : UnitTangent M → BilliardPhase d} (hπ : MeasurePreserving π ν (billiardMeasure Q))
    (hπ_c₀ : ∀ (z : UnitTangent M) (hz : (utProj M z).1 ∈ c₀.source),
      π z = (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2))
    {F G : BilliardPhase d → ℂ} (hF : AEStronglyMeasurable F (billiardMeasure Q))
    (hG : AEStronglyMeasurable G (billiardMeasure Q))
    (hFG : ∀ᵐ z ∂ν, (utProj M z).1 ∈ c₀.source → F (π z) = G (π z)) :
    F =ᵐ[billiardMeasure Q] G := by
  let A : Set (BilliardPhase d) := { p | hF.mk F p ≠ hG.mk G p } ∩ c₀.target ×ˢ Set.univ
  have hA_meas : MeasurableSet A :=
    (measurableSet_eq_fun hF.stronglyMeasurable_mk.measurable
      hG.stronglyMeasurable_mk.measurable).compl.inter
      (c₀.isOpen_target.measurableSet.prod MeasurableSet.univ)
  have hνA : ν { z | ∃ (hz : (utProj M z).1 ∈ c₀.source),
      (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) ∈ A } = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hFG, hπ.quasiMeasurePreserving.ae hF.ae_eq_mk,
      hπ.quasiMeasurePreserving.ae hG.ae_eq_mk] with z h1 h2 h3
    rintro ⟨hz, hmem⟩
    rw [← hπ_c₀ z hz] at hmem
    exact hmem.1 (h2.symm.trans ((h1 hz).trans h3))
  rw [hν_chart c₀ hc₀ A hA_meas Set.inter_subset_right] at hνA
  have hA_null : (volume.prod (sphereProbMeasure d)) A = 0 :=
    (mul_eq_zero.mp hνA).resolve_left (ENNReal.inv_ne_zero.mpr (hne).1.ne)
  have hac : billiardMeasure Q ≪ volume.prod (sphereProbMeasure d) := by
    unfold billiardMeasure
    exact (Measure.smul_absolutelyContinuous.trans
      Measure.restrict_le_self.absolutelyContinuous).prod Measure.AbsolutelyContinuous.rfl
  have hint : ∀ᵐ p ∂(billiardMeasure Q), p.1 ∈ interior Q.carrier := by
    unfold billiardMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_smul_measure (ae_restrict_mem isOpen_interior.measurableSet) _)
  filter_upwards [hF.ae_eq_mk, hG.ae_eq_mk, measure_eq_zero_iff_ae_notMem.mp (hac hA_null),
    hint] with p h1 h2 h3 h4
  by_contra hne_p
  exact h3 ⟨fun heq => hne_p (h1.trans (heq.trans h2.symm)), hc₀_tgt ▸ h4, Set.mem_univ _⟩

/-- **Theorem 1.3(a) and (b) for an arbitrary bounded polytope `Q`, from Theorem 1.2(a) alone.**
    There is a measure-preserving flow `Φ_Q` on `(Q × S^{d-1}, μ_Q)` agreeing a.e. at every time with
    the billiard flow map of `Q`, for which
    (a) `E_λ(Φ_Q) = ⊥` for all `λ ≠ 0`; `E_0(Φ_Q)` consists precisely of the direction-only functions
        `(x, v) ↦ c(v)` with `c ∈ L²(S^{d-1}, σ)^{Γ(Q)}`; and `E_0(Φ_Q) ≃ₗᵢ L²(S^{d-1}, σ)^{Γ(Q)}`;
    (b) weakly mixing ↔ ergodic ↔ `Γ(Q)` dense in `O(d)` ↔ `Γ(Q)` infinite and irreducible. -/
theorem theorem_1_3_of_theorem_1_2_a (h12a : Theorem12aStatement d hd) (Q : BoundedPolytope d hd) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ Φ_Q : MeasurePreservingFlow (BilliardPhase d) (billiardMeasure Q),
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      -- (a)
      ((∀ lam : ℝ, lam ≠ 0 → Φ_Q.eigenspace lam = ⊥) ∧
        (∀ g : Lp ℂ 2 (billiardMeasure Q), g ∈ Φ_Q.eigenspace 0 ↔
          ∃ c ∈ sphereInvariantSubspace d (facetReflectionGroup Q),
            g =ᵐ[billiardMeasure Q] fun p => c p.2) ∧
        Nonempty (Φ_Q.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (facetReflectionGroup Q))) ∧
      -- (b)
      ((Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
        (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d)))) ∧
        (Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ↔
          Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) ∧
          ActsIrreducibly (facetReflectionGroup Q))) := by
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  obtain ⟨M, _, ν, hν, Φ_M, Φ_Q, π, hπ, hcomm, x₀, c₀, hc₀, hx₀, hol, dev, r₀,
    hν_chart, hstrong, hflow_reg, hSO, _, hdeck, hdev_loc, hc₀_pre, hbase1, hc₀_tgt, hπ_c₀, hagree,
    hr₀_mem, hr₀_det, hhol, hdeck_char⟩ := general_polytope_double_prop_2_6_canonical Q
  have hne := flatBounds M
  have h12a_M : ∀ (lam : ℝ) (f : Lp ℂ 2 ν), f ∈ Φ_M.eigenspace lam → HasLocalPlaneWave M lam f :=
    h12a M hne ν hν Φ_M hν_chart hstrong hflow_reg
  obtain ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line, _⟩ := hflow_reg
  have hgeo := exists_isFlatGeodesic_of_flow_straight M Φ_M
    ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line⟩
  have hnonzero : ∀ lam : ℝ, lam ≠ 0 → Φ_M.eigenspace lam = ⊥ :=
    theorem_1_2_b_nonzero M hne Φ_M hν_chart hgeo h12a_M
  obtain ⟨e₀, he₀⟩ := theorem_1_2_b_zero_canonical M hne Φ_M hν_chart
    ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line⟩ x₀ c₀ hc₀ hx₀ hol dev hSO hdeck hdev_loc
    hc₀_pre hbase1 (h12a_M 0)
  have h12c := theorem_1_2_c M Φ_M hstrong x₀ hol hnonzero ⟨e₀⟩
  -- Rewrite `Hol(M°)` as `Γ^+(Q)`, and pass to its closure, keeping the canonical formula.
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
  have hThm12c : ActsTransitivelyOnSphere
      (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure →
      Φ_M.IsWeaklyMixing := by
    intro htrans
    rw [← hhol'] at htrans
    exact h12c.1.mpr (h12c.2.mpr htrans)
  have hThm53 : Set.Infinite (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) →
      ActsIrreducibly (facetReflectionGroup Q) →
      Dense (facetReflectionGroup Q : Set (OrthGroup (EuclideanVec d))) := fun hinf hirr =>
    (theorem_5_3_reflection_density (by simpa using hd) _ _).mpr ⟨hinf, hirr⟩
  -- Every `g ∈ E_0(Φ_Q)` is the direction-only function given by the profile of its pullback.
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
  have h13a := theorem_1_3_a_from_double Q Φ_M Φ_Q π hπ hcomm r₀ hr₀_mem hr₀_det hnonzero e_M h_deck
  exact ⟨Φ_Q, hagree, ⟨h13a.1, hprecise, h13a.2⟩,
    theorem_1_3_b_from_double Q Φ_M Φ_Q π hπ hcomm r₀ hr₀_mem hr₀_det e_M h_deck hThm12c hThm53⟩

end CanonicalDouble

end PolyhedralBilliards

end
