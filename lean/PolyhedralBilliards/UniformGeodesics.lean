-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.BirkhoffErgodic
public import PolyhedralBilliards.MainResults
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Corollary 5.3: Uniform Distribution of Almost Every Geodesic on a Flat Cone Manifold

Proves Corollary 5.3 (`cor:uniform-geodesics`): for every compact, connected,
oriented flat polyhedral cone `d`-manifold `(M, Σ)` (`d ≥ 2`), for `ν`-almost every
`(x, v) ∈ SM°`, the geodesic with initial data `(x, v)` is uniformly distributed in `M` for
every continuous function `φ ∈ C(M)` simultaneously:
  `lim_{T → ∞} T⁻¹ ∫_0^T φ(π_M(Ψ_t(x, v))) dt = (vol M)⁻¹ ∫_{M°} φ d vol`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate Topology Classical
open MeasureTheory Set Metric Filter

section UniformGeodesics

variable {d : ℕ} {hd : 2 ≤ d}

/-- Normalized spatial probability measure `μ_M = (M.core.vol Set.univ)⁻¹ • M.core.vol` on `M`. -/
noncomputable def coneBaseProbMeasure (M : FlatConeMfd d hd) : Measure M.core.Carrier :=
  (M.core.vol Set.univ)⁻¹ • M.core.vol

lemma isProbabilityMeasure_coneBaseProbMeasure (M : FlatConeMfd d hd) :
    IsProbabilityMeasure (coneBaseProbMeasure M) := by
  have hb := flatBounds M
  have hne0 : M.core.vol Set.univ ≠ 0 := by
    obtain ⟨x, hx⟩ := M.core.isConnected_reg.nonempty
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x hx
    have hvol_src : M.core.vol c.source = volume (c.toFun '' c.source) :=
      M.vol_chart c hc c.source c.isOpen_source.measurableSet le_rfl
    have himg : c.toFun '' c.source = c.target := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩; exact c.mapsTo hw
      · intro hy; exact ⟨c.invFun y, c.invMapsTo hy, c.right_inv y hy⟩
    rw [himg] at hvol_src
    have hpos : volume c.target ≠ 0 :=
      c.isOpen_target.measure_ne_zero volume ⟨c.toFun x, c.mapsTo hxc⟩
    intro h0
    exact hpos (by rw [← hvol_src]; exact measure_mono_null (Set.subset_univ _) h0)
  constructor
  simp only [coneBaseProbMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne0 hb.1.ne

/-- For any flat chart `c ∈ M.charts`, the projection of a chart-supported integrable function
    on `UnitTangent M` agrees with its integral over `c.target × S^{d-1}` scaled by `(vol M)⁻¹`. -/
lemma integral_ut_over_chart_set (M : FlatConeMfd d hd)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {B : Set (EuclideanVec d)} (hB_meas : MeasurableSet B) (hB_sub : B ⊆ c.target)
    {g : UnitTangent M → ℂ} (hg : Integrable g ν)
    {φ : M.core.Carrier → ℂ} (hφ : Continuous φ)
    {c_rot : Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hc_rot : Integrable c_rot (sphereProbMeasure d))
    (hagree : ∀ᵐ p ∂((volume.restrict B).prod (sphereProbMeasure d)),
      ∀ hy : p.1 ∈ c.target,
        g (utOfChart M c hc p.1 hy p.2) = c_rot p.2) :
    ∫ z in { z : UnitTangent M | ∃ hz : (utProj M z).1 ∈ c.source, c.toFun (utProj M z).1 ∈ B },
      φ (utProj M z).1 * g z ∂ν =
    (∫ x in (c.invFun '' B), φ x ∂(coneBaseProbMeasure M)) *
      (∫ v, c_rot v ∂(sphereProbMeasure d)) := by
  letI : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure (by omega)
  letI : IsProbabilityMeasure (coneBaseProbMeasure M) := isProbabilityMeasure_coneBaseProbMeasure M
  have hS_meas : MeasurableSet
      { z : UnitTangent M | ∃ hz : (utProj M z).1 ∈ c.source, c.toFun (utProj M z).1 ∈ B } := by
    have heq : { z : UnitTangent M | ∃ hz : (utProj M z).1 ∈ c.source, c.toFun (utProj M z).1 ∈ B } =
        (fun z => (utProj M z).1) ⁻¹' (c.invFun '' B) := by
      ext z
      constructor
      · rintro ⟨hz, hB⟩
        exact ⟨c.toFun (utProj M z).1, hB, c.left_inv _ hz⟩
      · rintro ⟨y, hyB, hyeq⟩
        have hyeq' : c.invFun y = (utProj M z).1 := hyeq
        have hsrc : (utProj M z).1 ∈ c.source := by
          rw [← hyeq']; exact c.invMapsTo (hB_sub hyB)
        refine ⟨hsrc, ?_⟩
        have h1 : c.toFun (utProj M z).1 = y := by
          rw [← hyeq']; exact c.right_inv y (hB_sub hyB)
        rw [h1]
        exact hyB
    rw [heq]
    have him_meas : MeasurableSet (c.invFun '' B) := by
      have hpre : c.invFun '' B = Subtype.val '' ((c.source.domRestrict c.toFun) ⁻¹' B) := by
        ext x
        constructor
        · rintro ⟨y, hyB, rfl⟩
          exact ⟨⟨c.invFun y, c.invMapsTo (hB_sub hyB)⟩, by
            change c.toFun (c.invFun y) ∈ B
            rw [c.right_inv y (hB_sub hyB)]
            exact hyB, rfl⟩
        · rintro ⟨⟨x', hx'⟩, htx, rfl⟩
          exact ⟨c.toFun x', htx, c.left_inv x' hx'⟩
      rw [hpre]
      exact (MeasurableEmbedding.subtype_coe c.isOpen_source.measurableSet).measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp c.continuousOn_toFun).measurable hB_meas)
    exact (continuous_subtypeVal.comp (continuous_utProj M)).measurable him_meas
  -- Construct measurable map `Ψ : B × S^{d-1} → UnitTangent M` given by `utOfChart` (sending off-`c.target` to a dummy point),
  -- pushing forward `(M.core.vol univ)⁻¹ • (volume.restrict B × σ)` to `ν.restrict S`!
  let μ_B : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    (M.core.vol Set.univ)⁻¹ • ((volume.restrict B).prod (sphereProbMeasure d))
  -- Default point in `UnitTangent M` (exists since `M.core.Sigmaᶜ` is nonempty).
  obtain ⟨x_def, hx_def⟩ := M.core.isConnected_reg.nonempty
  obtain ⟨c_def, hc_def, hx_cdef⟩ := M.oriented_atlas.1 x_def hx_def
  let v_def : Metric.sphere (0 : EuclideanVec d) 1 := ⟨stdBasisVec ⟨0, by omega⟩, by
    rw [mem_sphere_zero_iff_norm]; exact stdBasisVec_norm _⟩
  let z_def : UnitTangent M := utOfChart M c_def hc_def (c_def.toFun x_def) (c_def.mapsTo hx_cdef) v_def
  let emb : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → UnitTangent M := fun p =>
    if hy : p.1 ∈ c.target then utOfChart M c hc p.1 hy p.2 else z_def
  have hemb_meas : Measurable emb := by
    refine measurable_of_isOpen fun U hU => ?_
    let T_open : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := c.target ×ˢ Set.univ
    have hT_open : IsOpen T_open := c.isOpen_target.prod isOpen_univ
    have hcont_on : Continuous (fun p : T_open => utOfChart M c hc p.1.1 p.2.1 p.1.2) := by
      have h1 : Continuous (fun p : T_open =>
          (⟨⟨c.invFun p.1.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo p.2.1)⟩,
            c.invMapsTo p.2.1⟩ : { x : MReg M // x.1 ∈ c.source })) := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact c.continuousOn_invFun.comp_continuous (continuous_fst.comp continuous_subtypeVal)
          fun p => p.2.1
      have h2 : Continuous (fun p : T_open => p.1.2) := continuous_snd.comp continuous_subtypeVal
      exact (continuous_utMk M hc).comp (h1.prodMk h2)
    have hpre : emb ⁻¹' U =
        (Subtype.val '' ((fun p : T_open => utOfChart M c hc p.1.1 p.2.1 p.1.2) ⁻¹' U)) ∪
        (T_openᶜ ∩ if z_def ∈ U then Set.univ else ∅) := by
      ext ⟨y, v⟩
      by_cases hy : y ∈ c.target
      · have hmem : (y, v) ∈ T_open := ⟨hy, trivial⟩
        simp only [Set.mem_preimage, emb, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Set.mem_inter_iff, Set.mem_compl_iff, hmem, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => ⟨⟨(y, v), hmem⟩, h, rfl⟩, fun ⟨⟨q, hq⟩, h, heq⟩ => by subst heq; exact h⟩
      · have hmem : (y, v) ∉ T_open := fun h => hy h.1
        simp only [Set.mem_preimage, emb, hy, ↓reduceDIte, Set.mem_union, Set.mem_image,
          Set.mem_inter_iff, Set.mem_compl_iff, hmem, not_false_eq_true, true_and]
        constructor
        · intro h; right; simp [h]
        · rintro (⟨⟨q, hq⟩, _, rfl⟩ | h)
          · exact absurd hq hmem
          · split_ifs at h with hd'; exact hd'; exact absurd h (Set.notMem_empty _)
    rw [hpre]
    refine MeasurableSet.union ?_ (hT_open.isClosed_compl.measurableSet.inter (by split_ifs <;> simp))
    exact (hT_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage hcont_on)).measurableSet
  -- Prove `Measure.map emb μ_B = ν.restrict S`.
  set S : Set (UnitTangent M) :=
    { z : UnitTangent M | ∃ hz : (utProj M z).1 ∈ c.source, c.toFun (utProj M z).1 ∈ B }
  have hmap_eq : Measure.map emb μ_B = ν.restrict S := by
    ext E hE
    rw [Measure.map_apply hemb_meas hE, Measure.restrict_apply hE]
    let A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := (emb ⁻¹' E) ∩ (B ×ˢ Set.univ)
    have hA_meas : MeasurableSet A := (hE.preimage hemb_meas).inter (hB_meas.prod MeasurableSet.univ)
    have hA_sub : A ⊆ c.target ×ˢ Set.univ := fun p hp => ⟨hB_sub hp.2.1, trivial⟩
    have hLHS : μ_B (emb ⁻¹' E) = (M.core.vol Set.univ)⁻¹ * (volume.prod (sphereProbMeasure d)) A := by
      simp only [μ_B, smul_apply, smul_eq_mul]
      congr 1
      have hprod_rest : (volume.restrict B).prod (sphereProbMeasure d) =
          (volume.prod (sphereProbMeasure d)).restrict (B ×ˢ Set.univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_rest, Measure.restrict_apply (hE.preimage hemb_meas)]
    have hRHS_set : E ∩ S =
        { z | ∃ hz : (utProj M z).1 ∈ c.source,
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } := by
      ext z
      constructor
      · rintro ⟨hzE, hz, hB⟩
        refine ⟨hz, ?_, hB, trivial⟩
        have hy : c.toFun (utProj M z).1 ∈ c.target := hB_sub hB
        show emb (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ E
        simp only [emb, hy, ↓reduceDIte]
        have hzeq : utOfChart M c hc (c.toFun (utProj M z).1) hy (utChartEquiv M c hc ⟨z, hz⟩).2 = z := by
          have h1 : utMk M c hc (utProj M z) hz (utChartEquiv M c hc ⟨z, hz⟩).2 = z :=
            congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hz⟩)
          have hinv : (⟨c.invFun (c.toFun (utProj M z).1),
              Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ : MReg M) = utProj M z :=
            Subtype.ext (c.left_inv _ hz)
          unfold utOfChart
          exact (by congr 1 : utMk M c hc _ (c.invMapsTo hy) (utChartEquiv M c hc ⟨z, hz⟩).2 =
            utMk M c hc (utProj M z) hz (utChartEquiv M c hc ⟨z, hz⟩).2).trans h1
        rwa [hzeq]
      · rintro ⟨hz, hzE, hB, _⟩
        have hy : c.toFun (utProj M z).1 ∈ c.target := hB_sub hB
        simp only [Set.mem_preimage, emb, hy, ↓reduceDIte] at hzE
        have hzeq : utOfChart M c hc (c.toFun (utProj M z).1) hy (utChartEquiv M c hc ⟨z, hz⟩).2 = z := by
          have h1 : utMk M c hc (utProj M z) hz (utChartEquiv M c hc ⟨z, hz⟩).2 = z :=
            congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hz⟩)
          have hinv : (⟨c.invFun (c.toFun (utProj M z).1),
              Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ : MReg M) = utProj M z :=
            Subtype.ext (c.left_inv _ hz)
          unfold utOfChart
          exact (by congr 1 : utMk M c hc _ (c.invMapsTo hy) (utChartEquiv M c hc ⟨z, hz⟩).2 =
            utMk M c hc (utProj M z) hz (utChartEquiv M c hc ⟨z, hz⟩).2).trans h1
        rw [hzeq] at hzE
        exact ⟨hzE, hz, hB⟩
    rw [hLHS, hRHS_set, hν_chart c hc A hA_meas hA_sub]
  -- Now transport the integral along `emb`!
  have hφg_int : Integrable (fun z => φ (utProj M z).1 * g z) (ν.restrict S) := by
    have hbdd : ∃ C, ∀ x : M.core.Carrier, ‖φ x‖ ≤ C := by
      let fC : C(M.core.Carrier, ℂ) := ⟨φ, hφ⟩
      exact ⟨‖fC‖, fun x => ContinuousMap.norm_coe_le_norm fC x⟩
    obtain ⟨C, hC⟩ := hbdd
    exact (hg.integrableOn.norm.const_mul C).mono'
      (((hφ.comp (continuous_subtypeVal.comp (continuous_utProj M))).aestronglyMeasurable).mul
        hg.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  rw [← hmap_eq, integral_map hemb_meas.aemeasurable (hmap_eq ▸ hφg_int.aestronglyMeasurable)]
  -- On `μ_B`-a.e. `(y, v)`, `y ∈ B ⊆ c.target`, `(utProj M (emb (y, v))).1 = c.invFun y`, and `g (emb (y, v)) = c_rot v`!
  have hμB_ae : ∀ᵐ p ∂μ_B,
      φ (utProj M (emb p)).1 * g (emb p) = φ (c.invFun p.1) * c_rot p.2 := by
    have hmem : ∀ᵐ p ∂((volume.restrict B).prod (sphereProbMeasure d)), p.1 ∈ B :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hB_meas)
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [hmem, hagree] with p hpB hgp
    have hy : p.1 ∈ c.target := hB_sub hpB
    simp only [emb, hy, ↓reduceDIte]
    rw [hgp hy]
    congr 2
  rw [integral_congr_ae hμB_ae]
  -- Factor the product integral!
  simp only [μ_B, integral_smul_measure, ENNReal.toReal_inv]
  rw [integral_prod_mul (f := fun y : EuclideanVec d => φ (c.invFun y)) (g := c_rot)]
  -- Identify `(M.core.vol univ)⁻¹ * ∫ y in B, φ (c.invFun y)` with `∫ x in c.invFun '' B, φ x ∂(coneBaseProbMeasure M)`!
  have hbase_eq : ((M.core.vol Set.univ).toReal⁻¹ : ℝ) • ∫ y in B, φ (c.invFun y) =
      ∫ x in (c.invFun '' B), φ x ∂(coneBaseProbMeasure M) := by
    unfold coneBaseProbMeasure
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv]
    congr 1
    -- Show `Measure.map c.invFun (volume.restrict B) = M.core.vol.restrict (c.invFun '' B)`!
    let x₀_m : M.core.Carrier := x_def
    let invExt : EuclideanVec d → M.core.Carrier := fun y => if y ∈ c.target then c.invFun y else x₀_m
    have hinv_meas : Measurable invExt := by
      refine measurable_of_isOpen fun U hU => ?_
      have hpre : invExt ⁻¹' U =
          (Subtype.val '' ((c.target.domRestrict c.invFun) ⁻¹' U)) ∪
          (c.targetᶜ ∩ if x₀_m ∈ U then Set.univ else ∅) := by
        ext y
        by_cases hy : y ∈ c.target
        · simp only [Set.mem_preimage, invExt, hy, ↓reduceIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
          exact ⟨fun h => ⟨⟨y, hy⟩, h, rfl⟩, fun ⟨⟨y', _⟩, h, heq⟩ => heq ▸ h⟩
        · simp only [Set.mem_preimage, invExt, hy, ↓reduceIte, Set.mem_union, Set.mem_image,
            Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
          constructor
          · intro h; right; simp [h]
          · rintro (⟨⟨y', hy'⟩, _, rfl⟩ | h)
            · exact absurd hy' hy
            · split_ifs at h with hx; exact hx; exact absurd h (Set.notMem_empty _)
      rw [hpre]
      refine MeasurableSet.union ?_ (c.isOpen_target.isClosed_compl.measurableSet.inter (by split_ifs <;> simp))
      exact (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp c.continuousOn_invFun).measurable hU.measurableSet)
    have hmap_base : Measure.map invExt (volume.restrict B) = M.core.vol.restrict (c.invFun '' B) := by
      ext E hE
      rw [Measure.map_apply hinv_meas hE, Measure.restrict_apply hE,
        Measure.restrict_apply (hE.preimage hinv_meas)]
      have hEsub : E ∩ c.invFun '' B ⊆ c.source := fun x hx => by
        rcases hx.2 with ⟨y, hyB, rfl⟩; exact c.invMapsTo (hB_sub hyB)
      have hEmeas : MeasurableSet (E ∩ c.invFun '' B) := by
        refine hE.inter ?_
        have hpre : c.invFun '' B = Subtype.val '' ((c.source.domRestrict c.toFun) ⁻¹' B) := by
          ext x
          constructor
          · rintro ⟨y, hyB, rfl⟩
            exact ⟨⟨c.invFun y, c.invMapsTo (hB_sub hyB)⟩, by
              change c.toFun (c.invFun y) ∈ B; rw [c.right_inv y (hB_sub hyB)]; exact hyB, rfl⟩
          · rintro ⟨⟨x', hx'⟩, htx, rfl⟩
            exact ⟨c.toFun x', htx, c.left_inv x' hx'⟩
        rw [hpre]
        exact (MeasurableEmbedding.subtypeVal c.isOpen_source.measurableSet).measurableSet_image.mpr
          ((continuousOn_iff_continuous_domRestrict.mp c.continuousOn_toFun).measurable hB_meas)
      rw [M.vol_chart c hc _ hEmeas hEsub]
      congr 1
      ext y
      constructor
      · rintro ⟨hyE, hyB⟩
        have hyt : y ∈ c.target := hB_sub hyB
        simp only [Set.mem_preimage, invExt, hyt, ↓reduceIte] at hyE
        exact ⟨c.invFun y, ⟨hyE, ⟨y, hyB, rfl⟩⟩, c.right_inv y hyt⟩
      · rintro ⟨x, ⟨hxE, y', hy'B, rfl⟩, hyeq⟩
        have hy't : y' ∈ c.target := hB_sub hy'B
        rw [c.right_inv y' hy't] at hyeq
        subst hyeq
        exact ⟨by simp [invExt, hy't, hxE], hy'B⟩
    rw [← hmap_base, integral_map hinv_meas.aemeasurable hφ.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hB_meas] with y hyB
    simp [invExt, hB_sub hyB]
  rw [← hbase_eq]
  simp [Complex.real_smul, mul_assoc]

/-- **Corollary 5.3 (Uniform distribution of almost every geodesic on a flat cone manifold).**
    For any compact, connected, oriented flat polyhedral cone `d`-manifold `(M, Σ)` (`d ≥ 2`),
    the canonical Liouville measure `ν` and geodesic flow `Φ` of Theorem 1.8 satisfy:
    for `ν`-almost every `z ∈ SM°`, the geodesic `t ↦ π_M(Φ_t(z))` is uniformly distributed in `M`
    for every `φ ∈ C(M)` simultaneously. -/
theorem corollary_5_3_uniform_geodesics (M : FlatConeMfd d hd) :
    ∃ (ν : Measure (UnitTangent M)) (_ : IsProbabilityMeasure ν)
      (Φ : MeasurePreservingFlow (UnitTangent M) ν),
      (∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
        MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
        ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
              (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
          (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) ∧
      Φ.StronglyContinuousKoopman ∧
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
              (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀)) ∧
      ∀ᵐ z ∂ν, ∀ φ : C(M.core.Carrier, ℝ),
        Tendsto
          (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, φ (utProj M (Φ.flow t z)).1)
          atTop
          (𝓝 (∫ x, φ x ∂(coneBaseProbMeasure M))) := by
  letI : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure (by omega)
  letI : IsProbabilityMeasure (coneBaseProbMeasure M) := isProbabilityMeasure_coneBaseProbMeasure M
  obtain ⟨ν, hν, Φ, hν_chart, hstrong, ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line, _⟩,
    _, hnz, hhol_all⟩ := theorem_1_8_flat_cone M
  obtain ⟨x₀_val, hx₀_reg⟩ := M.core.isConnected_reg.nonempty
  let x₀ : MReg M := ⟨x₀_val, hx₀_reg⟩
  obtain ⟨c₀, hc₀, hx₀_c₀⟩ := M.oriented_atlas.1 x₀_val hx₀_reg
  obtain ⟨hol, dev, e, _, _, hloc, _, he, _, _⟩ := hhol_all x₀ c₀ hc₀ hx₀_c₀
  -- Step 1: Cover `M.core.Sigmaᶜ` by countably many local-dev chart balls!
  -- Every regular point `x ∈ M.core.Sigmaᶜ` has a lift `z_uc : FlatUniversalCover` (since `MReg M` is path-connected),
  -- a chart `c ∈ M.charts`, and a ball `B_x = Metric.ball (c.toFun x) ρ_x ⊆ c.target` on which `he` holds.
  have hpc_reg : IsPathConnected (M.core.Sigmaᶜ : Set M.core.Carrier) := by
    -- `M.core.Sigmaᶜ` is open and connected in a locally Euclidean space, or use `M.core.isLengthSpace`!
    refine ⟨x₀_val, hx₀_reg, fun y hy => ?_⟩
    obtain ⟨γ, _⟩ := M.core.isLengthSpace x₀ ⟨y, hy⟩ 1 one_pos
    exact ⟨γ.map continuous_subtypeVal, fun t => (γ t).2⟩
  have hcover_pt : ∀ x : MReg M, ∃ (c : FlatChart M.core.Carrier M.core.Sigma d)
      (hc : c ∈ M.charts) (ρ : ℝ) (g : AffOrth d),
      0 < ρ ∧ x.1 ∈ c.source ∧
      Metric.ball (c.toFun x.1) ρ ⊆ c.target ∧
      (∀ f : Φ.eigenspace 0,
        ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun x.1) ρ)).prod (sphereProbMeasure d)),
          ∀ hy : p.1 ∈ c.target,
            f.1 (utOfChart M c hc p.1 hy p.2) = (e f).1 (orthSphereMap g.rot p.2)) := by
    intro x
    obtain ⟨γ, _⟩ := M.core.isLengthSpace x₀ x 1 one_pos
    let z_uc : FlatUniversalCover (MReg M) x₀ := ⟨x, ⟦γ⟧⟩
    obtain ⟨c, hc, hx_c⟩ := M.oriented_atlas.1 x.1 x.2
    obtain ⟨g, hg_SO, r, hr_pos, hr_sub, hdev_eq⟩ := hloc z_uc c hc hx_c
    have hcont_inv : ContinuousAt c.invFun (c.toFun x.1) :=
      c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo hx_c))
    have hpre_ball : c.invFun ⁻¹' Metric.ball x.1 r ∈ 𝓝 (c.toFun x.1) :=
      hcont_inv.preimage_mem_nhds (by rw [c.left_inv x.1 hx_c]; exact Metric.ball_mem_nhds x.1 hr_pos)
    obtain ⟨ρ₁, hρ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp (c.isOpen_target.mem_nhds (c.mapsTo hx_c))
    obtain ⟨ρ₂, hρ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hpre_ball
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ_pos : 0 < ρ := lt_min hρ₁ hρ₂
    have hball_tgt : Metric.ball (c.toFun x.1) ρ ⊆ c.target :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
    have hball_src : c.invFun '' Metric.ball (c.toFun x.1) ρ ⊆ Metric.ball x.1 r := by
      rintro _ ⟨y, hy, rfl⟩
      exact hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
    have hisloc : IsLocalDev M dev z_uc c r g := ⟨hr_pos, hg_SO, hr_sub, hdev_eq⟩
    exact ⟨c, hc, ρ, g, hρ_pos, hx_c, hball_tgt, fun f => he f z_uc c hc r g hisloc ρ hρ_pos hball_tgt hball_src⟩
  choose c_pt hc_pt ρ_pt g_pt hρ_pt hx_pt hball_pt hhe_pt using hcover_pt
  -- By Lindelöf (`SecondCountableTopology M.core.Carrier`), pick a countable subcover of `M.core.Sigmaᶜ`!
  let U_pt : MReg M → Set M.core.Carrier := fun x =>
    (c_pt x).invFun '' Metric.ball ((c_pt x).toFun x.1) (ρ_pt x)
  have hU_open : ∀ x : MReg M, IsOpen (U_pt x) := fun x => by
    have heq : U_pt x = (c_pt x).source ∩ (c_pt x).toFun ⁻¹' Metric.ball ((c_pt x).toFun x.1) (ρ_pt x) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(c_pt x).invMapsTo (hball_pt x hw), ?_⟩
        change (c_pt x).toFun ((c_pt x).invFun w) ∈ Metric.ball ((c_pt x).toFun x.1) (ρ_pt x)
        rw [(c_pt x).right_inv w (hball_pt x hw)]
        exact hw
      · rintro ⟨hy, hty⟩
        exact ⟨(c_pt x).toFun y, hty, (c_pt x).left_inv y hy⟩
    rw [heq]
    exact (c_pt x).continuousOn_toFun.isOpen_inter_preimage (c_pt x).isOpen_source Metric.isOpen_ball
  have hU_mem : ∀ x : MReg M, x.1 ∈ U_pt x := fun x =>
    ⟨(c_pt x).toFun x.1, Metric.mem_ball_self (hρ_pt x), (c_pt x).left_inv x.1 (hx_pt x)⟩
  have hcover_U : (M.core.Sigmaᶜ : Set M.core.Carrier) ⊆ ⋃ x : MReg M, U_pt x := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hU_mem ⟨y, hy⟩⟩
  obtain ⟨S_sub, hS_count, hS_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : MReg M => U_pt x) hU_open
  have hS_ne : S_sub.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem := hcover_U hx₀_reg
    rw [← hS_cov, hemp] at hmem
    simp at hmem
  obtain ⟨seq, hseq_range⟩ := hS_count.exists_eq_range hS_ne
  -- Disjointify `U_n := U_pt (seq n)` into `E_n := U_n \ ⋃_{j < n} U_j`!
  let U : ℕ → Set M.core.Carrier := fun n => U_pt (seq n)
  let E : ℕ → Set M.core.Carrier := fun n => U n \ ⋃ j < n, U j
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    (hU_open (seq n)).measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (hU_open (seq j)).measurableSet)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun x hi hj => hj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hi.1⟩)
  have hE_union : (⋃ n : ℕ, E n) = ⋃ n : ℕ, U n := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩; exact Set.mem_iUnion.mpr ⟨n, hx.1⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      have hmin : ∀ m : ℕ, x ∈ U m → ∃ k ≤ m, x ∈ U k ∧ ∀ j < k, x ∉ U j := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          by_cases hex : ∃ j < m, x ∈ U j
          · obtain ⟨j, hjm, hxj⟩ := hex
            obtain ⟨k, hkj, hxk, hmin_k⟩ := ih j hjm hxj
            exact ⟨k, le_trans hkj hjm.le, hxk, hmin_k⟩
          · push Not at hex
            exact ⟨m, le_rfl, hm, hex⟩
      obtain ⟨n₀, _, hn₀, hmin₀⟩ := hmin n hn
      exact Set.mem_iUnion.mpr ⟨n₀, hn₀, fun h => by
        rcases Set.mem_iUnion₂.mp h with ⟨j, hj, hxj⟩
        exact hmin₀ j hj hxj⟩
  have hU_eq_reg : (⋃ n : ℕ, U n) = M.core.Sigmaᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion_subset fun n => ?_
      rintro _ ⟨w, hw, rfl⟩
      exact Set.disjoint_left.mp (c_pt (seq n)).disjoint_sigma
        ((c_pt (seq n)).invMapsTo (hball_pt (seq n) hw))
    · refine hcover_U.trans ?_
      rw [← hS_cov, hseq_range]
      rintro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨x, ⟨n, rfl⟩, hxy⟩
      exact Set.mem_iUnion.mpr ⟨n, hxy⟩
  -- Step 2: Prove orthogonality of `(φ ∘ utProj - mean φ)` to EVERY `f ∈ Φ.eigenspace 0`!
  have horth_cone : ∀ (φ : C(M.core.Carrier, ℝ)) (f : Lp ℂ 2 ν), f ∈ Φ.eigenspace 0 →
      ∫ z, (((φ (utProj M z).1 - ∫ x, φ x ∂(coneBaseProbMeasure M) : ℝ) : ℂ) * conj (f z)) ∂ν = 0 := by
    intro φ f hf
    set mean : ℝ := ∫ x, φ x ∂(coneBaseProbMeasure M)
    let ψ : M.core.Carrier → ℂ := fun x => ((φ x - mean : ℝ) : ℂ)
    have hψ_cont : Continuous ψ :=
      Complex.continuous_ofReal.comp (φ.continuous.sub continuous_const)
    -- Lift `conj (f z)` to `Integrable` on `ν`, and partition `UnitTangent M` by `P n := (utProj M ·).1 ⁻¹' E n`.
    let P : ℕ → Set (UnitTangent M) := fun n => (fun z => (utProj M z).1) ⁻¹' E n
    have hP_meas : ∀ n, MeasurableSet (P n) := fun n =>
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable (hE_meas n)
    have hP_disj : Pairwise (Function.onFun Disjoint P) := fun i j hij =>
      (hE_disj hij).preimage _
    have hP_union : (⋃ n : ℕ, P n) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, P, Set.mem_preimage, Set.mem_univ, iff_true]
      have hmem : (utProj M z).1 ∈ ⋃ n : ℕ, E n := by
        rw [hE_union, hU_eq_reg]; exact (utProj M z).2
      exact Set.mem_iUnion.mp hmem
    have hconj_int : Integrable (fun z => conj (f z)) ν :=
      ((Lp.memLp f).integrable one_le_two).norm.mono'
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun _ => by simp)
    have hprod_int : Integrable (fun z => ψ (utProj M z).1 * conj (f z)) ν := by
      let ψC : C(M.core.Carrier, ℂ) := ⟨ψ, hψ_cont⟩
      exact (hconj_int.norm.const_mul ‖ψC‖).mono'
        (((hψ_cont.comp (continuous_subtypeVal.comp (continuous_utProj M))).aestronglyMeasurable).mul
          hconj_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψC _) (norm_nonneg _))
    -- By countable additivity of the integral over `⋃ n, P n = univ`:
    have hsum_P : HasSum (fun n : ℕ => ∫ z in P n, ψ (utProj M z).1 * conj (f z) ∂ν)
        (∫ z, ψ (utProj M z).1 * conj (f z) ∂ν) := by
      have h := hasSum_integral_iUnion hP_meas hP_disj (by rw [hP_union]; exact hprod_int.integrableOn)
      simpa [hP_union] using h
    -- Evaluate each `n`-th term using `integral_ut_over_chart_set`!
    set C_f : ℂ := ∫ v, conj ((e ⟨f, hf⟩).1 v) ∂(sphereProbMeasure d)
    have hterm : ∀ n : ℕ, ∫ z in P n, ψ (utProj M z).1 * conj (f z) ∂ν =
        (∫ x in E n, ψ x ∂(coneBaseProbMeasure M)) * C_f := by
      intro n
      let x := seq n
      let B_n : Set (EuclideanVec d) := (c_pt x).toFun '' E n
      have hEn_sub : E n ⊆ U_pt x := Set.sdiff_subset
      have hEn_src : E n ⊆ (c_pt x).source := fun y hy => by
        rcases hEn_sub hy with ⟨w, hw, rfl⟩; exact (c_pt x).invMapsTo (hball_pt x hw)
      have hBn_sub_ball : B_n ⊆ Metric.ball ((c_pt x).toFun x.1) (ρ_pt x) := by
        rintro _ ⟨y, hy, rfl⟩
        rcases hEn_sub hy with ⟨w, hw, rfl⟩
        rwa [(c_pt x).right_inv w (hball_pt x hw)]
      have hBn_sub_tgt : B_n ⊆ (c_pt x).target := hBn_sub_ball.trans (hball_pt x)
      have hBn_meas : MeasurableSet B_n := by
        have hpre : B_n = Subtype.val '' (((c_pt x).target.domRestrict (c_pt x).invFun) ⁻¹' E n) := by
          ext w
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyt : (c_pt x).toFun y ∈ (c_pt x).target := (c_pt x).mapsTo (hEn_src hy)
            exact ⟨⟨(c_pt x).toFun y, hyt⟩, by
              change (c_pt x).invFun ((c_pt x).toFun y) ∈ E n
              rw [(c_pt x).left_inv y (hEn_src hy)]; exact hy, rfl⟩
          · rintro ⟨⟨w', hw'⟩, hmem, rfl⟩
            exact ⟨(c_pt x).invFun w', hmem, (c_pt x).right_inv w' hw'⟩
        rw [hpre]
        exact (MeasurableEmbedding.subtypeVal (c_pt x).isOpen_target.measurableSet).measurableSet_image.mpr
          ((continuousOn_iff_continuous_domRestrict.mp (c_pt x).continuousOn_invFun).measurable (hE_meas n))
      have hinv_Bn : (c_pt x).invFun '' B_n = E n := by
        ext y
        constructor
        · rintro ⟨w, ⟨y', hy', rfl⟩, rfl⟩
          rwa [(c_pt x).left_inv y' (hEn_src hy')]
        · intro hy
          exact ⟨(c_pt x).toFun y, ⟨y, hy, rfl⟩, (c_pt x).left_inv y (hEn_src hy)⟩
      have hPn_eq : P n =
          { z : UnitTangent M | ∃ hz : (utProj M z).1 ∈ (c_pt x).source, (c_pt x).toFun (utProj M z).1 ∈ B_n } := by
        ext z
        constructor
        · intro hz
          exact ⟨hEn_src hz, (utProj M z).1, hz, rfl⟩
        · rintro ⟨hz, y, hy, hyeq⟩
          have hEq : (utProj M z).1 = y := by
            have h1 := congrArg (c_pt x).invFun hyeq
            rw [(c_pt x).left_inv _ hz, (c_pt x).left_inv _ (hEn_src hy)] at h1
            exact h1.symm
          change (utProj M z).1 ∈ E n
          rw [hEq]
          exact hy
      have hc_rot_int : Integrable (fun v => conj ((e ⟨f, hf⟩).1 (orthSphereMap (g_pt x).rot v)))
          (sphereProbMeasure d) :=
        (((Lp.memLp (e ⟨f, hf⟩).1).comp_measurePreserving
          (measurePreserving_orthSphereMap (g_pt x).rot)).integrable one_le_two).norm.mono'
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable (e ⟨f, hf⟩).1).comp_quasiMeasurePreserving
              (measurePreserving_orthSphereMap (g_pt x).rot).quasiMeasurePreserving))
          (Eventually.of_forall fun _ => by simp)
      have hagree_n : ∀ᵐ p ∂((volume.restrict B_n).prod (sphereProbMeasure d)),
          ∀ hy : p.1 ∈ (c_pt x).target,
            conj (f (utOfChart M (c_pt x) (hc_pt x) p.1 hy p.2)) =
              conj ((e ⟨f, hf⟩).1 (orthSphereMap (g_pt x).rot p.2)) := by
        have hle_m : (volume.restrict B_n).prod (sphereProbMeasure d) ≤
            (volume.restrict (Metric.ball ((c_pt x).toFun x.1) (ρ_pt x))).prod (sphereProbMeasure d) :=
          Measure.prod_mono (Measure.restrict_mono hBn_sub_ball le_rfl) le_rfl
        filter_upwards [ae_mono hle_m (hhe_pt x ⟨f, hf⟩)] with p hp hy
        exact congrArg star (hp hy)
      have hstep := integral_ut_over_chart_set M hν_chart (c_pt x) (hc_pt x) hBn_meas hBn_sub_tgt
        hconj_int hψ_cont hc_rot_int hagree_n
      rw [hPn_eq, hstep, hinv_Bn]
      congr 1
      -- `∫ v, conj ((e f) (g.rot v)) dσ = ∫ v, conj ((e f) v) dσ` by rotation invariance of `σ`!
      have hmp := measurePreserving_orthSphereMap (g_pt x).rot
      have hch := integral_map (haar_continuous_orthSphereMap (g_pt x).rot).measurable.aemeasurable
        (f := fun v => conj ((e ⟨f, hf⟩).1 v))
        (by
          rw [hmp.map_eq]
          exact Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (e ⟨f, hf⟩).1))
      rw [hmp.map_eq] at hch
      exact hch.symm
    -- Sum `(∫_{E n} ψ dμ) * C_f` over `n`:
    have hψ_int_base : Integrable ψ (coneBaseProbMeasure M) := by
      let ψC : C(M.core.Carrier, ℂ) := ⟨ψ, hψ_cont⟩
      exact Integrable.of_bound hψ_cont.aestronglyMeasurable ‖ψC‖
        (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm ψC x)
    have hsum_base : HasSum (fun n : ℕ => ∫ x in E n, ψ x ∂(coneBaseProbMeasure M))
        (∫ x, ψ x ∂(coneBaseProbMeasure M)) := by
      have h := hasSum_integral_iUnion hE_meas hE_disj hψ_int_base.integrableOn
      have hnull_compl : coneBaseProbMeasure M (⋃ n : ℕ, E n)ᶜ = 0 := by
        rw [hE_union, hU_eq_reg, compl_compl]
        simp [coneBaseProbMeasure, M.core.vol_sigma_zero]
      have heq_univ : (coneBaseProbMeasure M).restrict (⋃ n : ℕ, E n) = coneBaseProbMeasure M :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull_compl)
      simpa [heq_univ] using h
    have hbase_zero : ∫ x, ψ x ∂(coneBaseProbMeasure M) = 0 := by
      have hre : ∫ x, (φ x - mean) ∂(coneBaseProbMeasure M) = 0 := by
        have hφ_int : Integrable φ (coneBaseProbMeasure M) :=
          Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
            (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm φ x)
        rw [integral_sub hφ_int (integrable_const mean), integral_const, probReal_univ, one_smul, sub_self]
      have hof : ∫ x, ((φ x - mean : ℝ) : ℂ) ∂(coneBaseProbMeasure M) =
          ((∫ x, (φ x - mean) ∂(coneBaseProbMeasure M) : ℝ) : ℂ) := integral_ofReal
      change ∫ x, ((φ x - mean : ℝ) : ℂ) ∂(coneBaseProbMeasure M) = 0
      rw [hof, hre, Complex.ofReal_zero]
    have hsum_zero : HasSum (fun n : ℕ => ∫ z in P n, ψ (utProj M z).1 * conj (f z) ∂ν) 0 := by
      have hmul := hsum_base.mul_right C_f
      rw [hbase_zero, zero_mul] at hmul
      have hfun_eq : (fun n : ℕ => (∫ x in E n, ψ x ∂(coneBaseProbMeasure M)) * C_f) =
          fun n : ℕ => ∫ z in P n, ψ (utProj M z).1 * conj (f z) ∂ν := funext fun n => (hterm n).symm
      rwa [hfun_eq] at hmul
    exact hsum_P.unique hsum_zero
  -- Step 3: Continuity of `t ↦ (utProj M (Φ.flow t z)).1` on `ℛ` and a.e. shift compatibility!
  have hcont_pos : ∀ z ∈ ℛ, Continuous (fun t : ℝ => (utProj M (Φ.flow t z)).1) := by
    intro z hz
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (Φ.flow t₀ z)).1 (utProj M (Φ.flow t₀ z)).2
    obtain ⟨δ, hδ, hline⟩ := hℛ_line z hz t₀ c hc h₀
    set v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
    let f_loc : ℝ → M.core.Carrier := fun t =>
      c.invFun (c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1)
    have hf_cont : ContinuousAt f_loc t₀ := by
      have hlin : ContinuousAt (fun t : ℝ => c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1) t₀ :=
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).continuousAt
      have hinv : ContinuousAt c.invFun (c.toFun (utProj M (Φ.flow t₀ z)).1) :=
        c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo h₀))
      have h0 : c.toFun (utProj M (Φ.flow t₀ z)).1 + (t₀ - t₀) • v₀.1 = c.toFun (utProj M (Φ.flow t₀ z)).1 := by
        simp
      have hinv' : ContinuousAt c.invFun (c.toFun (utProj M (Φ.flow t₀ z)).1 + (t₀ - t₀) • v₀.1) := by
        simpa [h0] using hinv
      exact ContinuousAt.comp (g := c.invFun)
        (f := fun t : ℝ => c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1) hinv' hlin
    refine hf_cont.congr ?_
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨ht_src, hteq, _⟩ := hline t ht
    simp only [f_loc, ← hteq, c.left_inv _ ht_src]
  -- Shift compatibility on `ℕ × ℚ` extends to all `ℕ × ℝ` by continuity!
  have hshift_pos : ∀ᵐ z ∂ν, z ∈ ℛ ∧
      ∀ (n : ℕ) (s : ℝ), (utProj M (Φ.flow ((n : ℝ) + s) z)).1 =
        (utProj M (Φ.flow s ((Φ.flow 1)^[n] z))).1 := by
    have hiter_eq : ∀ n : ℕ, (fun z => (Φ.flow 1)^[n] z) =ᵐ[ν] (fun z => Φ.flow (n : ℝ) z) := by
      intro n
      induction n with
      | zero => filter_upwards with z; simp [Φ.flow_zero]
      | succ n ih =>
        have h1 := (Φ.measurePreserving 1).quasiMeasurePreserving.ae ih
        have h2 := Φ.flow_add (n : ℝ) 1
        filter_upwards [h1, h2] with z hz1 hz2
        rw [Function.iterate_succ_apply, hz1, ← hz2]
        congr 1; push_cast; ring
    have hnq : ∀ (n : ℕ) (q : ℚ),
        (fun z => Φ.flow ((n : ℝ) + (q : ℝ)) z) =ᵐ[ν] (fun z => Φ.flow (q : ℝ) ((Φ.flow 1)^[n] z)) := by
      intro n q
      have h1 := Φ.flow_add (q : ℝ) (n : ℝ)
      filter_upwards [h1, hiter_eq n] with z hz1 hz2
      rw [add_comm (n : ℝ) (q : ℝ), hz1, hz2]
    have hR_ae : ∀ᵐ z ∂ν, z ∈ ℛ := ae_iff.mpr hℛ_null
    filter_upwards [hR_ae, ae_all_iff.mpr fun n => ae_all_iff.mpr fun q => hnq n q] with z hzR hzq
    refine ⟨hzR, fun n => ?_⟩
    have hRn : (Φ.flow 1)^[n] z ∈ ℛ := by
      induction n with
      | zero => exact hzR
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (Set.ext_iff.mp (hℛ_inv 1) _).mpr ih
    have hc1 : Continuous (fun s : ℝ => (utProj M (Φ.flow ((n : ℝ) + s) z)).1) :=
      (hcont_pos z hzR).comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun s : ℝ => (utProj M (Φ.flow s ((Φ.flow 1)^[n] z))).1) :=
      hcont_pos _ hRn
    have hfun := hc1.ext_on Rat.denseRange_cast hc2 (by
      rintro _ ⟨q, rfl⟩
      exact congrArg (fun w => (utProj M w).1) (hzq n q))
    exact congrFun hfun
  -- Step 4: Countable dense family in `C(M.core.Carrier, ℝ)` + uniform approximation!
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(M.core.Carrier, ℝ)
  have hsingle : ∀ ψ : C(M.core.Carrier, ℝ),
      ∀ᵐ z ∂ν, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1)
        atTop (𝓝 (∫ x, ψ x ∂(coneBaseProbMeasure M))) := by
    intro ψ
    set mean : ℝ := ∫ x, ψ x ∂(coneBaseProbMeasure M)
    let F : UnitTangent M → ℝ := fun z => ψ (utProj M z).1
    let g : UnitTangent M → ℝ := fun _ => mean
    let γ : ℝ → UnitTangent M → ℝ := fun t z => ψ (utProj M (Φ.flow t z)).1
    have hF_meas : AEStronglyMeasurable F ν :=
      (ψ.continuous.comp (continuous_subtypeVal.comp (continuous_utProj M))).aestronglyMeasurable
    have hF_bdd : ∀ᵐ z ∂ν, |F z| ≤ ‖ψ‖ :=
      Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ _
    have hγ_bdd : ∀ᵐ z ∂ν, ∀ t ≥ (0 : ℝ), |γ t z| ≤ ‖ψ‖ :=
      Eventually.of_forall fun z t _ => by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ _
    have hγ_rc : ∀ᵐ z ∂ν, ∀ s ≥ (0 : ℝ), Tendsto (fun u => γ u z) (𝓝[≥] s) (𝓝 (γ s z)) := by
      filter_upwards [ae_iff.mpr hℛ_null] with z hzR s _
      exact ((ψ.continuous.comp (hcont_pos z hzR)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hγ_int : ∀ᵐ z ∂ν, ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun t => γ t z) volume 0 T := by
      filter_upwards [ae_iff.mpr hℛ_null] with z hzR T _
      exact (ψ.continuous.comp (hcont_pos z hzR)).intervalIntegrable 0 T
    have hγ_shift : ∀ᵐ z ∂ν, ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        γ ((n : ℝ) + s) z = γ s ((Φ.flow 1)^[n] z) := by
      filter_upwards [hshift_pos] with z ⟨_, hsh⟩ n s _
      simp only [γ, hsh n s]
    exact tendsto_timeAvg_of_no_nonzero_eig Φ hstrong hnz F g γ ‖ψ‖ (norm_nonneg ψ)
      hF_meas hF_bdd (memLp_const mean) (fun _ => EventuallyEq.rfl) (horth_cone ψ)
      hγ_bdd hγ_rc hγ_int (fun _ => EventuallyEq.rfl) hγ_shift
  have hall_D : ∀ᵐ z ∂ν, ∀ ψ ∈ D,
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1)
        atTop (𝓝 (∫ x, ψ x ∂(coneBaseProbMeasure M))) :=
    (ae_ball_iff hD_count).mpr fun ψ _ => hsingle ψ
  refine ⟨ν, hν, Φ, hν_chart, hstrong, ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_line⟩, ?_⟩
  filter_upwards [ae_iff.mpr hℛ_null, hall_D] with z hzR hzD φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ψ, hψD, hψ_dist⟩ := Metric.mem_closure_iff.mp (hD_dense φ) (ε / 3) (by positivity)
  have hdiff_pt : ∀ x : M.core.Carrier, |φ x - ψ x| < ε / 3 := fun x => by
    have h1 : dist (φ x) (ψ x) ≤ dist φ ψ := ContinuousMap.dist_apply_le_dist x
    rw [Real.dist_eq] at h1; linarith
  have hmean_diff : |(∫ x, φ x ∂(coneBaseProbMeasure M)) - (∫ x, ψ x ∂(coneBaseProbMeasure M))| ≤ ε / 3 := by
    have hφ_int : Integrable φ (coneBaseProbMeasure M) :=
      Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
        (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm φ x)
    have hψ_int : Integrable ψ (coneBaseProbMeasure M) :=
      Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
        (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm ψ x)
    rw [← integral_sub hφ_int hψ_int]
    have hle := norm_integral_le_of_norm_le_const (μ := coneBaseProbMeasure M)
      (f := fun x => φ x - ψ x) (C := ε / 3)
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using (hdiff_pt x).le)
    simpa [Real.norm_eq_abs] using hle
  filter_upwards [Metric.tendsto_nhds.mp (hzD ψ hψD) (ε / 3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with T hTψ hT_pos
  have havg_diff : |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (utProj M (Φ.flow t z)).1) -
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1)| ≤ ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (f := fun t => φ (utProj M (Φ.flow t z)).1) (g := fun t => ψ (utProj M (Φ.flow t z)).1)
      ((φ.continuous.comp (hcont_pos z hzR)).intervalIntegrable 0 T)
      ((ψ.continuous.comp (hcont_pos z hzR)).intervalIntegrable 0 T),
      abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun t => φ (utProj M (Φ.flow t z)).1 - ψ (utProj M (Φ.flow t z)).1) (C := ε / 3)
      fun t _ => by simpa [Real.norm_eq_abs] using (hdiff_pt _).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT_pos] at hle
    calc T⁻¹ * |∫ t in (0 : ℝ)..T, (φ (utProj M (Φ.flow t z)).1 - ψ (utProj M (Φ.flow t z)).1)|
        ≤ T⁻¹ * (ε / 3 * T) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT_pos.le)
      _ = ε / 3 := by field_simp [hT_pos.ne']
  rw [Real.dist_eq] at hTψ ⊢
  calc |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (utProj M (Φ.flow t z)).1) - ∫ x, φ x ∂(coneBaseProbMeasure M)|
      = |((T⁻¹ * ∫ t in (0 : ℝ)..T, φ (utProj M (Φ.flow t z)).1) -
            (T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1)) +
          ((T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1) -
            ∫ x, ψ x ∂(coneBaseProbMeasure M)) +
          ((∫ x, ψ x ∂(coneBaseProbMeasure M)) - ∫ x, φ x ∂(coneBaseProbMeasure M))| := by ring_nf
    _ ≤ |(T⁻¹ * ∫ t in (0 : ℝ)..T, φ (utProj M (Φ.flow t z)).1) -
            (T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1)| +
        |(T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (utProj M (Φ.flow t z)).1) -
            ∫ x, ψ x ∂(coneBaseProbMeasure M)| +
        |(∫ x, ψ x ∂(coneBaseProbMeasure M)) - ∫ x, φ x ∂(coneBaseProbMeasure M)| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [abs_sub_comm (∫ x, ψ x ∂(coneBaseProbMeasure M))]
      linarith
    _ = ε := by ring

end UniformGeodesics

end PolyhedralBilliards
end
