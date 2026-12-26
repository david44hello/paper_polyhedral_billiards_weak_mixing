-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.HaarCocycle
public import PolyhedralBilliards.PolytopeDouble

/-!
# General Heron Metric Double, Polar Measures, and Cone Unfolding

Provides the metric and measure-theoretic foundation for Proposition 2.6 in full generality:
1. Unnormalized `k`-dimensional spherical surface measure `sphSurfMeasure k` and exact Euclidean
   and spherical polar product measure formulas (`euclidean_polar_measure_eq`,
   `spherical_polar_measure_eq`).
2. Spherical arc-length metric helpers (`ArcSphere k`, `sphericalArcDist_*`) and unconditional
   Euclidean/spherical cone unfolding (`euclidean_cone_unfolding_all`, `spherical_cone_unfolding_all`
   for all `θ₁, θ₂ ≥ 0`).
3. Abstract compact Heron metric double `HeronDouble P` for any compact metric space `X` and
   nonempty closed boundary `P.B ⊆ X`:
   - `MetricSpace`, `CompactSpace`, `ConnectedSpace`, `BorelSpace`,
   - `isometry_inl`, `isometry_inr`, `isometry_swap`, `lipschitzWith_fold`,
   - `isRegularLengthSpace_heronDouble`,
   - Exact cone chart lifting (`liftConeEquiv_isom_euclidean`, `liftConeEquiv_isom_spherical`),
   - Exact Euclidean and spherical half-ball doubling (`heronDouble_euclideanHalfBall`,
     `heronDouble_sphericalHalfBall`).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical Pointwise
open MeasureTheory Set Metric Filter

/-! ## Section 1: Surface Measure `sphSurfMeasure` and Polar Product Measure Formulas -/

section PolarMeasures

/-- Unnormalized `k`-dimensional surface measure on `S^k ⊂ ℝ^{k+1}`. -/
noncomputable def sphSurfMeasure (k : ℕ) :
    Measure (Metric.sphere (0 : EuclideanVec (k + 1)) 1) :=
  (volume : Measure (EuclideanVec (k + 1))).toSphere

lemma sphSurfMeasure_univ_lt_top (k : ℕ) : sphSurfMeasure k Set.univ < ⊤ :=
  show (volume : Measure (EuclideanVec (k + 1))).toSphere Set.univ < ⊤ from measure_lt_top _ _

instance instIsFiniteMeasure_sphSurfMeasure (k : ℕ) :
    IsFiniteMeasure (sphSurfMeasure k) :=
  ⟨sphSurfMeasure_univ_lt_top k⟩

lemma measurePreserving_orthSphereMap_sphSurfMeasure {k : ℕ}
    (g : OrthGroup (EuclideanVec (k + 1))) :
    MeasurePreserving (orthSphereMap g) (sphSurfMeasure k) (sphSurfMeasure k) :=
  measurePreserving_orthSphereMap_toSphere g

/-- Any equatorial slice `{ u ∈ S^k | ⟪a, u⟫ = 0 }` (`a ≠ 0`) has `sphSurfMeasure k`-measure zero. -/
lemma sphSurfMeasure_hyperplane_zero {k : ℕ} {a : EuclideanVec (k + 1)} (ha : a ≠ 0) :
    sphSurfMeasure k { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 | ⟪a, u.1⟫_ℝ = 0 } = 0 := by
  unfold sphSurfMeasure
  have hmeas : MeasurableSet
      { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 | ⟪a, u.1⟫_ℝ = 0 } :=
    (isClosed_eq ((innerSL ℝ a).continuous.comp continuous_subtypeVal) continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub : Ioo (0 : ℝ) 1 •
      (Subtype.val '' { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 | ⟪a, u.1⟫_ℝ = 0 }) ⊆
      ((ℝ ∙ a)ᗮ : Set (EuclideanVec (k + 1))) := by
    rintro x ⟨r, _, y, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪a, r • u.1⟫_ℝ = 0
    rw [inner_smul_right, hu, mul_zero]
  have hne_top : (ℝ ∙ a)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanVec (k + 1))) := by
    intro htop
    have ha_mem : a ∈ (ℝ ∙ a)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at ha_mem
    exact ha (inner_self_eq_zero.mp ha_mem)
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top), mul_zero]

private lemma volume_Ioo_zero_smul_sphere {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    {s : Set (Metric.sphere (0 : EuclideanVec n) 1)} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanVec n)) (Ioo (0 : ℝ) b • (Subtype.val '' s)) =
      ENNReal.ofReal (b ^ n / (n : ℝ)) * (volume : Measure (EuclideanVec n)).toSphere s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfinrank : Module.finrank ℝ (EuclideanVec n) = n := finrank_euclideanSpace_fin
  have htoSphere : (volume : Measure (EuclideanVec n)).toSphere s =
      (n : ℝ≥0∞) * (volume : Measure (EuclideanVec n)) (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [Measure.toSphere_apply' _ hs, hfinrank]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [zero_pow hn.ne']
  · have hscale : Ioo (0 : ℝ) b • (Subtype.val '' s) =
        b • (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      simp only [Set.mem_smul, Set.mem_smul_set, Set.mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hrb⟩, y, hy, rfl⟩
        refine ⟨(r / b) • y, ⟨r / b, ⟨div_pos hr0 hb_pos, (div_lt_one hb_pos).mpr hrb⟩, y, hy, rfl⟩, ?_⟩
        rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']
      · rintro ⟨z, ⟨r, ⟨hr0, hr1⟩, y, hy, rfl⟩, rfl⟩
        refine ⟨b * r, ⟨mul_pos hb_pos hr0, by nlinarith⟩, y, hy, ?_⟩
        rw [smul_smul]
    rw [hscale, Measure.addHaar_smul, hfinrank, abs_of_pos (pow_pos hb_pos n), htoSphere, ← mul_assoc]
    congr 1
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from (ENNReal.ofReal_natCast n).symm,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hb_pos.le n) hn_pos.le),
      div_mul_cancel₀ _ hn_pos.ne']

private lemma volume_singleton_smul_sphere {n : ℕ} (hn : 0 < n) {a : ℝ} (ha_pos : 0 < a)
    {s : Set (Metric.sphere (0 : EuclideanVec n) 1)} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanVec n)) (({a} : Set ℝ) • (Subtype.val '' s)) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_antisymm ?_ zero_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hfin : (volume : Measure (EuclideanVec n)).toSphere s < ⊤ := measure_lt_top _ _
  have hcont : ContinuousAt (fun δ : ℝ => (((a + δ) ^ n - (a - δ) ^ n) / (n : ℝ))) 0 :=
    ((((continuous_const.add continuous_id).pow n).sub
      ((continuous_const.sub continuous_id).pow n)).div_const (n : ℝ)).continuousAt
  have h0val : ((a + 0) ^ n - (a - 0) ^ n) / (n : ℝ) = 0 := by simp
  have htend : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (((a + δ) ^ n - (a - δ) ^ n) / (n : ℝ)) *
      (volume : Measure (EuclideanVec n)).toSphere s) (𝓝 0) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (((a + δ) ^ n - (a - δ) ^ n) / (n : ℝ))) (𝓝 0) (𝓝 0) := by
      conv_rhs => rw [← ENNReal.ofReal_zero, ← h0val]
      exact (ENNReal.continuous_ofReal.tendsto _).comp hcont.tendsto
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hfin.ne)
  have hev := (tendsto_order.mp htend).2 ε hε
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη_pos, hη⟩ := hev
  set δ : ℝ := min (a / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ha_pos) (half_pos hη_pos)
  have hδ_lt_a : δ < a := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha_pos)
  have hδ_lt_η : |δ| < η := by
    rw [abs_of_pos hδ_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hsub : ({a} : Set ℝ) • (Subtype.val '' s) ⊆
      (Ioo (0 : ℝ) (a + δ) • (Subtype.val '' s)) \ (Ioo (0 : ℝ) (a - δ) • (Subtype.val '' s)) := by
    rintro x ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hr; rw [hr]
    refine ⟨⟨a, ⟨ha_pos, by linarith⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨r', hr', y', ⟨u', _, rfl⟩, heq⟩
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr'.1.le, Real.norm_of_nonneg ha_pos.le,
      mem_sphere_zero_iff_norm.mp u'.2, mem_sphere_zero_iff_norm.mp u.2, mul_one, mul_one] at hnorm
    linarith [hr'.2]
  have hsub_in : Ioo (0 : ℝ) (a - δ) • (Subtype.val '' s) ⊆
      Ioo (0 : ℝ) (a + δ) • (Subtype.val '' s) := by
    rintro x ⟨r, hr, y, hy, rfl⟩
    exact ⟨r, ⟨hr.1, by linarith [hr.2]⟩, y, hy, rfl⟩
  have hmeas_smul : ∀ c : ℝ, 0 < c →
      MeasurableSet (Ioo (0 : ℝ) c • (Subtype.val '' s)) := fun c hc => by
    have hemb : MeasurableEmbedding
        (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanVec n)).symm) :=
      (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
        (Homeomorph.measurableEmbedding _)
    have him : Ioo (0 : ℝ) c • (Subtype.val '' s) =
        (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanVec n)).symm) ''
          (s ×ˢ Set.Iio (⟨c, Set.mem_Ioi.2 hc⟩ : Set.Ioi (0 : ℝ))) := by
      ext x
      simp only [Set.mem_smul, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_Iio,
        Function.comp_apply, Prod.exists]
      constructor
      · rintro ⟨r, ⟨hr0, hrc⟩, y, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, ⟨r, hr0⟩, ⟨hu, hrc⟩, rfl⟩
      · rintro ⟨u, r, ⟨hu, hrc⟩, rfl⟩
        exact ⟨r.1, ⟨r.2, hrc⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩
    rw [him]
    exact hemb.measurableSet_image.mpr (hs.prod measurableSet_Iio)
  calc (volume : Measure (EuclideanVec n)) (({a} : Set ℝ) • (Subtype.val '' s))
      ≤ (volume : Measure (EuclideanVec n))
          ((Ioo (0 : ℝ) (a + δ) • (Subtype.val '' s)) \ (Ioo (0 : ℝ) (a - δ) • (Subtype.val '' s))) :=
        measure_mono hsub
    _ = volume (Ioo (0 : ℝ) (a + δ) • (Subtype.val '' s)) -
        volume (Ioo (0 : ℝ) (a - δ) • (Subtype.val '' s)) := by
        rw [measure_sdiff hsub_in (hmeas_smul _ (by linarith)).nullMeasurableSet]
        rw [volume_Ioo_zero_smul_sphere hn (by linarith) hs]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
    _ = ENNReal.ofReal (((a + δ) ^ n - (a - δ) ^ n) / (n : ℝ)) *
          (volume : Measure (EuclideanVec n)).toSphere s := by
        rw [volume_Ioo_zero_smul_sphere hn (by linarith) hs,
          volume_Ioo_zero_smul_sphere hn (by linarith) hs, ← ENNReal.sub_mul (fun _ _ => hfin.ne),
          ← ENNReal.ofReal_sub _ (div_nonneg (pow_nonneg (by linarith) n) hn_pos.le), sub_div]
    _ ≤ ε := (hη (by simpa [Real.dist_eq] using hδ_lt_η)).le

private lemma volume_Ioo_smul_sphere {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {s : Set (Metric.sphere (0 : EuclideanVec n) 1)} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanVec n)) (Ioo a b • (Subtype.val '' s)) =
      ENNReal.ofReal ((b ^ n - a ^ n) / (n : ℝ)) * (volume : Measure (EuclideanVec n)).toSphere s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [zero_pow hn.ne', volume_Ioo_zero_smul_sphere hn hab hs]
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hfin : (volume : Measure (EuclideanVec n)).toSphere s < ⊤ := measure_lt_top _ _
  have hsphere_null : (volume : Measure (EuclideanVec n)) (({a} : Set ℝ) • (Subtype.val '' s)) = 0 :=
    volume_singleton_smul_sphere hn ha_pos hs
  have hmeas_Ioo : MeasurableSet (Ioo a b • (Subtype.val '' s)) := by
    have hemb : MeasurableEmbedding
        (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanVec n)).symm) :=
      (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
        (Homeomorph.measurableEmbedding _)
    have him : Ioo a b • (Subtype.val '' s) =
        (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanVec n)).symm) ''
          (s ×ˢ Set.Ioo (⟨a, Set.mem_Ioi.2 ha_pos⟩ : Set.Ioi (0 : ℝ))
            (⟨b, Set.mem_Ioi.2 (lt_trans ha_pos hab_lt)⟩ : Set.Ioi (0 : ℝ))) := by
      ext x
      simp only [Set.mem_smul, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Function.comp_apply,
        Prod.exists, Subtype.mk_lt_mk]
      constructor
      · rintro ⟨r, ⟨har, hrb⟩, y, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, ⟨r, lt_trans ha_pos har⟩, ⟨hu, har, hrb⟩, rfl⟩
      · rintro ⟨u, r, ⟨hu, har, hrb⟩, rfl⟩
        exact ⟨r.1, ⟨har, hrb⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩
    rw [him]
    exact hemb.measurableSet_image.mpr (hs.prod measurableSet_Ioo)
  have hpart : Ioo (0 : ℝ) b • (Subtype.val '' s) =
      (Ioo (0 : ℝ) a • (Subtype.val '' s)) ∪ (({a} : Set ℝ) • (Subtype.val '' s)) ∪
        (Ioo a b • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_union, Set.mem_smul, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, ⟨hr0, hrb⟩, y, hy, rfl⟩
      rcases lt_trichotomy r a with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨r, ⟨hr0, hlt⟩, y, hy, rfl⟩)
      · exact Or.inl (Or.inr ⟨r, rfl, y, hy, rfl⟩)
      · exact Or.inr ⟨r, ⟨hgt, hrb⟩, y, hy, rfl⟩
    · rintro ((⟨r, ⟨hr0, hra⟩, y, hy, rfl⟩ | ⟨r, hr, y, hy, rfl⟩) | ⟨r, ⟨har, hrb⟩, y, hy, rfl⟩)
      · exact ⟨r, ⟨hr0, lt_trans hra hab_lt⟩, y, hy, rfl⟩
      · exact ⟨r, ⟨hr ▸ ha_pos, hr ▸ hab_lt⟩, y, hy, rfl⟩
      · exact ⟨r, ⟨lt_trans ha_pos har, hrb⟩, y, hy, rfl⟩
  have hdisj1 : Disjoint (Ioo (0 : ℝ) a • (Subtype.val '' s)) (({a} : Set ℝ) • (Subtype.val '' s)) := by
    rw [Set.disjoint_left]
    rintro x ⟨r, hr, y, ⟨u, _, rfl⟩, rfl⟩ ⟨r', hr', y', ⟨u', _, rfl⟩, heq⟩
    rw [Set.mem_singleton_iff] at hr'; subst hr'
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg ha_pos.le,
      mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u'.2, mul_one, mul_one] at hnorm
    linarith [hr.2]
  have hdisj2 : Disjoint ((Ioo (0 : ℝ) a • (Subtype.val '' s)) ∪ (({a} : Set ℝ) • (Subtype.val '' s)))
      (Ioo a b • (Subtype.val '' s)) := by
    rw [Set.disjoint_left]
    rintro x (⟨r, hr, y, ⟨u, _, rfl⟩, rfl⟩ | ⟨r, hr, y, ⟨u, _, rfl⟩, rfl⟩)
      ⟨r', hr', y', ⟨u', _, rfl⟩, heq⟩
    · have hnorm := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1.le,
        Real.norm_of_nonneg (lt_trans ha_pos hr'.1).le,
        mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u'.2, mul_one, mul_one] at hnorm
      linarith [hr.2, hr'.1]
    · rw [Set.mem_singleton_iff] at hr; subst hr
      have hnorm := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_pos.le,
        Real.norm_of_nonneg (lt_trans ha_pos hr'.1).le,
        mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u'.2, mul_one, mul_one] at hnorm
      linarith [hr'.1]
  have hvol_sum : (volume : Measure (EuclideanVec n)) (Ioo (0 : ℝ) b • (Subtype.val '' s)) =
      volume (Ioo (0 : ℝ) a • (Subtype.val '' s)) + volume (Ioo a b • (Subtype.val '' s)) := by
    rw [hpart, measure_union hdisj2 hmeas_Ioo]
    congr 1
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hsphere_null, add_zero]))
      (measure_mono Set.subset_union_left)
  have ha_fin : volume (Ioo (0 : ℝ) a • (Subtype.val '' s)) ≠ ⊤ := by
    rw [volume_Ioo_zero_smul_sphere hn ha_pos.le hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hdiff : volume (Ioo a b • (Subtype.val '' s)) =
      volume (Ioo (0 : ℝ) b • (Subtype.val '' s)) - volume (Ioo (0 : ℝ) a • (Subtype.val '' s)) := by
    rw [hvol_sum, ENNReal.add_sub_cancel_left ha_fin]
  rw [hdiff, volume_Ioo_zero_smul_sphere hn (lt_trans ha_pos hab_lt).le hs,
    volume_Ioo_zero_smul_sphere hn ha_pos.le hs, ← ENNReal.sub_mul (fun _ _ => hfin.ne),
    ← ENNReal.ofReal_sub _ (div_nonneg (pow_nonneg ha_pos.le n) hn_pos.le), sub_div]

/-- **Exact Euclidean polar product measure formula:**
    For `p ∈ ℝ^{k+1}` and `ρ > 0`, the polar map `(r, ω) ↦ p + r • ω` pushes forward
    `(euclideanConeRadialMeasure (k + 1) ρ).prod (sphSurfMeasure k)` to `volume` on `ball p ρ \ {p}`. -/
theorem euclidean_polar_measure_eq {k : ℕ} (p : EuclideanVec (k + 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (A : Set (Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1))
    (hA : MeasurableSet A) :
    (volume : Measure (EuclideanVec (k + 1)))
        ((fun x : Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1 =>
            p + x.1.1 • x.2.1) '' A) =
      ((euclideanConeRadialMeasure (k + 1) ρ).prod (sphSurfMeasure k)) A := by
  let Φ : Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1 → EuclideanVec (k + 1) :=
    fun x => p + x.1.1 • x.2.1
  have hΦ_emb : MeasurableEmbedding Φ := by
    let e0 := (homeomorphUnitSphereProd (EuclideanVec (k + 1))).symm
    let ι : Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1 →
        Metric.sphere (0 : EuclideanVec (k + 1)) 1 × Set.Ioi (0 : ℝ) :=
      fun x => (x.2, ⟨x.1.1, x.1.2.1⟩)
    have hι_emb : MeasurableEmbedding ι := by
      have h1 : MeasurableEmbedding (fun r : Set.Ioo (0 : ℝ) ρ => (⟨r.1, r.2.1⟩ : Set.Ioi (0 : ℝ))) :=
        ⟨fun r₁ r₂ h => Subtype.ext (congrArg (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) h),
         continuous_subtypeVal.subtype_mk _ |>.measurable,
         fun s hs => by
           have him : (fun r : Set.Ioo (0 : ℝ) ρ => (⟨r.1, r.2.1⟩ : Set.Ioi (0 : ℝ))) '' s =
               Subtype.val ⁻¹' (Subtype.val '' s) := by
             ext y
             simp only [Set.mem_image, Set.mem_preimage]
             constructor
             · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
             · rintro ⟨r, hr, heq⟩; exact ⟨r, hr, Subtype.ext heq⟩
           rw [him]
           exact ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs).preimage
             continuous_subtypeVal.measurable⟩
      exact (MeasurableEmbedding.id.prodMap h1).comp (Homeomorph.prodComm _ _).measurableEmbedding
    have htr : MeasurableEmbedding (fun x : EuclideanVec (k + 1) => p + x) :=
      (Homeomorph.addLeft p).measurableEmbedding
    have hsub : MeasurableEmbedding (Subtype.val : {x : EuclideanVec (k + 1) // x ≠ 0} → EuclideanVec (k + 1)) :=
      MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl
    have heq : Φ = (fun x => p + x) ∘ Subtype.val ∘ e0 ∘ ι := by
      funext ⟨r, ω⟩; rfl
    rw [heq]
    exact htr.comp (hsub.comp (e0.measurableEmbedding.comp hι_emb))
  have hfin_rad : IsFiniteMeasure (euclideanConeRadialMeasure (k + 1) ρ) := by
    constructor
    unfold euclideanConeRadialMeasure
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs) _
      MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_self]
    calc ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (r ^ k) ∂volume
        ≤ ∫⁻ _r in Ioo 0 ρ, ENNReal.ofReal (ρ ^ k) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun r hr =>
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2.le k)
      _ = ENNReal.ofReal (ρ ^ k) * volume (Ioo 0 ρ) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
  have hmeas_eq : Measure.comap Φ volume =
      (euclideanConeRadialMeasure (k + 1) ρ).prod (sphSurfMeasure k) := by
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.comap_apply Φ hΦ_emb.injective (fun u hu => hΦ_emb.measurableSet_image.mpr hu) _
      (hs.prod ht)]
    let ν₁ : Measure ℝ := Measure.map (fun r : Set.Ioo (0 : ℝ) ρ => r.1)
      ((Measure.comap Φ volume).restrict (Set.univ ×ˢ t) |>.map Prod.fst)
    let ν₂ : Measure ℝ :=
      sphSurfMeasure k t •
        ((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity (fun r => ENNReal.ofReal (r ^ k)))
    have hν₁_apply : ∀ u : Set ℝ, MeasurableSet u →
        ν₁ u = (volume : Measure (EuclideanVec (k + 1))) (Φ '' ((Subtype.val ⁻¹' u) ×ˢ t)) := by
      intro u hu
      rw [Measure.map_apply continuous_subtypeVal.measurable hu,
        Measure.map_apply measurable_fst (hu.preimage continuous_subtypeVal.measurable),
        Measure.restrict_apply ((hu.preimage continuous_subtypeVal.measurable).preimage measurable_fst)]
      have hset : (Prod.fst ⁻¹' ((Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ) ⁻¹' u) :
          Set (Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1)) ∩
          (Set.univ ×ˢ t) = ((Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ) ⁻¹' u) ×ˢ t := by
        ext ⟨r, ω⟩; simp
      rw [hset, Measure.comap_apply Φ hΦ_emb.injective
        (fun w hw => hΦ_emb.measurableSet_image.mpr hw) _
        ((hu.preimage continuous_subtypeVal.measurable).prod ht)]
    have hν₂_apply : ∀ u : Set ℝ, MeasurableSet u →
        ν₂ u = sphSurfMeasure k t *
          ∫⁻ r in u ∩ Ioo (0 : ℝ) ρ, ENNReal.ofReal (r ^ k) ∂volume := by
      intro u hu
      simp only [ν₂, smul_apply, smul_eq_mul, withDensity_apply _ hu,
        Measure.restrict_restrict hu]
    have hν₁_fin : IsFiniteMeasure ν₁ := by
      constructor
      rw [hν₁_apply Set.univ MeasurableSet.univ]
      have hsub : Φ '' ((Subtype.val ⁻¹' Set.univ) ×ˢ t) ⊆ Metric.ball p ρ := by
        rintro _ ⟨⟨r, ω⟩, _, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [Φ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r.2.1.le,
          mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        exact r.2.2
      exact lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top
    have hν₂_fin : IsFiniteMeasure ν₂ := by
      constructor
      rw [hν₂_apply Set.univ MeasurableSet.univ, Set.univ_inter]
      refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
      calc ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (r ^ k) ∂volume
          ≤ ∫⁻ _r in Ioo 0 ρ, ENNReal.ofReal (ρ ^ k) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun r hr =>
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2.le k)
        _ = ENNReal.ofReal (ρ ^ k) * volume (Ioo 0 ρ) := by rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
    have hν_eq : ν₁ = ν₂ := by
      refine Measure.ext_of_Ioc ν₁ ν₂ fun a b hab => ?_
      rw [hν₁_apply (Ioc a b) measurableSet_Ioc, hν₂_apply (Ioc a b) measurableSet_Ioc]
      set a' : ℝ := max 0 (min ρ a)
      set b' : ℝ := max 0 (min ρ b)
      have ha'0 : 0 ≤ a' := le_max_left _ _
      have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left ρ hab.le)
      have hΦ_trans : (volume : Measure (EuclideanVec (k + 1)))
          (Φ '' ((Subtype.val ⁻¹' Ioc a b) ×ˢ t)) =
          volume ((Ioc a b ∩ Ioo 0 ρ) • (Subtype.val '' t)) := by
        have him : Φ '' ((Subtype.val ⁻¹' Ioc a b) ×ˢ t) =
            (fun x => -p + x) ⁻¹' ((Ioc a b ∩ Ioo 0 ρ) • (Subtype.val '' t)) := by
          ext x
          simp only [Set.mem_image, Set.mem_prod, Set.mem_preimage, Set.mem_smul, Set.mem_inter_iff,
            Prod.exists, Φ]
          constructor
          · rintro ⟨r, ω, ⟨hr, hω⟩, rfl⟩
            exact ⟨r.1, ⟨hr, r.2⟩, ω.1, ⟨ω, hω, rfl⟩, by abel⟩
          · rintro ⟨r, ⟨hr1, hr2⟩, _, ⟨ω, hω, rfl⟩, hx⟩
            refine ⟨⟨r, hr2⟩, ω, ⟨hr1, hω⟩, ?_⟩
            have := congrArg (p + ·) hx; simpa [add_assoc] using this
        rw [him, measure_preimage_add]
      rw [hΦ_trans]
      have hset_diff_sub : (Ioc a b ∩ Ioo 0 ρ) ⊆ Ioo a' b' ∪ (if 0 < b' then {b'} else ∅) := by
        intro r ⟨⟨har, hrb⟩, ⟨hr0, hrρ⟩⟩
        by_cases hrb' : r = b'
        · right
          have hb'_pos : 0 < b' := hrb' ▸ hr0
          simp [hb'_pos, hrb']
        · left
          refine ⟨max_lt hr0 (lt_of_le_of_lt (min_le_right _ _) har), ?_⟩
          exact lt_of_le_of_ne (le_trans (le_min hrρ.le hrb) (le_max_right _ _)) hrb'
      have hset_sub : Ioo a' b' ⊆ Ioc a b ∩ Ioo 0 ρ := by
        intro r ⟨ha'r, hrb'⟩
        have hr0 : 0 < r := lt_of_le_of_lt ha'0 ha'r
        have hrb_min : r < min ρ b := by
          dsimp only [b'] at hrb'
          by_cases h0 : min ρ b ≤ 0
          · rw [max_eq_left h0] at hrb'; linarith
          · push Not at h0; rwa [max_eq_right h0.le] at hrb'
        have hrρ : r < ρ := lt_of_lt_of_le hrb_min (min_le_left _ _)
        have hrb : r ≤ b := (lt_of_lt_of_le hrb_min (min_le_right _ _)).le
        have har : a < r := by
          have ha_min : min ρ a < r := lt_of_le_of_lt (le_max_right _ _) ha'r
          by_cases hρa : ρ ≤ a
          · rw [min_eq_left hρa] at ha_min; linarith
          · push Not at hρa; rwa [min_eq_right hρa.le] at ha_min
        exact ⟨⟨har, hrb⟩, ⟨hr0, hrρ⟩⟩
      have hvol_eq : volume ((Ioc a b ∩ Ioo 0 ρ) • (Subtype.val '' t)) =
          volume (Ioo a' b' • (Subtype.val '' t)) := by
        apply le_antisymm
        · calc volume ((Ioc a b ∩ Ioo 0 ρ) • (Subtype.val '' t))
              ≤ volume ((Ioo a' b' ∪ (if 0 < b' then {b'} else ∅)) • (Subtype.val '' t)) :=
                measure_mono (Set.smul_subset_smul_right hset_diff_sub)
            _ = volume ((Ioo a' b' • (Subtype.val '' t)) ∪
                  ((if 0 < b' then {b'} else ∅) • (Subtype.val '' t))) := by
                rw [Set.union_smul]
            _ ≤ volume (Ioo a' b' • (Subtype.val '' t)) +
                  volume ((if 0 < b' then {b'} else ∅) • (Subtype.val '' t)) :=
                measure_union_le _ _
            _ = volume (Ioo a' b' • (Subtype.val '' t)) := by
                split_ifs with hb'
                · rw [volume_singleton_smul_sphere (Nat.succ_pos k) hb' ht, add_zero]
                · simp
        · exact measure_mono (Set.smul_subset_smul_right hset_sub)
      rw [hvol_eq, volume_Ioo_smul_sphere (Nat.succ_pos k) ha'0 hab' ht]
      have hint_eq : ∫⁻ r in Ioc a b ∩ Ioo (0 : ℝ) ρ, ENNReal.ofReal (r ^ k) ∂volume =
          ∫⁻ r in Ioo a' b', ENNReal.ofReal (r ^ k) ∂volume := by
        refine setLIntegral_congr ?_
        have hdiff_null : volume ((Ioc a b ∩ Ioo 0 ρ) \ Ioo a' b') = 0 := by
          refine measure_mono_null (fun r hr => ?_) (by
            split_ifs with hb'
            · exact Real.volume_singleton
            · simp : volume (if 0 < b' then ({b'} : Set ℝ) else ∅) = 0)
          rcases hset_diff_sub hr.1 with h | h
          · exact absurd h hr.2
          · exact h
        exact ae_eq_set.mpr ⟨hdiff_null, by simp [Set.sdiff_eq_empty.mpr hset_sub]⟩
      rw [hint_eq]
      have hint_val : ∫⁻ r in Ioo a' b', ENNReal.ofReal (r ^ k) ∂volume =
          ENNReal.ofReal ((b' ^ (k + 1) - a' ^ (k + 1)) / ((k : ℝ) + 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hab', integral_pow]
        · exact ((continuous_pow k).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg (ha'0.trans hr.1.le) k
      rw [hint_val]
      unfold sphSurfMeasure
      rw [mul_comm]
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    have hval := congrArg (fun μ : Measure ℝ => μ (Subtype.val '' s)) hν_eq
    rw [hν₁_apply (Subtype.val '' s)
        ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs),
      hν₂_apply (Subtype.val '' s)
        ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs)] at hval
    have hpre : (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ) ⁻¹' (Subtype.val '' s) = s :=
      Set.preimage_image_eq s Subtype.val_injective
    rw [hpre] at hval
    rw [hval, mul_comm]
    congr 1
    unfold euclideanConeRadialMeasure
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun u hu => (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hu) _ hs,
      withDensity_apply _ ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs),
      Measure.restrict_restrict ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs)]
    simp only [Nat.add_sub_cancel]
  rw [← hmeas_eq, Measure.comap_apply Φ hΦ_emb.injective
    (fun u hu => hΦ_emb.measurableSet_image.mpr hu) _ hA]

private lemma spherical_polar_1d_ftc (k : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi / 2) :
    ((k : ℝ) + 2) *
      (∫ x in (0 : ℝ)..(Real.cos a),
        ((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) - (x * Real.tan a) ^ (k + 1))) =
      ((k : ℝ) + 1) * ∫ r in a..b, (Real.sin r) ^ k := by
  have hcos_a_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hab hb⟩
  have hcos_b_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb⟩
  have hcos_le : Real.cos b ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha.le (hb.le.trans (half_le_self Real.pi_pos.le)) hab
  have hsin_a_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (lt_trans (lt_of_le_of_lt hab hb) (half_lt_self Real.pi_pos))
  have hsin_b_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hab) (lt_trans hb (half_lt_self Real.pi_pos))
  have htan_b_pos : 0 < Real.tan b := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_b_pos hcos_b_pos
  have hsplit : ∫ x in (0 : ℝ)..(Real.cos a),
      ((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) - (x * Real.tan a) ^ (k + 1)) =
      (∫ x in (0 : ℝ)..(Real.cos b), (x * Real.tan b) ^ (k + 1)) +
      (∫ x in (Real.cos b)..(Real.cos a), (Real.sqrt (1 - x ^ 2)) ^ (k + 1)) -
      (∫ x in (0 : ℝ)..(Real.cos a), (x * Real.tan a) ^ (k + 1)) := by
    have hsub : ∫ x in (0 : ℝ)..(Real.cos a),
        ((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) - (x * Real.tan a) ^ (k + 1)) =
        (∫ x in (0 : ℝ)..(Real.cos a), (min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1)) -
        (∫ x in (0 : ℝ)..(Real.cos a), (x * Real.tan a) ^ (k + 1)) :=
      intervalIntegral.integral_sub
        ((((continuous_id.mul continuous_const).min
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).pow (k + 1)).intervalIntegrable _ _)
        (((continuous_id.mul continuous_const).pow (k + 1)).intervalIntegrable _ _)
    rw [hsub]
    congr 1
    let g_min : ℝ → ℝ := fun x => (min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1)
    have hg_cont : Continuous g_min :=
      ((continuous_id.mul continuous_const).min
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).pow (k + 1)
    have hadj : (∫ x in (0 : ℝ)..(Real.cos b), g_min x) +
        (∫ x in (Real.cos b)..(Real.cos a), g_min x) =
        ∫ x in (0 : ℝ)..(Real.cos a), g_min x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (Real.cos b))
        (hg_cont.intervalIntegrable (Real.cos b) (Real.cos a))
    rw [← hadj]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hcos_b_pos.le] at hx
      dsimp only [g_min]
      congr 1
      apply min_eq_left
      have hsq : (x * Real.tan b) ^ 2 ≤ 1 - x ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq b
        rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow]
        have h1 : x ^ 2 ≤ Real.cos b ^ 2 := by nlinarith [hx.1, hx.2]
        have h3 : x ^ 2 * (1 / Real.cos b ^ 2) ≤ 1 := by
          rw [mul_one_div, div_le_one (sq_pos_of_pos hcos_b_pos)]; exact h1
        have h4 : x ^ 2 * (Real.sin b ^ 2 / Real.cos b ^ 2) + x ^ 2 = x ^ 2 * (1 / Real.cos b ^ 2) := by
          field_simp [hcos_b_pos.ne']; nlinarith
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hcos_le] at hx
      dsimp only [g_min]
      congr 1
      apply min_eq_right
      have hx_pos : 0 ≤ x := le_trans hcos_b_pos.le hx.1
      have hsq : 1 - x ^ 2 ≤ (x * Real.tan b) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq b
        rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow]
        have h1 : Real.cos b ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, hcos_b_pos]
        have h4 : x ^ 2 * (Real.sin b ^ 2 / Real.cos b ^ 2) + x ^ 2 = x ^ 2 / Real.cos b ^ 2 := by
          field_simp [hcos_b_pos.ne']; nlinarith
        have h5 : 1 ≤ x ^ 2 / Real.cos b ^ 2 := (one_le_div (sq_pos_of_pos hcos_b_pos)).mpr h1
        linarith
      calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt ((x * Real.tan b) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = x * Real.tan b := Real.sqrt_sq (mul_nonneg hx_pos htan_b_pos.le)
  have hpow_int : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      ∫ x in (0 : ℝ)..(Real.cos θ), (x * Real.tan θ) ^ (k + 1) =
        (Real.sin θ) ^ (k + 1) * Real.cos θ / ((k : ℝ) + 2) := by
    intro θ hθ0 hθ1
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
    have heq : (fun x : ℝ => (x * Real.tan θ) ^ (k + 1)) =
        fun x => (Real.tan θ) ^ (k + 1) * x ^ (k + 1) := by
      funext x; rw [mul_pow, mul_comm]
    rw [heq, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
    rw [Real.tan_eq_sin_div_cos, div_pow, pow_succ (Real.cos θ) (k + 1)]
    have hkp2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hkp2]
    field_simp [hcos_pos.ne']
  rw [hsplit, hpow_int b (lt_of_lt_of_le ha hab) hb, hpow_int a ha (lt_of_le_of_lt hab hb)]
  let H : ℝ → ℝ := fun r =>
    (Real.sin r) ^ (k + 1) * Real.cos r +
      ((k : ℝ) + 2) * ∫ x in (Real.cos r)..(Real.cos a), (Real.sqrt (1 - x ^ 2)) ^ (k + 1)
  have hH_deriv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt H (((k : ℝ) + 1) * (Real.sin r) ^ k) r := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
    have hr_lt : r < Real.pi / 2 := lt_of_le_of_lt hr.2 hb
    have hsin_nn : 0 ≤ Real.sin r := (Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans hr_lt (half_lt_self Real.pi_pos))).le
    have h1 : HasDerivAt (fun t => (Real.sin t) ^ (k + 1) * Real.cos t)
        (((k + 1 : ℕ) : ℝ) * (Real.sin r) ^ k * Real.cos r * Real.cos r +
          (Real.sin r) ^ (k + 1) * (-Real.sin r)) r :=
      ((Real.hasDerivAt_sin r).pow (k + 1)).mul (Real.hasDerivAt_cos r)
    have hcont_g : Continuous (fun x : ℝ => (Real.sqrt (1 - x ^ 2)) ^ (k + 1)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).pow (k + 1)
    have h2_int : HasDerivAt (fun u : ℝ => ∫ x in u..(Real.cos a), (Real.sqrt (1 - x ^ 2)) ^ (k + 1))
        (-((Real.sqrt (1 - (Real.cos r) ^ 2)) ^ (k + 1))) (Real.cos r) := by
      have hneg := intervalIntegral.integral_hasDerivAt_right
        (hcont_g.intervalIntegrable (Real.cos a) (Real.cos r))
        (hcont_g.stronglyMeasurableAtFilter volume (𝓝 (Real.cos r))) hcont_g.continuousAt
      have heq : (fun u : ℝ => ∫ x in u..(Real.cos a), (Real.sqrt (1 - x ^ 2)) ^ (k + 1)) =
          fun u => -(∫ x in (Real.cos a)..u, (Real.sqrt (1 - x ^ 2)) ^ (k + 1)) := by
        funext u; exact intervalIntegral.integral_symm _ _
      rw [heq]
      exact hneg.neg
    have h2 : HasDerivAt
        (fun t => ((k : ℝ) + 2) * ∫ x in (Real.cos t)..(Real.cos a), (Real.sqrt (1 - x ^ 2)) ^ (k + 1))
        (((k : ℝ) + 2) * (-((Real.sqrt (1 - (Real.cos r) ^ 2)) ^ (k + 1)) * (-Real.sin r))) r :=
      (h2_int.comp r (Real.hasDerivAt_cos r)).const_mul ((k : ℝ) + 2)
    have hsqrt_sin : Real.sqrt (1 - (Real.cos r) ^ 2) = Real.sin r := by
      have hsc := Real.sin_sq_add_cos_sq r
      rw [show 1 - (Real.cos r) ^ 2 = (Real.sin r) ^ 2 by linarith, Real.sqrt_sq hsin_nn]
    have hsum := h1.add h2
    convert hsum using 1
    rw [hsqrt_sin, Nat.cast_add, Nat.cast_one, pow_succ (Real.sin r) k]
    have hsc := Real.sin_sq_add_cos_sq r
    calc ((k : ℝ) + 1) * Real.sin r ^ k
        = ((k : ℝ) + 1) * Real.sin r ^ k * (Real.sin r ^ 2 + Real.cos r ^ 2) := by rw [hsc, mul_one]
      _ = _ := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    (((Real.continuous_sin.pow k).const_mul ((k : ℝ) + 1)).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  dsimp only [H]
  simp only [intervalIntegral.integral_same, mul_zero, add_zero]
  have hkp2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hkp2]

set_option maxHeartbeats 800000 in
/-- **Exact spherical polar product measure formula:**
    For `q ∈ S^{k+1}`, `e : ℝ^{k+1} ≃ₗᵢ[ℝ] (ℝ ∙ q)ᗮ`, `0 < ρ < π/2`,
    `(r, ω) ↦ cos r • q + sin r • e(ω)` pushes forward
    `(sphericalConeRadialMeasure (k + 1) ρ).prod (sphSurfMeasure k)` to `sphSurfMeasure (k + 1)`. -/
theorem spherical_polar_measure_eq {k : ℕ}
    (q : Metric.sphere (0 : EuclideanVec (k + 2)) 1)
    (e : EuclideanVec (k + 1) ≃ₗᵢ[ℝ] (ℝ ∙ q.1)ᗮ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < Real.pi / 2)
    (A : Set (Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1))
    (hA : MeasurableSet A) :
    let Ψ : Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1 →
        Metric.sphere (0 : EuclideanVec (k + 2)) 1 :=
      fun x => ⟨Real.cos x.1.1 • q.1 + Real.sin x.1.1 • (e x.2.1).1, by
        rw [mem_sphere_zero_iff_norm]
        have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        have he1 : ‖(e x.2.1).1‖ = 1 := by
          change ‖e x.2.1‖ = 1; rw [e.norm_map, mem_sphere_zero_iff_norm.mp x.2.2]
        have horth : ⟪q.1, (e x.2.1).1⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e x.2.1).2
        have horth' : ⟪(e x.2.1).1, q.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
        have hsq : ‖Real.cos x.1.1 • q.1 + Real.sin x.1.1 • (e x.2.1).1‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, hq1, he1, horth, horth']
          nlinarith [Real.sin_sq_add_cos_sq x.1.1]
        nlinarith [norm_nonneg (Real.cos x.1.1 • q.1 + Real.sin x.1.1 • (e x.2.1).1)]⟩
    sphSurfMeasure (k + 1) (Ψ '' A) =
      ((sphericalConeRadialMeasure (k + 1) ρ).prod (sphSurfMeasure k)) A := by
  intro Ψ
  have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hqq : ⟪q.1, q.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq1]; norm_num
  have horth_e : ∀ y : EuclideanVec (k + 1), ⟪q.1, (e y).1⟫_ℝ = 0 := fun y =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e y).2
  have horth_e' : ∀ y : EuclideanVec (k + 1), ⟪(e y).1, q.1⟫_ℝ = 0 := fun y => by
    rw [real_inner_comm]; exact horth_e y
  let tailVec : EuclideanVec (k + 2) → EuclideanVec (k + 1) :=
    fun z => WithLp.toLp 2 (fun j : Fin (k + 1) => z j.succ)
  let Φ0 : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] EuclideanVec (k + 2) :=
    { toLinearEquiv :=
        { toFun := fun z => z 0 • q.1 + (e (tailVec z)).1
          invFun := fun w =>
            WithLp.toLp 2 (Fin.cons ⟪q.1, w⟫_ℝ (fun j =>
              (e.symm ⟨w - ⟪q.1, w⟫_ℝ • q.1, by
                rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
                  inner_smul_right, hqq]; ring⟩) j))
          map_add' := fun z₁ z₂ => by
            have ht : tailVec (z₁ + z₂) = tailVec z₁ + tailVec z₂ := rfl
            rw [ht, map_add]
            change (z₁ 0 + z₂ 0) • q.1 + ((e (tailVec z₁)).1 + (e (tailVec z₂)).1) = _
            module
          map_smul' := fun c z => by
            have ht : tailVec (c • z) = c • tailVec z := rfl
            rw [ht, map_smul]
            change (c * z 0) • q.1 + c • (e (tailVec z)).1 = _
            simp only [RingHom.id_apply]; module
          left_inv := fun z => by
            ext i
            have hin : ⟪q.1, z 0 • q.1 + (e (tailVec z)).1⟫_ℝ = z 0 := by
              rw [inner_add_right, inner_smul_right, hqq, horth_e]; ring
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa using hin
            · simp only [Fin.cons_succ]
              have hsub : (⟨z 0 • q.1 + (e (tailVec z)).1 - ⟪q.1, z 0 • q.1 + (e (tailVec z)).1⟫_ℝ • q.1,
                  by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
                    inner_smul_right, hqq]; ring⟩ : (ℝ ∙ q.1)ᗮ) = e (tailVec z) := by
                apply Subtype.ext
                change z 0 • q.1 + (e (tailVec z)).1 - ⟪q.1, z 0 • q.1 + (e (tailVec z)).1⟫_ℝ • q.1 = (e (tailVec z)).1
                rw [hin]; abel
              rw [hsub, e.symm_apply_apply]
          right_inv := fun w => by
            have htail : tailVec (WithLp.toLp 2 (Fin.cons ⟪q.1, w⟫_ℝ (fun j =>
                (e.symm ⟨w - ⟪q.1, w⟫_ℝ • q.1, by
                  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
                    inner_smul_right, hqq]; ring⟩) j))) =
                e.symm ⟨w - ⟪q.1, w⟫_ℝ • q.1, by
                  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
                    inner_smul_right, hqq]; ring⟩ := by
              ext j; rfl
            dsimp only
            rw [htail, e.apply_symm_apply]
            simp only [Fin.cons_zero]
            abel }
      norm_map' := fun z => by
        change ‖z 0 • q.1 + (e (tailVec z)).1‖ = ‖z‖
        have hsq : ‖z 0 • q.1 + (e (tailVec z)).1‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hqq, horth_e, horth_e', mul_one, mul_zero, add_zero, zero_add]
          have he_sq : ⟪(e (tailVec z)).1, (e (tailVec z)).1⟫_ℝ = ‖tailVec z‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq]
            change ‖e (tailVec z)‖ ^ 2 = _
            rw [e.norm_map]
          rw [he_sq]
          conv_lhs => rw [EuclideanSpace.norm_sq_eq]
          conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
          simp only [tailVec, Real.norm_eq_abs, sq_abs]
          ring
        nlinarith [norm_nonneg (z 0 • q.1 + (e (tailVec z)).1), norm_nonneg z] }
  have hΦ0_apply : ∀ (x : ℝ) (y : EuclideanVec (k + 1)),
      Φ0 (WithLp.toLp 2 (Fin.cons x (fun j => y j))) = x • q.1 + (e y).1 := by
    intro x y
    change x • q.1 + (e (tailVec (WithLp.toLp 2 (Fin.cons x (fun j => y j))))).1 = _
    have htail : tailVec (WithLp.toLp 2 (Fin.cons x (fun j => y j))) = y := by ext j; rfl
    rw [htail]
  let E_prod : ℝ × EuclideanVec (k + 1) ≃ᵐ EuclideanVec (k + 2) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm).trans
      (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).symm).trans
        ((MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).trans Φ0.toHomeomorph.toMeasurableEquiv))
  have hE_prod_apply : ∀ (x : ℝ) (y : EuclideanVec (k + 1)),
      E_prod (x, y) = x • q.1 + (e y).1 := by
    intro x y
    have hcons : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).symm
        (x, fun j => y j) = Fin.cons x (fun j => y j) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
    change Φ0 (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).symm
      (x, fun j => y j))) = _
    rw [hcons]
    exact hΦ0_apply x y
  have hE_prod_mp : MeasurePreserving E_prod
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanVec (k + 1))))
      (volume : Measure (EuclideanVec (k + 2))) := by
    have h1 : MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm)
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanVec (k + 1))))
        ((volume : Measure ℝ).prod (volume : Measure (Fin (k + 1) → ℝ))) :=
      (MeasurePreserving.id volume).prod
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1)))
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin (k + 1) → ℝ)))
        (volume : Measure (Fin (k + 2) → ℝ)) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).symm
    have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ))
        (volume : Measure (Fin (k + 2) → ℝ)) (volume : Measure (EuclideanVec (k + 2))) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 2))).symm
    exact Φ0.measurePreserving.comp (h3.comp (h2.comp h1))
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.subtype_mk ?_ _
    exact ((Real.continuous_cos.comp (continuous_subtypeVal.comp continuous_fst)).smul continuous_const).add
      ((Real.continuous_sin.comp (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (e.continuous.comp (continuous_subtypeVal.comp continuous_snd))))
  have hΨ_inj : Function.Injective Ψ := by
    intro ⟨r₁, ω₁⟩ ⟨r₂, ω₂⟩ heq
    have hval := congrArg Subtype.val heq
    have hcos : Real.cos r₁.1 = Real.cos r₂.1 := by
      have h1 := congrArg (fun v => ⟪q.1, v⟫_ℝ) hval
      simpa only [Ψ, inner_add_right, inner_smul_right, hqq, horth_e, mul_one, mul_zero, add_zero] using h1
    have hr : r₁ = r₂ := Subtype.ext (Real.injOn_cos
      ⟨r₁.2.1.le, (r₁.2.2.trans hρ_lt).le.trans (half_le_self Real.pi_pos.le)⟩
      ⟨r₂.2.1.le, (r₂.2.2.trans hρ_lt).le.trans (half_le_self Real.pi_pos.le)⟩ hcos)
    subst hr
    have hsin_pos : 0 < Real.sin r₁.1 :=
      Real.sin_pos_of_pos_of_lt_pi r₁.2.1 (lt_trans (lt_trans r₁.2.2 hρ_lt) (half_lt_self Real.pi_pos))
    have he_eq : (e ω₁.1).1 = (e ω₂.1).1 := by
      have h2 : Real.sin r₁.1 • (e ω₁.1).1 = Real.sin r₁.1 • (e ω₂.1).1 := add_left_cancel hval
      exact smul_right_injective _ hsin_pos.ne' h2
    exact Prod.ext rfl (Subtype.ext (e.injective (Subtype.ext he_eq)))
  have hΨ_emb : MeasurableEmbedding Ψ := by
    let U : Set (Metric.sphere (0 : EuclideanVec (k + 2)) 1) :=
      { u | Real.cos ρ < ⟪q.1, u.1⟫_ℝ ∧ ⟪q.1, u.1⟫_ℝ < 1 }
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const ((innerSL ℝ q.1).continuous.comp continuous_subtypeVal)).inter
        (isOpen_lt ((innerSL ℝ q.1).continuous.comp continuous_subtypeVal) continuous_const)
    have hrange : Set.range Ψ = U := by
      ext u
      simp only [Set.mem_range, U, Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨r, ω, rfl⟩
        have hinner : ⟪q.1, (Ψ (r, ω)).1⟫_ℝ = Real.cos r.1 := by
          simp [Ψ, inner_add_right, inner_smul_right, hqq, horth_e]
        rw [hinner]
        exact ⟨Real.strictAntiOn_cos ⟨r.2.1.le, (r.2.2.trans hρ_lt).le.trans (half_le_self Real.pi_pos.le)⟩
            ⟨hρ_pos.le, hρ_lt.le.trans (half_le_self Real.pi_pos.le)⟩ r.2.2,
          by rw [← Real.cos_zero]
             exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
               ⟨r.2.1.le, (r.2.2.trans hρ_lt).le.trans (half_le_self Real.pi_pos.le)⟩ r.2.1⟩
      · rintro ⟨hgt, hlt⟩
        have hcos_ge : -1 ≤ ⟪q.1, u.1⟫_ℝ := by
          have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ_lt⟩
          linarith
        let r : ℝ := Real.arccos ⟪q.1, u.1⟫_ℝ
        have hr_pos : 0 < r := by
          rw [← Real.arccos_one]
          exact Real.strictAntiOn_arccos ⟨hcos_ge, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
        have hr_lt : r < ρ := by
          rw [← Real.arccos_cos hρ_pos.le (hρ_lt.le.trans (half_le_self Real.pi_pos.le))]
          exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos ρ, Real.cos_le_one ρ⟩
            ⟨hcos_ge, hlt.le⟩ hgt
        have hsin_pos : 0 < Real.sin r :=
          Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans (lt_trans hr_lt hρ_lt) (half_lt_self Real.pi_pos))
        let w : EuclideanVec (k + 2) := (Real.sin r)⁻¹ • (u.1 - ⟪q.1, u.1⟫_ℝ • q.1)
        have hw_orth : w ∈ (ℝ ∙ q.1)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          simp [w, inner_smul_right, inner_sub_right, hqq]
        have hw_norm : ‖w‖ = 1 := by
          have hcos_r : Real.cos r = ⟪q.1, u.1⟫_ℝ := Real.cos_arccos hcos_ge hlt.le
          have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          have hsq : ‖u.1 - ⟪q.1, u.1⟫_ℝ • q.1‖ ^ 2 = (Real.sin r) ^ 2 := by
            have h1 : ‖u.1 - ⟪q.1, u.1⟫_ℝ • q.1‖ ^ 2 = 1 - ⟪q.1, u.1⟫_ℝ ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu1, hq1, mul_one, sq_abs,
                inner_smul_right, real_inner_comm u.1 q.1]
              ring
            have hsc := Real.sin_sq_add_cos_sq r
            rw [hcos_r] at hsc; linarith
          have hnorm_sub : ‖u.1 - ⟪q.1, u.1⟫_ℝ • q.1‖ = Real.sin r := by
            nlinarith [norm_nonneg (u.1 - ⟪q.1, u.1⟫_ℝ • q.1)]
          simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hnorm_sub,
            inv_mul_cancel₀ hsin_pos.ne']
        let ω : Metric.sphere (0 : EuclideanVec (k + 1)) 1 :=
          ⟨e.symm ⟨w, hw_orth⟩, by
            rw [mem_sphere_zero_iff_norm, e.symm.norm_map]; exact hw_norm⟩
        refine ⟨⟨r, hr_pos, hr_lt⟩, ω, Subtype.ext ?_⟩
        change Real.cos r • q.1 + Real.sin r • (e (e.symm ⟨w, hw_orth⟩)).1 = u.1
        rw [e.apply_symm_apply]
        have hcos_r : Real.cos r = ⟪q.1, u.1⟫_ℝ := Real.cos_arccos hcos_ge hlt.le
        simp only [hcos_r, w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
        abel
    let invU : U → Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1 := fun u =>
      let r : ℝ := Real.arccos ⟪q.1, u.1.1⟫_ℝ
      have hcos_ge : -1 ≤ ⟪q.1, u.1.1⟫_ℝ := by
        have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ_lt⟩; linarith [u.2.1]
      have hr_pos : 0 < r := by
        rw [← Real.arccos_one]
        exact Real.strictAntiOn_arccos ⟨hcos_ge, u.2.2.le⟩ ⟨by norm_num, le_rfl⟩ u.2.2
      have hr_lt : r < ρ := by
        rw [← Real.arccos_cos hρ_pos.le (hρ_lt.le.trans (half_le_self Real.pi_pos.le))]
        exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos ρ, Real.cos_le_one ρ⟩
          ⟨hcos_ge, u.2.2.le⟩ u.2.1
      have hsin_pos : 0 < Real.sin r :=
        Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans (lt_trans hr_lt hρ_lt) (half_lt_self Real.pi_pos))
      let w : EuclideanVec (k + 2) := (Real.sin r)⁻¹ • (u.1.1 - ⟪q.1, u.1.1⟫_ℝ • q.1)
      have hw_orth : w ∈ (ℝ ∙ q.1)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        simp [w, inner_smul_right, inner_sub_right, hqq]
      have hw_norm : ‖w‖ = 1 := by
        have hcos_r : Real.cos r = ⟪q.1, u.1.1⟫_ℝ := Real.cos_arccos hcos_ge u.2.2.le
        have hu1 : ‖u.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.1.2
        have hsq : ‖u.1.1 - ⟪q.1, u.1.1⟫_ℝ • q.1‖ ^ 2 = (Real.sin r) ^ 2 := by
          have h1 : ‖u.1.1 - ⟪q.1, u.1.1⟫_ℝ • q.1‖ ^ 2 = 1 - ⟪q.1, u.1.1⟫_ℝ ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu1, hq1, mul_one, sq_abs,
              inner_smul_right, real_inner_comm u.1.1 q.1]
            ring
          have hsc := Real.sin_sq_add_cos_sq r
          rw [hcos_r] at hsc; linarith
        have hnorm_sub : ‖u.1.1 - ⟪q.1, u.1.1⟫_ℝ • q.1‖ = Real.sin r := by
          nlinarith [norm_nonneg (u.1.1 - ⟪q.1, u.1.1⟫_ℝ • q.1)]
        simp [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hnorm_sub,
          inv_mul_cancel₀ hsin_pos.ne']
      (⟨r, hr_pos, hr_lt⟩, ⟨e.symm ⟨w, hw_orth⟩, by
        rw [mem_sphere_zero_iff_norm, e.symm.norm_map]; exact hw_norm⟩)
    have hinvU_cont : Continuous invU := by
      have hinner_cont : Continuous (fun u : U => ⟪q.1, u.1.1⟫_ℝ) :=
        (innerSL ℝ q.1).continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)
      have hr_cont : Continuous (fun u : U => Real.arccos ⟪q.1, u.1.1⟫_ℝ) :=
        Real.continuous_arccos.comp hinner_cont
      refine Continuous.prodMk (hr_cont.subtype_mk _) ?_
      refine Continuous.subtype_mk (e.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _
      have hsin_ne : ∀ u : U, Real.sin (Real.arccos ⟪q.1, u.1.1⟫_ℝ) ≠ 0 := fun u => by
        have hcos_ge : -1 ≤ ⟪q.1, u.1.1⟫_ℝ := by
          have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ_lt⟩; linarith [u.2.1]
        have hr_pos : 0 < Real.arccos ⟪q.1, u.1.1⟫_ℝ := by
          rw [← Real.arccos_one]
          exact Real.strictAntiOn_arccos ⟨hcos_ge, u.2.2.le⟩ ⟨by norm_num, le_rfl⟩ u.2.2
        have hr_lt : Real.arccos ⟪q.1, u.1.1⟫_ℝ < ρ := by
          rw [← Real.arccos_cos hρ_pos.le (hρ_lt.le.trans (half_le_self Real.pi_pos.le))]
          exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos ρ, Real.cos_le_one ρ⟩
            ⟨hcos_ge, u.2.2.le⟩ u.2.1
        exact (Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans (lt_trans hr_lt hρ_lt) (half_lt_self Real.pi_pos))).ne'
      exact ((Real.continuous_sin.comp hr_cont).inv₀ hsin_ne).smul
        ((continuous_subtypeVal.comp continuous_subtypeVal).sub (hinner_cont.smul continuous_const))
    let hHomeo : (Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1) ≃ₜ U :=
      { toFun := fun x => ⟨Ψ x, hrange ▸ ⟨x, rfl⟩⟩
        invFun := invU
        left_inv := fun x => hΨ_inj (by
          change Ψ (invU ⟨Ψ x, _⟩) = Ψ x
          apply Subtype.ext
          have hinner : ⟪q.1, (Ψ x).1⟫_ℝ = Real.cos x.1.1 := by
            simp [Ψ, inner_add_right, inner_smul_right, hqq, horth_e]
          have hr_eq : Real.arccos ⟪q.1, (Ψ x).1⟫_ℝ = x.1.1 := by
            rw [hinner]
            exact Real.arccos_cos x.1.2.1.le ((x.1.2.2.trans hρ_lt).le.trans (half_le_self Real.pi_pos.le))
          have hsin_pos : 0 < Real.sin x.1.1 :=
            Real.sin_pos_of_pos_of_lt_pi x.1.2.1 (lt_trans (lt_trans x.1.2.2 hρ_lt) (half_lt_self Real.pi_pos))
          have h1 : (e (e.symm ⟨(Real.sin (Real.arccos ⟪q.1, (Ψ x).1⟫_ℝ))⁻¹ •
              ((Ψ x).1 - ⟪q.1, (Ψ x).1⟫_ℝ • q.1), by
                rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
                simp [inner_smul_right, inner_sub_right, hqq]⟩)).1 =
              (Real.sin (Real.arccos ⟪q.1, (Ψ x).1⟫_ℝ))⁻¹ • ((Ψ x).1 - ⟪q.1, (Ψ x).1⟫_ℝ • q.1) := by
            rw [e.apply_symm_apply]
          change Real.cos (Real.arccos ⟪q.1, (Ψ x).1⟫_ℝ) • q.1 +
            Real.sin (Real.arccos ⟪q.1, (Ψ x).1⟫_ℝ) •
              (e (e.symm ⟨(Real.sin (Real.arccos ⟪q.1, (Ψ x).1⟫_ℝ))⁻¹ •
                ((Ψ x).1 - ⟪q.1, (Ψ x).1⟫_ℝ • q.1), _⟩)).1 = (Ψ x).1
          rw [h1, hr_eq, hinner, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
          abel)
        right_inv := fun u => by
          apply Subtype.ext; apply Subtype.ext
          dsimp only [Ψ, invU]
          have hcos_ge : -1 ≤ ⟪q.1, u.1.1⟫_ℝ := by
            have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ_lt⟩; linarith [u.2.1]
          have hr_pos : 0 < Real.arccos ⟪q.1, u.1.1⟫_ℝ := by
            rw [← Real.arccos_one]
            exact Real.strictAntiOn_arccos ⟨hcos_ge, u.2.2.le⟩ ⟨by norm_num, le_rfl⟩ u.2.2
          have hr_lt : Real.arccos ⟪q.1, u.1.1⟫_ℝ < ρ := by
            rw [← Real.arccos_cos hρ_pos.le (hρ_lt.le.trans (half_le_self Real.pi_pos.le))]
            exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos ρ, Real.cos_le_one ρ⟩
              ⟨hcos_ge, u.2.2.le⟩ u.2.1
          have hsin_pos : 0 < Real.sin (Real.arccos ⟪q.1, u.1.1⟫_ℝ) :=
            Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans (lt_trans hr_lt hρ_lt) (half_lt_self Real.pi_pos))
          have hcos_r : Real.cos (Real.arccos ⟪q.1, u.1.1⟫_ℝ) = ⟪q.1, u.1.1⟫_ℝ :=
            Real.cos_arccos hcos_ge u.2.2.le
          simp only [hcos_r, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
          abel
        continuous_toFun := hΨ_cont.subtype_mk _
        continuous_invFun := hinvU_cont }
    have hcomp : Ψ = Subtype.val ∘ hHomeo := rfl
    rw [hcomp]
    exact (MeasurableEmbedding.subtypeVal hU_open.measurableSet).comp hHomeo.measurableEmbedding
  have hrect_Ioo : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < ρ →
      ∀ {t : Set (Metric.sphere (0 : EuclideanVec (k + 1)) 1)}, MeasurableSet t →
      sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo a b) ×ˢ t)) =
        (∫⁻ r in Ioo a b, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume) * sphSurfMeasure k t := by
    intro a b ha hab hb t ht
    have hmeas_im : MeasurableSet (Ψ '' ((Subtype.val ⁻¹' Ioo a b) ×ˢ t)) :=
      hΨ_emb.measurableSet_image.mpr ((measurableSet_Ioo.preimage continuous_subtypeVal.measurable).prod ht)
    unfold sphSurfMeasure
    rw [Measure.toSphere_apply' _ hmeas_im, finrank_euclideanSpace_fin]
    set S : Set (EuclideanVec (k + 2)) :=
      Ioo (0 : ℝ) 1 • (Subtype.val '' (Ψ '' ((Subtype.val ⁻¹' Ioo a b) ×ˢ t)))
    have hS_meas : MeasurableSet S := by
      have hemb : MeasurableEmbedding
          (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanVec (k + 2))).symm) :=
        (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comp
          (Homeomorph.measurableEmbedding _)
      have him : S = (Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanVec (k + 2))).symm) ''
          ((Ψ '' ((Subtype.val ⁻¹' Ioo a b) ×ˢ t)) ×ˢ
            Set.Iio (⟨1, Set.mem_Ioi.2 one_pos⟩ : Set.Ioi (0 : ℝ))) := by
        ext x
        simp only [S, Set.mem_smul, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_Iio,
          Function.comp_apply, Prod.exists]
        constructor
        · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, ⟨r, hr0⟩, ⟨hu, hr1⟩, rfl⟩
        · rintro ⟨u, r, ⟨hu, hr1⟩, rfl⟩
          exact ⟨r.1, ⟨r.2, hr1⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩
      rw [him]
      exact hemb.measurableSet_image.mpr (hmeas_im.prod measurableSet_Iio)
    change ((k + 2 : ℕ) : ℝ≥0∞) * volume S = _
    rw [← hE_prod_mp.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply (E_prod.measurable hS_meas)]
    have hcos_a_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hab (lt_trans hb hρ_lt)⟩
    have hslice : ∀ x : ℝ,
        (fun y : EuclideanVec (k + 1) => (x, y)) ⁻¹' (E_prod ⁻¹' S) =
          if x ∈ Ioo (0 : ℝ) (Real.cos a) then
            Ioo (x * Real.tan a) (min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) • (Subtype.val '' t)
          else ∅ := by
      intro x
      ext y
      simp only [Set.mem_preimage, hE_prod_apply, S, Set.mem_smul, Set.mem_image, Set.mem_prod,
        Set.mem_Ioo, Prod.exists]
      by_cases hx : 0 < x ∧ x < Real.cos a
      · rw [if_pos hx]
        simp only [Set.mem_smul, Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨s₀, ⟨hs0, hs1⟩, _, ⟨_, ⟨r, ω, ⟨⟨har, hrb⟩, hω⟩, rfl⟩, rfl⟩, heq⟩
          have hr_lt : r.1 < Real.pi / 2 := lt_trans r.2.2 hρ_lt
          have hcos_r_pos : 0 < Real.cos r.1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩
          have hsin_r_pos : 0 < Real.sin r.1 := Real.sin_pos_of_pos_of_lt_pi r.2.1 (lt_trans hr_lt (half_lt_self Real.pi_pos))
          have hx_eq : x = s₀ * Real.cos r.1 := by
            have h1 := congrArg (fun v => ⟪q.1, v⟫_ℝ) heq
            dsimp only [Ψ] at h1
            simp only [inner_smul_right, inner_add_right, hqq, horth_e, mul_one, mul_zero,
              add_zero] at h1
            exact h1.symm
          have hy_eq : y = (s₀ * Real.sin r.1) • ω.1 := by
            have h2 : (e y).1 = (e ((s₀ * Real.sin r.1) • ω.1)).1 := by
              rw [map_smul]
              have h3 : x • q.1 + (e y).1 = (s₀ * Real.cos r.1) • q.1 + (s₀ * Real.sin r.1) • (e ω.1).1 := by
                simpa [Ψ, smul_add, smul_smul] using heq.symm
              rw [← hx_eq] at h3
              exact add_left_cancel h3
            exact e.injective (Subtype.ext h2)
          refine ⟨s₀ * Real.sin r.1, ⟨?_, lt_min ?_ ?_⟩, ω.1, ⟨ω, hω, rfl⟩, hy_eq.symm⟩
          · rw [hx_eq, Real.tan_eq_sin_div_cos]
            have htan_lt : Real.tan a < Real.tan r.1 :=
              Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hab (lt_trans hb hρ_lt)⟩
                ⟨by linarith [Real.pi_pos], hr_lt⟩ har
            rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan_lt
            have hmul := mul_lt_mul_of_pos_left htan_lt (mul_pos hs0 hcos_r_pos)
            have h1 : s₀ * Real.cos r.1 * (Real.sin r.1 / Real.cos r.1) = s₀ * Real.sin r.1 := by
              field_simp [hcos_r_pos.ne']
            linarith
          · rw [hx_eq, Real.tan_eq_sin_div_cos]
            have htan_lt : Real.tan r.1 < Real.tan b :=
              Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hr_lt⟩
                ⟨by linarith [Real.pi_pos], lt_trans hb hρ_lt⟩ hrb
            rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan_lt
            have hmul := mul_lt_mul_of_pos_left htan_lt (mul_pos hs0 hcos_r_pos)
            have h1 : s₀ * Real.cos r.1 * (Real.sin r.1 / Real.cos r.1) = s₀ * Real.sin r.1 := by
              field_simp [hcos_r_pos.ne']
            linarith
          · have hsq : (s₀ * Real.sin r.1) ^ 2 < 1 - x ^ 2 := by
              rw [hx_eq]
              have hsc := Real.sin_sq_add_cos_sq r.1
              have hs_sq : s₀ ^ 2 < 1 := by nlinarith
              nlinarith
            exact (Real.lt_sqrt (mul_nonneg hs0.le hsin_r_pos.le)).mpr hsq
        · rintro ⟨ρy, ⟨hlo, hhi⟩, _, ⟨ω, hω, rfl⟩, rfl⟩
          have htan_a_pos : 0 < Real.tan a := by
            rw [Real.tan_eq_sin_div_cos]
            exact div_pos (Real.sin_pos_of_pos_of_lt_pi ha (lt_trans (lt_of_le_of_lt hab (lt_trans hb hρ_lt)) (half_lt_self Real.pi_pos)))
              hcos_a_pos
          have hρy_pos : 0 < ρy := lt_trans (mul_pos hx.1 htan_a_pos) hlo
          have hρy_lt_sqrt : ρy < Real.sqrt (1 - x ^ 2) := lt_of_lt_of_le hhi (min_le_right _ _)
          have hρy_lt_tanb : ρy < x * Real.tan b := lt_of_lt_of_le hhi (min_le_left _ _)
          have hx_sq_lt : x ^ 2 < 1 := by
            have hca : Real.cos a < 1 := by
              rw [← Real.cos_zero]
              exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                ⟨ha.le, (lt_of_le_of_lt hab (lt_trans hb hρ_lt)).le.trans (half_le_self Real.pi_pos.le)⟩ ha
            nlinarith [hx.1, hx.2]
          set s₀ : ℝ := Real.sqrt (x ^ 2 + ρy ^ 2)
          have hs0_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
          have hs0_lt1 : s₀ < 1 := by
            rw [Real.sqrt_lt' one_pos]
            have h1 : ρy ^ 2 < 1 - x ^ 2 := by
              have := (Real.lt_sqrt hρy_pos.le).mp hρy_lt_sqrt
              linarith
            linarith
          set r : ℝ := Real.arctan (ρy / x)
          have hdiv_gt : Real.tan a < ρy / x := (lt_div_iff₀ hx.1).mpr (by linarith)
          have hdiv_lt : ρy / x < Real.tan b := (div_lt_iff₀ hx.1).mpr (by linarith)
          have har : a < r := by
            rw [← Real.arctan_tan (by linarith [Real.pi_pos]) (lt_of_le_of_lt hab (lt_trans hb hρ_lt))]
            exact Real.arctan_strictMono hdiv_gt
          have hrb : r < b := by
            rw [← Real.arctan_tan (by linarith [Real.pi_pos]) (lt_trans hb hρ_lt)]
            exact Real.arctan_strictMono hdiv_lt
          have hcos_r : Real.cos r = x / s₀ := by
            rw [Real.cos_arctan]
            have h1 : 1 + (ρy / x) ^ 2 = (x ^ 2 + ρy ^ 2) / x ^ 2 := by field_simp [hx.1.ne']
            rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.1.le]
            dsimp only [s₀] at hs0_pos ⊢
            field_simp [hx.1.ne', hs0_pos.ne']
          have hsin_r : Real.sin r = ρy / s₀ := by
            rw [Real.sin_arctan]
            have h1 : 1 + (ρy / x) ^ 2 = (x ^ 2 + ρy ^ 2) / x ^ 2 := by field_simp [hx.1.ne']
            rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.1.le]
            dsimp only [s₀] at hs0_pos ⊢
            field_simp [hx.1.ne', hs0_pos.ne']
          refine ⟨s₀, ⟨hs0_pos, hs0_lt1⟩, (Ψ (⟨r, lt_trans ha har, lt_trans hrb hb⟩, ω)).1,
            ⟨Ψ (⟨r, lt_trans ha har, lt_trans hrb hb⟩, ω),
              ⟨⟨r, lt_trans ha har, lt_trans hrb hb⟩, ω, ⟨⟨har, hrb⟩, hω⟩, rfl⟩, rfl⟩, ?_⟩
          simp only [Ψ, smul_add, smul_smul, hcos_r, hsin_r,
            mul_div_cancel₀ _ hs0_pos.ne', map_smul]; rfl
      · rw [if_neg hx]
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨s₀, ⟨hs0, hs1⟩, _, ⟨_, ⟨r, ω, ⟨⟨har, hrb⟩, _⟩, rfl⟩, rfl⟩, heq⟩
        have hr_lt : r.1 < Real.pi / 2 := lt_trans r.2.2 hρ_lt
        have hx_eq : x = s₀ * Real.cos r.1 := by
          have h1 := congrArg (fun v => ⟪q.1, v⟫_ℝ) heq
          dsimp only [Ψ] at h1
          simp only [inner_smul_right, inner_add_right, hqq, horth_e, mul_one, mul_zero,
            add_zero] at h1
          exact h1.symm
        have hcos_r_pos : 0 < Real.cos r.1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩
        have hcos_lt : Real.cos r.1 < Real.cos a :=
          Real.strictAntiOn_cos ⟨ha.le, (lt_of_le_of_lt hab (lt_trans hb hρ_lt)).le.trans (half_le_self Real.pi_pos.le)⟩
            ⟨r.2.1.le, hr_lt.le.trans (half_le_self Real.pi_pos.le)⟩ har
        apply hx
        refine ⟨by rw [hx_eq]; positivity, ?_⟩
        rw [hx_eq]
        calc s₀ * Real.cos r.1 < 1 * Real.cos r.1 := mul_lt_mul_of_pos_right hs1 hcos_r_pos
          _ = Real.cos r.1 := one_mul _
          _ < Real.cos a := hcos_lt
    simp_rw [hslice]
    have hite : (fun x : ℝ => volume (if x ∈ Ioo (0 : ℝ) (Real.cos a) then
        Ioo (x * Real.tan a) (min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) • (Subtype.val '' t) else ∅)) =
        (Ioo (0 : ℝ) (Real.cos a)).indicator (fun x =>
          ENNReal.ofReal (((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) - (x * Real.tan a) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) *
            (volume : Measure (EuclideanVec (k + 1))).toSphere t) := by
      funext x
      by_cases hx : x ∈ Ioo (0 : ℝ) (Real.cos a)
      · rw [if_pos hx, Set.indicator_of_mem hx]
        have htan_a_nn : 0 ≤ Real.tan a := by
          rw [Real.tan_eq_sin_div_cos]
          exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi ha (lt_trans (lt_of_le_of_lt hab (lt_trans hb hρ_lt)) (half_lt_self Real.pi_pos))).le hcos_a_pos.le
        have htan_le : Real.tan a ≤ Real.tan b :=
          Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hab (lt_trans hb hρ_lt)⟩
            ⟨by linarith [Real.pi_pos], lt_trans hb hρ_lt⟩ hab
        have hle_sqrt : x * Real.tan a ≤ Real.sqrt (1 - x ^ 2) := by
          apply Real.le_sqrt_of_sq_le
          have hsc := Real.sin_sq_add_cos_sq a
          rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow]
          have h1 : x ^ 2 ≤ Real.cos a ^ 2 := by nlinarith [hx.1, hx.2]
          have h4 : x ^ 2 * (Real.sin a ^ 2 / Real.cos a ^ 2) + x ^ 2 = x ^ 2 / Real.cos a ^ 2 := by
            field_simp [hcos_a_pos.ne']; nlinarith
          have h5 : x ^ 2 / Real.cos a ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hcos_a_pos)).mpr h1
          linarith
        have hle_min : x * Real.tan a ≤ min (x * Real.tan b) (Real.sqrt (1 - x ^ 2)) :=
          le_min (mul_le_mul_of_nonneg_left htan_le hx.1.le) hle_sqrt
        exact volume_Ioo_smul_sphere (Nat.succ_pos k) (mul_nonneg hx.1.le htan_a_nn) hle_min ht
      · rw [if_neg hx, Set.indicator_of_notMem hx, measure_empty]
    rw [hite, lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by
      exact (ENNReal.continuous_ofReal.comp
        (((((continuous_id.mul continuous_const).min
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).pow (k + 1)).sub
          ((continuous_id.mul continuous_const).pow (k + 1))).div_const _)).measurable)]
    have hnonneg_x : ∀ x ∈ Ioo (0 : ℝ) (Real.cos a),
        0 ≤ ((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) - (x * Real.tan a) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
      intro x hx
      apply div_nonneg _ (Nat.cast_nonneg _)
      have htan_a_nn : 0 ≤ Real.tan a := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi ha (lt_trans (lt_of_le_of_lt hab (lt_trans hb hρ_lt)) (half_lt_self Real.pi_pos))).le hcos_a_pos.le
      have htan_le : Real.tan a ≤ Real.tan b :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hab (lt_trans hb hρ_lt)⟩
          ⟨by linarith [Real.pi_pos], lt_trans hb hρ_lt⟩ hab
      have hle_sqrt : x * Real.tan a ≤ Real.sqrt (1 - x ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        have hsc := Real.sin_sq_add_cos_sq a
        rw [Real.tan_eq_sin_div_cos, mul_pow, div_pow]
        have h1 : x ^ 2 ≤ Real.cos a ^ 2 := by nlinarith [hx.1, hx.2]
        have h4 : x ^ 2 * (Real.sin a ^ 2 / Real.cos a ^ 2) + x ^ 2 = x ^ 2 / Real.cos a ^ 2 := by
          field_simp [hcos_a_pos.ne']; nlinarith
        have h5 : x ^ 2 / Real.cos a ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hcos_a_pos)).mpr h1
        linarith
      have hle_min : x * Real.tan a ≤ min (x * Real.tan b) (Real.sqrt (1 - x ^ 2)) :=
        le_min (mul_le_mul_of_nonneg_left htan_le hx.1.le) hle_sqrt
      linarith [pow_le_pow_left₀ (mul_nonneg hx.1.le htan_a_nn) hle_min (k + 1)]
    have hint_x : IntegrableOn
        (fun x : ℝ => ((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) -
          (x * Real.tan a) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ))
        (Ioo (0 : ℝ) (Real.cos a)) volume := by
      have hc : Continuous (fun x : ℝ =>
          ((min (x * Real.tan b) (Real.sqrt (1 - x ^ 2))) ^ (k + 1) -
            (x * Real.tan a) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) :=
        ((((continuous_id.mul continuous_const).min
            (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).pow (k + 1)).sub
          ((continuous_id.mul continuous_const).pow (k + 1))).div_const _
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg_x)]
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcos_a_pos.le,
      intervalIntegral.integral_div]
    have hsin_int : ∫⁻ r in Ioo a b, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume =
        ENNReal.ofReal (∫ r in a..b, (Real.sin r) ^ k) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
      · exact ((Real.continuous_sin.pow k).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      · exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => pow_nonneg
          (Real.sin_pos_of_pos_of_lt_pi (lt_trans ha hr.1) (lt_trans (lt_trans hr.2 hb) (lt_trans hρ_lt (half_lt_self Real.pi_pos)))).le k
    rw [hsin_int, ← mul_assoc]
    congr 1
    have hcast2 : ((k + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) + 2) := by
      push_cast; rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat]
    rw [hcast2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hkp1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hftc := spherical_polar_1d_ftc k ha hab (lt_trans hb hρ_lt)
    rw [Nat.cast_add, Nat.cast_one, mul_div_assoc', hftc, mul_div_cancel_left₀ _ hkp1_ne]
  have hlat_zero : ∀ (r : Set.Ioo (0 : ℝ) ρ) (t : Set (Metric.sphere (0 : EuclideanVec (k + 1)) 1)),
      MeasurableSet t →
      sphSurfMeasure (k + 1) (Ψ '' ({r} ×ˢ t)) = 0 := by
    intro r t ht
    refine le_antisymm ?_ zero_le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hfin : sphSurfMeasure k t < ⊤ := measure_lt_top _ _
    have htend : Filter.Tendsto
        (fun δ : ℝ => ENNReal.ofReal (2 * δ) * sphSurfMeasure k t) (𝓝 0) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (2 * δ)) (𝓝 0) (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        have h0 : Filter.Tendsto (fun δ : ℝ => (2 : ℝ) * δ) (𝓝 0) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).continuousAt
        rw [mul_zero] at h0
        exact ENNReal.tendsto_ofReal h0
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hfin.ne)
    have hev := (tendsto_order.mp htend).2 ε hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη_pos, hη⟩ := hev
    set δ : ℝ := min (min (r.1 / 2) ((ρ - r.1) / 2)) (η / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos r.2.1) (half_pos (sub_pos.mpr r.2.2))) (half_pos hη_pos)
    have hδ_lt_r : δ < r.1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self r.2.1)
    have hδ_lt_ρ : r.1 + δ < ρ := by
      have hδ_le : δ ≤ (ρ - r.1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [r.2.2]
    have hδ_lt_η : |δ| < η := by
      rw [abs_of_pos hδ_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
    have hsub : Ψ '' ({r} ×ˢ t) ⊆ Ψ '' ((Subtype.val ⁻¹' Ioo (r.1 - δ) (r.1 + δ)) ×ˢ t) :=
      Set.image_mono (Set.prod_mono_left fun x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨by linarith, by linarith⟩)
    calc sphSurfMeasure (k + 1) (Ψ '' ({r} ×ˢ t))
        ≤ sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo (r.1 - δ) (r.1 + δ)) ×ˢ t)) :=
          measure_mono hsub
      _ = (∫⁻ s in Ioo (r.1 - δ) (r.1 + δ), ENNReal.ofReal ((Real.sin s) ^ k) ∂volume) *
            sphSurfMeasure k t := hrect_Ioo (by linarith) (by linarith) hδ_lt_ρ ht
      _ ≤ (∫⁻ _s in Ioo (r.1 - δ) (r.1 + δ), 1 ∂volume) * sphSurfMeasure k t := by
          gcongr with s
          have hle1 : (Real.sin s) ^ k ≤ 1 := by
            calc (Real.sin s) ^ k ≤ |Real.sin s| ^ k := le_abs_self _ |>.trans (by rw [abs_pow])
              _ ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one s) k
              _ = 1 := one_pow k
          exact (ENNReal.ofReal_le_ofReal hle1).trans (by simp)
      _ = ENNReal.ofReal (2 * δ) * sphSurfMeasure k t := by
          rw [setLIntegral_const, one_mul, Real.volume_Ioo]
          congr 2; ring
      _ ≤ ε := (hη (by simpa [Real.dist_eq] using hδ_lt_η)).le
  have hfin_rad : IsFiniteMeasure (sphericalConeRadialMeasure (k + 1) ρ) := by
    constructor
    unfold sphericalConeRadialMeasure
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs) _
      MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_self, Nat.add_sub_cancel]
    calc ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume
        ≤ ∫⁻ _r in Ioo 0 ρ, 1 ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun r _ => by
            have hle1 : (Real.sin r) ^ k ≤ 1 := by
              calc (Real.sin r) ^ k ≤ |Real.sin r| ^ k := le_abs_self _ |>.trans (by rw [abs_pow])
                _ ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one r) k
                _ = 1 := one_pow k
            exact (ENNReal.ofReal_le_ofReal hle1).trans (by simp)
      _ = volume (Ioo 0 ρ) := by rw [setLIntegral_const, one_mul]
      _ < ⊤ := by simp [Real.volume_Ioo]
  have hmeas_eq : Measure.comap Ψ (sphSurfMeasure (k + 1)) =
      (sphericalConeRadialMeasure (k + 1) ρ).prod (sphSurfMeasure k) := by
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.comap_apply Ψ hΨ_emb.injective (fun u hu => hΨ_emb.measurableSet_image.mpr hu) _
      (hs.prod ht)]
    let ν₁ : Measure ℝ := Measure.map (fun r : Set.Ioo (0 : ℝ) ρ => r.1)
      ((Measure.comap Ψ (sphSurfMeasure (k + 1))).restrict (Set.univ ×ˢ t) |>.map Prod.fst)
    let ν₂ : Measure ℝ :=
      sphSurfMeasure k t •
        ((volume.restrict (Ioo (0 : ℝ) ρ)).withDensity (fun r => ENNReal.ofReal ((Real.sin r) ^ k)))
    have hν₁_apply : ∀ u : Set ℝ, MeasurableSet u →
        ν₁ u = sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' u) ×ˢ t)) := by
      intro u hu
      rw [Measure.map_apply continuous_subtypeVal.measurable hu,
        Measure.map_apply measurable_fst (hu.preimage continuous_subtypeVal.measurable),
        Measure.restrict_apply ((hu.preimage continuous_subtypeVal.measurable).preimage measurable_fst)]
      have hset : (Prod.fst ⁻¹' ((Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ) ⁻¹' u) :
          Set (Set.Ioo (0 : ℝ) ρ × Metric.sphere (0 : EuclideanVec (k + 1)) 1)) ∩
          (Set.univ ×ˢ t) = ((Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ) ⁻¹' u) ×ˢ t := by
        ext ⟨r, ω⟩; simp
      rw [hset, Measure.comap_apply Ψ hΨ_emb.injective
        (fun w hw => hΨ_emb.measurableSet_image.mpr hw) _
        ((hu.preimage continuous_subtypeVal.measurable).prod ht)]
    have hν₂_apply : ∀ u : Set ℝ, MeasurableSet u →
        ν₂ u = sphSurfMeasure k t *
          ∫⁻ r in u ∩ Ioo (0 : ℝ) ρ, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume := by
      intro u hu
      simp only [ν₂, smul_apply, smul_eq_mul, withDensity_apply _ hu,
        Measure.restrict_restrict hu]
    have hν₁_fin : IsFiniteMeasure ν₁ := by
      constructor
      rw [hν₁_apply Set.univ MeasurableSet.univ]
      exact measure_lt_top _ _
    have hν₂_fin : IsFiniteMeasure ν₂ := by
      constructor
      rw [hν₂_apply Set.univ MeasurableSet.univ, Set.univ_inter]
      refine ENNReal.mul_lt_top (measure_lt_top _ _) ?_
      calc ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume
          ≤ ∫⁻ _r in Ioo 0 ρ, 1 ∂volume :=
            setLIntegral_mono' measurableSet_Ioo fun r _ => by
              have hle1 : (Real.sin r) ^ k ≤ 1 := by
                calc (Real.sin r) ^ k ≤ |Real.sin r| ^ k := le_abs_self _ |>.trans (by rw [abs_pow])
                  _ ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one r) k
                  _ = 1 := one_pow k
              exact (ENNReal.ofReal_le_ofReal hle1).trans (by simp)
        _ < ⊤ := by rw [setLIntegral_const, one_mul]; simp [Real.volume_Ioo]
    have hν_eq : ν₁ = ν₂ := by
      refine Measure.ext_of_Ioc ν₁ ν₂ fun a b hab => ?_
      rw [hν₁_apply (Ioc a b) measurableSet_Ioc, hν₂_apply (Ioc a b) measurableSet_Ioc]
      set a' : ℝ := max 0 (min ρ a)
      set b' : ℝ := max 0 (min ρ b)
      have ha'0 : 0 ≤ a' := le_max_left _ _
      have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left ρ hab.le)
      have hb'ρ : b' ≤ ρ := max_le hρ_pos.le (min_le_left _ _)
      have hset_sub : (Subtype.val ⁻¹' Ioo a' b' : Set (Set.Ioo (0 : ℝ) ρ)) ⊆ Subtype.val ⁻¹' Ioc a b := by
        intro r ⟨ha'r, hrb'⟩
        have hrb_min : r.1 < min ρ b := by
          dsimp only [b'] at hrb'
          by_cases h0 : min ρ b ≤ 0
          · rw [max_eq_left h0] at hrb'; linarith [r.2.1]
          · push Not at h0; rwa [max_eq_right h0.le] at hrb'
        have hrb : r.1 ≤ b := (lt_of_lt_of_le hrb_min (min_le_right _ _)).le
        have har : a < r.1 := by
          have ha_min : min ρ a < r.1 := lt_of_le_of_lt (le_max_right _ _) ha'r
          by_cases hρa : ρ ≤ a
          · rw [min_eq_left hρa] at ha_min; linarith [r.2.2]
          · push Not at hρa; rwa [min_eq_right hρa.le] at ha_min
        exact ⟨har, hrb⟩
      have hvol_ioo : sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioc a b) ×ˢ t)) =
          sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo a' b') ×ˢ t)) := by
        apply le_antisymm
        · by_cases hb'in : b' ∈ Ioo (0 : ℝ) ρ
          · have hsub : (Subtype.val ⁻¹' Ioc a b : Set (Set.Ioo (0 : ℝ) ρ)) ⊆
                (Subtype.val ⁻¹' Ioo a' b') ∪ {⟨b', hb'in⟩} := by
              intro r ⟨har, hrb⟩
              by_cases hrb' : r.1 = b'
              · right; exact Set.mem_singleton_iff.mpr (Subtype.ext hrb')
              · left
                refine ⟨max_lt r.2.1 (lt_of_le_of_lt (min_le_right _ _) har),
                  lt_of_le_of_ne (le_trans (le_min r.2.2.le hrb) (le_max_right _ _)) hrb'⟩
            calc sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioc a b) ×ˢ t))
                ≤ sphSurfMeasure (k + 1) (Ψ '' (((Subtype.val ⁻¹' Ioo a' b') ∪ {⟨b', hb'in⟩}) ×ˢ t)) :=
                  measure_mono (Set.image_mono (Set.prod_mono_left hsub))
              _ = sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo a' b') ×ˢ t) ∪
                    Ψ '' ({⟨b', hb'in⟩} ×ˢ t)) := by rw [Set.union_prod, Set.image_union]
              _ ≤ sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo a' b') ×ˢ t)) +
                    sphSurfMeasure (k + 1) (Ψ '' ({⟨b', hb'in⟩} ×ˢ t)) := measure_union_le _ _
              _ = sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo a' b') ×ˢ t)) := by
                  rw [hlat_zero ⟨b', hb'in⟩ t ht, add_zero]
          · refine measure_mono (Set.image_mono (Set.prod_mono_left fun r ⟨har, hrb⟩ => ?_))
            have hle : r.1 ≤ b' := le_trans (le_min r.2.2.le hrb) (le_max_right _ _)
            have hne : r.1 ≠ b' := fun h => hb'in (h ▸ r.2)
            exact ⟨max_lt r.2.1 (lt_of_le_of_lt (min_le_right _ _) har), lt_of_le_of_ne hle hne⟩
        · exact measure_mono (Set.image_mono (Set.prod_mono_left hset_sub))
      rw [hvol_ioo]
      have hint_eq : ∫⁻ r in Ioc a b ∩ Ioo (0 : ℝ) ρ, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume =
          ∫⁻ r in Ioo a' b', ENNReal.ofReal ((Real.sin r) ^ k) ∂volume := by
        refine setLIntegral_congr ?_
        have hsub1 : Ioo a' b' ⊆ Ioc a b ∩ Ioo 0 ρ := by
          intro r hr
          have hr0 : 0 < r := lt_of_le_of_lt ha'0 hr.1
          have hrρ : r < ρ := lt_of_lt_of_le hr.2 hb'ρ
          exact ⟨hset_sub (a := ⟨r, hr0, hrρ⟩) hr, hr0, hrρ⟩
        have hdiff_sub : (Ioc a b ∩ Ioo 0 ρ) \ Ioo a' b' ⊆ {b'} := by
          intro r ⟨⟨⟨har, hrb⟩, ⟨hr0, hrρ⟩⟩, hnot⟩
          by_contra hne
          apply hnot
          exact ⟨max_lt hr0 (lt_of_le_of_lt (min_le_right _ _) har),
            lt_of_le_of_ne (le_trans (le_min hrρ.le hrb) (le_max_right _ _)) hne⟩
        exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub Real.volume_singleton,
          by simp [Set.sdiff_eq_empty.mpr hsub1]⟩
      rw [hint_eq, mul_comm (sphSurfMeasure k t)]
      rcases eq_or_lt_of_le hab' with h_eq | hab'_lt
      · simp [h_eq]
      · let an : ℕ → ℝ := fun n => a' + (b' - a') / ((n : ℝ) + 3)
        let bn : ℕ → ℝ := fun n => b' - (b' - a') / ((n : ℝ) + 3)
        have hmono : Monotone (fun n => Ψ '' ((Subtype.val ⁻¹' Ioo (an n) (bn n)) ×ˢ t)) := by
          intro m n hmn
          refine Set.image_mono (Set.prod_mono_left fun r ⟨h1, h2⟩ => ?_)
          have hd : (b' - a') / ((n : ℝ) + 3) ≤ (b' - a') / ((m : ℝ) + 3) :=
            div_le_div_of_nonneg_left (sub_pos.mpr hab'_lt).le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hmn 3)
          exact ⟨by dsimp only [an] at h1 ⊢; linarith, by dsimp only [bn] at h2 ⊢; linarith⟩
        have hunion : (⋃ n : ℕ, Ψ '' ((Subtype.val ⁻¹' Ioo (an n) (bn n)) ×ˢ t)) =
            Ψ '' ((Subtype.val ⁻¹' Ioo a' b') ×ˢ t) := by
          ext u
          simp only [Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_preimage, Set.mem_Ioo, Prod.exists]
          constructor
          · rintro ⟨n, r, ω, ⟨⟨h1, h2⟩, hω⟩, rfl⟩
            have hd : 0 < (b' - a') / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab'_lt) (by positivity)
            exact ⟨r, ω, ⟨⟨by dsimp only [an] at h1; linarith, by dsimp only [bn] at h2; linarith⟩, hω⟩, rfl⟩
          · rintro ⟨r, ω, ⟨⟨h1, h2⟩, hω⟩, rfl⟩
            have hmin : 0 < min (r.1 - a') (b' - r.1) := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
            obtain ⟨n, hn⟩ := exists_nat_gt ((b' - a') / min (r.1 - a') (b' - r.1))
            have hden : 0 < (n : ℝ) + 3 := by positivity
            have hlt : (b' - a') / ((n : ℝ) + 3) < min (r.1 - a') (b' - r.1) := by
              rw [div_lt_iff₀ hden]
              have hlt1 := (div_lt_iff₀ hmin).mp hn
              nlinarith
            refine ⟨n, r, ω, ⟨⟨?_, ?_⟩, hω⟩, rfl⟩
            · dsimp only [an]; linarith [lt_of_lt_of_le hlt (min_le_left _ _)]
            · dsimp only [bn]; linarith [lt_of_lt_of_le hlt (min_le_right _ _)]
        have hunion_Ioo : (⋃ n : ℕ, Ioo (an n) (bn n)) = Ioo a' b' := by
          ext r
          simp only [Set.mem_iUnion, Set.mem_Ioo]
          constructor
          · rintro ⟨n, h1, h2⟩
            have hd : 0 < (b' - a') / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab'_lt) (by positivity)
            exact ⟨by dsimp only [an] at h1; linarith, by dsimp only [bn] at h2; linarith⟩
          · rintro ⟨h1, h2⟩
            have hmin : 0 < min (r - a') (b' - r) := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
            obtain ⟨n, hn⟩ := exists_nat_gt ((b' - a') / min (r - a') (b' - r))
            have hden : 0 < (n : ℝ) + 3 := by positivity
            have hlt : (b' - a') / ((n : ℝ) + 3) < min (r - a') (b' - r) := by
              rw [div_lt_iff₀ hden]
              have hlt1 := (div_lt_iff₀ hmin).mp hn
              nlinarith
            exact ⟨n, by dsimp only [an]; linarith [lt_of_lt_of_le hlt (min_le_left _ _)],
              by dsimp only [bn]; linarith [lt_of_lt_of_le hlt (min_le_right _ _)]⟩
        have hmono_Ioo : Monotone (fun n => Ioo (an n) (bn n)) := by
          intro m n hmn r ⟨h1, h2⟩
          have hd : (b' - a') / ((n : ℝ) + 3) ≤ (b' - a') / ((m : ℝ) + 3) :=
            div_le_div_of_nonneg_left (sub_pos.mpr hab'_lt).le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hmn 3)
          exact ⟨by dsimp only [an] at h1 ⊢; linarith, by dsimp only [bn] at h2 ⊢; linarith⟩
        rw [← hunion, hmono.measure_iUnion]
        have heach : ∀ n : ℕ, sphSurfMeasure (k + 1) (Ψ '' ((Subtype.val ⁻¹' Ioo (an n) (bn n)) ×ˢ t)) =
            (∫⁻ r in Ioo (an n) (bn n), ENNReal.ofReal ((Real.sin r) ^ k) ∂volume) * sphSurfMeasure k t := by
          intro n
          have hd_pos : 0 < (b' - a') / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab'_lt) (by positivity)
          have hd_le : 2 * ((b' - a') / ((n : ℝ) + 3)) < b' - a' := by
            have h3 : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
          exact hrect_Ioo (by dsimp only [an]; linarith) (by dsimp only [an, bn]; linarith)
            (by dsimp only [bn]; linarith) ht
        simp_rw [heach]
        rw [← ENNReal.iSup_mul]
        congr 1
        let μw : Measure ℝ := volume.withDensity (fun r => ENNReal.ofReal ((Real.sin r) ^ k))
        have heq_w : ∀ s : Set ℝ, MeasurableSet s →
            ∫⁻ r in s, ENNReal.ofReal ((Real.sin r) ^ k) ∂volume = μw s := fun s hs =>
          (withDensity_apply _ hs).symm
        simp_rw [heq_w _ measurableSet_Ioo]
        rw [← hmono_Ioo.measure_iUnion, hunion_Ioo]
    have hval := congrArg (fun μ : Measure ℝ => μ (Subtype.val '' s)) hν_eq
    rw [hν₁_apply (Subtype.val '' s)
        ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs),
      hν₂_apply (Subtype.val '' s)
        ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs)] at hval
    have hpre : (Subtype.val : Set.Ioo (0 : ℝ) ρ → ℝ) ⁻¹' (Subtype.val '' s) = s :=
      Set.preimage_image_eq s Subtype.val_injective
    rw [hpre] at hval
    rw [hval, mul_comm]
    congr 1
    unfold sphericalConeRadialMeasure
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun u hu => (MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hu) _ hs,
      withDensity_apply _ ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs),
      Measure.restrict_restrict ((MeasurableEmbedding.subtypeVal measurableSet_Ioo).measurableSet_image.mpr hs)]
    simp only [Nat.add_sub_cancel]
  rw [← hmeas_eq, Measure.comap_apply Ψ hΨ_emb.injective
    (fun u hu => hΨ_emb.measurableSet_image.mpr hu) _ hA]

end PolarMeasures

/-! ## Section 2: Spherical Arc-Length Metric and Unconditional Cone Unfolding -/

section SphericalArcAndUnfolding

lemma hd_inner_mem_Icc_of_sphere {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    ⟪u.1, v.1⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h := abs_real_inner_le_norm u.1 v.1
  rw [hu, hv, mul_one, abs_le] at h
  exact h

lemma hd_sphericalArcDist_nonneg {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    0 ≤ sphericalArcDist u v :=
  Real.arccos_nonneg _

lemma hd_sphericalArcDist_le_pi {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

lemma hd_sphericalArcDist_comm {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u v = sphericalArcDist v u := by
  unfold sphericalArcDist; rw [real_inner_comm]

lemma hd_sphericalArcDist_eq_zero_iff {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have h1 : ⟪u.1, v.1⟫_ℝ = 1 := by
      have hc := congrArg Real.cos h
      rw [Real.cos_zero, sphericalArcDist,
        Real.cos_arccos (hd_inner_mem_Icc_of_sphere u v).1 (hd_inner_mem_Icc_of_sphere u v).2] at hc
      exact hc
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq : ‖u.1 - v.1‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, h1]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
  · rintro rfl; exact sphericalArcDist_self u

lemma hd_sphericalArcDist_triangle {k : ℕ}
    (u v w : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u w ≤ sphericalArcDist u v + sphericalArcDist v w := by
  set α := sphericalArcDist u v
  set β := sphericalArcDist v w
  by_cases hpi : Real.pi ≤ α + β
  · exact (hd_sphericalArcDist_le_pi u w).trans hpi
  · push Not at hpi
    have hα0 : 0 ≤ α := hd_sphericalArcDist_nonneg u v
    have hβ0 : 0 ≤ β := hd_sphericalArcDist_nonneg v w
    have hcosα : Real.cos α = ⟪u.1, v.1⟫_ℝ :=
      Real.cos_arccos (hd_inner_mem_Icc_of_sphere u v).1 (hd_inner_mem_Icc_of_sphere u v).2
    have hcosβ : Real.cos β = ⟪v.1, w.1⟫_ℝ :=
      Real.cos_arccos (hd_inner_mem_Icc_of_sphere v w).1 (hd_inner_mem_Icc_of_sphere v w).2
    have hsinα : Real.sin α = Real.sqrt (1 - ⟪u.1, v.1⟫_ℝ ^ 2) := Real.sin_arccos ⟪u.1, v.1⟫_ℝ
    have hsinβ : Real.sin β = Real.sqrt (1 - ⟪v.1, w.1⟫_ℝ ^ 2) := Real.sin_arccos ⟪v.1, w.1⟫_ℝ
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hvv : ⟪v.1, v.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv1]; norm_num
    let u' : EuclideanVec (k + 1) := u.1 - ⟪u.1, v.1⟫_ℝ • v.1
    let w' : EuclideanVec (k + 1) := w.1 - ⟪v.1, w.1⟫_ℝ • v.1
    have hu'_sq : ‖u'‖ ^ 2 = 1 - ⟪u.1, v.1⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1, hv1, real_inner_comm v.1 u.1]
      ring
    have hw'_sq : ‖w'‖ ^ 2 = 1 - ⟪v.1, w.1⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw1, hv1, real_inner_comm w.1 v.1]
      ring
    have hu'_norm : ‖u'‖ = Real.sqrt (1 - ⟪u.1, v.1⟫_ℝ ^ 2) := by
      rw [← hu'_sq, Real.sqrt_sq (norm_nonneg _)]
    have hw'_norm : ‖w'‖ = Real.sqrt (1 - ⟪v.1, w.1⟫_ℝ ^ 2) := by
      rw [← hw'_sq, Real.sqrt_sq (norm_nonneg _)]
    have hinner_uw' : ⟪u', w'⟫_ℝ = ⟪u.1, w.1⟫_ℝ - ⟪u.1, v.1⟫_ℝ * ⟪v.1, w.1⟫_ℝ := by
      simp only [u', w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hvv, real_inner_comm v.1 u.1]
      ring
    have hcs := abs_real_inner_le_norm u' w'
    rw [hinner_uw', hu'_norm, hw'_norm, ← hsinα, ← hsinβ, abs_le] at hcs
    have hcos_le : Real.cos (α + β) ≤ ⟪u.1, w.1⟫_ℝ := by
      rw [Real.cos_add, hcosα, hcosβ]; linarith [hcs.1]
    have harccos : Real.arccos ⟪u.1, w.1⟫_ℝ ≤ Real.arccos (Real.cos (α + β)) := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
      linarith [Real.arcsin_le_arcsin hcos_le]
    rwa [Real.arccos_cos (add_nonneg hα0 hβ0) hpi.le] at harccos

lemma hd_sphericalArcDist_orthApply {k : ℕ} (g : OrthGroup (EuclideanVec (k + 1)))
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist (orthSphereMap g u) (orthSphereMap g v) = sphericalArcDist u v := by
  unfold sphericalArcDist orthSphereMap
  simp only [haar_orthApply_inner]

lemma hd_euclidean_norm_le_sphericalArcDist {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    dist u v ≤ sphericalArcDist u v := by
  set θ := sphericalArcDist u v
  have hθ0 : 0 ≤ θ := hd_sphericalArcDist_nonneg u v
  have hθpi : θ ≤ Real.pi := hd_sphericalArcDist_le_pi u v
  have hcos : Real.cos θ = ⟪u.1, v.1⟫_ℝ :=
    Real.cos_arccos (hd_inner_mem_Icc_of_sphere u v).1 (hd_inner_mem_Icc_of_sphere u v).2
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsq : dist u v ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    change ‖u.1 - v.1‖ ^ 2 = _
    rw [norm_sub_sq_real, hu, hv, ← hcos]
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      nlinarith
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdist_eq : dist u v = 2 * Real.sin (θ / 2) := by
    nlinarith [dist_nonneg (x := u) (y := v)]
  rw [hdist_eq]
  linarith [Real.sin_le (by linarith : 0 ≤ θ / 2)]

lemma hd_sphericalArcDist_le_pi_div_two_mul_dist {k : ℕ}
    (u v : Metric.sphere (0 : EuclideanVec (k + 1)) 1) :
    sphericalArcDist u v ≤ (Real.pi / 2) * dist u v := by
  set θ := sphericalArcDist u v
  have hθ0 : 0 ≤ θ := hd_sphericalArcDist_nonneg u v
  have hθpi : θ ≤ Real.pi := hd_sphericalArcDist_le_pi u v
  have hcos : Real.cos θ = ⟪u.1, v.1⟫_ℝ :=
    Real.cos_arccos (hd_inner_mem_Icc_of_sphere u v).1 (hd_inner_mem_Icc_of_sphere u v).2
  have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsq : dist u v ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    change ‖u.1 - v.1‖ ^ 2 = _
    rw [norm_sub_sq_real, hu, hv, ← hcos]
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      nlinarith
    nlinarith
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdist_eq : dist u v = 2 * Real.sin (θ / 2) := by
    nlinarith [dist_nonneg (x := u) (y := v)]
  rw [hdist_eq]
  have hmul := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcalc : (Real.pi / 2) * (2 * Real.sin (θ / 2)) = Real.pi * Real.sin (θ / 2) := by ring
  rw [hcalc]
  have hmul' := mul_le_mul_of_nonneg_left hmul hpi.le
  have hleft : Real.pi * (2 / Real.pi * (θ / 2)) = θ := by field_simp [hpi.ne']
  linarith

lemma hd_sphericalArcDist_great_circle_add {k : ℕ}
    (A B M : Metric.sphere (0 : EuclideanVec (k + 1)) 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hAB_lt : sphericalArcDist A B < Real.pi)
    (hZ_ne : (1 - s) • A.1 + s • B.1 ≠ 0)
    (hM : M.1 = ‖(1 - s) • A.1 + s • B.1‖⁻¹ • ((1 - s) • A.1 + s • B.1)) :
    sphericalArcDist A M + sphericalArcDist M B = sphericalArcDist A B := by
  set Z : EuclideanVec (k + 1) := (1 - s) • A.1 + s • B.1
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ_ne
  set α := sphericalArcDist A B
  set α₁ := sphericalArcDist A M
  set α₂ := sphericalArcDist M B
  by_cases hα0 : α = 0
  · have hAB_eq : A = B := (hd_sphericalArcDist_eq_zero_iff A B).mp hα0
    have hZ_eq : Z = A.1 := by dsimp only [Z]; rw [hAB_eq]; module
    have hZ_norm : ‖Z‖ = 1 := by rw [hZ_eq]; exact mem_sphere_zero_iff_norm.mp A.2
    have hMA : M = A := Subtype.ext (by rw [hM, hZ_norm, inv_one, one_smul, hZ_eq])
    dsimp only [α, α₁, α₂]
    simp [hMA, hAB_eq, sphericalArcDist_self]
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (hd_sphericalArcDist_nonneg A B) (Ne.symm hα0)) hAB_lt
  have hAA : ⟪A.1, A.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp A.2]; norm_num
  have hBB : ⟪B.1, B.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp B.2]; norm_num
  have hABc : ⟪A.1, B.1⟫_ℝ = Real.cos α :=
    (Real.cos_arccos (hd_inner_mem_Icc_of_sphere A B).1 (hd_inner_mem_Icc_of_sphere A B).2).symm
  have hBAc : ⟪B.1, A.1⟫_ℝ = Real.cos α := by rw [real_inner_comm]; exact hABc
  have hZ_sq : ‖Z‖ ^ 2 = (1 - s) ^ 2 + s ^ 2 + 2 * (1 - s) * s * Real.cos α := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [Z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hAA, hBB, hABc, hBAc]
    ring
  have hcos_α1 : Real.cos α₁ = ((1 - s) + s * Real.cos α) / ‖Z‖ := by
    dsimp only [α₁, sphericalArcDist]
    rw [Real.cos_arccos (hd_inner_mem_Icc_of_sphere A M).1 (hd_inner_mem_Icc_of_sphere A M).2, hM]
    simp only [Z, inner_smul_right, inner_add_right, hAA, hABc]
    ring
  have hcos_α2 : Real.cos α₂ = (s + (1 - s) * Real.cos α) / ‖Z‖ := by
    dsimp only [α₂, sphericalArcDist]
    rw [Real.cos_arccos (hd_inner_mem_Icc_of_sphere M B).1 (hd_inner_mem_Icc_of_sphere M B).2, hM]
    simp only [Z, inner_smul_left, inner_add_left, RCLike.conj_to_real, hBB, hABc]
    ring
  have hsc := Real.sin_sq_add_cos_sq α
  have hsin_α1 : Real.sin α₁ = s * Real.sin α / ‖Z‖ := by
    have hsc1 := Real.sin_sq_add_cos_sq α₁
    have hnum : ‖Z‖ ^ 2 - ((1 - s) + s * Real.cos α) ^ 2 = (s * Real.sin α) ^ 2 := by
      rw [hZ_sq]
      have hsc' : s ^ 2 * Real.sin α ^ 2 = s ^ 2 * (1 - Real.cos α ^ 2) := by congr 1; linarith
      calc (1 - s) ^ 2 + s ^ 2 + 2 * (1 - s) * s * Real.cos α - ((1 - s) + s * Real.cos α) ^ 2
          = s ^ 2 * (1 - Real.cos α ^ 2) := by ring
        _ = (s * Real.sin α) ^ 2 := by rw [← hsc']; ring
    have hsq : Real.sin α₁ ^ 2 = (s * Real.sin α / ‖Z‖) ^ 2 := by
      calc Real.sin α₁ ^ 2 = 1 - Real.cos α₁ ^ 2 := by linarith
        _ = 1 - (((1 - s) + s * Real.cos α) / ‖Z‖) ^ 2 := by rw [hcos_α1]
        _ = (‖Z‖ ^ 2 - ((1 - s) + s * Real.cos α) ^ 2) / ‖Z‖ ^ 2 := by field_simp [hZ_pos.ne']
        _ = (s * Real.sin α / ‖Z‖) ^ 2 := by rw [hnum, div_pow]
    have hnn1 : 0 ≤ Real.sin α₁ := Real.sin_nonneg_of_nonneg_of_le_pi (hd_sphericalArcDist_nonneg _ _) (hd_sphericalArcDist_le_pi _ _)
    have hnn2 : 0 ≤ s * Real.sin α / ‖Z‖ := by positivity
    nlinarith
  have hsin_α2 : Real.sin α₂ = (1 - s) * Real.sin α / ‖Z‖ := by
    have hsc2 := Real.sin_sq_add_cos_sq α₂
    have hnum : ‖Z‖ ^ 2 - (s + (1 - s) * Real.cos α) ^ 2 = ((1 - s) * Real.sin α) ^ 2 := by
      rw [hZ_sq]
      have hsc' : (1 - s) ^ 2 * Real.sin α ^ 2 = (1 - s) ^ 2 * (1 - Real.cos α ^ 2) := by congr 1; linarith
      calc (1 - s) ^ 2 + s ^ 2 + 2 * (1 - s) * s * Real.cos α - (s + (1 - s) * Real.cos α) ^ 2
          = (1 - s) ^ 2 * (1 - Real.cos α ^ 2) := by ring
        _ = ((1 - s) * Real.sin α) ^ 2 := by rw [← hsc']; ring
    have hsq : Real.sin α₂ ^ 2 = ((1 - s) * Real.sin α / ‖Z‖) ^ 2 := by
      calc Real.sin α₂ ^ 2 = 1 - Real.cos α₂ ^ 2 := by linarith
        _ = 1 - ((s + (1 - s) * Real.cos α) / ‖Z‖) ^ 2 := by rw [hcos_α2]
        _ = (‖Z‖ ^ 2 - (s + (1 - s) * Real.cos α) ^ 2) / ‖Z‖ ^ 2 := by field_simp [hZ_pos.ne']
        _ = ((1 - s) * Real.sin α / ‖Z‖) ^ 2 := by rw [hnum, div_pow]
    have hnn1 : 0 ≤ Real.sin α₂ := Real.sin_nonneg_of_nonneg_of_le_pi (hd_sphericalArcDist_nonneg _ _) (hd_sphericalArcDist_le_pi _ _)
    have hnn2 : 0 ≤ (1 - s) * Real.sin α / ‖Z‖ := div_nonneg (mul_nonneg (by linarith) hsin_α_pos.le) hZ_pos.le
    nlinarith
  have hcos_sum : Real.cos (α₁ + α₂) = Real.cos α := by
    rw [Real.cos_add, hcos_α1, hcos_α2, hsin_α1, hsin_α2]
    have hnum : ((1 - s) + s * Real.cos α) * (s + (1 - s) * Real.cos α) -
        (s * Real.sin α) * ((1 - s) * Real.sin α) = Real.cos α * ‖Z‖ ^ 2 := by
      rw [hZ_sq]
      have hsc' : (1 - s) * s * Real.sin α ^ 2 = (1 - s) * s * (1 - Real.cos α ^ 2) := by congr 1; linarith
      calc ((1 - s) + s * Real.cos α) * (s + (1 - s) * Real.cos α) -
            (s * Real.sin α) * ((1 - s) * Real.sin α)
          = ((1 - s) + s * Real.cos α) * (s + (1 - s) * Real.cos α) - (1 - s) * s * Real.sin α ^ 2 := by ring
        _ = ((1 - s) + s * Real.cos α) * (s + (1 - s) * Real.cos α) - (1 - s) * s * (1 - Real.cos α ^ 2) := by rw [hsc']
        _ = Real.cos α * ((1 - s) ^ 2 + s ^ 2 + 2 * (1 - s) * s * Real.cos α) := by ring
    calc ((1 - s) + s * Real.cos α) / ‖Z‖ * ((s + (1 - s) * Real.cos α) / ‖Z‖) -
          s * Real.sin α / ‖Z‖ * ((1 - s) * Real.sin α / ‖Z‖)
        = (((1 - s) + s * Real.cos α) * (s + (1 - s) * Real.cos α) -
            (s * Real.sin α) * ((1 - s) * Real.sin α)) / ‖Z‖ ^ 2 := by ring
      _ = (Real.cos α * ‖Z‖ ^ 2) / ‖Z‖ ^ 2 := by rw [hnum]
      _ = Real.cos α := mul_div_cancel_right₀ _ (sq_pos_of_pos hZ_pos).ne'
  have hsin_sum : 0 ≤ Real.sin (α₁ + α₂) := by
    rw [Real.sin_add, hsin_α1, hcos_α2, hcos_α1, hsin_α2]
    have hnum : (s * Real.sin α) * (s + (1 - s) * Real.cos α) +
        ((1 - s) + s * Real.cos α) * ((1 - s) * Real.sin α) = Real.sin α * ‖Z‖ ^ 2 := by
      rw [hZ_sq]; ring
    calc s * Real.sin α / ‖Z‖ * ((s + (1 - s) * Real.cos α) / ‖Z‖) +
          ((1 - s) + s * Real.cos α) / ‖Z‖ * ((1 - s) * Real.sin α / ‖Z‖)
        = ((s * Real.sin α) * (s + (1 - s) * Real.cos α) +
            ((1 - s) + s * Real.cos α) * ((1 - s) * Real.sin α)) / ‖Z‖ ^ 2 := by ring
      _ = (Real.sin α * ‖Z‖ ^ 2) / ‖Z‖ ^ 2 := by rw [hnum]
      _ = Real.sin α := mul_div_cancel_right₀ _ (sq_pos_of_pos hZ_pos).ne'
      _ ≥ 0 := hsin_α_pos.le
  have hsum_le_pi : α₁ + α₂ ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hle2pi : α₁ + α₂ ≤ 2 * Real.pi := by
      linarith [hd_sphericalArcDist_le_pi A M, hd_sphericalArcDist_le_pi M B]
    have hlt2pi : α₁ + α₂ < 2 * Real.pi := by
      by_contra h2pi
      have heq : α₁ + α₂ = 2 * Real.pi := le_antisymm hle2pi (le_of_not_gt h2pi)
      rw [heq, Real.cos_two_pi] at hcos_sum
      have : α = 0 := by
        dsimp only [α]
        rw [← Real.arccos_cos (hd_sphericalArcDist_nonneg A B) (hd_sphericalArcDist_le_pi A B),
          ← hcos_sum, Real.arccos_one]
      exact hα0 this
    have hsin_neg : Real.sin (α₁ + α₂) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith)
      rwa [Real.sin_sub_pi, neg_pos] at this
    linarith
  exact Real.injOn_cos ⟨add_nonneg (hd_sphericalArcDist_nonneg _ _) (hd_sphericalArcDist_nonneg _ _), hsum_le_pi⟩
    ⟨hd_sphericalArcDist_nonneg _ _, hd_sphericalArcDist_le_pi _ _⟩ hcos_sum

/-- Monotonicity of `euclideanConeDistFormula r₁ r₂ θ` in `θ ≥ 0`. -/
lemma euclideanConeDistFormula_mono {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hθ₁ : 0 ≤ θ₁) (h : θ₁ ≤ θ₂) :
    euclideanConeDistFormula r₁ r₂ θ₁ ≤ euclideanConeDistFormula r₁ r₂ θ₂ := by
  unfold euclideanConeDistFormula
  apply Real.sqrt_le_sqrt
  have hmin : min θ₁ Real.pi ≤ min θ₂ Real.pi := min_le_min_right Real.pi h
  have hcos : Real.cos (min θ₂ Real.pi) ≤ Real.cos (min θ₁ Real.pi) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_min hθ₁ Real.pi_pos.le) (min_le_right _ _) hmin
  nlinarith [mul_nonneg hr₁ hr₂]

/-- Monotonicity of `sphericalConeDistFormula r₁ r₂ θ` in `θ ≥ 0` for `r₁, r₂ ∈ [0, π/2]`. -/
lemma sphericalConeDistFormula_mono {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁le : r₁ ≤ Real.pi / 2)
    (hr₂ : 0 ≤ r₂) (hr₂le : r₂ ≤ Real.pi / 2)
    (hθ₁ : 0 ≤ θ₁) (h : θ₁ ≤ θ₂) :
    sphericalConeDistFormula r₁ r₂ θ₁ ≤ sphericalConeDistFormula r₁ r₂ θ₂ := by
  unfold sphericalConeDistFormula
  have hmin : min θ₁ Real.pi ≤ min θ₂ Real.pi := min_le_min_right Real.pi h
  have hcos : Real.cos (min θ₂ Real.pi) ≤ Real.cos (min θ₁ Real.pi) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_min hθ₁ Real.pi_pos.le) (min_le_right _ _) hmin
  have hsr₁ : 0 ≤ Real.sin r₁ := Real.sin_nonneg_of_nonneg_of_le_pi hr₁ (hr₁le.trans (half_le_self Real.pi_pos.le))
  have hsr₂ : 0 ≤ Real.sin r₂ := Real.sin_nonneg_of_nonneg_of_le_pi hr₂ (hr₂le.trans (half_le_self Real.pi_pos.le))
  have harg : Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (min θ₂ Real.pi) ≤
      Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (min θ₁ Real.pi) := by
    nlinarith [mul_nonneg hsr₁ hsr₂]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.arcsin_le_arcsin harg]

/-- Continuity of `euclideanConeDistFormula r₁ r₂` in `θ`. -/
lemma continuous_euclideanConeDistFormula_angle (r₁ r₂ : ℝ) :
    Continuous (fun θ : ℝ => euclideanConeDistFormula r₁ r₂ θ) := by
  unfold euclideanConeDistFormula
  exact Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_id.min continuous_const))))

/-- Continuity of `sphericalConeDistFormula r₁ r₂` in `θ`. -/
lemma continuous_sphericalConeDistFormula_angle (r₁ r₂ : ℝ) :
    Continuous (fun θ : ℝ => sphericalConeDistFormula r₁ r₂ θ) := by
  unfold sphericalConeDistFormula
  exact Real.continuous_arccos.comp
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_id.min continuous_const))))

private lemma min_add_min_pi {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h₂ : 0 ≤ θ₂) :
    min (min θ₁ Real.pi + min θ₂ Real.pi) Real.pi = min (θ₁ + θ₂) Real.pi := by
  rcases le_total θ₁ Real.pi with h1 | h1
  · rcases le_total θ₂ Real.pi with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right h1, min_eq_right (by linarith [le_min h₂ Real.pi_pos.le]),
      min_eq_right (by linarith)]

/-- **Unconditional Euclidean cone unfolding (all `θ₁, θ₂ ≥ 0`):**
    `inf_{t ≥ 0} (euclideanConeDistFormula r₁ t θ₁ + euclideanConeDistFormula r₂ t θ₂)`
    equals `euclideanConeDistFormula r₁ r₂ (θ₁ + θ₂)` and is attained on `[0, max r₁ r₂]`. -/
theorem euclidean_cone_unfolding_all {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    (∀ t : ℝ, 0 ≤ t →
      euclideanConeDistFormula r₁ r₂ (θ₁ + θ₂) ≤
        euclideanConeDistFormula r₁ t θ₁ + euclideanConeDistFormula r₂ t θ₂) ∧
    (∃ t ∈ Set.Icc 0 (max r₁ r₂),
      euclideanConeDistFormula r₁ t θ₁ + euclideanConeDistFormula r₂ t θ₂ =
        euclideanConeDistFormula r₁ r₂ (θ₁ + θ₂)) := by
  -- Reduce to `a = min θ₁ π`, `b = min θ₂ π ∈ [0, π]`.
  set a := min θ₁ Real.pi
  set b := min θ₂ Real.pi
  have ha0 : 0 ≤ a := le_min hθ₁ Real.pi_pos.le
  have hapi : a ≤ Real.pi := min_le_right _ _
  have hb0 : 0 ≤ b := le_min hθ₂ Real.pi_pos.le
  have hbpi : b ≤ Real.pi := min_le_right _ _
  have hred : euclideanConeDistFormula r₁ r₂ (θ₁ + θ₂) = euclideanConeDistFormula r₁ r₂ (a + b) := by
    unfold euclideanConeDistFormula; rw [min_add_min_pi hθ₁ hθ₂]
  have hred1 : ∀ t, euclideanConeDistFormula r₁ t θ₁ = Real.sqrt (r₁ ^ 2 + t ^ 2 - 2 * r₁ * t * Real.cos a) :=
    fun _ => rfl
  have hred2 : ∀ t, euclideanConeDistFormula r₂ t θ₂ = Real.sqrt (r₂ ^ 2 + t ^ 2 - 2 * r₂ * t * Real.cos b) :=
    fun _ => rfl
  rw [hred]
  simp_rw [hred1, hred2]
  -- 2D realization for `a' + b' ≤ π`.
  have hle_pi : ∀ a' b' : ℝ, 0 ≤ a' → a' ≤ Real.pi → 0 ≤ b' → b' ≤ Real.pi → a' + b' ≤ Real.pi →
      (∀ t : ℝ, 0 ≤ t →
        Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (a' + b')) ≤
          Real.sqrt (r₁ ^ 2 + t ^ 2 - 2 * r₁ * t * Real.cos a') +
          Real.sqrt (r₂ ^ 2 + t ^ 2 - 2 * r₂ * t * Real.cos b')) ∧
      (∃ t ∈ Set.Icc 0 (max r₁ r₂),
        Real.sqrt (r₁ ^ 2 + t ^ 2 - 2 * r₁ * t * Real.cos a') +
        Real.sqrt (r₂ ^ 2 + t ^ 2 - 2 * r₂ * t * Real.cos b') =
          Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (a' + b'))) := by
    intro a' b' ha'0 ha'pi hb'0 hb'pi hab'
    let A : EuclideanVec 2 := WithLp.toLp 2 ![r₁ * Real.cos a', r₁ * Real.sin a']
    let B : EuclideanVec 2 := WithLp.toLp 2 ![r₂ * Real.cos b', -(r₂ * Real.sin b')]
    let P : ℝ → EuclideanVec 2 := fun t => WithLp.toLp 2 ![t, 0]
    have hAP : ∀ t : ℝ, dist A (P t) = Real.sqrt (r₁ ^ 2 + t ^ 2 - 2 * r₁ * t * Real.cos a') := by
      intro t
      rw [dist_eq_norm, EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_two]
      simp only [A, P, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs, sq_abs, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq a'; nlinarith
    have hPB : ∀ t : ℝ, dist (P t) B = Real.sqrt (r₂ ^ 2 + t ^ 2 - 2 * r₂ * t * Real.cos b') := by
      intro t
      rw [dist_eq_norm, EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_two]
      simp only [B, P, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs, sq_abs, zero_sub, neg_neg]
      have hsc := Real.sin_sq_add_cos_sq b'; nlinarith
    have hAB : dist A B = Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (a' + b')) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_two]
      simp only [A, B, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs, sq_abs, sub_neg_eq_add]
      have hsc1 := Real.sin_sq_add_cos_sq a'; have hsc2 := Real.sin_sq_add_cos_sq b'
      rw [Real.cos_add]; nlinarith
    refine ⟨fun t _ => by rw [← hAB, ← hAP t, ← hPB t]; exact dist_triangle A (P t) B, ?_⟩
    have hsin_a : 0 ≤ Real.sin a' := Real.sin_nonneg_of_nonneg_of_le_pi ha'0 ha'pi
    have hsin_b : 0 ≤ Real.sin b' := Real.sin_nonneg_of_nonneg_of_le_pi hb'0 hb'pi
    have hsin_ab : 0 ≤ Real.sin (a' + b') := Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg ha'0 hb'0) hab'
    set denom : ℝ := r₁ * Real.sin a' + r₂ * Real.sin b'
    by_cases hd0 : denom = 0
    · have hsa0 : Real.sin a' = 0 := by nlinarith
      have hsb0 : Real.sin b' = 0 := by nlinarith
      by_cases hca : Real.cos a' = 1
      · by_cases hcb : Real.cos b' = 1
        · refine ⟨min r₁ r₂, ⟨le_min hr₁.le hr₂.le, (min_le_left _ _).trans (le_max_left _ _)⟩, ?_⟩
          have hcab : Real.cos (a' + b') = 1 := by rw [Real.cos_add, hca, hcb, hsa0, hsb0]; ring
          rw [hca, hcb, hcab]
          have h1 : r₁ ^ 2 + min r₁ r₂ ^ 2 - 2 * r₁ * min r₁ r₂ * 1 = (r₁ - min r₁ r₂) ^ 2 := by ring
          have h2 : r₂ ^ 2 + min r₁ r₂ ^ 2 - 2 * r₂ * min r₁ r₂ * 1 = (r₂ - min r₁ r₂) ^ 2 := by ring
          have h3 : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * 1 = (r₁ - r₂) ^ 2 := by ring
          rw [h1, h2, h3, Real.sqrt_sq (sub_nonneg.mpr (min_le_left _ _)),
            Real.sqrt_sq (sub_nonneg.mpr (min_le_right _ _)), Real.sqrt_sq_eq_abs]
          rcases le_total r₁ r₂ with h | h <;> simp [min_eq_left, min_eq_right, h, abs_of_nonpos, abs_of_nonneg, sub_nonpos, sub_nonneg] <;> ring
        · have hcbm : Real.cos b' = -1 := by
            have := Real.sin_sq_add_cos_sq b'; rw [hsb0] at this
            rcases mul_eq_zero.mp (by nlinarith : (Real.cos b' - 1) * (Real.cos b' + 1) = 0) with h | h
            · exact absurd (by linarith) hcb
            · linarith
          refine ⟨0, ⟨le_rfl, le_max_of_le_left hr₁.le⟩, ?_⟩
          have hcab : Real.cos (a' + b') = -1 := by rw [Real.cos_add, hca, hcbm, hsa0, hsb0]; ring
          rw [hcab]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            mul_zero, zero_mul, sub_zero]
          rw [Real.sqrt_sq hr₁.le, Real.sqrt_sq hr₂.le,
            show r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1 = (r₁ + r₂) ^ 2 by ring,
            Real.sqrt_sq (add_nonneg hr₁.le hr₂.le)]
      · have hcam : Real.cos a' = -1 := by
          have := Real.sin_sq_add_cos_sq a'; rw [hsa0] at this
          rcases mul_eq_zero.mp (by nlinarith : (Real.cos a' - 1) * (Real.cos a' + 1) = 0) with h | h
          · exact absurd (by linarith) hca
          · linarith
        have hcb : Real.cos b' = 1 := by
          have ha_pi : a' = Real.pi := by rw [← Real.arccos_cos ha'0 ha'pi, hcam, Real.arccos_neg_one]
          have hb_zero : b' = 0 := by linarith
          rw [hb_zero, Real.cos_zero]
        refine ⟨0, ⟨le_rfl, le_max_of_le_left hr₁.le⟩, ?_⟩
        have hcab : Real.cos (a' + b') = -1 := by rw [Real.cos_add, hcam, hcb, hsa0, hsb0]; ring
        rw [hcab]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          mul_zero, zero_mul, sub_zero]
        rw [Real.sqrt_sq hr₁.le, Real.sqrt_sq hr₂.le,
          show r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1 = (r₁ + r₂) ^ 2 by ring,
          Real.sqrt_sq (add_nonneg hr₁.le hr₂.le)]
    · have hden_pos : 0 < denom := lt_of_le_of_ne (by positivity) (Ne.symm hd0)
      set s : ℝ := (r₁ * Real.sin a') / denom
      have hs0 : 0 ≤ s := div_nonneg (by positivity) hden_pos.le
      have hs1 : s ≤ 1 := (div_le_one hden_pos).mpr (by dsimp only [denom]; linarith [mul_nonneg hr₂.le hsin_b])
      set t : ℝ := (1 - s) * (r₁ * Real.cos a') + s * (r₂ * Real.cos b')
      have h1s : 1 - s = (r₂ * Real.sin b') / denom := by
        rw [sub_eq_iff_eq_add, show s = (r₁ * Real.sin a') / denom from rfl, ← add_div,
          add_comm (r₂ * Real.sin b'), div_self hden_pos.ne']
      have ht_formula : t = r₁ * r₂ * Real.sin (a' + b') / denom := by
        dsimp only [t]; rw [h1s, Real.sin_add]; dsimp only [s]; ring
      have ht0 : 0 ≤ t := by rw [ht_formula]; positivity
      have hP_eq : P t = (1 - s) • A + s • B := by
        ext i; fin_cases i
        · simp [P, A, B, t]
        · change (0 : ℝ) = (1 - s) * (r₁ * Real.sin a') + s * -(r₂ * Real.sin b')
          rw [h1s]; dsimp only [s]; ring
      have hA_norm : ‖A‖ = r₁ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hsc := Real.sin_sq_add_cos_sq a'
        rw [show (r₁ * Real.cos a') ^ 2 + (r₁ * Real.sin a') ^ 2 = r₁ ^ 2 by nlinarith, Real.sqrt_sq hr₁.le]
      have hB_norm : ‖B‖ = r₂ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
        have hsc := Real.sin_sq_add_cos_sq b'
        rw [show (r₂ * Real.cos b') ^ 2 + (r₂ * Real.sin b') ^ 2 = r₂ ^ 2 by nlinarith, Real.sqrt_sq hr₂.le]
      have hP_norm : ‖P t‖ = t := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [P, Real.sqrt_sq ht0]
      have ht_le : t ≤ max r₁ r₂ := by
        rw [← hP_norm, hP_eq]
        have h1 : (1 - s) * r₁ ≤ (1 - s) * max r₁ r₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        have h2 : s * r₂ ≤ s * max r₁ r₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) hs0
        calc ‖(1 - s) • A + s • B‖ ≤ ‖(1 - s) • A‖ + ‖s • B‖ := norm_add_le _ _
          _ = (1 - s) * r₁ + s * r₂ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0, hA_norm, hB_norm]
          _ ≤ (1 - s) * max r₁ r₂ + s * max r₁ r₂ := add_le_add h1 h2
          _ = max r₁ r₂ := by ring
      refine ⟨t, ⟨ht0, ht_le⟩, ?_⟩
      rw [← hAP t, ← hPB t, ← hAB, hP_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have h1 : A - ((1 - s) • A + s • B) = s • (A - B) := by module
      have h2 : ((1 - s) • A + s • B) - B = (1 - s) • (A - B) := by module
      rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]
      ring
  by_cases hsum : a + b ≤ Real.pi
  · unfold euclideanConeDistFormula; rw [min_eq_left hsum]
    exact hle_pi a b ha0 hapi hb0 hbpi hsum
  · push Not at hsum
    unfold euclideanConeDistFormula; rw [min_eq_right hsum.le, Real.cos_pi]
    have hval : Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1) = r₁ + r₂ := by
      rw [show r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1 = (r₁ + r₂) ^ 2 by ring, Real.sqrt_sq (add_nonneg hr₁.le hr₂.le)]
    rw [hval]
    refine ⟨fun t ht => ?_, ⟨0, ⟨le_rfl, le_max_of_le_left hr₁.le⟩, by simp [Real.sqrt_sq hr₁.le, Real.sqrt_sq hr₂.le]⟩⟩
    set b' : ℝ := Real.pi - a
    have hb'0 : 0 ≤ b' := by linarith
    have hb'le : b' ≤ b := by linarith
    have hcos_le : Real.cos b ≤ Real.cos b' := Real.cos_le_cos_of_nonneg_of_le_pi hb'0 hbpi hb'le
    have h1 := (hle_pi a b' ha0 hapi hb'0 (by linarith) (by dsimp only [b']; linarith)).1 t ht
    rw [show a + b' = Real.pi by ring, Real.cos_pi, hval] at h1
    refine h1.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
    nlinarith [mul_nonneg hr₂.le ht]

/-- **Unconditional spherical cone unfolding (all `θ₁, θ₂ ≥ 0`):**
    `inf_{t ∈ [0, π/2]} (sphericalConeDistFormula r₁ t θ₁ + sphericalConeDistFormula r₂ t θ₂)`
    equals `sphericalConeDistFormula r₁ r₂ (θ₁ + θ₂)` and is attained on `[0, max r₁ r₂]`. -/
theorem spherical_cone_unfolding_all {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁lt : r₁ < Real.pi / 2)
    (hr₂ : 0 < r₂) (hr₂lt : r₂ < Real.pi / 2)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    (∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
      sphericalConeDistFormula r₁ r₂ (θ₁ + θ₂) ≤
        sphericalConeDistFormula r₁ t θ₁ + sphericalConeDistFormula r₂ t θ₂) ∧
    (∃ t ∈ Set.Icc 0 (max r₁ r₂),
      sphericalConeDistFormula r₁ t θ₁ + sphericalConeDistFormula r₂ t θ₂ =
        sphericalConeDistFormula r₁ r₂ (θ₁ + θ₂)) := by
  set a := min θ₁ Real.pi
  set b := min θ₂ Real.pi
  have ha0 : 0 ≤ a := le_min hθ₁ Real.pi_pos.le
  have hapi : a ≤ Real.pi := min_le_right _ _
  have hb0 : 0 ≤ b := le_min hθ₂ Real.pi_pos.le
  have hbpi : b ≤ Real.pi := min_le_right _ _
  have hred : sphericalConeDistFormula r₁ r₂ (θ₁ + θ₂) = sphericalConeDistFormula r₁ r₂ (a + b) := by
    unfold sphericalConeDistFormula; rw [min_add_min_pi hθ₁ hθ₂]
  have hred1 : ∀ t, sphericalConeDistFormula r₁ t θ₁ =
      Real.arccos (Real.cos r₁ * Real.cos t + Real.sin r₁ * Real.sin t * Real.cos a) := fun _ => rfl
  have hred2 : ∀ t, sphericalConeDistFormula r₂ t θ₂ =
      Real.arccos (Real.cos r₂ * Real.cos t + Real.sin r₂ * Real.sin t * Real.cos b) := fun _ => rfl
  rw [hred]
  simp_rw [hred1, hred2]
  have hle_pi : ∀ a' b' : ℝ, 0 ≤ a' → a' ≤ Real.pi → 0 ≤ b' → b' ≤ Real.pi → a' + b' ≤ Real.pi →
      (∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
        Real.arccos (Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (a' + b')) ≤
          Real.arccos (Real.cos r₁ * Real.cos t + Real.sin r₁ * Real.sin t * Real.cos a') +
          Real.arccos (Real.cos r₂ * Real.cos t + Real.sin r₂ * Real.sin t * Real.cos b')) ∧
      (∃ t ∈ Set.Icc 0 (max r₁ r₂),
        Real.arccos (Real.cos r₁ * Real.cos t + Real.sin r₁ * Real.sin t * Real.cos a') +
        Real.arccos (Real.cos r₂ * Real.cos t + Real.sin r₂ * Real.sin t * Real.cos b') =
          Real.arccos (Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (a' + b'))) := by
    intro a' b' ha'0 ha'pi hb'0 hb'pi hab'
    let mkS : ℝ → ℝ → Metric.sphere (0 : EuclideanVec 3) 1 := fun r φ =>
      ⟨WithLp.toLp 2 ![Real.sin r * Real.cos φ, Real.sin r * Real.sin φ, Real.cos r], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have h1 := Real.sin_sq_add_cos_sq r; have h2 := Real.sin_sq_add_cos_sq φ
        rw [show (Real.sin r * Real.cos φ) ^ 2 + (Real.sin r * Real.sin φ) ^ 2 + Real.cos r ^ 2 = 1 by nlinarith,
          Real.sqrt_one]⟩
    let A := mkS r₁ a'
    let B := mkS r₂ (-b')
    let M : ℝ → Metric.sphere (0 : EuclideanVec 3) 1 := fun t => mkS t 0
    have hinner_AM : ∀ t, ⟪A.1, (M t).1⟫_ℝ = Real.cos r₁ * Real.cos t + Real.sin r₁ * Real.sin t * Real.cos a' := by
      intro t
      simp only [A, M, mkS, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; ring
    have hinner_MB : ∀ t, ⟪(M t).1, B.1⟫_ℝ = Real.cos r₂ * Real.cos t + Real.sin r₂ * Real.sin t * Real.cos b' := by
      intro t
      simp only [B, M, mkS, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.cos_zero, Real.sin_zero, Real.cos_neg, mul_one, mul_zero]; ring
    have hinner_AB : ⟪A.1, B.1⟫_ℝ = Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * Real.cos (a' + b') := by
      simp only [A, B, mkS, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.cos_neg, Real.sin_neg]
      rw [Real.cos_add]; ring
    refine ⟨fun t _ _ => ?_, ?_⟩
    · have htri := hd_sphericalArcDist_triangle A (M t) B
      unfold sphericalArcDist at htri
      rwa [hinner_AM t, hinner_MB t, hinner_AB] at htri
    · have hsr₁ : 0 < Real.sin r₁ := Real.sin_pos_of_pos_of_lt_pi hr₁ (lt_trans hr₁lt (half_lt_self Real.pi_pos))
      have hsr₂ : 0 < Real.sin r₂ := Real.sin_pos_of_pos_of_lt_pi hr₂ (lt_trans hr₂lt (half_lt_self Real.pi_pos))
      have hcr₁ : 0 < Real.cos r₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr₁lt⟩
      have hcr₂ : 0 < Real.cos r₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr₂lt⟩
      have hsa : 0 ≤ Real.sin a' := Real.sin_nonneg_of_nonneg_of_le_pi ha'0 ha'pi
      have hsb : 0 ≤ Real.sin b' := Real.sin_nonneg_of_nonneg_of_le_pi hb'0 hb'pi
      have hsab : 0 ≤ Real.sin (a' + b') := Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg ha'0 hb'0) hab'
      set denom : ℝ := Real.sin r₁ * Real.sin a' + Real.sin r₂ * Real.sin b'
      by_cases hd0 : denom = 0
      · have hsa0 : Real.sin a' = 0 := by nlinarith
        have hsb0 : Real.sin b' = 0 := by nlinarith
        by_cases hca : Real.cos a' = 1
        · by_cases hcb : Real.cos b' = 1
          · refine ⟨min r₁ r₂, ⟨le_min hr₁.le hr₂.le, (min_le_left _ _).trans (le_max_left _ _)⟩, ?_⟩
            have hcab : Real.cos (a' + b') = 1 := by rw [Real.cos_add, hca, hcb, hsa0, hsb0]; ring
            rw [hca, hcb, hcab, mul_one, mul_one, mul_one,
              ← Real.cos_sub r₁ (min r₁ r₂), ← Real.cos_sub r₂ (min r₁ r₂), ← Real.cos_sub r₁ r₂]
            rcases le_total r₁ r₂ with h | h
            · rw [min_eq_left h, sub_self, Real.cos_zero, Real.arccos_one, zero_add,
                show Real.cos (r₂ - r₁) = Real.cos (r₁ - r₂) by rw [← Real.cos_neg (r₁ - r₂), neg_sub]]
            · rw [min_eq_right h, sub_self, Real.cos_zero, Real.arccos_one, add_zero]
          · have hcbm : Real.cos b' = -1 := by
              have := Real.sin_sq_add_cos_sq b'; rw [hsb0] at this
              rcases mul_eq_zero.mp (by nlinarith : (Real.cos b' - 1) * (Real.cos b' + 1) = 0) with h | h
              · exact absurd (by linarith) hcb
              · linarith
            refine ⟨0, ⟨le_rfl, le_max_of_le_left hr₁.le⟩, ?_⟩
            have hcab : Real.cos (a' + b') = -1 := by rw [Real.cos_add, hca, hcbm, hsa0, hsb0]; ring
            rw [hcab, Real.cos_zero, Real.sin_zero]
            simp only [mul_one, mul_zero, zero_mul, add_zero, mul_neg_one]
            rw [Real.arccos_cos hr₁.le (hr₁lt.le.trans (half_le_self Real.pi_pos.le)),
              Real.arccos_cos hr₂.le (hr₂lt.le.trans (half_le_self Real.pi_pos.le)),
              ← sub_eq_add_neg, ← Real.cos_add, Real.arccos_cos (add_nonneg hr₁.le hr₂.le) (by linarith)]
        · have hcam : Real.cos a' = -1 := by
            have := Real.sin_sq_add_cos_sq a'; rw [hsa0] at this
            rcases mul_eq_zero.mp (by nlinarith : (Real.cos a' - 1) * (Real.cos a' + 1) = 0) with h | h
            · exact absurd (by linarith) hca
            · linarith
          have hcb : Real.cos b' = 1 := by
            have ha_pi : a' = Real.pi := by rw [← Real.arccos_cos ha'0 ha'pi, hcam, Real.arccos_neg_one]
            have hb_zero : b' = 0 := by linarith
            rw [hb_zero, Real.cos_zero]
          refine ⟨0, ⟨le_rfl, le_max_of_le_left hr₁.le⟩, ?_⟩
          have hcab : Real.cos (a' + b') = -1 := by rw [Real.cos_add, hcam, hcb, hsa0, hsb0]; ring
          rw [hcab, Real.cos_zero, Real.sin_zero]
          simp only [mul_one, mul_zero, zero_mul, add_zero, mul_neg_one]
          rw [Real.arccos_cos hr₁.le (hr₁lt.le.trans (half_le_self Real.pi_pos.le)),
            Real.arccos_cos hr₂.le (hr₂lt.le.trans (half_le_self Real.pi_pos.le)),
            ← sub_eq_add_neg, ← Real.cos_add, Real.arccos_cos (add_nonneg hr₁.le hr₂.le) (by linarith)]
      · have hden_pos : 0 < denom := lt_of_le_of_ne (by positivity) (Ne.symm hd0)
        set s : ℝ := (Real.sin r₁ * Real.sin a') / denom
        have hs0 : 0 ≤ s := div_nonneg (by positivity) hden_pos.le
        have hs1 : s ≤ 1 := (div_le_one hden_pos).mpr (by dsimp only [denom]; linarith [mul_nonneg hsr₂.le hsb])
        have h1s : 1 - s = (Real.sin r₂ * Real.sin b') / denom := by
          rw [sub_eq_iff_eq_add, show s = (Real.sin r₁ * Real.sin a') / denom from rfl, ← add_div,
            add_comm (Real.sin r₂ * Real.sin b'), div_self hden_pos.ne']
        let Z : EuclideanVec 3 := (1 - s) • A.1 + s • B.1
        have hZ_y : Z 1 = 0 := by
          change (1 - s) * (Real.sin r₁ * Real.sin a') + s * (Real.sin r₂ * Real.sin (-b')) = 0
          rw [h1s, Real.sin_neg]; dsimp only [s]; ring
        have hZ_x : 0 ≤ Z 0 := by
          change 0 ≤ (1 - s) * (Real.sin r₁ * Real.cos a') + s * (Real.sin r₂ * Real.cos (-b'))
          rw [h1s, Real.cos_neg]
          have hval : (Real.sin r₂ * Real.sin b') / denom * (Real.sin r₁ * Real.cos a') +
              s * (Real.sin r₂ * Real.cos b') = Real.sin r₁ * Real.sin r₂ * Real.sin (a' + b') / denom := by
            rw [Real.sin_add]; dsimp only [s]; ring
          rw [hval]; positivity
        have hZ_z : min (Real.cos r₁) (Real.cos r₂) ≤ Z 2 := by
          simp only [Z, A, B, mkS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          have h1 : (1 - s) * min (Real.cos r₁) (Real.cos r₂) + s * min (Real.cos r₁) (Real.cos r₂) =
              min (Real.cos r₁) (Real.cos r₂) := by ring
          nlinarith [min_le_left (Real.cos r₁) (Real.cos r₂), min_le_right (Real.cos r₁) (Real.cos r₂)]
        have hZ_z_pos : 0 < Z 2 := lt_of_lt_of_le (lt_min hcr₁ hcr₂) hZ_z
        have hZ_norm_pos : 0 < ‖Z‖ := norm_pos_iff.mpr fun h0 => by
          have : Z 2 = 0 := by rw [h0]; rfl
          linarith
        have hZ_norm_le : ‖Z‖ ≤ 1 := by
          calc ‖Z‖ ≤ ‖(1 - s) • A.1‖ + ‖s • B.1‖ := norm_add_le _ _
            _ = (1 - s) * 1 + s * 1 := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0,
                  mem_sphere_zero_iff_norm.mp A.2, mem_sphere_zero_iff_norm.mp B.2]
            _ = 1 := by ring
        set t : ℝ := Real.arccos (Z 2 / ‖Z‖)
        have hZz_le1 : Z 2 / ‖Z‖ ≤ 1 := by
          rw [div_le_one hZ_norm_pos]
          calc Z 2 ≤ |Z 2| := le_abs_self _
            _ ≤ ‖Z‖ := PiLp.norm_apply_le Z 2
        have hZz_ge : Real.cos (max r₁ r₂) ≤ Z 2 / ‖Z‖ := by
          have hcos_max : Real.cos (max r₁ r₂) = min (Real.cos r₁) (Real.cos r₂) := by
            rcases le_total r₁ r₂ with h | h
            · rw [max_eq_right h, min_eq_right (Real.cos_le_cos_of_nonneg_of_le_pi hr₁.le (hr₂lt.le.trans (half_le_self Real.pi_pos.le)) h)]
            · rw [max_eq_left h, min_eq_left (Real.cos_le_cos_of_nonneg_of_le_pi hr₂.le (hr₁lt.le.trans (half_le_self Real.pi_pos.le)) h)]
          rw [hcos_max]
          calc min (Real.cos r₁) (Real.cos r₂) ≤ Z 2 := hZ_z
            _ = Z 2 / 1 := (div_one _).symm
            _ ≤ Z 2 / ‖Z‖ := div_le_div_of_nonneg_left hZ_z_pos.le hZ_norm_pos hZ_norm_le
        have ht0 : 0 ≤ t := Real.arccos_nonneg _
        have ht_le : t ≤ max r₁ r₂ := by
          have hmax_lt : max r₁ r₂ < Real.pi / 2 := max_lt hr₁lt hr₂lt
          rw [← Real.arccos_cos (le_max_of_le_left hr₁.le) (hmax_lt.le.trans (half_le_self Real.pi_pos.le))]
          dsimp only [t]
          rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
          linarith [Real.arcsin_le_arcsin hZz_ge]
        have hMt : (M t).1 = ‖Z‖⁻¹ • Z := by
          have hcos_t : Real.cos t = Z 2 / ‖Z‖ :=
            Real.cos_arccos (by linarith [div_pos hZ_z_pos hZ_norm_pos]) hZz_le1
          have hsin_t : Real.sin t = Z 0 / ‖Z‖ := by
            rw [Real.sin_arccos]
            have hsq : ‖Z‖ ^ 2 = (Z 0) ^ 2 + (Z 2) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hZ_y]; simp [Real.norm_eq_abs, sq_abs]
            have h1 : 1 - (Z 2 / ‖Z‖) ^ 2 = (Z 0 / ‖Z‖) ^ 2 := by field_simp [hZ_norm_pos.ne']; linarith
            rw [h1, Real.sqrt_sq (div_nonneg hZ_x hZ_norm_pos.le)]
          ext i; fin_cases i
          · simp [M, mkS, hsin_t, div_eq_inv_mul]
          · simp [M, mkS, hZ_y]
          · simp [M, mkS, hcos_t, div_eq_inv_mul]
        refine ⟨t, ⟨ht0, ht_le⟩, ?_⟩
        rw [← hinner_AM t, ← hinner_MB t, ← hinner_AB]
        change sphericalArcDist A (M t) + sphericalArcDist (M t) B = sphericalArcDist A B
        have hα_lt_pi : sphericalArcDist A B < Real.pi := by
          have hinner_gt : -1 < ⟪A.1, B.1⟫_ℝ := by
            have h2 : -(Real.sin r₁ * Real.sin r₂) ≤ Real.sin r₁ * Real.sin r₂ * Real.cos (a' + b') := by
              nlinarith [Real.neg_one_le_cos (a' + b'), mul_nonneg hsr₁.le hsr₂.le]
            have h3 : Real.cos (r₁ + r₂) = Real.cos r₁ * Real.cos r₂ - Real.sin r₁ * Real.sin r₂ :=
              Real.cos_add r₁ r₂
            have h4 : -1 < Real.cos (r₁ + r₂) := by
              rw [← Real.cos_pi]
              exact Real.strictAntiOn_cos ⟨add_nonneg hr₁.le hr₂.le, by linarith⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by linarith)
            rw [hinner_AB]; linarith
          rw [← Real.arccos_neg_one]
          exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ (hd_inner_mem_Icc_of_sphere A B) hinner_gt
        exact hd_sphericalArcDist_great_circle_add A B (M t) hs0 hs1 hα_lt_pi
          (norm_pos_iff.mp hZ_norm_pos) hMt
  by_cases hsum : a + b ≤ Real.pi
  · unfold sphericalConeDistFormula; rw [min_eq_left hsum]
    exact hle_pi a b ha0 hapi hb0 hbpi hsum
  · push Not at hsum
    unfold sphericalConeDistFormula; rw [min_eq_right hsum.le, Real.cos_pi]
    have hval : Real.arccos (Real.cos r₁ * Real.cos r₂ + Real.sin r₁ * Real.sin r₂ * -1) = r₁ + r₂ := by
      rw [mul_neg_one, ← sub_eq_add_neg, ← Real.cos_add,
        Real.arccos_cos (add_nonneg hr₁.le hr₂.le) (by linarith)]
    rw [hval]
    refine ⟨fun t ht0 htpi => ?_, ⟨0, ⟨le_rfl, le_max_of_le_left hr₁.le⟩, by
      rw [Real.cos_zero, Real.sin_zero]; simp only [mul_one, mul_zero, zero_mul, add_zero]
      rw [Real.arccos_cos hr₁.le (hr₁lt.le.trans (half_le_self Real.pi_pos.le)),
        Real.arccos_cos hr₂.le (hr₂lt.le.trans (half_le_self Real.pi_pos.le))]⟩⟩
    set b' : ℝ := Real.pi - a
    have hb'0 : 0 ≤ b' := by linarith
    have hb'le : b' ≤ b := by linarith
    have hcos_le : Real.cos b ≤ Real.cos b' := Real.cos_le_cos_of_nonneg_of_le_pi hb'0 hbpi hb'le
    have h1 := (hle_pi a b' ha0 hapi hb'0 (by linarith) (by dsimp only [b']; linarith)).1 t ht0 htpi
    rw [show a + b' = Real.pi by ring, Real.cos_pi, hval] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    have hsr₂ : 0 ≤ Real.sin r₂ := (Real.sin_pos_of_pos_of_lt_pi hr₂ (lt_trans hr₂lt (half_lt_self Real.pi_pos))).le
    have hst : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (htpi.trans (half_le_self Real.pi_pos.le))
    have harg : Real.cos r₂ * Real.cos t + Real.sin r₂ * Real.sin t * Real.cos b ≤
        Real.cos r₂ * Real.cos t + Real.sin r₂ * Real.sin t * Real.cos b' := by
      nlinarith [mul_nonneg hsr₂ hst]
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_le_arcsin harg]

end SphericalArcAndUnfolding

/-! ## Section 3: Abstract Compact Heron Metric Double `HeronDouble P` -/

section AbstractHeronDouble

/-- A compact metric space `X` together with a nonempty closed boundary set `B ⊆ X`. -/
structure BoundaryPair (X : Type*) [MetricSpace X] [CompactSpace X] where
  B : Set X
  isClosed_B : IsClosed B
  nonempty_B : B.Nonempty

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Equivalence relation gluing two copies of `X` along `P.B`. -/
def heronRel (P : BoundaryPair X) (p q : X × Bool) : Prop :=
  p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ P.B)

lemma heronRel_equiv (P : BoundaryPair X) : Equivalence (heronRel P) where
  refl p := ⟨rfl, Or.inl rfl⟩
  symm h := ⟨h.1.symm, h.2.imp Eq.symm (fun hb => h.1 ▸ hb)⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, by
    rcases h₁.2 with h | hb
    · rcases h₂.2 with h' | hb'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h₁.1.symm ▸ hb')
    · exact Or.inr hb⟩

def heronSetoid (P : BoundaryPair X) : Setoid (X × Bool) :=
  ⟨heronRel P, heronRel_equiv P⟩

/-- The Heron metric double `(X × Bool) / ~` obtained by gluing two copies of `X` along `P.B`. -/
def HeronDouble (P : BoundaryPair X) : Type _ :=
  Quotient (heronSetoid P)

namespace HeronDouble

variable {P : BoundaryPair X}

def mk (x : X) (b : Bool) : HeronDouble P :=
  Quotient.mk (heronSetoid P) (x, b)

def inl (x : X) : HeronDouble P := mk x false
def inr (x : X) : HeronDouble P := mk x true

lemma mk_eq_iff {x y : X} {b₁ b₂ : Bool} :
    (mk x b₁ : HeronDouble P) = mk y b₂ ↔ x = y ∧ (b₁ = b₂ ∨ x ∈ P.B) :=
  Quotient.eq (r := heronSetoid P)

lemma inl_eq_inr_iff {x y : X} :
    (inl x : HeronDouble P) = inr y ↔ x = y ∧ x ∈ P.B := by
  simp [inl, inr, mk_eq_iff]

lemma inl_eq_inr_of_mem {x : X} (hx : x ∈ P.B) :
    (inl x : HeronDouble P) = inr x :=
  inl_eq_inr_iff.mpr ⟨rfl, hx⟩

lemma inl_injective : Function.Injective (inl : X → HeronDouble P) := by
  intro x y h; exact (mk_eq_iff.mp h).1

lemma inr_injective : Function.Injective (inr : X → HeronDouble P) := by
  intro x y h; exact (mk_eq_iff.mp h).1

/-- Folding projection `π_fold : HeronDouble P → X`. -/
def fold : HeronDouble P → X :=
  Quotient.lift Prod.fst (fun _ _ h => h.1)

@[simp] lemma fold_mk (x : X) (b : Bool) : fold (mk x b : HeronDouble P) = x := rfl
@[simp] lemma fold_inl (x : X) : fold (inl x : HeronDouble P) = x := rfl
@[simp] lemma fold_inr (x : X) : fold (inr x : HeronDouble P) = x := rfl

/-- Sheet-swapping deck involution on `HeronDouble P`. -/
def swap : HeronDouble P → HeronDouble P :=
  Quotient.lift (fun p => mk p.1 (!p.2)) (fun _ _ h =>
    mk_eq_iff.mpr ⟨h.1, h.2.imp (fun hb => congrArg (!·) hb) id⟩)

@[simp] lemma swap_mk (x : X) (b : Bool) : swap (mk x b : HeronDouble P) = mk x (!b) := rfl
@[simp] lemma swap_inl (x : X) : swap (inl x : HeronDouble P) = inr x := rfl
@[simp] lemma swap_inr (x : X) : swap (inr x : HeronDouble P) = inl x := rfl
@[simp] lemma swap_swap (z : HeronDouble P) : swap (swap z) = z := by
  refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
  change mk x (!!b) = mk x b; simp

@[simp] lemma fold_swap (z : HeronDouble P) : fold (swap z) = fold z := by
  refine Quotient.inductionOn z fun ⟨_, _⟩ => rfl

/-- Opposite-sheet Heron distance `⨅ w ∈ P.B, (dist x w + dist w y)`. -/
noncomputable def crossDist (P : BoundaryPair X) (x y : X) : ℝ :=
  sInf { r : ℝ | ∃ w ∈ P.B, r = dist x w + dist w y }

lemma crossDist_attained (P : BoundaryPair X) (x y : X) :
    ∃ w ∈ P.B, crossDist P x y = dist x w + dist w y := by
  have hcont : Continuous (fun w : X => dist x w + dist w y) :=
    (continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)
  obtain ⟨w₀, hw₀, hmin⟩ :=
    P.isClosed_B.isCompact.exists_isMinOn P.nonempty_B hcont.continuousOn
  refine ⟨w₀, hw₀, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩ ⟨w₀, hw₀, rfl⟩
  · refine le_csInf ⟨_, ⟨w₀, hw₀, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hmin hw

lemma crossDist_le (P : BoundaryPair X) {x y w : X} (hw : w ∈ P.B) :
    crossDist P x y ≤ dist x w + dist w y :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩ ⟨w, hw, rfl⟩

lemma dist_le_crossDist (P : BoundaryPair X) (x y : X) :
    dist x y ≤ crossDist P x y := by
  obtain ⟨w, _, hw⟩ := crossDist_attained P x y
  rw [hw]; exact dist_triangle x w y

lemma crossDist_comm (P : BoundaryPair X) (x y : X) :
    crossDist P x y = crossDist P y x := by
  apply le_antisymm
  · obtain ⟨w, hw, heq⟩ := crossDist_attained P y x
    rw [heq, add_comm, dist_comm y w, dist_comm w x]
    exact crossDist_le P hw
  · obtain ⟨w, hw, heq⟩ := crossDist_attained P x y
    rw [heq, add_comm, dist_comm x w, dist_comm w y]
    exact crossDist_le P hw

lemma crossDist_eq_dist_of_mem_left (P : BoundaryPair X) {x : X} (hx : x ∈ P.B) (y : X) :
    crossDist P x y = dist x y := by
  apply le_antisymm
  · simpa using crossDist_le P (x := x) (y := y) hx
  · exact dist_le_crossDist P x y

lemma crossDist_eq_dist_of_mem_right (P : BoundaryPair X) (x : X) {y : X} (hy : y ∈ P.B) :
    crossDist P x y = dist x y := by
  rw [crossDist_comm, crossDist_eq_dist_of_mem_left P hy, dist_comm]

/-- Raw distance on `X × Bool`. -/
noncomputable def rawDist (P : BoundaryPair X) (p q : X × Bool) : ℝ :=
  if p.2 = q.2 then dist p.1 q.1 else crossDist P p.1 q.1

lemma rawDist_congr (P : BoundaryPair X) {p₁ p₂ q₁ q₂ : X × Bool}
    (hp : heronRel P p₁ p₂) (hq : heronRel P q₁ q₂) :
    rawDist P p₁ q₁ = rawDist P p₂ q₂ := by
  rcases hp with ⟨hx, hbx | hxB⟩
  · rcases hq with ⟨hy, hby | hyB⟩
    · simp only [rawDist, hx, hbx, hy, hby]
    · simp only [rawDist, hx, hy]
      have hyB' : q₂.1 ∈ P.B := hy ▸ hyB
      split_ifs
      · rfl
      · exact (crossDist_eq_dist_of_mem_right P p₂.1 hyB').symm
      · exact crossDist_eq_dist_of_mem_right P p₂.1 hyB'
      · rfl
  · simp only [rawDist, hx, hq.1]
    have hxB' : p₂.1 ∈ P.B := hx ▸ hxB
    split_ifs
    · rfl
    · exact (crossDist_eq_dist_of_mem_left P hxB' q₂.1).symm
    · exact crossDist_eq_dist_of_mem_left P hxB' q₂.1
    · rfl

/-- Exact Heron metric on `HeronDouble P`. -/
noncomputable def hdist : HeronDouble P → HeronDouble P → ℝ :=
  Quotient.lift₂ (rawDist P) (fun _ _ _ _ hp hq => rawDist_congr P hp hq)

lemma hdist_mk_same (x y : X) (b : Bool) :
    hdist (mk x b : HeronDouble P) (mk y b) = dist x y := by
  change rawDist P (x, b) (y, b) = dist x y
  simp [rawDist]

lemma hdist_mk_opp (x y : X) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    hdist (mk x b₁ : HeronDouble P) (mk y b₂) = crossDist P x y := by
  change rawDist P (x, b₁) (y, b₂) = crossDist P x y
  simp [rawDist, hb]

lemma hdist_self (z : HeronDouble P) : hdist z z = 0 := by
  refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
  change hdist (mk x b) (mk x b) = 0
  rw [hdist_mk_same, dist_self]

lemma hdist_comm (z₁ z₂ : HeronDouble P) : hdist z₁ z₂ = hdist z₂ z₁ := by
  refine Quotient.inductionOn₂ z₁ z₂ fun ⟨x, b₁⟩ ⟨y, b₂⟩ => ?_
  change rawDist P (x, b₁) (y, b₂) = rawDist P (y, b₂) (x, b₁)
  unfold rawDist
  by_cases h : b₁ = b₂
  · subst h; simp [dist_comm]
  · have h' : b₂ ≠ b₁ := Ne.symm h
    simp [h, h', crossDist_comm]

lemma hdist_triangle (z₁ z₂ z₃ : HeronDouble P) :
    hdist z₁ z₃ ≤ hdist z₁ z₂ + hdist z₂ z₃ := by
  refine Quotient.inductionOn₃ z₁ z₂ z₃ fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨x₃, b₃⟩ => ?_
  change rawDist P (x₁, b₁) (x₃, b₃) ≤ rawDist P (x₁, b₁) (x₂, b₂) + rawDist P (x₂, b₂) (x₃, b₃)
  unfold rawDist
  by_cases h12 : b₁ = b₂ <;> by_cases h23 : b₂ = b₃
  · subst h12; subst h23; simp [dist_triangle]
  · subst h12
    have h13 : b₁ ≠ b₃ := h23
    simp only [↓reduceIte, h23]
    obtain ⟨w, hw, heq⟩ := crossDist_attained P x₂ x₃
    rw [heq]
    calc crossDist P x₁ x₃ ≤ dist x₁ w + dist w x₃ := crossDist_le P hw
      _ ≤ (dist x₁ x₂ + dist x₂ w) + dist w x₃ := by linarith [dist_triangle x₁ x₂ w]
      _ = dist x₁ x₂ + (dist x₂ w + dist w x₃) := by ring
  · subst h23
    simp only [h12, ↓reduceIte]
    obtain ⟨w, hw, heq⟩ := crossDist_attained P x₁ x₂
    rw [heq]
    calc crossDist P x₁ x₃ ≤ dist x₁ w + dist w x₃ := crossDist_le P hw
      _ ≤ dist x₁ w + (dist w x₂ + dist x₂ x₃) := by linarith [dist_triangle w x₂ x₃]
      _ = (dist x₁ w + dist w x₂) + dist x₂ x₃ := by ring
  · have h13 : b₁ = b₃ := by cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all
    rw [if_pos h13, if_neg h12, if_neg h23]
    obtain ⟨w₁, _, hw₁⟩ := crossDist_attained P x₁ x₂
    obtain ⟨w₂, _, hw₂⟩ := crossDist_attained P x₂ x₃
    rw [hw₁, hw₂]
    have h1 := dist_triangle x₁ x₂ x₃
    have h2 := dist_triangle x₁ w₁ x₂
    have h3 := dist_triangle x₂ w₂ x₃
    linarith

lemma eq_of_hdist_eq_zero {z₁ z₂ : HeronDouble P} (h : hdist z₁ z₂ = 0) : z₁ = z₂ := by
  refine Quotient.inductionOn₂ z₁ z₂ (fun ⟨x, b₁⟩ ⟨y, b₂⟩ h => ?_) h
  change rawDist P (x, b₁) (y, b₂) = 0 at h
  unfold rawDist at h
  by_cases hb : b₁ = b₂
  · rw [if_pos hb] at h
    exact mk_eq_iff.mpr ⟨eq_of_dist_eq_zero h, Or.inl hb⟩
  · rw [if_neg hb] at h
    obtain ⟨w, hw, heq⟩ := crossDist_attained P x y
    rw [heq] at h
    have hxw : dist x w = 0 := by linarith [dist_nonneg (x := x) (y := w), dist_nonneg (x := w) (y := y)]
    have hwy : dist w y = 0 := by linarith [dist_nonneg (x := x) (y := w), dist_nonneg (x := w) (y := y)]
    have hx : x = w := eq_of_dist_eq_zero hxw
    have hy : w = y := eq_of_dist_eq_zero hwy
    exact mk_eq_iff.mpr ⟨hx.trans hy, Or.inr (hx ▸ hw)⟩

noncomputable instance instMetricSpace (P : BoundaryPair X) : MetricSpace (HeronDouble P) where
  dist := hdist
  dist_self := hdist_self
  dist_comm := hdist_comm
  dist_triangle := hdist_triangle
  eq_of_dist_eq_zero := eq_of_hdist_eq_zero

@[simp] lemma dist_mk_same (x y : X) (b : Bool) :
    dist (mk x b : HeronDouble P) (mk y b) = dist x y :=
  hdist_mk_same x y b

@[simp] lemma dist_inl_inl (x y : X) :
    dist (inl x : HeronDouble P) (inl y) = dist x y :=
  hdist_mk_same x y false

@[simp] lemma dist_inr_inr (x y : X) :
    dist (inr x : HeronDouble P) (inr y) = dist x y :=
  hdist_mk_same x y true

@[simp] lemma dist_inl_inr (x y : X) :
    dist (inl x : HeronDouble P) (inr y) = crossDist P x y :=
  hdist_mk_opp x y (by decide)

@[simp] lemma dist_inr_inl (x y : X) :
    dist (inr x : HeronDouble P) (inl y) = crossDist P x y :=
  hdist_mk_opp x y (by decide)

lemma isometry_inl (P : BoundaryPair X) : Isometry (inl : X → HeronDouble P) :=
  isometry_iff_dist_eq.mpr fun x y => dist_inl_inl x y

lemma isometry_inr (P : BoundaryPair X) : Isometry (inr : X → HeronDouble P) :=
  isometry_iff_dist_eq.mpr fun x y => dist_inr_inr x y

lemma isometry_swap (P : BoundaryPair X) : Isometry (swap : HeronDouble P → HeronDouble P) := by
  rw [isometry_iff_dist_eq]
  intro z₁ z₂
  refine Quotient.inductionOn₂ z₁ z₂ fun ⟨x, b₁⟩ ⟨y, b₂⟩ => ?_
  change rawDist P (x, !b₁) (y, !b₂) = rawDist P (x, b₁) (y, b₂)
  unfold rawDist
  by_cases h : b₁ = b₂
  · subst h; simp
  · have h' : !b₁ ≠ !b₂ := by cases b₁ <;> cases b₂ <;> simp_all
    simp [h, h']

lemma dist_fold_le (z₁ z₂ : HeronDouble P) :
    dist (fold z₁) (fold z₂) ≤ dist z₁ z₂ := by
  refine Quotient.inductionOn₂ z₁ z₂ fun ⟨x, b₁⟩ ⟨y, b₂⟩ => ?_
  change dist x y ≤ rawDist P (x, b₁) (y, b₂)
  unfold rawDist
  split_ifs
  · exact le_rfl
  · exact dist_le_crossDist P x y

lemma lipschitzWith_fold (P : BoundaryPair X) :
    LipschitzWith 1 (fold : HeronDouble P → X) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ => by simpa using dist_fold_le z₁ z₂

lemma continuous_fold (P : BoundaryPair X) : Continuous (fold : HeronDouble P → X) :=
  (lipschitzWith_fold P).continuous

noncomputable instance instCompactSpace (P : BoundaryPair X) : CompactSpace (HeronDouble P) := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set (HeronDouble P)) = Set.range (inl : X → HeronDouble P) ∪ Set.range inr := by
    ext z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    cases b
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  rw [huniv]
  exact (isCompact_range (isometry_inl P).continuous).union (isCompact_range (isometry_inr P).continuous)

noncomputable instance instMeasurableSpace (P : BoundaryPair X) : MeasurableSpace (HeronDouble P) :=
  borel (HeronDouble P)

noncomputable instance instBorelSpace (P : BoundaryPair X) : BorelSpace (HeronDouble P) := ⟨rfl⟩

lemma connectedSpace_of_connected (P : BoundaryPair X) [ConnectedSpace X] :
    ConnectedSpace (HeronDouble P) := by
  refine connectedSpace_iff_univ.mpr ?_
  have huniv : (Set.univ : Set (HeronDouble P)) =
      Set.range (inl : X → HeronDouble P) ∪ Set.range inr := by
    ext z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    cases b
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  rw [huniv]
  obtain ⟨b₀, hb₀⟩ := P.nonempty_B
  exact (isConnected_range (isometry_inl P).continuous).union
    ⟨inl b₀, ⟨b₀, rfl⟩, ⟨b₀, (inl_eq_inr_of_mem hb₀).symm⟩⟩
    (isConnected_range (isometry_inr P).continuous)

lemma isClosed_inl_image (P : BoundaryPair X) {S : Set X} (hS : IsClosed S) :
    IsClosed ((inl : X → HeronDouble P) '' S) :=
  (hS.isCompact.image (isometry_inl P).continuous).isClosed

lemma isOpen_inl_compl_B (P : BoundaryPair X) :
    IsOpen ((inl : X → HeronDouble P) '' P.Bᶜ) := by
  have heq : (inl : X → HeronDouble P) '' P.Bᶜ = (Set.range (inr : X → HeronDouble P))ᶜ := by
    ext z
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    change (mk x b : HeronDouble P) ∈ inl '' P.Bᶜ ↔ (mk x b : HeronDouble P) ∉ Set.range inr
    simp only [Set.mem_image, Set.mem_range]
    cases b
    · constructor
      · rintro ⟨y, hy, heq⟩ ⟨w, hw⟩
        have h1 : y = x := (mk_eq_iff.mp heq).1
        have h2 := inl_eq_inr_iff.mp (hw.symm : inl x = inr w)
        exact hy (h1 ▸ h2.2)
      · intro h
        refine ⟨x, fun hxB => h ⟨x, (inl_eq_inr_of_mem hxB).symm⟩, rfl⟩
    · constructor
      · rintro ⟨y, hy, heq⟩ _
        have h2 := inl_eq_inr_iff.mp (heq : inl y = inr x)
        exact hy h2.2
      · intro h; exact (h ⟨x, rfl⟩).elim
  rw [heq]
  exact (isCompact_range (isometry_inr P).continuous).isClosed.isOpen_compl

lemma isOpen_inr_compl_B (P : BoundaryPair X) :
    IsOpen ((inr : X → HeronDouble P) '' P.Bᶜ) := by
  have heq : (inr : X → HeronDouble P) '' P.Bᶜ = (Set.range (inl : X → HeronDouble P))ᶜ := by
    ext z
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    change (mk x b : HeronDouble P) ∈ inr '' P.Bᶜ ↔ (mk x b : HeronDouble P) ∉ Set.range inl
    simp only [Set.mem_image, Set.mem_range]
    cases b
    · constructor
      · rintro ⟨y, hy, heq⟩ _
        have h2 := inl_eq_inr_iff.mp (heq.symm : inl x = inr y)
        exact hy (h2.1 ▸ h2.2)
      · intro h; exact (h ⟨x, rfl⟩).elim
    · constructor
      · rintro ⟨y, hy, heq⟩ ⟨w, hw⟩
        have h1 : y = x := (mk_eq_iff.mp heq).1
        have h2 := inl_eq_inr_iff.mp (hw : inl w = inr x)
        exact hy (h1 ▸ h2.1 ▸ h2.2)
      · intro h
        refine ⟨x, fun hxB => h ⟨x, inl_eq_inr_of_mem hxB⟩, rfl⟩
  rw [heq]
  exact (isCompact_range (isometry_inl P).continuous).isClosed.isOpen_compl

lemma fold_preimage_compl_B (P : BoundaryPair X) :
    (fold : HeronDouble P → X) ⁻¹' P.Bᶜ =
      (inl '' P.Bᶜ) ∪ (inr '' P.Bᶜ) := by
  ext z
  refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
  change x ∈ P.Bᶜ ↔ (mk x b : HeronDouble P) ∈ inl '' P.Bᶜ ∪ inr '' P.Bᶜ
  simp only [Set.mem_union, Set.mem_image]
  cases b
  · constructor
    · intro hx; exact Or.inl ⟨x, hx, rfl⟩
    · rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩)
      · exact (mk_eq_iff.mp heq).1 ▸ hy
      · exact (mk_eq_iff.mp heq).1 ▸ hy
  · constructor
    · intro hx; exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩)
      · exact (mk_eq_iff.mp heq).1 ▸ hy
      · exact (mk_eq_iff.mp heq).1 ▸ hy

lemma disjoint_inl_inr_compl_B (P : BoundaryPair X) :
    Disjoint ((inl : X → HeronDouble P) '' P.Bᶜ) (inr '' P.Bᶜ) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, _, hy⟩
  exact hx (inl_eq_inr_iff.mp hy.symm).2

/-- If `U = P.Bᶜ` is connected and dense in `X`, and `B_reg ⊆ P.B` is nonempty, then
    `Σᶜ` is connected and dense in `HeronDouble P` where `Σ = inl '' (P.B \ B_reg)`. -/
lemma isConnected_and_dense_reg (P : BoundaryPair X) {B_reg : Set X}
    (hBreg_sub : B_reg ⊆ P.B) (hBreg_ne : B_reg.Nonempty)
    (hU_conn : IsConnected P.Bᶜ) (hU_dense : Dense P.Bᶜ) :
    let Sigma : Set (HeronDouble P) := inl '' (P.B \ B_reg)
    IsConnected Sigmaᶜ ∧ Dense Sigmaᶜ := by
  intro Sigma
  have hXreg_conn : IsConnected (P.Bᶜ ∪ B_reg) := by
    have hsub1 : P.Bᶜ ⊆ P.Bᶜ ∪ B_reg := Set.subset_union_left
    have hsub2 : P.Bᶜ ∪ B_reg ⊆ closure P.Bᶜ := by
      rw [hU_dense.closure_eq]; exact Set.subset_univ _
    exact hU_conn.subset_closure hsub1 hsub2
  have hcompl_eq : Sigmaᶜ = inl '' (P.Bᶜ ∪ B_reg) ∪ inr '' (P.Bᶜ ∪ B_reg) := by
    ext z
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    simp only [Sigma, Set.mem_compl_iff, Set.mem_image, Set.mem_diff, Set.mem_union]
    cases b
    · constructor
      · intro h
        left; refine ⟨x, ?_, rfl⟩
        by_cases hxB : x ∈ P.B
        · right; by_contra hnr; exact h ⟨x, ⟨hxB, hnr⟩, rfl⟩
        · left; exact hxB
      · rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩) ⟨w, ⟨hwB, hwnr⟩, hw⟩
        · have h1 := (mk_eq_iff.mp heq).1; have h2 := (mk_eq_iff.mp hw).1
          subst h1; subst h2; rcases hy with h | h <;> contradiction
        · have h1 := (mk_eq_iff.mp heq).1; have h2 := (mk_eq_iff.mp hw).1
          subst h1; subst h2; rcases hy with h | h <;> contradiction
    · constructor
      · intro h
        right; refine ⟨x, ?_, rfl⟩
        by_cases hxB : x ∈ P.B
        · right; by_contra hnr; exact h ⟨x, ⟨hxB, hnr⟩, inl_eq_inr_of_mem hxB⟩
        · left; exact hxB
      · rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩) ⟨w, ⟨hwB, hwnr⟩, hw⟩
        · have h1 := (mk_eq_iff.mp heq).1; have h2 := (mk_eq_iff.mp hw).1
          subst h1; subst h2; rcases hy with h | h <;> contradiction
        · have h1 := (mk_eq_iff.mp heq).1; have h2 := (mk_eq_iff.mp hw).1
          subst h1; subst h2; rcases hy with h | h <;> contradiction
  refine ⟨?_, ?_⟩
  · rw [hcompl_eq]
    obtain ⟨w, hw⟩ := hBreg_ne
    exact (hXreg_conn.image inl (isometry_inl P).continuous.continuousOn).union
      ⟨inl w, ⟨w, Or.inr hw, rfl⟩, ⟨w, Or.inr hw, (inl_eq_inr_of_mem (hBreg_sub hw)).symm⟩⟩
      (hXreg_conn.image inr (isometry_inr P).continuous.continuousOn)
  · rw [dense_iff_closure_eq, hcompl_eq]
    have hcl_l : Set.range (inl : X → HeronDouble P) ⊆ closure (inl '' (P.Bᶜ ∪ B_reg)) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure (P.Bᶜ ∪ B_reg) := by
        have := hU_dense x
        exact closure_mono Set.subset_union_left this
      exact image_closure_subset_closure_image (isometry_inl P).continuous ⟨x, hx, rfl⟩
    have hcl_r : Set.range (inr : X → HeronDouble P) ⊆ closure (inr '' (P.Bᶜ ∪ B_reg)) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure (P.Bᶜ ∪ B_reg) := by
        have := hU_dense x
        exact closure_mono Set.subset_union_left this
      exact image_closure_subset_closure_image (isometry_inr P).continuous ⟨x, hx, rfl⟩
    rw [closure_union]
    ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    cases b
    · exact Or.inl (hcl_l ⟨x, rfl⟩)
    · exact Or.inr (hcl_r ⟨x, rfl⟩)

/-- **Regular length-space transfer to `HeronDouble P`:**
    If `X \ (P.B \ B_reg)` is a regular length space and `B_reg` is dense in `P.B`,
    then `HeronDouble P` is a regular length space with respect to `Σ = inl '' (P.B \ B_reg)`. -/
theorem isRegularLengthSpace_heronDouble (P : BoundaryPair X) {B_reg : Set X}
    (hBreg_sub : B_reg ⊆ P.B)
    (hBreg_dense : P.B ⊆ closure B_reg)
    (hX_len : IsRegularLengthSpace X (P.B \ B_reg)) :
    IsRegularLengthSpace (HeronDouble P) (inl '' (P.B \ B_reg)) := by
  let Sigma : Set (HeronDouble P) := inl '' (P.B \ B_reg)
  have hmem_l : ∀ x : X, x ∉ P.B \ B_reg → (inl x : HeronDouble P) ∉ Sigma := by
    intro x hx ⟨y, hy, heq⟩
    exact hx ((mk_eq_iff.mp heq).1 ▸ hy)
  have hmem_r : ∀ x : X, x ∉ P.B \ B_reg → (inr x : HeronDouble P) ∉ Sigma := by
    intro x hx ⟨y, hy, heq⟩
    exact hx ((mk_eq_iff.mp heq).1 ▸ hy)
  have hnot_sig : ∀ x : X, ∀ b : Bool, (mk x b : HeronDouble P) ∉ Sigma → x ∉ P.B \ B_reg := by
    intro x b h hx
    apply h
    cases b
    · exact ⟨x, hx, rfl⟩
    · exact ⟨x, hx, inl_eq_inr_of_mem hx.1⟩
  have hlift_l : ∀ (a b : { x : X // x ∉ P.B \ B_reg }) (ε : ℝ), 0 < ε →
      ∃ γ : Path (⟨inl a.1, hmem_l a.1 a.2⟩ : { p : HeronDouble P // p ∉ Sigma })
                 ⟨inl b.1, hmem_l b.1 b.2⟩,
        eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) < ENNReal.ofReal (dist a.1 b.1 + ε) := by
    intro a b ε hε
    obtain ⟨γ₀, hγ₀⟩ := hX_len a b ε hε
    let γ : Path (⟨inl a.1, hmem_l a.1 a.2⟩ : { p : HeronDouble P // p ∉ Sigma })
                 ⟨inl b.1, hmem_l b.1 b.2⟩ :=
      { toFun := fun t => ⟨inl (γ₀ t).1, hmem_l _ (γ₀ t).2⟩
        continuous_toFun := ((isometry_inl P).continuous.comp
          (continuous_subtypeVal.comp γ₀.continuous)).subtype_mk _
        source' := Subtype.ext (by simp [γ₀.source])
        target' := Subtype.ext (by simp [γ₀.target]) }
    refine ⟨γ, ?_⟩
    have heq : (fun t : ℝ => (γ.extend t).1) = inl ∘ (fun t : ℝ => (γ₀.extend t).1) := by
      funext t
      rfl
    rw [heq]
    have hvar_eq : eVariationOn ((inl : X → HeronDouble P) ∘ fun t : ℝ => (γ₀.extend t).1) (Icc 0 1) =
        eVariationOn (fun t : ℝ => (γ₀.extend t).1) (Icc 0 1) := by
      simp only [eVariationOn, Function.comp_apply, (isometry_inl P).edist_eq]
    rw [hvar_eq]
    exact hγ₀
  have hlift_r : ∀ (a b : { x : X // x ∉ P.B \ B_reg }) (ε : ℝ), 0 < ε →
      ∃ γ : Path (⟨inr a.1, hmem_r a.1 a.2⟩ : { p : HeronDouble P // p ∉ Sigma })
                 ⟨inr b.1, hmem_r b.1 b.2⟩,
        eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) < ENNReal.ofReal (dist a.1 b.1 + ε) := by
    intro a b ε hε
    obtain ⟨γ₀, hγ₀⟩ := hX_len a b ε hε
    let γ : Path (⟨inr a.1, hmem_r a.1 a.2⟩ : { p : HeronDouble P // p ∉ Sigma })
                 ⟨inr b.1, hmem_r b.1 b.2⟩ :=
      { toFun := fun t => ⟨inr (γ₀ t).1, hmem_r _ (γ₀ t).2⟩
        continuous_toFun := ((isometry_inr P).continuous.comp
          (continuous_subtypeVal.comp γ₀.continuous)).subtype_mk _
        source' := Subtype.ext (by simp [γ₀.source])
        target' := Subtype.ext (by simp [γ₀.target]) }
    refine ⟨γ, ?_⟩
    have heq : (fun t : ℝ => (γ.extend t).1) = inr ∘ (fun t : ℝ => (γ₀.extend t).1) := by
      funext t
      rfl
    rw [heq]
    have hvar_eq : eVariationOn ((inr : X → HeronDouble P) ∘ fun t : ℝ => (γ₀.extend t).1) (Icc 0 1) =
        eVariationOn (fun t : ℝ => (γ₀.extend t).1) (Icc 0 1) := by
      simp only [eVariationOn, Function.comp_apply, (isometry_inr P).edist_eq]
    rw [hvar_eq]
    exact hγ₀
  -- Helper: `eVariationOn` of `γ₁.trans γ₂` is at most the sum of the two variations.
  have hvar_trans : ∀ {a b c : { p : HeronDouble P // p ∉ Sigma }}
      (γ₁ : Path a b) (γ₂ : Path b c),
      eVariationOn (fun t : ℝ => ((γ₁.trans γ₂).extend t).1) (Icc 0 1) ≤
        eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
        eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := by
    intro a b c γ₁ γ₂
    let f : ℝ → HeronDouble P := fun t => ((γ₁.trans γ₂).extend t).1
    have hsplit : eVariationOn f (Icc (0 : ℝ) 1) =
        eVariationOn f (Icc 0 (1 / 2)) + eVariationOn f (Icc (1 / 2) 1) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact eVariationOn.union f (isGreatest_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (isLeast_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1))
    rw [hsplit]
    have h1 : eVariationOn f (Icc 0 (1 / 2)) = eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) := by
      have heq : EqOn f (fun s => (γ₁.extend (2 * s)).1) (Icc 0 (1 / 2)) := by
        intro s hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
        have h2sI : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        dsimp only [f]
        have he1 : (γ₁.trans γ₂).extend s = (γ₁.trans γ₂) ⟨s, hsI⟩ :=
          (γ₁.trans γ₂).extend_extends' ⟨s, hsI⟩
        have he2 : γ₁.extend (2 * s) = γ₁ ⟨2 * s, h2sI⟩ :=
          γ₁.extend_extends' ⟨2 * s, h2sI⟩
        rw [he1, he2, Path.trans_apply]
        simp only [hs.2, ↓reduceDIte]
      rw [eVariationOn.congr heq]
      have hcomp := eVariationOn.comp_eq_of_monotoneOn (fun t => (γ₁.extend t).1)
        (fun s : ℝ => 2 * s) (t := Icc 0 (1 / 2))
        (fun x _ y _ hxy => by linarith)
      have him : (fun s : ℝ => 2 * s) '' Icc 0 (1 / 2) = Icc 0 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h0, h1⟩; exact ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩
      rw [him] at hcomp
      exact hcomp
    have h2 : eVariationOn f (Icc (1 / 2) 1) = eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := by
      have heq : EqOn f (fun s => (γ₂.extend (2 * s - 1)).1) (Icc (1 / 2) 1) := by
        intro s hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
        have h2sI : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        dsimp only [f]
        have he1 : (γ₁.trans γ₂).extend s = (γ₁.trans γ₂) ⟨s, hsI⟩ :=
          (γ₁.trans γ₂).extend_extends' ⟨s, hsI⟩
        have he2 : γ₂.extend (2 * s - 1) = γ₂ ⟨2 * s - 1, h2sI⟩ :=
          γ₂.extend_extends' ⟨2 * s - 1, h2sI⟩
        rw [he1, he2, Path.trans_apply]
        split_ifs with hle
        · have hs_eq : s = 1 / 2 := le_antisymm hle hs.1
          subst hs_eq
          have harg1 : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = 1 := by ext; norm_num
          have harg2 : (⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = 0 := by ext; norm_num
          change (γ₁ ⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩).1 =
            (γ₂ ⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩).1
          rw [harg1, harg2, γ₁.target, γ₂.source]
        · rfl
      rw [eVariationOn.congr heq]
      have hcomp := eVariationOn.comp_eq_of_monotoneOn (fun t => (γ₂.extend t).1)
        (fun s : ℝ => 2 * s - 1) (t := Icc (1 / 2) 1)
        (fun x _ y _ hxy => by linarith)
      have him : (fun s : ℝ => 2 * s - 1) '' Icc (1 / 2) 1 = Icc 0 1 := by
        ext y; simp only [Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨s, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h0, h1⟩; exact ⟨(y + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
      rw [him] at hcomp
      exact hcomp
    rw [h1, h2]
  -- Now prove `IsRegularLengthSpace` by cases on the two sheets.
  rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ε hε
  obtain ⟨⟨x₁, b₁⟩, hx₁⟩ := Quotient.exists_rep z₁
  obtain ⟨⟨x₂, b₂⟩, hx₂⟩ := Quotient.exists_rep z₂
  change mk x₁ b₁ = z₁ at hx₁
  change mk x₂ b₂ = z₂ at hx₂
  have h1 : x₁ ∉ P.B \ B_reg := hnot_sig x₁ b₁ (hx₁.symm ▸ hz₁)
  have h2 : x₂ ∉ P.B \ B_reg := hnot_sig x₂ b₂ (hx₂.symm ▸ hz₂)
  cases b₁ <;> cases b₂
  · -- both `false`
    have hz₁_eq : (⟨z₁, hz₁⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inl x₁, hmem_l x₁ h1⟩ :=
      Subtype.ext hx₁.symm
    have hz₂_eq : (⟨z₂, hz₂⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inl x₂, hmem_l x₂ h2⟩ :=
      Subtype.ext hx₂.symm
    rw [hz₁_eq, hz₂_eq, dist_inl_inl]
    exact hlift_l ⟨x₁, h1⟩ ⟨x₂, h2⟩ ε hε
  · -- `false`, `true`
    have hz₁_eq : (⟨z₁, hz₁⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inl x₁, hmem_l x₁ h1⟩ :=
      Subtype.ext hx₁.symm
    have hz₂_eq : (⟨z₂, hz₂⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inr x₂, hmem_r x₂ h2⟩ :=
      Subtype.ext hx₂.symm
    rw [hz₁_eq, hz₂_eq, dist_inl_inr]
    obtain ⟨w, hwB, hcd⟩ := crossDist_attained P x₁ x₂
    have hw_cl : w ∈ closure B_reg := hBreg_dense hwB
    obtain ⟨w', hw'reg, hww'⟩ := Metric.mem_closure_iff.mp hw_cl (ε / 4) (by positivity)
    have hw'_not : w' ∉ P.B \ B_reg := fun h => h.2 hw'reg
    have hmid_eq : (⟨inl w', hmem_l w' hw'_not⟩ : { p : HeronDouble P // p ∉ Sigma }) =
        ⟨inr w', hmem_r w' hw'_not⟩ := Subtype.ext (inl_eq_inr_of_mem (hBreg_sub hw'reg))
    obtain ⟨γ₁, hγ₁⟩ := hlift_l ⟨x₁, h1⟩ ⟨w', hw'_not⟩ (ε / 4) (by positivity)
    obtain ⟨γ₂, hγ₂⟩ := hlift_r ⟨w', hw'_not⟩ ⟨x₂, h2⟩ (ε / 4) (by positivity)
    let γ₂' : Path (⟨inl w', hmem_l w' hw'_not⟩ : { p : HeronDouble P // p ∉ Sigma })
        ⟨inr x₂, hmem_r x₂ h2⟩ := γ₂.cast hmid_eq rfl
    refine ⟨γ₁.trans γ₂', ?_⟩
    have hvar₂ : eVariationOn (fun t : ℝ => (γ₂'.extend t).1) (Icc 0 1) =
        eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := rfl
    have hdist_le : dist x₁ w' + dist w' x₂ < crossDist P x₁ x₂ + ε / 2 := by
      rw [hcd]
      have h1' : dist x₁ w' ≤ dist x₁ w + dist w w' := dist_triangle x₁ w w'
      have h2' : dist w' x₂ ≤ dist w' w + dist w x₂ := dist_triangle w' w x₂
      rw [dist_comm w' w] at h2'
      linarith
    calc eVariationOn (fun t : ℝ => ((γ₁.trans γ₂').extend t).1) (Icc 0 1)
        ≤ eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
            eVariationOn (fun t : ℝ => (γ₂'.extend t).1) (Icc 0 1) := hvar_trans γ₁ γ₂'
      _ = eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
            eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := by rw [hvar₂]
      _ < ENNReal.ofReal (dist x₁ w' + ε / 4) + ENNReal.ofReal (dist w' x₂ + ε / 4) :=
          ENNReal.add_lt_add hγ₁ hγ₂
      _ = ENNReal.ofReal (dist x₁ w' + dist w' x₂ + ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (crossDist P x₁ x₂ + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  · -- `true`, `false`
    have hz₁_eq : (⟨z₁, hz₁⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inr x₁, hmem_r x₁ h1⟩ :=
      Subtype.ext hx₁.symm
    have hz₂_eq : (⟨z₂, hz₂⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inl x₂, hmem_l x₂ h2⟩ :=
      Subtype.ext hx₂.symm
    rw [hz₁_eq, hz₂_eq, dist_inr_inl]
    obtain ⟨w, hwB, hcd⟩ := crossDist_attained P x₁ x₂
    have hw_cl : w ∈ closure B_reg := hBreg_dense hwB
    obtain ⟨w', hw'reg, hww'⟩ := Metric.mem_closure_iff.mp hw_cl (ε / 4) (by positivity)
    have hw'_not : w' ∉ P.B \ B_reg := fun h => h.2 hw'reg
    have hmid_eq : (⟨inr w', hmem_r w' hw'_not⟩ : { p : HeronDouble P // p ∉ Sigma }) =
        ⟨inl w', hmem_l w' hw'_not⟩ := Subtype.ext (inl_eq_inr_of_mem (hBreg_sub hw'reg)).symm
    obtain ⟨γ₁, hγ₁⟩ := hlift_r ⟨x₁, h1⟩ ⟨w', hw'_not⟩ (ε / 4) (by positivity)
    obtain ⟨γ₂, hγ₂⟩ := hlift_l ⟨w', hw'_not⟩ ⟨x₂, h2⟩ (ε / 4) (by positivity)
    let γ₂' : Path (⟨inr w', hmem_r w' hw'_not⟩ : { p : HeronDouble P // p ∉ Sigma })
        ⟨inl x₂, hmem_l x₂ h2⟩ := γ₂.cast hmid_eq rfl
    refine ⟨γ₁.trans γ₂', ?_⟩
    have hvar₂ : eVariationOn (fun t : ℝ => (γ₂'.extend t).1) (Icc 0 1) =
        eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := rfl
    have hdist_le : dist x₁ w' + dist w' x₂ < crossDist P x₁ x₂ + ε / 2 := by
      rw [hcd]
      have h1' : dist x₁ w' ≤ dist x₁ w + dist w w' := dist_triangle x₁ w w'
      have h2' : dist w' x₂ ≤ dist w' w + dist w x₂ := dist_triangle w' w x₂
      rw [dist_comm w' w] at h2'
      linarith
    calc eVariationOn (fun t : ℝ => ((γ₁.trans γ₂').extend t).1) (Icc 0 1)
        ≤ eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
            eVariationOn (fun t : ℝ => (γ₂'.extend t).1) (Icc 0 1) := hvar_trans γ₁ γ₂'
      _ = eVariationOn (fun t : ℝ => (γ₁.extend t).1) (Icc 0 1) +
            eVariationOn (fun t : ℝ => (γ₂.extend t).1) (Icc 0 1) := by rw [hvar₂]
      _ < ENNReal.ofReal (dist x₁ w' + ε / 4) + ENNReal.ofReal (dist w' x₂ + ε / 4) :=
          ENNReal.add_lt_add hγ₁ hγ₂
      _ = ENNReal.ofReal (dist x₁ w' + dist w' x₂ + ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (crossDist P x₁ x₂ + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  · -- both `true`
    have hz₁_eq : (⟨z₁, hz₁⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inr x₁, hmem_r x₁ h1⟩ :=
      Subtype.ext hx₁.symm
    have hz₂_eq : (⟨z₂, hz₂⟩ : { p : HeronDouble P // p ∉ Sigma }) = ⟨inr x₂, hmem_r x₂ h2⟩ :=
      Subtype.ext hx₂.symm
    rw [hz₁_eq, hz₂_eq, dist_inr_inr]
    exact hlift_r ⟨x₁, h1⟩ ⟨x₂, h2⟩ ε hε

/-! ### Section 4: Cone Chart Lifting and Half-Ball Doubling on `HeronDouble P` -/

lemma dist_mk_inl_of_mem (P : BoundaryPair X) {p : X} (hp : p ∈ P.B) (x : X) (b : Bool) :
    dist (mk x b : HeronDouble P) (inl p) = dist x p := by
  cases b
  · exact dist_inl_inl x p
  · rw [show mk x true = inr x from rfl, dist_inr_inl, crossDist_eq_dist_of_mem_right P x hp]

/-- Lift a cone ball `B_X(p, ρ) ≃ ConePt Λ ρ` (`p ∈ P.B`) to a bijection
    `B_{HeronDouble P}(inl p, ρ / 2) ≃ ConePt (HeronDouble P_Λ) (ρ / 2)`. -/
noncomputable def liftConeEquiv {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (P : BoundaryPair X) (P_Λ : BoundaryPair Λ)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_rad : ∀ a : Metric.ball p ρ, dist a.1 p = match e a with | none => 0 | some (r, _) => r.1)
    (he_B : ∀ a : Metric.ball p ρ,
      a.1 ∈ P.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) ρ) (ω : Λ), e a = some (r, ω) ∧ ω ∈ P_Λ.B) :
    Metric.ball (inl p : HeronDouble P) (ρ / 2) ≃ ConePt (HeronDouble P_Λ) (ρ / 2) :=
  let toRaw : X × Bool → ConePt (HeronDouble P_Λ) (ρ / 2) := fun q =>
    if hlt : dist q.1 p < ρ / 2 then
      have hqρ : q.1 ∈ Metric.ball p ρ := Metric.mem_ball.mpr (lt_trans hlt (half_lt_self hρ))
      match h : e ⟨q.1, hqρ⟩ with
      | none => none
      | some (r, ω) =>
        have hr_lt : r.1 < ρ / 2 := by
          have hr_eq : dist q.1 p = r.1 := by simpa [h] using he_rad ⟨q.1, hqρ⟩
          rwa [← hr_eq]
        some (⟨r.1, r.2.1, hr_lt⟩, mk ω q.2)
    else none
  have htoRaw_eq_none : ∀ (x : X) (b : Bool) (hlt : dist x p < ρ / 2),
      e ⟨x, Metric.mem_ball.mpr (lt_trans hlt (half_lt_self hρ))⟩ = none →
      toRaw (x, b) = none := by
    intro x b hlt h
    simp only [toRaw, hlt, ↓reduceDIte]
    split
    · rfl
    · rename_i r ω h'; rw [h] at h'; cases h'
  have htoRaw_eq_some : ∀ (x : X) (b : Bool) (hlt : dist x p < ρ / 2)
      (r : Set.Ioo (0 : ℝ) ρ) (ω : Λ)
      (h : e ⟨x, Metric.mem_ball.mpr (lt_trans hlt (half_lt_self hρ))⟩ = some (r, ω)),
      ∃ hr_lt : r.1 < ρ / 2, toRaw (x, b) = some (⟨r.1, r.2.1, hr_lt⟩, mk ω b) := by
    intro x b hlt r ω h
    have hr_lt : r.1 < ρ / 2 := by
      have hr_eq : dist x p = r.1 := by simpa [h] using he_rad ⟨x, Metric.mem_ball.mpr (lt_trans hlt (half_lt_self hρ))⟩
      rwa [← hr_eq]
    refine ⟨hr_lt, ?_⟩
    simp only [toRaw, hlt, ↓reduceDIte]
    split
    · rename_i h'; rw [h] at h'; cases h'
    · rename_i r₁ ω₁ h'
      rw [h] at h'; cases h'; rfl
  have htoRaw_congr : ∀ q₁ q₂ : X × Bool, heronRel P q₁ q₂ → toRaw q₁ = toRaw q₂ := by
    rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨hx, hrel⟩
    subst hx
    by_cases hlt : dist x₁ p < ρ / 2
    · have hqρ : x₁ ∈ Metric.ball p ρ := Metric.mem_ball.mpr (lt_trans hlt (half_lt_self hρ))
      rcases h : e ⟨x₁, hqρ⟩ with _ | ⟨r, ω⟩
      · rw [htoRaw_eq_none x₁ b₁ hlt h, htoRaw_eq_none x₁ b₂ hlt h]
      · obtain ⟨hr_lt1, h1⟩ := htoRaw_eq_some x₁ b₁ hlt r ω h
        obtain ⟨hr_lt2, h2⟩ := htoRaw_eq_some x₁ b₂ hlt r ω h
        rw [h1, h2]
        congr 2
        refine mk_eq_iff.mpr ⟨rfl, hrel.imp id fun hxB => ?_⟩
        rcases (he_B ⟨x₁, hqρ⟩).mp hxB with hnone | ⟨r', ω', hsome, hωB⟩
        · rw [h] at hnone; cases hnone
        · rw [h] at hsome; cases hsome; exact hωB
    · simp only [toRaw, hlt, ↓reduceDIte]
  let toFun0 : HeronDouble P → ConePt (HeronDouble P_Λ) (ρ / 2) :=
    Quotient.lift toRaw htoRaw_congr
  let invFun0 : ConePt (HeronDouble P_Λ) (ρ / 2) → Metric.ball (inl p : HeronDouble P) (ρ / 2) :=
    fun c => match c with
      | none => ⟨inl p, Metric.mem_ball_self (half_pos hρ)⟩
      | some (r, ζ) =>
        let r' : Set.Ioo (0 : ℝ) ρ := ⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩
        let liftPt : Λ × Bool → HeronDouble P := fun q =>
          mk (e.symm (some (r', q.1))).1 q.2
        have hlift_congr : ∀ q₁ q₂ : Λ × Bool, heronRel P_Λ q₁ q₂ → liftPt q₁ = liftPt q₂ := by
          rintro ⟨ω₁, b₁⟩ ⟨ω₂, b₂⟩ ⟨hω, hrel⟩
          subst hω
          refine mk_eq_iff.mpr ⟨rfl, hrel.imp id fun hωB => ?_⟩
          refine (he_B (e.symm (some (r', ω₁)))).mpr (Or.inr ⟨r', ω₁, e.apply_symm_apply _, hωB⟩)
        let z : HeronDouble P := Quotient.lift liftPt hlift_congr ζ
        have hz_ball : z ∈ Metric.ball (inl p : HeronDouble P) (ρ / 2) := by
          dsimp only [z]
          refine Quotient.inductionOn ζ fun ⟨ω, b⟩ => ?_
          change dist (mk (e.symm (some (r', ω))).1 b : HeronDouble P) (inl p) < ρ / 2
          rw [dist_mk_inl_of_mem P hp]
          have hrad := he_rad (e.symm (some (r', ω)))
          rw [e.apply_symm_apply] at hrad
          rw [hrad]; exact r.2.2
        ⟨z, hz_ball⟩
  { toFun := fun z => toFun0 z.1
    invFun := invFun0
    left_inv := fun z => by
      rcases z with ⟨z0, hz0⟩
      refine Quotient.inductionOn z0 (fun ⟨x, b⟩ hz0 => ?_) hz0
      have hxlt : dist x p < ρ / 2 := by
        have hmem : dist (mk x b : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz0
        rwa [dist_mk_inl_of_mem P hp] at hmem
      have hxρ : x ∈ Metric.ball p ρ := Metric.mem_ball.mpr (lt_trans hxlt (half_lt_self hρ))
      apply Subtype.ext
      change (invFun0 (toRaw (x, b))).1 = mk x b
      rcases he : e ⟨x, hxρ⟩ with _ | ⟨r, ω⟩
      · rw [htoRaw_eq_none x b hxlt he]
        have hxp : (⟨x, hxρ⟩ : Metric.ball p ρ) = ⟨p, Metric.mem_ball_self hρ⟩ :=
          e.injective (he.trans he_apex.symm)
        have hx_eq : x = p := congrArg Subtype.val hxp
        subst hx_eq
        exact mk_eq_iff.mpr ⟨rfl, Or.inr hp⟩
      · obtain ⟨hr_lt, hraw⟩ := htoRaw_eq_some x b hxlt r ω he
        rw [hraw]
        dsimp only [invFun0]
        change mk (e.symm (some (⟨r.1, r.2.1, lt_trans hr_lt (half_lt_self hρ)⟩, ω))).1 b = mk x b
        have hr_eq : (⟨r.1, r.2.1, lt_trans hr_lt (half_lt_self hρ)⟩ : Set.Ioo (0 : ℝ) ρ) = r :=
          Subtype.ext rfl
        rw [hr_eq, ← he, e.symm_apply_apply]
    right_inv := fun c => by
      cases c with
      | none =>
        change toRaw (p, false) = none
        exact htoRaw_eq_none p false (by simpa using half_pos hρ) he_apex
      | some rζ =>
        rcases rζ with ⟨r, ζ⟩
        refine Quotient.inductionOn ζ fun ⟨ω, b⟩ => ?_
        let r' : Set.Ioo (0 : ℝ) ρ := ⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩
        let x := (e.symm (some (r', ω))).1
        have hx_rad : dist x p = r.1 := by
          have h := he_rad (e.symm (some (r', ω)))
          rw [e.apply_symm_apply] at h; exact h
        have hxlt : dist x p < ρ / 2 := hx_rad ▸ r.2.2
        change toRaw (x, b) = some (r, mk ω b)
        have heq_pt : e ⟨x, Metric.mem_ball.mpr (lt_trans hxlt (half_lt_self hρ))⟩ = some (r', ω) := by
          have hsub : (⟨x, Metric.mem_ball.mpr (lt_trans hxlt (half_lt_self hρ))⟩ : Metric.ball p ρ) =
              e.symm (some (r', ω)) := Subtype.ext rfl
          rw [hsub, e.apply_symm_apply]
        obtain ⟨hr_lt, hraw⟩ := htoRaw_eq_some x b hxlt r' ω heq_pt
        rw [hraw] }

lemma liftConeEquiv_map_apex {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (P : BoundaryPair X) (P_Λ : BoundaryPair Λ)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_rad : ∀ a : Metric.ball p ρ, dist a.1 p = match e a with | none => 0 | some (r, _) => r.1)
    (he_B : ∀ a : Metric.ball p ρ,
      a.1 ∈ P.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) ρ) (ω : Λ), e a = some (r, ω) ∧ ω ∈ P_Λ.B) :
    liftConeEquiv P P_Λ hp hρ e he_apex he_rad he_B ⟨inl p, Metric.mem_ball_self (half_pos hρ)⟩ = none := by
  have hsymm : (liftConeEquiv P P_Λ hp hρ e he_apex he_rad he_B).symm none =
      ⟨inl p, Metric.mem_ball_self (half_pos hρ)⟩ := rfl
  rw [← hsymm, Equiv.apply_symm_apply]

lemma liftConeEquiv_symm_some {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (P : BoundaryPair X) (P_Λ : BoundaryPair Λ)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_rad : ∀ a : Metric.ball p ρ, dist a.1 p = match e a with | none => 0 | some (r, _) => r.1)
    (he_B : ∀ a : Metric.ball p ρ,
      a.1 ∈ P.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) ρ) (ω : Λ), e a = some (r, ω) ∧ ω ∈ P_Λ.B)
    (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : Λ) (b : Bool) :
    ((liftConeEquiv P P_Λ hp hρ e he_apex he_rad he_B).symm (some (r, mk ω b))).1 =
      mk (e.symm (some (⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩, ω))).1 b :=
  rfl

/-- **Euclidean Cone Chart Lifting:** `liftConeEquiv` is an exact isometry with `euclideanConeDist`. -/
theorem liftConeEquiv_isom_euclidean {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (P : BoundaryPair X) (P_Λ : BoundaryPair Λ)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = euclideanConeDist (e a) (e b))
    (he_B : ∀ a : Metric.ball p ρ,
      a.1 ∈ P.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) ρ) (ω : Λ), e a = some (r, ω) ∧ ω ∈ P_Λ.B) :
    have he_rad : ∀ a : Metric.ball p ρ, dist a.1 p = match e a with | none => 0 | some (r, _) => r.1 := by
      intro a; have h := he_isom a ⟨p, Metric.mem_ball_self hρ⟩; rw [he_apex] at h
      cases h' : e a <;> simpa [h', euclideanConeDist] using h
    let E := liftConeEquiv P P_Λ hp hρ e he_apex he_rad he_B
    ∀ a b : Metric.ball (inl p : HeronDouble P) (ρ / 2),
      dist a.1 b.1 = euclideanConeDist (E a) (E b) := by
  intro he_rad E a b
  rw [← E.symm_apply_apply a, ← E.symm_apply_apply b]
  generalize E a = ca
  generalize E b = cb
  rw [E.apply_symm_apply, E.apply_symm_apply]
  cases ca with
  | none =>
    cases cb with
    | none => simp [euclideanConeDist]
    | some rζ =>
      rcases rζ with ⟨r, ζ⟩
      refine Quotient.inductionOn ζ fun ⟨ω, s⟩ => ?_
      change dist (inl p : HeronDouble P) (mk (e.symm (some (⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩, ω))).1 s) = r.1
      rw [dist_comm, dist_mk_inl_of_mem P hp]
      have hr := he_rad (e.symm (some (⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩, ω)))
      rw [e.apply_symm_apply] at hr; exact hr
  | some rζ₁ =>
    rcases rζ₁ with ⟨r₁, ζ₁⟩
    cases cb with
    | none =>
      refine Quotient.inductionOn ζ₁ fun ⟨ω₁, s₁⟩ => ?_
      change dist (mk (e.symm (some (⟨r₁.1, r₁.2.1, lt_trans r₁.2.2 (half_lt_self hρ)⟩, ω₁))).1 s₁) (inl p : HeronDouble P) = r₁.1
      rw [dist_mk_inl_of_mem P hp]
      have hr := he_rad (e.symm (some (⟨r₁.1, r₁.2.1, lt_trans r₁.2.2 (half_lt_self hρ)⟩, ω₁)))
      rw [e.apply_symm_apply] at hr; exact hr
    | some rζ₂ =>
      rcases rζ₂ with ⟨r₂, ζ₂⟩
      refine Quotient.inductionOn₂ ζ₁ ζ₂ fun ⟨ω₁, s₁⟩ ⟨ω₂, s₂⟩ => ?_
      let r₁' : Set.Ioo (0 : ℝ) ρ := ⟨r₁.1, r₁.2.1, lt_trans r₁.2.2 (half_lt_self hρ)⟩
      let r₂' : Set.Ioo (0 : ℝ) ρ := ⟨r₂.1, r₂.2.1, lt_trans r₂.2.2 (half_lt_self hρ)⟩
      let x₁ := e.symm (some (r₁', ω₁))
      let x₂ := e.symm (some (r₂', ω₂))
      change dist (mk x₁.1 s₁ : HeronDouble P) (mk x₂.1 s₂) =
        euclideanConeDistFormula r₁.1 r₂.1 (dist (mk ω₁ s₁ : HeronDouble P_Λ) (mk ω₂ s₂))
      by_cases hs : s₁ = s₂
      · subst hs
        rw [dist_mk_same, dist_mk_same]
        have h := he_isom x₁ x₂
        simpa [x₁, x₂, r₁', r₂', euclideanConeDist] using h
      · rw [show dist (mk x₁.1 s₁ : HeronDouble P) (mk x₂.1 s₂) = crossDist P x₁.1 x₂.1 from
              hdist_mk_opp x₁.1 x₂.1 hs,
            show dist (mk ω₁ s₁ : HeronDouble P_Λ) (mk ω₂ s₂) = crossDist P_Λ ω₁ ω₂ from
              hdist_mk_opp ω₁ ω₂ hs]
        have hx₁_rad : dist x₁.1 p = r₁.1 := by simpa [x₁, r₁'] using he_rad x₁
        have hx₂_rad : dist x₂.1 p = r₂.1 := by simpa [x₂, r₂'] using he_rad x₂
        apply le_antisymm
        · -- Upper bound: attain `crossDist P_Λ ω₁ ω₂ = dist ω₁ η + dist η ω₂`, unfold in `t ∈ [0, max r₁ r₂]`.
          obtain ⟨η, hηB, hηeq⟩ := crossDist_attained P_Λ ω₁ ω₂
          rw [hηeq]
          obtain ⟨t, ht_mem, hteq⟩ :=
            (euclidean_cone_unfolding_all r₁.2.1 r₂.2.1 (dist_nonneg (x := ω₁) (y := η))
              (dist_nonneg (x := η) (y := ω₂))).2
          rw [← hteq]
          rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
          · have h1 : euclideanConeDistFormula r₁.1 0 (dist ω₁ η) = r₁.1 := by
              simp [euclideanConeDistFormula, Real.sqrt_sq r₁.2.1.le]
            have h2 : euclideanConeDistFormula r₂.1 0 (dist η ω₂) = r₂.1 := by
              simp [euclideanConeDistFormula, Real.sqrt_sq r₂.2.1.le]
            rw [h1, h2, ← hx₁_rad, ← hx₂_rad, dist_comm x₂.1 p]
            exact crossDist_le P hp
          · have ht_lt : t < ρ := lt_of_le_of_lt ht_mem.2 (max_lt (lt_trans r₁.2.2 (half_lt_self hρ))
              (lt_trans r₂.2.2 (half_lt_self hρ)))
            let t' : Set.Ioo (0 : ℝ) ρ := ⟨t, ht_pos, ht_lt⟩
            let w := e.symm (some (t', η))
            have hwB : w.1 ∈ P.B := (he_B w).mpr (Or.inr ⟨t', η, e.apply_symm_apply _, hηB⟩)
            have hxw1 : dist x₁.1 w.1 = euclideanConeDistFormula r₁.1 t (dist ω₁ η) := by
              have h := he_isom x₁ w; simpa [x₁, w, r₁', t', euclideanConeDist] using h
            have hxw2 : dist w.1 x₂.1 = euclideanConeDistFormula r₂.1 t (dist η ω₂) := by
              rw [dist_comm w.1 x₂.1]
              have h := he_isom x₂ w
              simpa [x₂, w, r₂', t', euclideanConeDist, dist_comm ω₂ η] using h
            rw [← hxw1, ← hxw2]
            exact crossDist_le P hwB
        · -- Lower bound: attain `crossDist P x₁.1 x₂.1 = dist x₁.1 w + dist w x₂.1`.
          obtain ⟨w, hwB, hweq⟩ := crossDist_attained P x₁.1 x₂.1
          rw [hweq]
          by_cases hw_ball : w ∈ Metric.ball p ρ
          · rcases (he_B ⟨w, hw_ball⟩).mp hwB with hnone | ⟨t', η, hsome, hηB⟩
            · have hwp : w = p := congrArg Subtype.val (e.injective (hnone.trans he_apex.symm))
              rw [hwp, hx₁_rad, dist_comm p x₂.1, hx₂_rad]
              have hle := euclideanConeDistFormula_mono r₁.2.1.le r₂.2.1.le
                (by linarith [dist_nonneg (x := ω₁) (y := ω₂), dist_le_crossDist P_Λ ω₁ ω₂])
                (le_max_left (crossDist P_Λ ω₁ ω₂) Real.pi)
              have hmax : euclideanConeDistFormula r₁.1 r₂.1 (max (crossDist P_Λ ω₁ ω₂) Real.pi) = r₁.1 + r₂.1 := by
                unfold euclideanConeDistFormula
                rw [min_eq_right (le_max_right _ _), Real.cos_pi,
                  show r₁.1 ^ 2 + r₂.1 ^ 2 - 2 * r₁.1 * r₂.1 * -1 = (r₁.1 + r₂.1) ^ 2 by ring,
                  Real.sqrt_sq (add_nonneg r₁.2.1.le r₂.2.1.le)]
              linarith
            · have hxw1 : dist x₁.1 w = euclideanConeDistFormula r₁.1 t'.1 (dist ω₁ η) := by
                have h := he_isom x₁ ⟨w, hw_ball⟩
                simpa [x₁, r₁', hsome, euclideanConeDist] using h
              have hxw2 : dist w x₂.1 = euclideanConeDistFormula r₂.1 t'.1 (dist η ω₂) := by
                rw [dist_comm w x₂.1]
                have h := he_isom x₂ ⟨w, hw_ball⟩
                simpa [x₂, r₂', hsome, euclideanConeDist, dist_comm ω₂ η] using h
              rw [hxw1, hxw2]
              have hcd_le : crossDist P_Λ ω₁ ω₂ ≤ dist ω₁ η + dist η ω₂ := crossDist_le P_Λ hηB
              calc euclideanConeDistFormula r₁.1 r₂.1 (crossDist P_Λ ω₁ ω₂)
                  ≤ euclideanConeDistFormula r₁.1 r₂.1 (dist ω₁ η + dist η ω₂) :=
                    euclideanConeDistFormula_mono r₁.2.1.le r₂.2.1.le
                      (le_trans dist_nonneg (dist_le_crossDist P_Λ ω₁ ω₂)) hcd_le
                _ ≤ euclideanConeDistFormula r₁.1 t'.1 (dist ω₁ η) +
                    euclideanConeDistFormula r₂.1 t'.1 (dist η ω₂) :=
                    (euclidean_cone_unfolding_all r₁.2.1 r₂.2.1 dist_nonneg dist_nonneg).1 t'.1 t'.2.1.le
          · -- `w ∉ ball p ρ`, so `dist x₁ w + dist w x₂ ≥ (ρ - r₁) + (ρ - r₂) > r₁ + r₂`.
            have hge : ρ ≤ dist w p := by simpa [Metric.mem_ball, not_lt] using hw_ball
            have h1 : dist w p ≤ dist w x₁.1 + dist x₁.1 p := dist_triangle w x₁.1 p
            have h2 : dist w p ≤ dist w x₂.1 + dist x₂.1 p := dist_triangle w x₂.1 p
            rw [dist_comm w x₁.1, hx₁_rad] at h1
            rw [hx₂_rad] at h2
            have hle := euclideanConeDistFormula_mono r₁.2.1.le r₂.2.1.le
              (le_trans dist_nonneg (dist_le_crossDist P_Λ ω₁ ω₂))
              (le_max_left (crossDist P_Λ ω₁ ω₂) Real.pi)
            have hmax : euclideanConeDistFormula r₁.1 r₂.1 (max (crossDist P_Λ ω₁ ω₂) Real.pi) = r₁.1 + r₂.1 := by
              unfold euclideanConeDistFormula
              rw [min_eq_right (le_max_right _ _), Real.cos_pi,
                show r₁.1 ^ 2 + r₂.1 ^ 2 - 2 * r₁.1 * r₂.1 * -1 = (r₁.1 + r₂.1) ^ 2 by ring,
                Real.sqrt_sq (add_nonneg r₁.2.1.le r₂.2.1.le)]
            linarith [r₁.2.2, r₂.2.2]

/-- **Spherical Cone Chart Lifting:** `liftConeEquiv` is an exact isometry with `sphericalConeDist`. -/
theorem liftConeEquiv_isom_spherical {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (P : BoundaryPair X) (P_Λ : BoundaryPair Λ)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 2)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = sphericalConeDist (e a) (e b))
    (he_B : ∀ a : Metric.ball p ρ,
      a.1 ∈ P.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) ρ) (ω : Λ), e a = some (r, ω) ∧ ω ∈ P_Λ.B) :
    have he_rad : ∀ a : Metric.ball p ρ, dist a.1 p = match e a with | none => 0 | some (r, _) => r.1 := by
      intro a; have h := he_isom a ⟨p, Metric.mem_ball_self hρ⟩; rw [he_apex] at h
      cases h' : e a <;> simpa [h', sphericalConeDist] using h
    let E := liftConeEquiv P P_Λ hp hρ e he_apex he_rad he_B
    ∀ a b : Metric.ball (inl p : HeronDouble P) (ρ / 2),
      dist a.1 b.1 = sphericalConeDist (E a) (E b) := by
  intro he_rad E a b
  rw [← E.symm_apply_apply a, ← E.symm_apply_apply b]
  generalize E a = ca
  generalize E b = cb
  rw [E.apply_symm_apply, E.apply_symm_apply]
  cases ca with
  | none =>
    cases cb with
    | none => simp [sphericalConeDist]
    | some rζ =>
      rcases rζ with ⟨r, ζ⟩
      refine Quotient.inductionOn ζ fun ⟨ω, s⟩ => ?_
      change dist (inl p : HeronDouble P) (mk (e.symm (some (⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩, ω))).1 s) = r.1
      rw [dist_comm, dist_mk_inl_of_mem P hp]
      have hr := he_rad (e.symm (some (⟨r.1, r.2.1, lt_trans r.2.2 (half_lt_self hρ)⟩, ω)))
      rw [e.apply_symm_apply] at hr; exact hr
  | some rζ₁ =>
    rcases rζ₁ with ⟨r₁, ζ₁⟩
    cases cb with
    | none =>
      refine Quotient.inductionOn ζ₁ fun ⟨ω₁, s₁⟩ => ?_
      change dist (mk (e.symm (some (⟨r₁.1, r₁.2.1, lt_trans r₁.2.2 (half_lt_self hρ)⟩, ω₁))).1 s₁) (inl p : HeronDouble P) = r₁.1
      rw [dist_mk_inl_of_mem P hp]
      have hr := he_rad (e.symm (some (⟨r₁.1, r₁.2.1, lt_trans r₁.2.2 (half_lt_self hρ)⟩, ω₁)))
      rw [e.apply_symm_apply] at hr; exact hr
    | some rζ₂ =>
      rcases rζ₂ with ⟨r₂, ζ₂⟩
      refine Quotient.inductionOn₂ ζ₁ ζ₂ fun ⟨ω₁, s₁⟩ ⟨ω₂, s₂⟩ => ?_
      let r₁' : Set.Ioo (0 : ℝ) ρ := ⟨r₁.1, r₁.2.1, lt_trans r₁.2.2 (half_lt_self hρ)⟩
      let r₂' : Set.Ioo (0 : ℝ) ρ := ⟨r₂.1, r₂.2.1, lt_trans r₂.2.2 (half_lt_self hρ)⟩
      let x₁ := e.symm (some (r₁', ω₁))
      let x₂ := e.symm (some (r₂', ω₂))
      have hr₁lt : r₁.1 < Real.pi / 2 := lt_trans (lt_trans r₁.2.2 (half_lt_self hρ)) hρ_lt
      have hr₂lt : r₂.1 < Real.pi / 2 := lt_trans (lt_trans r₂.2.2 (half_lt_self hρ)) hρ_lt
      change dist (mk x₁.1 s₁ : HeronDouble P) (mk x₂.1 s₂) =
        sphericalConeDistFormula r₁.1 r₂.1 (dist (mk ω₁ s₁ : HeronDouble P_Λ) (mk ω₂ s₂))
      by_cases hs : s₁ = s₂
      · subst hs
        rw [dist_mk_same, dist_mk_same]
        have h := he_isom x₁ x₂
        simpa [x₁, x₂, r₁', r₂', sphericalConeDist] using h
      · rw [show dist (mk x₁.1 s₁ : HeronDouble P) (mk x₂.1 s₂) = crossDist P x₁.1 x₂.1 from
              hdist_mk_opp x₁.1 x₂.1 hs,
            show dist (mk ω₁ s₁ : HeronDouble P_Λ) (mk ω₂ s₂) = crossDist P_Λ ω₁ ω₂ from
              hdist_mk_opp ω₁ ω₂ hs]
        have hx₁_rad : dist x₁.1 p = r₁.1 := by simpa [x₁, r₁'] using he_rad x₁
        have hx₂_rad : dist x₂.1 p = r₂.1 := by simpa [x₂, r₂'] using he_rad x₂
        have hmax_s : sphericalConeDistFormula r₁.1 r₂.1 (max (crossDist P_Λ ω₁ ω₂) Real.pi) = r₁.1 + r₂.1 := by
          unfold sphericalConeDistFormula
          rw [min_eq_right (le_max_right _ _), Real.cos_pi, mul_neg_one, ← sub_eq_add_neg,
            ← Real.cos_add, Real.arccos_cos (add_nonneg r₁.2.1.le r₂.2.1.le) (by linarith)]
        apply le_antisymm
        · obtain ⟨η, hηB, hηeq⟩ := crossDist_attained P_Λ ω₁ ω₂
          rw [hηeq]
          obtain ⟨t, ht_mem, hteq⟩ :=
            (spherical_cone_unfolding_all r₁.2.1 hr₁lt r₂.2.1 hr₂lt
              (dist_nonneg (x := ω₁) (y := η)) (dist_nonneg (x := η) (y := ω₂))).2
          rw [← hteq]
          rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
          · have h1 : sphericalConeDistFormula r₁.1 0 (dist ω₁ η) = r₁.1 := by
              simp [sphericalConeDistFormula, Real.arccos_cos r₁.2.1.le (hr₁lt.le.trans (half_le_self Real.pi_pos.le))]
            have h2 : sphericalConeDistFormula r₂.1 0 (dist η ω₂) = r₂.1 := by
              simp [sphericalConeDistFormula, Real.arccos_cos r₂.2.1.le (hr₂lt.le.trans (half_le_self Real.pi_pos.le))]
            rw [h1, h2, ← hx₁_rad, ← hx₂_rad, dist_comm x₂.1 p]
            exact crossDist_le P hp
          · have ht_lt : t < ρ := lt_of_le_of_lt ht_mem.2 (max_lt (lt_trans r₁.2.2 (half_lt_self hρ))
              (lt_trans r₂.2.2 (half_lt_self hρ)))
            let t' : Set.Ioo (0 : ℝ) ρ := ⟨t, ht_pos, ht_lt⟩
            let w := e.symm (some (t', η))
            have hwB : w.1 ∈ P.B := (he_B w).mpr (Or.inr ⟨t', η, e.apply_symm_apply _, hηB⟩)
            have hxw1 : dist x₁.1 w.1 = sphericalConeDistFormula r₁.1 t (dist ω₁ η) := by
              have h := he_isom x₁ w; simpa [x₁, w, r₁', t', sphericalConeDist] using h
            have hxw2 : dist w.1 x₂.1 = sphericalConeDistFormula r₂.1 t (dist η ω₂) := by
              rw [dist_comm w.1 x₂.1]
              have h := he_isom x₂ w
              simpa [x₂, w, r₂', t', sphericalConeDist, dist_comm ω₂ η] using h
            rw [← hxw1, ← hxw2]
            exact crossDist_le P hwB
        · obtain ⟨w, hwB, hweq⟩ := crossDist_attained P x₁.1 x₂.1
          rw [hweq]
          by_cases hw_ball : w ∈ Metric.ball p ρ
          · rcases (he_B ⟨w, hw_ball⟩).mp hwB with hnone | ⟨t', η, hsome, hηB⟩
            · have hwp : w = p := congrArg Subtype.val (e.injective (hnone.trans he_apex.symm))
              rw [hwp, hx₁_rad, dist_comm p x₂.1, hx₂_rad]
              have hle := sphericalConeDistFormula_mono r₁.2.1.le hr₁lt.le r₂.2.1.le hr₂lt.le
                (le_trans dist_nonneg (dist_le_crossDist P_Λ ω₁ ω₂))
                (le_max_left (crossDist P_Λ ω₁ ω₂) Real.pi)
              linarith
            · have hxw1 : dist x₁.1 w = sphericalConeDistFormula r₁.1 t'.1 (dist ω₁ η) := by
                have h := he_isom x₁ ⟨w, hw_ball⟩
                simpa [x₁, r₁', hsome, sphericalConeDist] using h
              have hxw2 : dist w x₂.1 = sphericalConeDistFormula r₂.1 t'.1 (dist η ω₂) := by
                rw [dist_comm w x₂.1]
                have h := he_isom x₂ ⟨w, hw_ball⟩
                simpa [x₂, r₂', hsome, sphericalConeDist, dist_comm ω₂ η] using h
              rw [hxw1, hxw2]
              have hcd_le : crossDist P_Λ ω₁ ω₂ ≤ dist ω₁ η + dist η ω₂ := crossDist_le P_Λ hηB
              calc sphericalConeDistFormula r₁.1 r₂.1 (crossDist P_Λ ω₁ ω₂)
                  ≤ sphericalConeDistFormula r₁.1 r₂.1 (dist ω₁ η + dist η ω₂) :=
                    sphericalConeDistFormula_mono r₁.2.1.le hr₁lt.le r₂.2.1.le hr₂lt.le
                      (le_trans dist_nonneg (dist_le_crossDist P_Λ ω₁ ω₂)) hcd_le
                _ ≤ sphericalConeDistFormula r₁.1 t'.1 (dist ω₁ η) +
                    sphericalConeDistFormula r₂.1 t'.1 (dist η ω₂) :=
                    (spherical_cone_unfolding_all r₁.2.1 hr₁lt r₂.2.1 hr₂lt dist_nonneg dist_nonneg).1
                      t'.1 t'.2.1.le (lt_trans t'.2.2 hρ_lt).le
          · have hge : ρ ≤ dist w p := by simpa [Metric.mem_ball, not_lt] using hw_ball
            have h1 : dist w p ≤ dist w x₁.1 + dist x₁.1 p := dist_triangle w x₁.1 p
            have h2 : dist w p ≤ dist w x₂.1 + dist x₂.1 p := dist_triangle w x₂.1 p
            rw [dist_comm w x₁.1, hx₁_rad] at h1
            rw [hx₂_rad] at h2
            have hle := sphericalConeDistFormula_mono r₁.2.1.le hr₁lt.le r₂.2.1.le hr₂lt.le
              (le_trans dist_nonneg (dist_le_crossDist P_Λ ω₁ ω₂))
              (le_max_left (crossDist P_Λ ω₁ ω₂) Real.pi)
            linarith [r₁.2.2, r₂.2.2]

/-- **Euclidean Half-Ball Doubling Theorem:**
    If `p ∈ P.B` has a ball `B_X(p, ρ)` isometric to the Euclidean half-ball
    `{ y ∈ B(x₀, ρ) | ⟪n, y⟫ ≤ h }` (with `P.B` corresponding to `{⟪n, y⟫ = h}`),
    then `B_{HeronDouble P}(inl p, ρ / 2)` is globally isometric to `Metric.ball x₀ (ρ / 2)`
    via `(y, false) ↦ y`, `(y, true) ↦ facetReflAffine n hn h y`. -/
theorem heronDouble_euclideanHalfBall {d : ℕ} (P : BoundaryPair X)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ)
    {x₀ n : EuclideanVec d} (hn : ‖n‖ = 1) {h : ℝ} (hx₀ : ⟪n, x₀⟫_ℝ = h)
    (e : Metric.ball p ρ ≃ { y : EuclideanVec d // y ∈ Metric.ball x₀ ρ ∧ ⟪n, y⟫_ℝ ≤ h })
    (he_center : (e ⟨p, Metric.mem_ball_self hρ⟩).1 = x₀)
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = dist (e a).1 (e b).1)
    (he_B : ∀ a : Metric.ball p ρ, a.1 ∈ P.B ↔ ⟪n, (e a).1⟫_ℝ = h) :
    ∃ φ : Metric.ball (inl p : HeronDouble P) (ρ / 2) ≃ Metric.ball x₀ (ρ / 2),
      (∀ (a : Metric.ball p (ρ / 2)),
        (φ ⟨inl a.1, by rw [Metric.mem_ball, dist_inl_inl]; exact Metric.mem_ball.mp a.2⟩).1 =
          (e ⟨a.1, Metric.ball_subset_ball (half_le_self hρ.le) a.2⟩).1) ∧
      (∀ (a : Metric.ball p (ρ / 2)),
        (φ ⟨inr a.1, by
            rw [Metric.mem_ball, dist_inr_inl, crossDist_eq_dist_of_mem_right P a.1 hp]
            exact Metric.mem_ball.mp a.2⟩).1 =
          facetReflAffine n hn h (e ⟨a.1, Metric.ball_subset_ball (half_le_self hρ.le) a.2⟩).1) ∧
      (∀ z₁ z₂ : Metric.ball (inl p : HeronDouble P) (ρ / 2),
        dist z₁.1 z₂.1 = dist (φ z₁).1 (φ z₂).1) := by
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hrefl_x₀ : facetReflAffine n hn h x₀ = x₀ := by
    simp [facetReflAffine, reflOrth_apply, hx₀]
  have hrefl_invol : ∀ y : EuclideanVec d, facetReflAffine n hn h (facetReflAffine n hn h y) = y := by
    intro y
    simp only [facetReflAffine, reflOrth_apply, inner_add_right, inner_sub_right, inner_smul_right, hnn]
    module
  have hrefl_inner : ∀ y : EuclideanVec d, ⟪n, facetReflAffine n hn h y⟫_ℝ = 2 * h - ⟪n, y⟫_ℝ := by
    intro y
    simp only [facetReflAffine, reflOrth_apply, inner_add_right, inner_sub_right, inner_smul_right, hnn]
    ring
  have hrefl_isom : Isometry (facetReflAffine n hn h) :=
    (isometry_add_right ((2 * h) • n)).comp (isometry_orthApply (reflOrth n hn))
  have hrefl_on_H : ∀ y : EuclideanVec d, ⟪n, y⟫_ℝ = h → facetReflAffine n hn h y = y := by
    intro y hy; simp [facetReflAffine, reflOrth_apply, hy]
  -- Heron reflection principle on `B(x₀, ρ)`:
  have hheron : ∀ (a₁ a₂ : Metric.ball p (ρ / 2)),
      crossDist P a₁.1 a₂.1 =
        dist (e ⟨a₁.1, Metric.ball_subset_ball (half_le_self hρ.le) a₁.2⟩).1
          (facetReflAffine n hn h (e ⟨a₂.1, Metric.ball_subset_ball (half_le_self hρ.le) a₂.2⟩).1) := by
    intro a₁ a₂
    let b₁ : Metric.ball p ρ := ⟨a₁.1, Metric.ball_subset_ball (half_le_self hρ.le) a₁.2⟩
    let b₂ : Metric.ball p ρ := ⟨a₂.1, Metric.ball_subset_ball (half_le_self hρ.le) a₂.2⟩
    set y₁ := (e b₁).1
    set y₂ := (e b₂).1
    set y₂' := facetReflAffine n hn h y₂
    have hy₁_dist : dist y₁ x₀ < ρ / 2 := by
      have h1 := he_isom b₁ ⟨p, Metric.mem_ball_self hρ⟩
      rw [he_center] at h1; rw [← h1]; exact Metric.mem_ball.mp a₁.2
    have hy₂_dist : dist y₂ x₀ < ρ / 2 := by
      have h2 := he_isom b₂ ⟨p, Metric.mem_ball_self hρ⟩
      rw [he_center] at h2; rw [← h2]; exact Metric.mem_ball.mp a₂.2
    have hy₂'_dist : dist y₂' x₀ < ρ / 2 := by
      rw [← hrefl_x₀, hrefl_isom.dist_eq]; exact hy₂_dist
    have hy₁_le : ⟪n, y₁⟫_ℝ ≤ h := (e b₁).2.2
    have hy₂_le : ⟪n, y₂⟫_ℝ ≤ h := (e b₂).2.2
    have hy₂'_ge : h ≤ ⟪n, y₂'⟫_ℝ := by rw [hrefl_inner]; linarith
    apply le_antisymm
    · -- Upper bound: intersect segment `[y₁, y₂']` with `{⟪n, w⟫ = h}`.
      set d1 := h - ⟪n, y₁⟫_ℝ
      set d2 := ⟪n, y₂'⟫_ℝ - h
      have hd1 : 0 ≤ d1 := by linarith
      have hd2 : 0 ≤ d2 := by linarith
      by_cases hsum : d1 + d2 = 0
      · have hd10 : ⟪n, y₁⟫_ℝ = h := by linarith
        have ha₁B : a₁.1 ∈ P.B := (he_B b₁).mpr hd10
        have hy₂_eq : y₂' = y₂ := by
          have hd20 : ⟪n, y₂'⟫_ℝ = h := by linarith
          have : ⟪n, y₂⟫_ℝ = h := by rw [hrefl_inner] at hd20; linarith
          exact hrefl_on_H y₂ this
        rw [crossDist_eq_dist_of_mem_left P ha₁B, show y₂' = y₂ from hy₂_eq]
        exact (he_isom b₁ b₂).le
      · have hden : 0 < d1 + d2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
        set s : ℝ := d1 / (d1 + d2)
        have hs0 : 0 ≤ s := div_nonneg hd1 hden.le
        have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
        let w₀ : EuclideanVec d := (1 - s) • y₁ + s • y₂'
        have hw₀_H : ⟪n, w₀⟫_ℝ = h := by
          simp only [w₀, inner_add_right, inner_smul_right]
          have hne : h - ⟪n, y₁⟫_ℝ + (⟪n, y₂'⟫_ℝ - h) ≠ 0 := hden.ne'
          dsimp only [s, d1, d2]; field_simp [hne]; ring
        have hw₀_ball : w₀ ∈ Metric.ball x₀ ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : w₀ - x₀ = (1 - s) • (y₁ - x₀) + s • (y₂' - x₀) := by simp only [w₀]; module
          rw [hsub]
          calc ‖(1 - s) • (y₁ - x₀) + s • (y₂' - x₀)‖
              ≤ ‖(1 - s) • (y₁ - x₀)‖ + ‖s • (y₂' - x₀)‖ := norm_add_le _ _
            _ = (1 - s) * dist y₁ x₀ + s * dist y₂' x₀ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0,
                  ← dist_eq_norm, ← dist_eq_norm]
            _ < (1 - s) * (ρ / 2) + s * (ρ / 2) := by
                rcases eq_or_lt_of_le hs0 with hs0' | hs0'
                · rw [← hs0']; linarith
                · rcases eq_or_lt_of_le hs1 with hs1' | hs1'
                  · rw [hs1']; linarith
                  · nlinarith
            _ = ρ / 2 := by ring
            _ < ρ := half_lt_self hρ
        let z := e.symm ⟨w₀, hw₀_ball, hw₀_H.le⟩
        have hzB : z.1 ∈ P.B := by rw [he_B z]; simp [z, hw₀_H]
        have h1 : dist a₁.1 z.1 = dist y₁ w₀ := by
          have := he_isom b₁ z; simpa [b₁, z, y₁] using this
        have h2 : dist z.1 a₂.1 = dist w₀ y₂' := by
          have := he_isom z b₂
          have h2' : dist w₀ y₂ = dist w₀ y₂' := by
            rw [← hrefl_on_H w₀ hw₀_H, hrefl_isom.dist_eq, hrefl_on_H w₀ hw₀_H]
          simpa [b₂, z, y₂, h2'] using this
        have hcol : dist y₁ w₀ + dist w₀ y₂' = dist y₁ y₂' := by
          simp only [dist_eq_norm, w₀]
          have hA : y₁ - ((1 - s) • y₁ + s • y₂') = s • (y₁ - y₂') := by module
          have hB : ((1 - s) • y₁ + s • y₂') - y₂' = (1 - s) • (y₁ - y₂') := by module
          rw [hA, hB, norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by linarith)]
          ring
        calc crossDist P a₁.1 a₂.1 ≤ dist a₁.1 z.1 + dist z.1 a₂.1 := crossDist_le P hzB
          _ = dist y₁ w₀ + dist w₀ y₂' := by rw [h1, h2]
          _ = dist y₁ y₂' := hcol
    · -- Lower bound: attain `crossDist P a₁.1 a₂.1 = dist a₁.1 w + dist w a₂.1`.
      obtain ⟨w, hwB, hweq⟩ := crossDist_attained P a₁.1 a₂.1
      rw [hweq]
      by_cases hw_ball : w ∈ Metric.ball p ρ
      · have hwH : ⟪n, (e ⟨w, hw_ball⟩).1⟫_ℝ = h := (he_B ⟨w, hw_ball⟩).mp hwB
        have h1 : dist a₁.1 w = dist y₁ (e ⟨w, hw_ball⟩).1 := he_isom b₁ ⟨w, hw_ball⟩
        have h2 : dist w a₂.1 = dist (e ⟨w, hw_ball⟩).1 y₂' := by
          rw [he_isom ⟨w, hw_ball⟩ b₂, ← hrefl_on_H _ hwH, hrefl_isom.dist_eq, hrefl_on_H _ hwH]
        rw [h1, h2]
        exact dist_triangle y₁ _ y₂'
      · have hge : ρ ≤ dist w p := by simpa [Metric.mem_ball, not_lt] using hw_ball
        have h1 : dist w p ≤ dist w a₁.1 + dist a₁.1 p := dist_triangle w a₁.1 p
        have h2 : dist w p ≤ dist w a₂.1 + dist a₂.1 p := dist_triangle w a₂.1 p
        rw [dist_comm w a₁.1] at h1
        have htri : dist y₁ y₂' ≤ dist y₁ x₀ + dist x₀ y₂' := dist_triangle y₁ x₀ y₂'
        rw [dist_comm x₀ y₂'] at htri
        have ha₁p : dist a₁.1 p < ρ / 2 := Metric.mem_ball.mp a₁.2
        have ha₂p : dist a₂.1 p < ρ / 2 := Metric.mem_ball.mp a₂.2
        linarith
  -- Construct the bijection `φ : Metric.ball (inl p) (ρ / 2) ≃ Metric.ball x₀ (ρ / 2)`.
  let toRaw : X × Bool → EuclideanVec d := fun q =>
    if hlt : dist q.1 p < ρ then
      if q.2 then facetReflAffine n hn h (e ⟨q.1, Metric.mem_ball.mpr hlt⟩).1
      else (e ⟨q.1, Metric.mem_ball.mpr hlt⟩).1
    else x₀
  have htoRaw_congr : ∀ q₁ q₂ : X × Bool, heronRel P q₁ q₂ → toRaw q₁ = toRaw q₂ := by
    rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨hx, hrel⟩
    subst hx
    simp only [toRaw]
    split_ifs with hlt hb₁ hb₂
    · rfl
    · rcases hrel with hb | hxB
      · cases hb; contradiction
      · exact hrefl_on_H _ ((he_B ⟨x₁, Metric.mem_ball.mpr hlt⟩).mp hxB)
    · rcases hrel with hb | hxB
      · cases hb; contradiction
      · exact (hrefl_on_H _ ((he_B ⟨x₁, Metric.mem_ball.mpr hlt⟩).mp hxB)).symm
    · rfl
    · rfl
  let φ0 : HeronDouble P → EuclideanVec d := Quotient.lift toRaw htoRaw_congr
  have hrefl_dist_x₀ : ∀ y : EuclideanVec d, dist (facetReflAffine n hn h y) x₀ = dist y x₀ := fun y => by
    conv_lhs => rw [← hrefl_x₀]
    exact hrefl_isom.dist_eq y x₀
  have hφ0_ball : ∀ z : Metric.ball (inl p : HeronDouble P) (ρ / 2), φ0 z.1 ∈ Metric.ball x₀ (ρ / 2) := by
    rintro ⟨z, hz⟩
    refine Quotient.inductionOn z (fun ⟨x, b⟩ hz => ?_) hz
    have hxlt : dist x p < ρ / 2 := by
      have hmem : dist (mk x b : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz
      rwa [dist_mk_inl_of_mem P hp] at hmem
    have hxρ : dist x p < ρ := lt_trans hxlt (half_lt_self hρ)
    change toRaw (x, b) ∈ Metric.ball x₀ (ρ / 2)
    simp only [toRaw, hxρ, ↓reduceDIte]
    have hdist_ex : dist (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1 x₀ < ρ / 2 := by
      have h1 := he_isom ⟨x, Metric.mem_ball.mpr hxρ⟩ ⟨p, Metric.mem_ball_self hρ⟩
      rw [he_center] at h1; rw [← h1]; exact hxlt
    cases b
    · simpa [Metric.mem_ball] using hdist_ex
    · rw [if_pos rfl, Metric.mem_ball, hrefl_dist_x₀]; exact hdist_ex
  let invFun0 : Metric.ball x₀ (ρ / 2) → Metric.ball (inl p : HeronDouble P) (ρ / 2) := fun y =>
    if hy : ⟪n, y.1⟫_ℝ ≤ h then
      have hyρ : y.1 ∈ Metric.ball x₀ ρ := Metric.ball_subset_ball (half_le_self hρ.le) y.2
      let a := e.symm ⟨y.1, hyρ, hy⟩
      ⟨inl a.1, by
        rw [Metric.mem_ball, dist_inl_inl]
        have h1 := he_isom a ⟨p, Metric.mem_ball_self hρ⟩
        rw [he_center] at h1
        have ha_eq : (e a).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hyρ, hy⟩)
        rw [h1, ha_eq]; exact Metric.mem_ball.mp y.2⟩
    else
      have hy' : ⟪n, facetReflAffine n hn h y.1⟫_ℝ ≤ h := by rw [hrefl_inner]; linarith
      have hy'ρ : facetReflAffine n hn h y.1 ∈ Metric.ball x₀ ρ := by
        rw [Metric.mem_ball, hrefl_dist_x₀]
        exact lt_trans (Metric.mem_ball.mp y.2) (half_lt_self hρ)
      let a := e.symm ⟨facetReflAffine n hn h y.1, hy'ρ, hy'⟩
      ⟨inr a.1, by
        rw [Metric.mem_ball, dist_inr_inl, crossDist_eq_dist_of_mem_right P a.1 hp]
        have h1 := he_isom a ⟨p, Metric.mem_ball_self hρ⟩
        rw [he_center] at h1
        have ha_eq : (e a).1 = facetReflAffine n hn h y.1 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨facetReflAffine n hn h y.1, hy'ρ, hy'⟩)
        rw [h1, ha_eq, hrefl_dist_x₀]; exact Metric.mem_ball.mp y.2⟩
  refine ⟨{
    toFun := fun z => ⟨φ0 z.1, hφ0_ball z⟩
    invFun := invFun0
    left_inv := fun ⟨z, hz⟩ => by
      refine Quotient.inductionOn z (fun ⟨x, b⟩ hz => ?_) hz
      have hxlt : dist x p < ρ / 2 := by
        have hmem : dist (mk x b : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz
        rwa [dist_mk_inl_of_mem P hp] at hmem
      have hxρ : dist x p < ρ := lt_trans hxlt (half_lt_self hρ)
      apply Subtype.ext
      have hφ_eq : φ0 (mk x b) = toRaw (x, b) := rfl
      change (invFun0 ⟨φ0 (mk x b), hφ0_ball ⟨mk x b, hz⟩⟩).1 = mk x b
      dsimp only [invFun0]
      simp only [hφ_eq, toRaw, hxρ, ↓reduceDIte]
      cases b
      · have hle : ⟪n, (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1⟫_ℝ ≤ h := (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.2
        simp only [Bool.false_eq_true, ↓reduceIte, hle, ↓reduceDIte]
        have heq : (⟨(e ⟨x, Metric.mem_ball.mpr hxρ⟩).1,
            (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.1, hle⟩ :
            { y : EuclideanVec d // y ∈ Metric.ball x₀ ρ ∧ ⟪n, y⟫_ℝ ≤ h }) =
            e ⟨x, Metric.mem_ball.mpr hxρ⟩ := Subtype.ext rfl
        rw [heq, e.symm_apply_apply]; rfl
      · simp only [↓reduceIte]
        by_cases hle : ⟪n, facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1⟫_ℝ ≤ h
        · rw [dif_pos hle]
          have hge : h ≤ ⟪n, facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1⟫_ℝ := by
            rw [hrefl_inner]; linarith [(e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.2]
          have heqH : ⟪n, (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1⟫_ℝ = h := by
            rw [hrefl_inner] at hle hge; linarith
          have hxB : x ∈ P.B := (he_B ⟨x, Metric.mem_ball.mpr hxρ⟩).mpr heqH
          have hmem_ball : facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1 ∈ Metric.ball x₀ ρ := by
            rw [hrefl_on_H _ heqH]; exact (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.1
          have heq : (⟨facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1, hmem_ball, hle⟩ :
              { y : EuclideanVec d // y ∈ Metric.ball x₀ ρ ∧ ⟪n, y⟫_ℝ ≤ h }) =
              e ⟨x, Metric.mem_ball.mpr hxρ⟩ := Subtype.ext (hrefl_on_H _ heqH)
          dsimp only
          rw [heq, e.symm_apply_apply]
          exact inl_eq_inr_of_mem hxB
        · rw [dif_neg hle]
          have hmem_b : facetReflAffine n hn h (facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1) ∈
              Metric.ball x₀ ρ := by rw [hrefl_invol]; exact (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.1
          have hmem_l : ⟪n, facetReflAffine n hn h (facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1)⟫_ℝ ≤ h := by
            rw [hrefl_invol]; exact (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.2
          have heq : (⟨facetReflAffine n hn h (facetReflAffine n hn h (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1), hmem_b, hmem_l⟩ :
              { y : EuclideanVec d // y ∈ Metric.ball x₀ ρ ∧ ⟪n, y⟫_ℝ ≤ h }) =
              e ⟨x, Metric.mem_ball.mpr hxρ⟩ := Subtype.ext (hrefl_invol _)
          dsimp only
          rw [heq, e.symm_apply_apply]; rfl
    right_inv := fun y => by
      apply Subtype.ext
      dsimp only [invFun0, φ0]
      split_ifs with hy
      · have hlt : dist (e.symm ⟨y.1, Metric.ball_subset_ball (half_le_self hρ.le) y.2, hy⟩).1 p < ρ :=
          Metric.mem_ball.mp (e.symm ⟨y.1, Metric.ball_subset_ball (half_le_self hρ.le) y.2, hy⟩).2
        change toRaw (_, false) = y.1
        simp only [toRaw, hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        have hsub : (⟨(e.symm ⟨y.1, Metric.ball_subset_ball (half_le_self hρ.le) y.2, hy⟩).1,
            Metric.mem_ball.mpr hlt⟩ : Metric.ball p ρ) =
            e.symm ⟨y.1, Metric.ball_subset_ball (half_le_self hρ.le) y.2, hy⟩ := Subtype.ext rfl
        rw [hsub, e.apply_symm_apply]
      · have hy' : ⟪n, facetReflAffine n hn h y.1⟫_ℝ ≤ h := by rw [hrefl_inner]; linarith
        have hy'ρ : facetReflAffine n hn h y.1 ∈ Metric.ball x₀ ρ := by
          rw [Metric.mem_ball, hrefl_dist_x₀]
          exact lt_trans (Metric.mem_ball.mp y.2) (half_lt_self hρ)
        have hlt : dist (e.symm ⟨facetReflAffine n hn h y.1, hy'ρ, hy'⟩).1 p < ρ :=
          Metric.mem_ball.mp (e.symm ⟨facetReflAffine n hn h y.1, hy'ρ, hy'⟩).2
        change toRaw (_, true) = y.1
        simp only [toRaw, hlt, ↓reduceDIte, ↓reduceIte]
        have hsub : (⟨(e.symm ⟨facetReflAffine n hn h y.1, hy'ρ, hy'⟩).1,
            Metric.mem_ball.mpr hlt⟩ : Metric.ball p ρ) =
            e.symm ⟨facetReflAffine n hn h y.1, hy'ρ, hy'⟩ := Subtype.ext rfl
        rw [hsub, e.apply_symm_apply, hrefl_invol]
  }, ?_, ?_, ?_⟩
  · intro a
    have hlt : dist a.1 p < ρ := lt_trans (Metric.mem_ball.mp a.2) (half_lt_self hρ)
    change toRaw (a.1, false) = _
    simp only [toRaw, hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · intro a
    have hlt : dist a.1 p < ρ := lt_trans (Metric.mem_ball.mp a.2) (half_lt_self hρ)
    change toRaw (a.1, true) = _
    simp only [toRaw, hlt, ↓reduceDIte, ↓reduceIte]
  · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    refine Quotient.inductionOn₂ z₁ z₂ (fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ hz₁ hz₂ => ?_) hz₁ hz₂
    have hx₁ : dist x₁ p < ρ / 2 := by
      have hmem : dist (mk x₁ b₁ : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz₁
      rwa [dist_mk_inl_of_mem P hp] at hmem
    have hx₂ : dist x₂ p < ρ / 2 := by
      have hmem : dist (mk x₂ b₂ : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz₂
      rwa [dist_mk_inl_of_mem P hp] at hmem
    have hx₁ρ : dist x₁ p < ρ := lt_trans hx₁ (half_lt_self hρ)
    have hx₂ρ : dist x₂ p < ρ := lt_trans hx₂ (half_lt_self hρ)
    change dist (mk x₁ b₁ : HeronDouble P) (mk x₂ b₂) = dist (toRaw (x₁, b₁)) (toRaw (x₂, b₂))
    simp only [toRaw, hx₁ρ, hx₂ρ, ↓reduceDIte]
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_mk_same]
      exact he_isom ⟨x₁, Metric.mem_ball.mpr hx₁ρ⟩ ⟨x₂, Metric.mem_ball.mpr hx₂ρ⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show dist (mk x₁ false : HeronDouble P) (mk x₂ true) = crossDist P x₁ x₂ from dist_inl_inr x₁ x₂]
      exact hheron ⟨x₁, Metric.mem_ball.mpr hx₁⟩ ⟨x₂, Metric.mem_ball.mpr hx₂⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show dist (mk x₁ true : HeronDouble P) (mk x₂ false) = crossDist P x₁ x₂ from dist_inr_inl x₁ x₂]
      rw [crossDist_comm, dist_comm]
      exact hheron ⟨x₂, Metric.mem_ball.mpr hx₂⟩ ⟨x₁, Metric.mem_ball.mpr hx₁⟩
    · simp only [↓reduceIte, dist_mk_same, hrefl_isom.dist_eq]
      exact he_isom ⟨x₁, Metric.mem_ball.mpr hx₁ρ⟩ ⟨x₂, Metric.mem_ball.mpr hx₂ρ⟩

/-- **Spherical Half-Ball Doubling Theorem:**
    If `p ∈ P.B` has a ball `B_X(p, ρ)` (`0 < ρ < π/2`) isometric to the spherical half-ball
    `{ u ∈ S^k | sphericalArcDist u x₀ < ρ ∧ ⟪n, u⟫ ≤ 0 }` (`‖n‖ = 1`, `⟪n, x₀⟫ = 0`, with
    `P.B` corresponding to `{⟪n, u⟫ = 0}`), then `B_{HeronDouble P}(inl p, ρ / 2)` is globally
    isometric to `{ u ∈ S^k | sphericalArcDist u x₀ < ρ / 2 }` via
    `(u, false) ↦ u`, `(u, true) ↦ orthSphereMap (reflOrth n hn) u`. -/
theorem heronDouble_sphericalHalfBall {k : ℕ} (P : BoundaryPair X)
    {p : X} (hp : p ∈ P.B) {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 2)
    {x₀ : Metric.sphere (0 : EuclideanVec (k + 1)) 1}
    {n : EuclideanVec (k + 1)} (hn : ‖n‖ = 1) (hx₀ : ⟪n, x₀.1⟫_ℝ = 0)
    (e : Metric.ball p ρ ≃ { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 //
        sphericalArcDist u x₀ < ρ ∧ ⟪n, u.1⟫_ℝ ≤ 0 })
    (he_center : (e ⟨p, Metric.mem_ball_self hρ⟩).1 = x₀)
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = sphericalArcDist (e a).1 (e b).1)
    (he_B : ∀ a : Metric.ball p ρ, a.1 ∈ P.B ↔ ⟪n, (e a).1.1⟫_ℝ = 0) :
    ∃ φ : Metric.ball (inl p : HeronDouble P) (ρ / 2) ≃
        { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u x₀ < ρ / 2 },
      φ ⟨inl p, Metric.mem_ball_self (half_pos hρ)⟩ =
        ⟨x₀, by rw [sphericalArcDist_self]; exact half_pos hρ⟩ ∧
      ∀ z₁ z₂ : Metric.ball (inl p : HeronDouble P) (ρ / 2),
        dist z₁.1 z₂.1 = sphericalArcDist (φ z₁).1 (φ z₂).1 := by
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  let R := reflOrth n hn
  have hR_x₀ : orthSphereMap R x₀ = x₀ := by
    apply Subtype.ext; simp [orthSphereMap, R, reflOrth_apply, hx₀]
  have hR_invol : ∀ u, orthSphereMap R (orthSphereMap R u) = u := by
    intro u; apply Subtype.ext
    change orthApply (R * R) u.1 = u.1
    rw [double_reflOrth_mul_self, orthApply_one]
  have hR_inner : ∀ u : Metric.sphere (0 : EuclideanVec (k + 1)) 1,
      ⟪n, (orthSphereMap R u).1⟫_ℝ = -⟪n, u.1⟫_ℝ := by
    intro u
    simp only [orthSphereMap, R, reflOrth_apply, inner_sub_right, inner_smul_right, hnn]; ring
  have hR_on_H : ∀ u : Metric.sphere (0 : EuclideanVec (k + 1)) 1,
      ⟪n, u.1⟫_ℝ = 0 → orthSphereMap R u = u := by
    intro u hu; apply Subtype.ext; simp [orthSphereMap, R, reflOrth_apply, hu]
  have hheron : ∀ (a₁ a₂ : Metric.ball p (ρ / 2)),
      crossDist P a₁.1 a₂.1 =
        sphericalArcDist (e ⟨a₁.1, Metric.ball_subset_ball (half_le_self hρ.le) a₁.2⟩).1
          (orthSphereMap R (e ⟨a₂.1, Metric.ball_subset_ball (half_le_self hρ.le) a₂.2⟩).1) := by
    intro a₁ a₂
    let b₁ : Metric.ball p ρ := ⟨a₁.1, Metric.ball_subset_ball (half_le_self hρ.le) a₁.2⟩
    let b₂ : Metric.ball p ρ := ⟨a₂.1, Metric.ball_subset_ball (half_le_self hρ.le) a₂.2⟩
    set u₁ := (e b₁).1
    set u₂ := (e b₂).1
    set u₂' := orthSphereMap R u₂
    have hu₁_dist : sphericalArcDist u₁ x₀ < ρ / 2 := by
      have h1 := he_isom b₁ ⟨p, Metric.mem_ball_self hρ⟩
      rw [he_center] at h1; rw [← h1]; exact Metric.mem_ball.mp a₁.2
    have hu₂_dist : sphericalArcDist u₂ x₀ < ρ / 2 := by
      have h2 := he_isom b₂ ⟨p, Metric.mem_ball_self hρ⟩
      rw [he_center] at h2; rw [← h2]; exact Metric.mem_ball.mp a₂.2
    have hu₂'_dist : sphericalArcDist u₂' x₀ < ρ / 2 := by
      rw [← hR_x₀, hd_sphericalArcDist_orthApply]; exact hu₂_dist
    have hu₁_le : ⟪n, u₁.1⟫_ℝ ≤ 0 := (e b₁).2.2
    have hu₂'_ge : 0 ≤ ⟪n, u₂'.1⟫_ℝ := by rw [hR_inner]; linarith [(e b₂).2.2]
    apply le_antisymm
    · set d1 := -⟪n, u₁.1⟫_ℝ
      set d2 := ⟪n, u₂'.1⟫_ℝ
      have hd1 : 0 ≤ d1 := by linarith
      have hd2 : 0 ≤ d2 := hu₂'_ge
      by_cases hsum : d1 + d2 = 0
      · have hd10 : ⟪n, u₁.1⟫_ℝ = 0 := by linarith
        have ha₁B : a₁.1 ∈ P.B := (he_B b₁).mpr hd10
        have hu₂_eq : u₂' = u₂ := by
          have hd20 : ⟪n, u₂'.1⟫_ℝ = 0 := by linarith
          have : ⟪n, u₂.1⟫_ℝ = 0 := by rw [hR_inner] at hd20; linarith
          exact hR_on_H u₂ this
        rw [crossDist_eq_dist_of_mem_left P ha₁B, show u₂' = u₂ from hu₂_eq]
        exact (he_isom b₁ b₂).le
      · have hden : 0 < d1 + d2 := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
        set s : ℝ := d1 / (d1 + d2)
        have hs0 : 0 ≤ s := div_nonneg hd1 hden.le
        have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
        set Z : EuclideanVec (k + 1) := (1 - s) • u₁.1 + s • u₂'.1
        have hcos_gt : Real.cos (ρ / 2) < ⟪x₀.1, u₁.1⟫_ℝ ∧ Real.cos (ρ / 2) < ⟪x₀.1, u₂'.1⟫_ℝ := by
          constructor
          · rw [real_inner_comm, ← Real.cos_arccos (hd_inner_mem_Icc_of_sphere u₁ x₀).1 (hd_inner_mem_Icc_of_sphere u₁ x₀).2]
            exact Real.strictAntiOn_cos ⟨hd_sphericalArcDist_nonneg _ _, (lt_trans hu₁_dist (lt_trans (half_lt_self hρ) hρ_lt)).le.trans (half_le_self Real.pi_pos.le)⟩
              ⟨(half_pos hρ).le, (lt_trans (half_lt_self hρ) hρ_lt).le.trans (half_le_self Real.pi_pos.le)⟩ hu₁_dist
          · rw [real_inner_comm, ← Real.cos_arccos (hd_inner_mem_Icc_of_sphere u₂' x₀).1 (hd_inner_mem_Icc_of_sphere u₂' x₀).2]
            exact Real.strictAntiOn_cos ⟨hd_sphericalArcDist_nonneg _ _, (lt_trans hu₂'_dist (lt_trans (half_lt_self hρ) hρ_lt)).le.trans (half_le_self Real.pi_pos.le)⟩
              ⟨(half_pos hρ).le, (lt_trans (half_lt_self hρ) hρ_lt).le.trans (half_le_self Real.pi_pos.le)⟩ hu₂'_dist
        have hcos_pos : 0 < Real.cos (ρ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_trans (half_lt_self hρ) hρ_lt⟩
        have hZ_inner_x₀ : Real.cos (ρ / 2) < ⟪x₀.1, Z⟫_ℝ := by
          simp only [Z, inner_add_right, inner_smul_right]
          rcases eq_or_lt_of_le hs0 with hs0' | hs0'
          · rw [← hs0']; linarith [hcos_gt.1]
          · rcases eq_or_lt_of_le hs1 with hs1' | hs1'
            · rw [hs1']; linarith [hcos_gt.2]
            · nlinarith [hcos_gt.1, hcos_gt.2]
        have hZ_ne : Z ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at hZ_inner_x₀; linarith
        have hZ_norm_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ_ne
        have hZ_norm_le : ‖Z‖ ≤ 1 := by
          calc ‖Z‖ ≤ ‖(1 - s) • u₁.1‖ + ‖s • u₂'.1‖ := norm_add_le _ _
            _ = (1 - s) * 1 + s * 1 := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0,
                  mem_sphere_zero_iff_norm.mp u₁.2, mem_sphere_zero_iff_norm.mp u₂'.2]
            _ = 1 := by ring
        let w₀ : Metric.sphere (0 : EuclideanVec (k + 1)) 1 :=
          ⟨‖Z‖⁻¹ • Z, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ_norm_pos.le), inv_mul_cancel₀ hZ_norm_pos.ne']⟩
        have hw₀_H : ⟪n, w₀.1⟫_ℝ = 0 := by
          simp only [w₀, Z, inner_smul_right, inner_add_right]
          have hne : -⟪n, u₁.1⟫_ℝ + ⟪n, u₂'.1⟫_ℝ ≠ 0 := hden.ne'
          have : (1 - s) * ⟪n, u₁.1⟫_ℝ + s * ⟪n, u₂'.1⟫_ℝ = 0 := by
            dsimp only [s, d1, d2]; field_simp [hne]; ring
          rw [this, mul_zero]
        have hw₀_ball : sphericalArcDist w₀ x₀ < ρ := by
          have hcos_w : Real.cos (ρ / 2) < ⟪w₀.1, x₀.1⟫_ℝ := by
            rw [real_inner_comm]
            change Real.cos (ρ / 2) < ⟪x₀.1, ‖Z‖⁻¹ • Z⟫_ℝ
            rw [inner_smul_right]
            calc Real.cos (ρ / 2) < ⟪x₀.1, Z⟫_ℝ := hZ_inner_x₀
              _ = 1 * ⟪x₀.1, Z⟫_ℝ := (one_mul _).symm
              _ ≤ ‖Z‖⁻¹ * ⟪x₀.1, Z⟫_ℝ :=
                  mul_le_mul_of_nonneg_right ((one_le_inv₀ hZ_norm_pos).mpr hZ_norm_le) (by linarith)
          have hlt_half : sphericalArcDist w₀ x₀ < ρ / 2 := by
            rw [← Real.arccos_cos (half_pos hρ).le ((lt_trans (half_lt_self hρ) hρ_lt).le.trans (half_le_self Real.pi_pos.le))]
            exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
              (hd_inner_mem_Icc_of_sphere w₀ x₀) hcos_w
          exact lt_trans hlt_half (half_lt_self hρ)
        let z := e.symm ⟨w₀, hw₀_ball, hw₀_H.le⟩
        have hzB : z.1 ∈ P.B := by rw [he_B z]; simp [z, hw₀_H]
        have h1 : dist a₁.1 z.1 = sphericalArcDist u₁ w₀ := by
          have := he_isom b₁ z; simpa [b₁, z, u₁] using this
        have h2 : dist z.1 a₂.1 = sphericalArcDist w₀ u₂' := by
          have := he_isom z b₂
          have h2' : sphericalArcDist w₀ u₂ = sphericalArcDist w₀ u₂' := by
            rw [← hR_on_H w₀ hw₀_H, hd_sphericalArcDist_orthApply, hR_on_H w₀ hw₀_H]
          simpa [b₂, z, u₂, h2'] using this
        have hu₁u₂'_lt : sphericalArcDist u₁ u₂' < Real.pi := by
          have htri := hd_sphericalArcDist_triangle u₁ x₀ u₂'
          rw [hd_sphericalArcDist_comm x₀ u₂'] at htri
          linarith
        have hcol : sphericalArcDist u₁ w₀ + sphericalArcDist w₀ u₂' = sphericalArcDist u₁ u₂' :=
          hd_sphericalArcDist_great_circle_add u₁ u₂' w₀ hs0 hs1 hu₁u₂'_lt hZ_ne rfl
        calc crossDist P a₁.1 a₂.1 ≤ dist a₁.1 z.1 + dist z.1 a₂.1 := crossDist_le P hzB
          _ = sphericalArcDist u₁ w₀ + sphericalArcDist w₀ u₂' := by rw [h1, h2]
          _ = sphericalArcDist u₁ u₂' := hcol
    · obtain ⟨w, hwB, hweq⟩ := crossDist_attained P a₁.1 a₂.1
      rw [hweq]
      by_cases hw_ball : w ∈ Metric.ball p ρ
      · have hwH : ⟪n, (e ⟨w, hw_ball⟩).1.1⟫_ℝ = 0 := (he_B ⟨w, hw_ball⟩).mp hwB
        have h1 : dist a₁.1 w = sphericalArcDist u₁ (e ⟨w, hw_ball⟩).1 := he_isom b₁ ⟨w, hw_ball⟩
        have h2 : dist w a₂.1 = sphericalArcDist (e ⟨w, hw_ball⟩).1 u₂' := by
          rw [he_isom ⟨w, hw_ball⟩ b₂, ← hR_on_H _ hwH, hd_sphericalArcDist_orthApply, hR_on_H _ hwH]
        rw [h1, h2]
        exact hd_sphericalArcDist_triangle u₁ _ u₂'
      · have hge : ρ ≤ dist w p := by simpa [Metric.mem_ball, not_lt] using hw_ball
        have h1 : dist w p ≤ dist w a₁.1 + dist a₁.1 p := dist_triangle w a₁.1 p
        have h2 : dist w p ≤ dist w a₂.1 + dist a₂.1 p := dist_triangle w a₂.1 p
        rw [dist_comm w a₁.1] at h1
        have htri := hd_sphericalArcDist_triangle u₁ x₀ u₂'
        rw [hd_sphericalArcDist_comm x₀ u₂'] at htri
        have ha₁p : dist a₁.1 p < ρ / 2 := Metric.mem_ball.mp a₁.2
        have ha₂p : dist a₂.1 p < ρ / 2 := Metric.mem_ball.mp a₂.2
        linarith
  -- Construct the bijection `φ`.
  let toRaw : X × Bool → Metric.sphere (0 : EuclideanVec (k + 1)) 1 := fun q =>
    if hlt : dist q.1 p < ρ then
      if q.2 then orthSphereMap R (e ⟨q.1, Metric.mem_ball.mpr hlt⟩).1
      else (e ⟨q.1, Metric.mem_ball.mpr hlt⟩).1
    else x₀
  have htoRaw_congr : ∀ q₁ q₂ : X × Bool, heronRel P q₁ q₂ → toRaw q₁ = toRaw q₂ := by
    rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨hx, hrel⟩
    subst hx
    simp only [toRaw]
    split_ifs with hlt hb₁ hb₂
    · rfl
    · rcases hrel with hb | hxB
      · cases hb; contradiction
      · exact hR_on_H _ ((he_B ⟨x₁, Metric.mem_ball.mpr hlt⟩).mp hxB)
    · rcases hrel with hb | hxB
      · cases hb; contradiction
      · exact (hR_on_H _ ((he_B ⟨x₁, Metric.mem_ball.mpr hlt⟩).mp hxB)).symm
    · rfl
    · rfl
  let φ0 : HeronDouble P → Metric.sphere (0 : EuclideanVec (k + 1)) 1 := Quotient.lift toRaw htoRaw_congr
  have hR_dist_x₀ : ∀ u : Metric.sphere (0 : EuclideanVec (k + 1)) 1,
      sphericalArcDist (orthSphereMap R u) x₀ = sphericalArcDist u x₀ := fun u => by
    conv_lhs => rw [← hR_x₀]
    exact hd_sphericalArcDist_orthApply R u x₀
  have hφ0_ball : ∀ z : Metric.ball (inl p : HeronDouble P) (ρ / 2),
      sphericalArcDist (φ0 z.1) x₀ < ρ / 2 := by
    rintro ⟨z, hz⟩
    refine Quotient.inductionOn z (fun ⟨x, b⟩ hz => ?_) hz
    have hxlt : dist x p < ρ / 2 := by
      have hmem : dist (mk x b : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz
      rwa [dist_mk_inl_of_mem P hp] at hmem
    have hxρ : dist x p < ρ := lt_trans hxlt (half_lt_self hρ)
    change sphericalArcDist (toRaw (x, b)) x₀ < ρ / 2
    simp only [toRaw, hxρ, ↓reduceDIte]
    have hdist_ex : sphericalArcDist (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1 x₀ < ρ / 2 := by
      have h1 := he_isom ⟨x, Metric.mem_ball.mpr hxρ⟩ ⟨p, Metric.mem_ball_self hρ⟩
      rw [he_center] at h1; rw [← h1]; exact hxlt
    cases b
    · simpa using hdist_ex
    · rw [if_pos rfl, hR_dist_x₀]; exact hdist_ex
  let invFun0 : { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u x₀ < ρ / 2 } →
      Metric.ball (inl p : HeronDouble P) (ρ / 2) := fun u =>
    if hu : ⟪n, u.1.1⟫_ℝ ≤ 0 then
      have huρ : sphericalArcDist u.1 x₀ < ρ := lt_trans u.2 (half_lt_self hρ)
      let a := e.symm ⟨u.1, huρ, hu⟩
      ⟨inl a.1, by
        rw [Metric.mem_ball, dist_inl_inl]
        have h1 := he_isom a ⟨p, Metric.mem_ball_self hρ⟩
        rw [he_center] at h1
        have ha_eq : (e a).1 = u.1 := congrArg Subtype.val (e.apply_symm_apply ⟨u.1, huρ, hu⟩)
        rw [h1, ha_eq]; exact u.2⟩
    else
      have hu' : ⟪n, (orthSphereMap R u.1).1⟫_ℝ ≤ 0 := by rw [hR_inner]; linarith
      have hu'ρ : sphericalArcDist (orthSphereMap R u.1) x₀ < ρ := by
        rw [hR_dist_x₀]; exact lt_trans u.2 (half_lt_self hρ)
      let a := e.symm ⟨orthSphereMap R u.1, hu'ρ, hu'⟩
      ⟨inr a.1, by
        rw [Metric.mem_ball, dist_inr_inl, crossDist_eq_dist_of_mem_right P a.1 hp]
        have h1 := he_isom a ⟨p, Metric.mem_ball_self hρ⟩
        rw [he_center] at h1
        have ha_eq : (e a).1 = orthSphereMap R u.1 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨orthSphereMap R u.1, hu'ρ, hu'⟩)
        rw [h1, ha_eq, hR_dist_x₀]; exact u.2⟩
  refine ⟨{
    toFun := fun z => ⟨φ0 z.1, hφ0_ball z⟩
    invFun := invFun0
    left_inv := fun ⟨z, hz⟩ => by
      refine Quotient.inductionOn z (fun ⟨x, b⟩ hz => ?_) hz
      have hxlt : dist x p < ρ / 2 := by
        have hmem : dist (mk x b : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz
        rwa [dist_mk_inl_of_mem P hp] at hmem
      have hxρ : dist x p < ρ := lt_trans hxlt (half_lt_self hρ)
      apply Subtype.ext
      have hφ_eq : φ0 (mk x b) = toRaw (x, b) := rfl
      change (invFun0 ⟨φ0 (mk x b), hφ0_ball ⟨mk x b, hz⟩⟩).1 = mk x b
      dsimp only [invFun0]
      simp only [hφ_eq, toRaw, hxρ, ↓reduceDIte]
      cases b
      · have hle : ⟪n, (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1.1⟫_ℝ ≤ 0 := (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.2
        simp only [Bool.false_eq_true, ↓reduceIte, hle, ↓reduceDIte]
        have heq : (⟨(e ⟨x, Metric.mem_ball.mpr hxρ⟩).1,
            (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.1, hle⟩ :
            { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u x₀ < ρ ∧ ⟪n, u.1⟫_ℝ ≤ 0 }) =
            e ⟨x, Metric.mem_ball.mpr hxρ⟩ := Subtype.ext rfl
        rw [heq, e.symm_apply_apply]; rfl
      · simp only [↓reduceIte]
        by_cases hle : ⟪n, (orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1).1⟫_ℝ ≤ 0
        · rw [dif_pos hle]
          have hge : 0 ≤ ⟪n, (orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1).1⟫_ℝ := by
            rw [hR_inner]; linarith [(e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.2]
          have heqH : ⟪n, (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1.1⟫_ℝ = 0 := by
            rw [hR_inner] at hle hge; linarith
          have hxB : x ∈ P.B := (he_B ⟨x, Metric.mem_ball.mpr hxρ⟩).mpr heqH
          have hmem_b : sphericalArcDist (orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1) x₀ < ρ := by
            rw [hR_on_H _ heqH]; exact (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.1
          have heq : (⟨orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1, hmem_b, hle⟩ :
              { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u x₀ < ρ ∧ ⟪n, u.1⟫_ℝ ≤ 0 }) =
              e ⟨x, Metric.mem_ball.mpr hxρ⟩ := Subtype.ext (hR_on_H _ heqH)
          dsimp only
          rw [heq, e.symm_apply_apply]
          exact inl_eq_inr_of_mem hxB
        · rw [dif_neg hle]
          have hmem_b : sphericalArcDist (orthSphereMap R (orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1)) x₀ < ρ := by
            rw [hR_invol]; exact (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.1
          have hmem_l : ⟪n, (orthSphereMap R (orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1)).1⟫_ℝ ≤ 0 := by
            rw [hR_invol]; exact (e ⟨x, Metric.mem_ball.mpr hxρ⟩).2.2
          have heq : (⟨orthSphereMap R (orthSphereMap R (e ⟨x, Metric.mem_ball.mpr hxρ⟩).1), hmem_b, hmem_l⟩ :
              { u : Metric.sphere (0 : EuclideanVec (k + 1)) 1 // sphericalArcDist u x₀ < ρ ∧ ⟪n, u.1⟫_ℝ ≤ 0 }) =
              e ⟨x, Metric.mem_ball.mpr hxρ⟩ := Subtype.ext (hR_invol _)
          dsimp only
          rw [heq, e.symm_apply_apply]; rfl
    right_inv := fun u => by
      apply Subtype.ext
      dsimp only [invFun0, φ0]
      split_ifs with hu
      · have hlt : dist (e.symm ⟨u.1, lt_trans u.2 (half_lt_self hρ), hu⟩).1 p < ρ :=
          Metric.mem_ball.mp (e.symm ⟨u.1, lt_trans u.2 (half_lt_self hρ), hu⟩).2
        change toRaw (_, false) = u.1
        simp only [toRaw, hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        have hsub : (⟨(e.symm ⟨u.1, lt_trans u.2 (half_lt_self hρ), hu⟩).1,
            Metric.mem_ball.mpr hlt⟩ : Metric.ball p ρ) =
            e.symm ⟨u.1, lt_trans u.2 (half_lt_self hρ), hu⟩ := Subtype.ext rfl
        rw [hsub, e.apply_symm_apply]
      · have hu' : ⟪n, (orthSphereMap R u.1).1⟫_ℝ ≤ 0 := by rw [hR_inner]; linarith
        have hu'ρ : sphericalArcDist (orthSphereMap R u.1) x₀ < ρ := by
          rw [hR_dist_x₀]; exact lt_trans u.2 (half_lt_self hρ)
        have hlt : dist (e.symm ⟨orthSphereMap R u.1, hu'ρ, hu'⟩).1 p < ρ :=
          Metric.mem_ball.mp (e.symm ⟨orthSphereMap R u.1, hu'ρ, hu'⟩).2
        change toRaw (_, true) = u.1
        simp only [toRaw, hlt, ↓reduceDIte, ↓reduceIte]
        have hsub : (⟨(e.symm ⟨orthSphereMap R u.1, hu'ρ, hu'⟩).1,
            Metric.mem_ball.mpr hlt⟩ : Metric.ball p ρ) =
            e.symm ⟨orthSphereMap R u.1, hu'ρ, hu'⟩ := Subtype.ext rfl
        rw [hsub, e.apply_symm_apply, hR_invol]
  }, ?_, ?_⟩
  · apply Subtype.ext
    change toRaw (p, false) = x₀
    simp only [toRaw, dist_self, hρ, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    exact he_center
  · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    refine Quotient.inductionOn₂ z₁ z₂ (fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ hz₁ hz₂ => ?_) hz₁ hz₂
    have hx₁ : dist x₁ p < ρ / 2 := by
      have hmem : dist (mk x₁ b₁ : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz₁
      rwa [dist_mk_inl_of_mem P hp] at hmem
    have hx₂ : dist x₂ p < ρ / 2 := by
      have hmem : dist (mk x₂ b₂ : HeronDouble P) (inl p) < ρ / 2 := Metric.mem_ball.mp hz₂
      rwa [dist_mk_inl_of_mem P hp] at hmem
    have hx₁ρ : dist x₁ p < ρ := lt_trans hx₁ (half_lt_self hρ)
    have hx₂ρ : dist x₂ p < ρ := lt_trans hx₂ (half_lt_self hρ)
    change dist (mk x₁ b₁ : HeronDouble P) (mk x₂ b₂) = sphericalArcDist (toRaw (x₁, b₁)) (toRaw (x₂, b₂))
    simp only [toRaw, hx₁ρ, hx₂ρ, ↓reduceDIte]
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_mk_same]
      exact he_isom ⟨x₁, Metric.mem_ball.mpr hx₁ρ⟩ ⟨x₂, Metric.mem_ball.mpr hx₂ρ⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show dist (mk x₁ false : HeronDouble P) (mk x₂ true) = crossDist P x₁ x₂ from dist_inl_inr x₁ x₂]
      exact hheron ⟨x₁, Metric.mem_ball.mpr hx₁⟩ ⟨x₂, Metric.mem_ball.mpr hx₂⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show dist (mk x₁ true : HeronDouble P) (mk x₂ false) = crossDist P x₁ x₂ from dist_inr_inl x₁ x₂]
      rw [crossDist_comm, hd_sphericalArcDist_comm]
      exact hheron ⟨x₂, Metric.mem_ball.mpr hx₂⟩ ⟨x₁, Metric.mem_ball.mpr hx₁⟩
    · simp only [↓reduceIte, dist_mk_same, hd_sphericalArcDist_orthApply]
      exact he_isom ⟨x₁, Metric.mem_ball.mpr hx₁ρ⟩ ⟨x₂, Metric.mem_ball.mpr hx₂ρ⟩

end HeronDouble

end AbstractHeronDouble

end PolyhedralBilliards

end
