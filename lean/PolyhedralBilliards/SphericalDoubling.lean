-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.HeronDouble
public import PolyhedralBilliards.PathMetricCompletion
public import PolyhedralBilliards.ConeCompletion
public import PolyhedralBilliards.ArrangementCells
public import PolyhedralBilliards.SphericalLocalDecomp

/-!
# Inductive Spherical Doubling (`IsSphericalConeMfd k`) & Uniform Double Volume Measures

1. Defines the canonical doubled volume measures `sphericalDoubleVol` and `euclideanDoubleVol`
   on `HeronDouble P`, proving `vol_sigma_zero`, finiteness, `vol_chart`, and the exact cone
   product volume formulas `sphericalDoubleVol_cone` and `euclideanDoubleVol_cone` via
   `spherical_polar_measure_eq` and `euclidean_polar_measure_eq`.
2. Proves `isCompact_closedBall_of_sphericalCone` and `isCompact_closedBall_of_euclideanCone`.
3. Proves the base case `k = 1` (`dim1_double_data`) via `dim1_completion_equiv_Icc`
   and the exact circle-metric formula on `HeronDouble P`.
4. Proves the main inductive theorem `spherical_domain_double_data` for every `k : ℕ` and
   `D : ProperSphericalDomain (k + 1)`, yielding `CompactSpace`, `bdry.Nonempty`, dense regular
   boundary, and `IsSphericalConeMfd (k + 1)` on `HeronDouble P`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

/-! ## Section 1: Uniform Measure Construction & Cone Volume Formulas on `HeronDouble P` -/

section DoubleVolumes

noncomputable instance instMeasurableSpacePathMetric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G) : MeasurableSpace (PathMetric D) :=
  borel (PathMetric D)

noncomputable instance instBorelSpacePathMetric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G) : BorelSpace (PathMetric D) := ⟨rfl⟩

noncomputable instance instMeasurableSpacePathCompletion {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G) : MeasurableSpace (PathCompletion D) :=
  borel (PathCompletion D)

noncomputable instance instBorelSpacePathCompletion {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G) : BorelSpace (PathCompletion D) := ⟨rfl⟩

/-- Canonical open embedding `PathMetric D → Metric.sphere 0 1` for a spherical domain `D`. -/
lemma isOpenEmbedding_pathMetric_toSphere {k : ℕ} (D : ProperSphericalDomain (k + 1)) :
    Topology.IsOpenEmbedding (fun x : PathMetric D.toOpenDomain => x.val.toSphere) :=
  (ArcSphere.toSphereHomeo (k + 1)).isOpenEmbedding.comp
    (D.isOpen_U.isOpenEmbedding_subtypeVal.comp (PathMetric.toSubtypeHomeo D.toOpenDomain).isOpenEmbedding)

/-- Canonical open embedding `PathMetric D → EuclideanVec (k + 2)` for a Euclidean domain `D`. -/
lemma isOpenEmbedding_pathMetric_euclid {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2))) :
    Topology.IsOpenEmbedding (fun x : PathMetric D => x.val) :=
  D.isOpen_U.isOpenEmbedding_subtypeVal.comp (PathMetric.toSubtypeHomeo D).isOpenEmbedding

lemma measurableEmbedding_ofPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G) :
    MeasurableEmbedding (PathCompletion.ofPt : PathMetric D → PathCompletion D) :=
  ({ toIsInducing := (PathCompletion.isometry_ofPt D).isUniformInducing.isInducing
     injective := (PathCompletion.isometry_ofPt D).injective
     isOpen_range := PathCompletion.isOpen_range_ofPt D : Topology.IsOpenEmbedding (PathCompletion.ofPt : PathMetric D → PathCompletion D) }).measurableEmbedding

lemma measurableEmbedding_inl_ofPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G)
    [CompactSpace (PathCompletion D)] (P : BoundaryPair (PathCompletion D)) :
    MeasurableEmbedding (fun x : PathMetric D => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P)) :=
  ((HeronDouble.isometry_inl P).isClosedEmbedding.measurableEmbedding).comp (measurableEmbedding_ofPt D)

lemma measurableEmbedding_inr_ofPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : GeodesicAmbient X} (D : OpenDomain G)
    [CompactSpace (PathCompletion D)] (P : BoundaryPair (PathCompletion D)) :
    MeasurableEmbedding (fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) :=
  ((HeronDouble.isometry_inr P).isClosedEmbedding.measurableEmbedding).comp (measurableEmbedding_ofPt D)

/-- Canonical doubled spherical surface measure on `HeronDouble P`. -/
noncomputable def sphericalDoubleVol {k : ℕ} (D : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    (P : BoundaryPair (PathCompletion D.toOpenDomain)) : Measure (HeronDouble P) :=
  let μ_U : Measure (PathMetric D.toOpenDomain) :=
    Measure.comap (fun x => x.val.toSphere) (sphSurfMeasure (k + 1))
  Measure.map (fun x => HeronDouble.inl (PathCompletion.ofPt x)) μ_U +
  Measure.map (fun x => HeronDouble.inr (PathCompletion.ofPt x)) μ_U

/-- Canonical doubled Euclidean volume measure on `HeronDouble P`. -/
noncomputable def euclideanDoubleVol {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    [CompactSpace (PathCompletion D)]
    (P : BoundaryPair (PathCompletion D)) : Measure (HeronDouble P) :=
  let μ_U : Measure (PathMetric D) :=
    Measure.comap (fun x => x.val) (volume : Measure (EuclideanVec (k + 2)))
  Measure.map (fun x => HeronDouble.inl (PathCompletion.ofPt x)) μ_U +
  Measure.map (fun x => HeronDouble.inr (PathCompletion.ofPt x)) μ_U

lemma sphericalDoubleVol_apply {k : ℕ} (D : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    (P : BoundaryPair (PathCompletion D.toOpenDomain))
    {S : Set (HeronDouble P)} (hS : MeasurableSet S) :
    sphericalDoubleVol D P S =
      sphSurfMeasure (k + 1) ((fun x : PathMetric D.toOpenDomain => x.val.toSphere) ''
        ((fun x => HeronDouble.inl (PathCompletion.ofPt x)) ⁻¹' S)) +
      sphSurfMeasure (k + 1) ((fun x : PathMetric D.toOpenDomain => x.val.toSphere) ''
        ((fun x => HeronDouble.inr (PathCompletion.ofPt x)) ⁻¹' S)) := by
  have hemb := (isOpenEmbedding_pathMetric_toSphere D).measurableEmbedding
  have hl := measurableEmbedding_inl_ofPt D.toOpenDomain P
  have hr := measurableEmbedding_inr_ofPt D.toOpenDomain P
  simp only [sphericalDoubleVol, Measure.add_apply, Measure.map_apply hl.measurable hS,
    Measure.map_apply hr.measurable hS]
  rw [Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _ (hl.measurable hS),
    Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _ (hr.measurable hS)]

lemma euclideanDoubleVol_apply {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    [CompactSpace (PathCompletion D)]
    (P : BoundaryPair (PathCompletion D))
    {S : Set (HeronDouble P)} (hS : MeasurableSet S) :
    euclideanDoubleVol D P S =
      volume ((fun x : PathMetric D => x.val) ''
        ((fun x => HeronDouble.inl (PathCompletion.ofPt x)) ⁻¹' S)) +
      volume ((fun x : PathMetric D => x.val) ''
        ((fun x => HeronDouble.inr (PathCompletion.ofPt x)) ⁻¹' S)) := by
  have hemb := (isOpenEmbedding_pathMetric_euclid D).measurableEmbedding
  have hl := measurableEmbedding_inl_ofPt D P
  have hr := measurableEmbedding_inr_ofPt D P
  simp only [euclideanDoubleVol, Measure.add_apply, Measure.map_apply hl.measurable hS,
    Measure.map_apply hr.measurable hS]
  rw [Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _ (hl.measurable hS),
    Measure.comap_apply _ hemb.injective (fun s hs => hemb.measurableSet_image.mpr hs) _ (hr.measurable hS)]

lemma sphericalDoubleVol_inl_bdry_zero {k : ℕ} (D : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    (P : BoundaryPair (PathCompletion D.toOpenDomain))
    (hPB : P.B = PathCompletion.bdry D.toOpenDomain) :
    sphericalDoubleVol D P (HeronDouble.inl '' P.B) = 0 := by
  have hmeas : MeasurableSet (HeronDouble.inl '' P.B) :=
    (HeronDouble.isClosed_inl_image P P.isClosed_B).measurableSet
  rw [sphericalDoubleVol_apply D P hmeas]
  have hemp_l : ((fun x : PathMetric D.toOpenDomain => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹'
      (HeronDouble.inl '' P.B)) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp heq
    have hpx : p = PathCompletion.ofPt x := (HeronDouble.mk_eq_iff.mp heq).1
    rw [hpx, hPB] at hp; exact hp ⟨x, rfl⟩
  have hemp_r : ((fun x : PathMetric D.toOpenDomain => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹'
      (HeronDouble.inl '' P.B)) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp heq
    have hpx : p = PathCompletion.ofPt x := (HeronDouble.mk_eq_iff.mp heq).1
    rw [hpx, hPB] at hp; exact hp ⟨x, rfl⟩
  rw [hemp_l, hemp_r]; simp

lemma euclideanDoubleVol_inl_bdry_zero {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    [CompactSpace (PathCompletion D)]
    (P : BoundaryPair (PathCompletion D))
    (hPB : P.B = PathCompletion.bdry D) :
    euclideanDoubleVol D P (HeronDouble.inl '' P.B) = 0 := by
  have hmeas : MeasurableSet (HeronDouble.inl '' P.B) :=
    (HeronDouble.isClosed_inl_image P P.isClosed_B).measurableSet
  rw [euclideanDoubleVol_apply D P hmeas]
  have hemp_l : ((fun x : PathMetric D => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹'
      (HeronDouble.inl '' P.B)) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp heq
    have hpx : p = PathCompletion.ofPt x := (HeronDouble.mk_eq_iff.mp heq).1
    rw [hpx, hPB] at hp; exact hp ⟨x, rfl⟩
  have hemp_r : ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹'
      (HeronDouble.inl '' P.B)) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp heq
    have hpx : p = PathCompletion.ofPt x := (HeronDouble.mk_eq_iff.mp heq).1
    rw [hpx, hPB] at hp; exact hp ⟨x, rfl⟩
  rw [hemp_l, hemp_r]; simp

lemma sphericalDoubleVol_univ_lt_top {k : ℕ} (D : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    (P : BoundaryPair (PathCompletion D.toOpenDomain)) :
    sphericalDoubleVol D P Set.univ < ⊤ := by
  rw [sphericalDoubleVol_apply D P MeasurableSet.univ]
  have hle : sphSurfMeasure (k + 1) ((fun x : PathMetric D.toOpenDomain => x.val.toSphere) '' Set.univ) ≤
      sphSurfMeasure (k + 1) Set.univ := measure_mono (Set.subset_univ _)
  exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hle (sphSurfMeasure_univ_lt_top (k + 1)),
    lt_of_le_of_lt hle (sphSurfMeasure_univ_lt_top (k + 1))⟩

lemma isFiniteMeasure_sphericalDoubleVol {k : ℕ} (D : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    (P : BoundaryPair (PathCompletion D.toOpenDomain)) :
    IsFiniteMeasure (sphericalDoubleVol D P) :=
  ⟨sphericalDoubleVol_univ_lt_top D P⟩

lemma euclideanDoubleVol_univ {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    [CompactSpace (PathCompletion D)]
    (P : BoundaryPair (PathCompletion D)) :
    euclideanDoubleVol D P Set.univ = 2 * volume D.U := by
  rw [euclideanDoubleVol_apply D P MeasurableSet.univ]
  have him : (fun x : PathMetric D => x.val) '' Set.univ = D.U := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.mem, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  simp only [Set.preimage_univ, him, two_mul]

/-- Polymorphic radius cast for cone equivalences (`r₁ = r₂`), avoiding dependent `rw`/`generalize`. -/
lemma coneEquiv_radius_cast {X Λ : Type*} [MetricSpace X] [MetricSpace Λ]
    {p : X} {r₁ r₂ : ℝ} (hr : r₁ = r₂) (E : Metric.ball p r₁ ≃ ConePt Λ r₁) :
    let E' : Metric.ball p r₂ ≃ ConePt Λ r₂ := hr ▸ E
    (∀ (hr₁ : 0 < r₁) (hr₂ : 0 < r₂), E ⟨p, Metric.mem_ball_self hr₁⟩ = none → E' ⟨p, Metric.mem_ball_self hr₂⟩ = none) ∧
    (∀ (r : Set.Ioo (0 : ℝ) r₂) (ζ : Λ),
      (E'.symm (some (r, ζ))).1 = (E.symm (some (⟨r.1, r.2.1, hr.symm ▸ r.2.2⟩, ζ))).1) ∧
    ((∀ a b : Metric.ball p r₁, dist a.1 b.1 = sphericalConeDist (E a) (E b)) →
      ∀ a b : Metric.ball p r₂, dist a.1 b.1 = sphericalConeDist (E' a) (E' b)) ∧
    ((∀ a b : Metric.ball p r₁, dist a.1 b.1 = euclideanConeDist (E a) (E b)) →
      ∀ a b : Metric.ball p r₂, dist a.1 b.1 = euclideanConeDist (E' a) (E' b)) := by
  subst hr
  exact ⟨fun _ _ h => h, fun _ _ => rfl, id, id⟩

/-- Volume identity with the final radius named before applying the lifted charts. -/
theorem sphericalDoubleVol_cone_at_radius {k : ℕ} (D : ProperSphericalDomain (k + 2))
    (Λ : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    [CompactSpace (PathCompletion Λ.toOpenDomain)]
    (P_D : BoundaryPair (PathCompletion D.toOpenDomain))
    (P_Λ : BoundaryPair (PathCompletion Λ.toOpenDomain))
    (hPD_B : P_D.B = PathCompletion.bdry D.toOpenDomain)
    (hPΛ_B : P_Λ.B = PathCompletion.bdry Λ.toOpenDomain)
    {x₀ : ArcSphere (k + 2)} {e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → sphConePt x₀ e_x r ω ∈ D.U)
    {p : PathCompletion D.toOpenDomain} (hp : p ∈ P_D.B)
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_apex : e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none)
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D.toOpenDomain) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_rad : ∀ a : Metric.ball p (ρ / 2),
      (e a = none → dist a.1 p = 0) ∧ ∀ r ω, e a = some (r, ω) → dist a.1 p = r.1)
    (he_B : ∀ a : Metric.ball p (ρ / 2),
      a.1 ∈ P_D.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathCompletion Λ.toOpenDomain),
        e a = some (r, ω) ∧ ω ∈ P_Λ.B)
    (r₄ : ℝ) (hsub : ρ / 2 / 2 = r₄)
    (A : Set (Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ)) (hA : MeasurableSet A) :
    let E := HeronDouble.liftConeEquiv P_D P_Λ hp (half_pos hρ) e he_apex
      (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_B
    let E' : Metric.ball (HeronDouble.inl p : HeronDouble P_D) r₄ ≃
        ConePt (HeronDouble P_Λ) r₄ := by
      -- Match the quarter-radius specialization so checking it need not unfold the lifted map.
      have h : ρ / 2 / 2 = r₄ := hsub
      exact h ▸ E
    sphericalDoubleVol D P_D (Subtype.val '' (E'.symm '' (Option.some '' A))) =
      ((sphericalConeRadialMeasure (k + 2) r₄).prod (sphericalDoubleVol Λ P_Λ)) A := by
  have hr₄ : 0 < r₄ := by linarith
  have hrad_le_pi2 : r₄ < Real.pi / 2 := by linarith
  intro E E'
  haveI : SFinite (sphericalConeRadialMeasure (k + 2) r₄) := by
    unfold sphericalConeRadialMeasure
    have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) r₄ → ℝ)
        ((volume.restrict (Ioo 0 r₄)).withDensity (fun r => ENNReal.ofReal ((Real.sin r) ^ (k + 1))))) := by
      constructor
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => isOpen_Ioo.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Set.image_univ, Subtype.range_coe, withDensity_apply _ measurableSet_Ioo]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr =>
        ENNReal.ofReal_le_ofReal (pow_le_one₀ (Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le (by linarith [hr.2])) (Real.sin_le_one r))) ?_
      simp [Real.volume_Ioo]
    infer_instance
  haveI : IsFiniteMeasure (sphericalDoubleVol Λ P_Λ) := isFiniteMeasure_sphericalDoubleVol Λ P_Λ
  have hE'_symm_some : ∀ (r : Set.Ioo (0 : ℝ) r₄) (ω : PathCompletion Λ.toOpenDomain) (b : Bool),
      (E'.symm (some (r, HeronDouble.mk ω b))).1 =
        HeronDouble.mk (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 b := by
    intro r ω b
    rw [(coneEquiv_radius_cast hsub E).2.1 r (HeronDouble.mk ω b)]
    exact HeronDouble.liftConeEquiv_symm_some P_D P_Λ hp (half_pos hρ) e he_apex
      (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_B
      ⟨r.1, r.2.1, hsub.symm ▸ r.2.2⟩ ω b
  -- Image of `A_b := A ∩ (univ ×ˢ S_b)` lies in `inl '' P_D.B` (measure 0)!
  have hE'_ofPt : ∀ (r : Set.Ioo (0 : ℝ) r₄) (ω : PathMetric Λ.toOpenDomain) (b : Bool),
      (E'.symm (some (r, HeronDouble.mk (PathCompletion.ofPt ω) b))).1 =
        HeronDouble.mk (PathCompletion.ofPt
          (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
            PathMetric D.toOpenDomain)) b := by
    intro r ω b
    rw [hE'_symm_some r (PathCompletion.ofPt ω) b]
    obtain ⟨hx, heq⟩ := he_ofPt ⟨r.1, r.2.1, by linarith [r.2.2]⟩ ω
    have hsym : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, PathCompletion.ofPt ω))).1 =
        PathCompletion.ofPt ⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ := by
      have := congrArg (fun z => (e.symm z).1) heq.symm
      simpa using this
    rw [hsym]
  -- Define the spherical polar map `Ψ : Ioo 0 (ρ/4) × S^{k+1} → S^{k+2}`:
  let Ψ : Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 →
      Metric.sphere (0 : EuclideanVec (k + 3)) 1 :=
    fun rω => (sphConePt x₀ e_x rω.1.1 ⟨rω.2⟩).toSphere
  -- Define sheet pullbacks `B_l, B_r ⊆ Ioo 0 (ρ/4) × PathMetric Λ`:
  let φ_l : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain → Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ :=
    fun rω => (rω.1, HeronDouble.inl (PathCompletion.ofPt rω.2))
  let φ_r : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain → Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ :=
    fun rω => (rω.1, HeronDouble.inr (PathCompletion.ofPt rω.2))
  have hφl_emb : MeasurableEmbedding φ_l := MeasurableEmbedding.id.prodMap (measurableEmbedding_inl_ofPt Λ.toOpenDomain P_Λ)
  have hφr_emb : MeasurableEmbedding φ_r := MeasurableEmbedding.id.prodMap (measurableEmbedding_inr_ofPt Λ.toOpenDomain P_Λ)
  let emb_toS : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain →
      Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 :=
    fun rω => (rω.1, rω.2.val.toSphere)
  have hemb_toS : MeasurableEmbedding emb_toS :=
    MeasurableEmbedding.id.prodMap (isOpenEmbedding_pathMetric_toSphere Λ).measurableEmbedding
  let S_img : Set (HeronDouble P_D) := Subtype.val '' (E'.symm '' (Option.some '' A))
  -- Split `S_img` into `S_img ∩ (inl '' P_D.Bᶜ)`, `S_img ∩ (inr '' P_D.Bᶜ)`, and `S_img ∩ (inl '' P_D.B)`!
  -- Actually: `S_img` is measurable? Wait: we only need `sphericalDoubleVol D P_D S_img`, and
  -- `Measure.map f μ S` works EVEN WITHOUT `MeasurableSet S` when `f` is a `MeasurableEmbedding`?
  -- YES!! `MeasurableEmbedding.map_apply` works for ARBITRARY `S` (no `MeasurableSet S` hypothesis)!!
  have hmap_l := (measurableEmbedding_inl_ofPt D.toOpenDomain P_D).map_apply
    (μ := Measure.comap (fun x : PathMetric D.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 2))) S_img
  have hmap_r := (measurableEmbedding_inr_ofPt D.toOpenDomain P_D).map_apply
    (μ := Measure.comap (fun x : PathMetric D.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 2))) S_img
  -- Compute `(inl ∘ ofPt) ⁻¹' S_img` and `(inr ∘ ofPt) ⁻¹' S_img`!
  have hpre_l : (fun x : PathMetric D.toOpenDomain => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P_D)) ⁻¹' S_img =
      (fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
        (⟨sphConePt x₀ e_x rω.1.1 rω.2.val, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
          PathMetric D.toOpenDomain)) '' (φ_l ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, S_img, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨z, ⟨_, ⟨r, ζ, hrζA, rfl⟩, rfl⟩, hz_eq⟩
      refine Quotient.inductionOn ζ (fun ⟨ω, b⟩ hrζA hz_eq => ?_) hrζA hz_eq
      change (E'.symm (some (r, HeronDouble.mk ω b))).1 = _ at hz_eq
      rw [hE'_symm_some r ω b] at hz_eq
      have hnotB : PathCompletion.ofPt x ∉ P_D.B := by rw [hPD_B]; exact fun h => h ⟨x, rfl⟩
      have hmk := HeronDouble.mk_eq_iff.mp hz_eq
      have hb_false : b = false := by
        rcases hmk.2 with hb | hB
        · exact hb
        · exfalso; exact hnotB (hmk.1 ▸ hB)
      subst hb_false
      have hω_notB : ω ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB => by
        have hxB : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 ∈ P_D.B :=
          (he_B _).mpr (Or.inr ⟨⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω, e.apply_symm_apply _, hPΛ_B.symm ▸ hB⟩)
        exact hnotB (hmk.1 ▸ hxB)
      obtain ⟨ω₀, hω₀⟩ : ω ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hω_notB
      subst hω₀
      refine ⟨r, ω₀, hrζA, ?_⟩
      obtain ⟨hx', heq'⟩ := he_ofPt ⟨r.1, r.2.1, by linarith [r.2.2]⟩ ω₀
      have hsym : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, PathCompletion.ofPt ω₀))).1 =
          PathCompletion.ofPt ⟨sphConePt x₀ e_x r.1 ω₀.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω₀.val ω₀.mem⟩ := by
        have := congrArg (fun a => (e.symm a).1) heq'.symm; simpa using this
      rw [hsym] at hmk
      exact (PathCompletion.isometry_ofPt D.toOpenDomain).injective hmk.1
    · rintro ⟨r, ω₀, hrωA, rfl⟩
      refine ⟨E'.symm (some (r, HeronDouble.inl (PathCompletion.ofPt ω₀))),
        ⟨some (r, HeronDouble.inl (PathCompletion.ofPt ω₀)), ⟨r, HeronDouble.inl (PathCompletion.ofPt ω₀), hrωA, rfl⟩, rfl⟩, ?_⟩
      exact hE'_ofPt r ω₀ false
  have hpre_r : (fun x : PathMetric D.toOpenDomain => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P_D)) ⁻¹' S_img =
      (fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
        (⟨sphConePt x₀ e_x rω.1.1 rω.2.val, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
          PathMetric D.toOpenDomain)) '' (φ_r ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, S_img, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨z, ⟨_, ⟨r, ζ, hrζA, rfl⟩, rfl⟩, hz_eq⟩
      refine Quotient.inductionOn ζ (fun ⟨ω, b⟩ hrζA hz_eq => ?_) hrζA hz_eq
      change (E'.symm (some (r, HeronDouble.mk ω b))).1 = _ at hz_eq
      rw [hE'_symm_some r ω b] at hz_eq
      have hnotB : PathCompletion.ofPt x ∉ P_D.B := by rw [hPD_B]; exact fun h => h ⟨x, rfl⟩
      have hmk := HeronDouble.mk_eq_iff.mp hz_eq
      have hb_true : b = true := by
        rcases hmk.2 with hb | hB
        · exact hb
        · exfalso; exact hnotB (hmk.1 ▸ hB)
      subst hb_true
      have hω_notB : ω ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB => by
        have hxB : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 ∈ P_D.B :=
          (he_B _).mpr (Or.inr ⟨⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω, e.apply_symm_apply _, hPΛ_B.symm ▸ hB⟩)
        exact hnotB (hmk.1 ▸ hxB)
      obtain ⟨ω₀, hω₀⟩ : ω ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hω_notB
      subst hω₀
      refine ⟨r, ω₀, hrζA, ?_⟩
      obtain ⟨hx', heq'⟩ := he_ofPt ⟨r.1, r.2.1, by linarith [r.2.2]⟩ ω₀
      have hsym : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, PathCompletion.ofPt ω₀))).1 =
          PathCompletion.ofPt ⟨sphConePt x₀ e_x r.1 ω₀.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω₀.val ω₀.mem⟩ := by
        have := congrArg (fun a => (e.symm a).1) heq'.symm; simpa using this
      rw [hsym] at hmk
      exact (PathCompletion.isometry_ofPt D.toOpenDomain).injective hmk.1
    · rintro ⟨r, ω₀, hrωA, rfl⟩
      refine ⟨E'.symm (some (r, HeronDouble.inr (PathCompletion.ofPt ω₀))),
        ⟨some (r, HeronDouble.inr (PathCompletion.ofPt ω₀)), ⟨r, HeronDouble.inr (PathCompletion.ofPt ω₀), hrωA, rfl⟩, rfl⟩, ?_⟩
      exact hE'_ofPt r ω₀ true
  -- Evaluate LHS using `spherical_polar_measure_eq`!
  have hemb_D := (isOpenEmbedding_pathMetric_toSphere D).measurableEmbedding
  have hemb_Λ := (isOpenEmbedding_pathMetric_toSphere Λ).measurableEmbedding
  have hsheet_eval : ∀ (B : Set (Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain)),
      MeasurableSet B →
      Measure.comap (fun x : PathMetric D.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 2))
        ((fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
          (⟨sphConePt x₀ e_x rω.1.1 rω.2.val, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
            PathMetric D.toOpenDomain)) '' B) =
      ((sphericalConeRadialMeasure (k + 2) r₄).prod
        (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1)))) B := by
    intro B hB
    have hB_img_meas : MeasurableSet (emb_toS '' B) := hemb_toS.measurableSet_image.mpr hB
    have hD_img_eq : (fun x : PathMetric D.toOpenDomain => x.val.toSphere) ''
        ((fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
          (⟨sphConePt x₀ e_x rω.1.1 rω.2.val, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
            PathMetric D.toOpenDomain)) '' B) = Ψ '' (emb_toS '' B) := by
      ext u; simp only [Set.mem_image, Prod.exists]; constructor
      · rintro ⟨_, ⟨r, ω, hB', rfl⟩, rfl⟩; exact ⟨r, ω.val.toSphere, ⟨r, ω, hB', rfl⟩, rfl⟩
      · rintro ⟨r, v, ⟨r', ω, hB', heq⟩, rfl⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨_, ⟨r', ω, hB', rfl⟩, rfl⟩
    have hB_D_meas : MeasurableSet ((fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
          (⟨sphConePt x₀ e_x rω.1.1 rω.2.val, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
            PathMetric D.toOpenDomain)) '' B) := by
      -- Since `f_D` is a `MeasurableEmbedding` and `f_D '' S = Ψ '' (emb_toS '' B)`, `S = f_D ⁻¹' (Ψ '' (emb_toS '' B))`!
      have hΨ_meas : MeasurableSet (Ψ '' (emb_toS '' B)) := by
        have hΨ_emb : Topology.IsOpenEmbedding Ψ := by
          have hx1 : ⟪x₀.toSphere.1, x₀.toSphere.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, x₀.norm_vec]; norm_num
          have horth : ∀ v : EuclideanVec (k + 2), ⟪x₀.toSphere.1, (e_x v).1⟫_ℝ = 0 := fun v =>
            (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (e_x v).2
          have hΨ_cont : Continuous Ψ := by
            refine Continuous.subtype_mk ?_ _
            have h1 : Continuous (fun rω : Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 =>
                Real.cos rω.1.1 • x₀.toSphere.1) :=
              (Real.continuous_cos.comp (continuous_subtypeVal.comp continuous_fst)).smul continuous_const
            have h2 : Continuous (fun rω : Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 =>
                Real.sin rω.1.1 • (e_x rω.2.1).1) :=
              (Real.continuous_sin.comp (continuous_subtypeVal.comp continuous_fst)).smul
                (continuous_subtypeVal.comp (e_x.continuous.comp (continuous_subtypeVal.comp continuous_snd)))
            exact h1.add h2
          let U_p : Set (Metric.sphere (0 : EuclideanVec (k + 3)) 1) :=
            { u | sphericalArcDist u x₀.toSphere < r₄ ∧ u ≠ x₀.toSphere }
          have hUp_open : IsOpen U_p := by
            have hc : Continuous (fun u : Metric.sphere (0 : EuclideanVec (k + 3)) 1 => sphericalArcDist u x₀.toSphere) := by
              have h1 : Continuous (fun u : Metric.sphere (0 : EuclideanVec (k + 3)) 1 =>
                  Real.arccos ⟪x₀.toSphere.1, u.1⟫_ℝ) :=
                Real.continuous_arccos.comp ((innerSL ℝ x₀.toSphere.1).continuous.comp continuous_subtypeVal)
              convert h1 using 1; funext u; exact congrArg Real.arccos (real_inner_comm x₀.toSphere.1 u.1)
            exact (isOpen_lt hc continuous_const).inter isClosed_singleton.isOpen_compl
          have hΨ_mem : ∀ rω, Ψ rω ∈ U_p := fun ⟨r, u⟩ => by
            have hd : sphericalArcDist (Ψ (r, u)) x₀.toSphere = r.1 :=
              dist_sphConePt_apex x₀ e_x r.2.1.le (by linarith [r.2.2]) ⟨u⟩
            exact ⟨hd ▸ r.2.2, fun h => by rw [h, sphericalArcDist_self] at hd; linarith [r.2.1]⟩
          let Ψ_inv : U_p → Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 := fun y =>
            let r := sphericalArcDist y.1 x₀.toSphere
            have hr0 : 0 < r := lt_of_le_of_ne (hd_sphericalArcDist_nonneg _ _) (Ne.symm fun h0 => y.2.2 ((hd_sphericalArcDist_eq_zero_iff _ _).mp h0))
            have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [y.2.1])
            let w : (ℝ ∙ x₀.toSphere.1)ᗮ := ⟨y.1.1 - ⟪x₀.toSphere.1, y.1.1⟫_ℝ • x₀.toSphere.1, by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩
            have hw_norm : ‖w.1‖ = Real.sin r := by
              have hcos : ⟪x₀.toSphere.1, y.1.1⟫_ℝ = Real.cos r := by
                rw [real_inner_comm]; exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere y.1 x₀.toSphere).1 (hd_inner_mem_Icc_of_sphere y.1 x₀.toSphere).2).symm
              have hcos' : ⟪y.1.1, x₀.toSphere.1⟫_ℝ = Real.cos r := by rw [real_inner_comm]; exact hcos
              have hy1 : ⟪y.1.1, y.1.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y.1.2]; norm_num
              have hsq : ‖w.1‖ ^ 2 = Real.sin r ^ 2 := by
                rw [← real_inner_self_eq_norm_sq]
                simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                  RCLike.conj_to_real, hy1, hx1, hcos, hcos']; nlinarith [Real.sin_sq_add_cos_sq r]
              nlinarith [norm_nonneg w.1, hsin_pos]
            (⟨r, hr0, y.2.1⟩, ⟨(Real.sin r)⁻¹ • e_x.symm w, by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
                e_x.symm.norm_map, show ‖w‖ = ‖w.1‖ from rfl, hw_norm, inv_mul_cancel₀ hsin_pos.ne']⟩)
          have hΨ_inv_cont : Continuous Ψ_inv := by
            have hr_c : Continuous (fun y : U_p => sphericalArcDist y.1 x₀.toSphere) := by
              have h1 : Continuous (fun y : U_p => Real.arccos ⟪x₀.toSphere.1, y.1.1⟫_ℝ) :=
                Real.continuous_arccos.comp ((innerSL ℝ x₀.toSphere.1).continuous.comp
                  (continuous_subtypeVal.comp continuous_subtypeVal))
              convert h1 using 1; funext y; exact congrArg Real.arccos (real_inner_comm x₀.toSphere.1 y.1.1)
            refine Continuous.prodMk (hr_c.subtype_mk _) (Continuous.subtype_mk ?_ _)
            have hv_c : Continuous (fun y : U_p => y.1.1) := continuous_subtypeVal.comp continuous_subtypeVal
            have hw_c : Continuous (fun y : U_p => (⟨y.1.1 - ⟪x₀.toSphere.1, y.1.1⟫_ℝ • x₀.toSphere.1,
                by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩ :
                (ℝ ∙ x₀.toSphere.1)ᗮ)) :=
              (hv_c.sub (((innerSL ℝ x₀.toSphere.1).continuous.comp hv_c).smul continuous_const)).subtype_mk _
            exact ((Real.continuous_sin.comp hr_c).inv₀ fun y =>
              (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (hd_sphericalArcDist_nonneg _ _)
                (Ne.symm fun h0 => y.2.2 ((hd_sphericalArcDist_eq_zero_iff _ _).mp h0))) (by linarith [y.2.1])).ne').smul
              (e_x.symm.continuous.comp hw_c)
          let h_homeo : Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 ≃ₜ U_p :=
            { toFun := fun rω => ⟨Ψ rω, hΨ_mem rω⟩
              invFun := Ψ_inv
              left_inv := fun ⟨r, u⟩ => by
                have hd : sphericalArcDist (Ψ (r, u)) x₀.toSphere = r.1 :=
                  dist_sphConePt_apex x₀ e_x r.2.1.le (by linarith [r.2.2]) ⟨u⟩
                have hsin_pos : 0 < Real.sin r.1 := Real.sin_pos_of_pos_of_lt_pi r.2.1 (by linarith [r.2.2])
                apply Prod.ext
                · exact Subtype.ext hd
                · apply Subtype.ext; change (Real.sin (sphericalArcDist (Ψ (r, u)) x₀.toSphere))⁻¹ • e_x.symm _ = u.1
                  rw [hd]
                  have hin : ⟪x₀.toSphere.1, (Ψ (r, u)).1⟫_ℝ = Real.cos r.1 := by
                    simp [Ψ, sphConePt, inner_add_right, inner_smul_right, horth]
                  have hw_eq : (⟨(Ψ (r, u)).1 - ⟪x₀.toSphere.1, (Ψ (r, u)).1⟫_ℝ • x₀.toSphere.1,
                      by rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hx1]; ring⟩ :
                      (ℝ ∙ x₀.toSphere.1)ᗮ) = e_x (Real.sin r.1 • u.1) := by
                    apply Subtype.ext; rw [map_smul]; change _ = Real.sin r.1 • (e_x u.1).1
                    dsimp only; rw [hin]; simp only [Ψ, sphConePt]; abel
                  rw [hw_eq, e_x.symm_apply_apply, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
              right_inv := fun y => by
                apply Subtype.ext; apply Subtype.ext
                set r := sphericalArcDist y.1 x₀.toSphere
                have hr0 : 0 < r := lt_of_le_of_ne (hd_sphericalArcDist_nonneg _ _)
                  (Ne.symm fun h0 => y.2.2 ((hd_sphericalArcDist_eq_zero_iff _ _).mp h0))
                have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [y.2.1])
                have hcos : ⟪x₀.toSphere.1, y.1.1⟫_ℝ = Real.cos r := by
                  rw [real_inner_comm]; exact (Real.cos_arccos (hd_inner_mem_Icc_of_sphere y.1 x₀.toSphere).1 (hd_inner_mem_Icc_of_sphere y.1 x₀.toSphere).2).symm
                change Real.cos r • x₀.toSphere.1 + Real.sin r • (e_x ((Real.sin r)⁻¹ • e_x.symm _)).1 = y.1.1
                rw [map_smul, e_x.apply_symm_apply]
                change Real.cos r • x₀.toSphere.1 + Real.sin r • ((Real.sin r)⁻¹ • (y.1.1 - ⟪x₀.toSphere.1, y.1.1⟫_ℝ • x₀.toSphere.1)) = y.1.1
                rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, hcos]; abel
              continuous_toFun := hΨ_cont.subtype_mk _
              continuous_invFun := hΨ_inv_cont }
          exact hUp_open.isOpenEmbedding_subtypeVal.comp h_homeo.isOpenEmbedding
        exact hΨ_emb.measurableEmbedding.measurableSet_image.mpr hB_img_meas
      have hpre_eq : (fun x : PathMetric D.toOpenDomain => x.val.toSphere) ⁻¹' (Ψ '' (emb_toS '' B)) =
          (fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
            (⟨sphConePt x₀ e_x rω.1.1 rω.2.val, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
              PathMetric D.toOpenDomain)) '' B := by
        rw [← hD_img_eq, Set.preimage_image_eq _ hemb_D.injective]
      rw [← hpre_eq]; exact hemb_D.measurable hΨ_meas
    rw [Measure.comap_apply _ hemb_D.injective (fun s hs => hemb_D.measurableSet_image.mpr hs) _ hB_D_meas,
      hD_img_eq]
    have hpol := spherical_polar_measure_eq x₀.toSphere e_x (by positivity : 0 < r₄) hrad_le_pi2
      (emb_toS '' B) hB_img_meas
    have hpol_eq : ((sphericalConeRadialMeasure (k + 2) r₄).prod (sphSurfMeasure (k + 1))) (emb_toS '' B) =
        ((sphericalConeRadialMeasure (k + 2) r₄).prod
          (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1)))) B := by
      haveI : SFinite (sphSurfMeasure (k + 1)) := by
        have : IsFiniteMeasure (sphSurfMeasure (k + 1)) := ⟨sphSurfMeasure_univ_lt_top (k + 1)⟩; infer_instance
      haveI : SFinite (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1))) := by
        have : IsFiniteMeasure (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1))) := by
          constructor
          rw [Measure.comap_apply _ hemb_Λ.injective (fun s hs => hemb_Λ.measurableSet_image.mpr hs) _ MeasurableSet.univ]
          exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (sphSurfMeasure_univ_lt_top (k + 1))
        infer_instance
      rw [Measure.prod_apply hB_img_meas, Measure.prod_apply hB]
      refine lintegral_congr fun r => ?_
      have hsec_meas : MeasurableSet (Prod.mk r ⁻¹' B) := hB.preimage (measurable_const.prodMk measurable_id)
      have hsec_eq : Prod.mk r ⁻¹' (emb_toS '' B) = (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) '' (Prod.mk r ⁻¹' B) := by
        ext u; simp only [Set.mem_preimage, Set.mem_image, Prod.exists]
        constructor
        · rintro ⟨r', ω, hB', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨ω, hB', rfl⟩
        · rintro ⟨ω, hB', rfl⟩; exact ⟨r, ω, hB', rfl⟩
      rw [hsec_eq, Measure.comap_apply _ hemb_Λ.injective (fun s hs => hemb_Λ.measurableSet_image.mpr hs) _ hsec_meas]
    exact hpol.trans hpol_eq
  -- Combine both sheets!
  change sphericalDoubleVol D P_D S_img = _
  conv_lhs => unfold sphericalDoubleVol
  rw [add_apply, hmap_l, hmap_r, hpre_l, hpre_r,
    hsheet_eval (φ_l ⁻¹' A) (hφl_emb.measurable hA),
    hsheet_eval (φ_r ⁻¹' A) (hφr_emb.measurable hA)]
  -- On the RHS, `sphericalDoubleVol Λ P_Λ = map (inl ∘ ofPt) μ_Λ + map (inr ∘ ofPt) μ_Λ`!
  let μ_Λ : Measure (PathMetric Λ.toOpenDomain) :=
    Measure.comap (fun x => x.val.toSphere) (sphSurfMeasure (k + 1))
  haveI : IsFiniteMeasure μ_Λ := by
    constructor
    rw [Measure.comap_apply _ hemb_Λ.injective (fun s hs => hemb_Λ.measurableSet_image.mpr hs) _ MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (sphSurfMeasure_univ_lt_top (k + 1))
  have hprod_add : ((sphericalConeRadialMeasure (k + 2) r₄).prod (sphericalDoubleVol Λ P_Λ)) A =
      ((sphericalConeRadialMeasure (k + 2) r₄).prod (Measure.map (fun x => HeronDouble.inl (PathCompletion.ofPt x)) μ_Λ)) A +
      ((sphericalConeRadialMeasure (k + 2) r₄).prod (Measure.map (fun x => HeronDouble.inr (PathCompletion.ofPt x)) μ_Λ)) A := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA, Measure.prod_apply hA, ← lintegral_add_left]
    · rfl
    · exact measurable_measure_prodMk_left hA
  rw [hprod_add]
  congr 1
  · rw [Measure.prod_apply (hφl_emb.measurable hA), Measure.prod_apply hA]
    refine lintegral_congr fun r => ?_
    rw [(measurableEmbedding_inl_ofPt Λ.toOpenDomain P_Λ).map_apply]; rfl
  · rw [Measure.prod_apply (hφr_emb.measurable hA), Measure.prod_apply hA]
    refine lintegral_congr fun r => ?_
    rw [(measurableEmbedding_inr_ofPt Λ.toOpenDomain P_Λ).map_apply]; rfl

/-- Exact cone product volume identity for `sphericalDoubleVol` on a lifted spherical cone chart! -/
theorem sphericalDoubleVol_cone {k : ℕ} (D : ProperSphericalDomain (k + 2))
    (Λ : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    [CompactSpace (PathCompletion Λ.toOpenDomain)]
    (P_D : BoundaryPair (PathCompletion D.toOpenDomain))
    (P_Λ : BoundaryPair (PathCompletion Λ.toOpenDomain))
    (hPD_B : P_D.B = PathCompletion.bdry D.toOpenDomain)
    (hPΛ_B : P_Λ.B = PathCompletion.bdry Λ.toOpenDomain)
    {x₀ : ArcSphere (k + 2)} {e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x₀.toSphere.1)ᗮ}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → sphConePt x₀ e_x r ω ∈ D.U)
    {p : PathCompletion D.toOpenDomain} (hp : p ∈ P_D.B)
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_apex : e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none)
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨sphConePt x₀ e_x r.1 ω.val, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D.toOpenDomain) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_rad : ∀ a : Metric.ball p (ρ / 2),
      (e a = none → dist a.1 p = 0) ∧ ∀ r ω, e a = some (r, ω) → dist a.1 p = r.1)
    (he_B : ∀ a : Metric.ball p (ρ / 2),
      a.1 ∈ P_D.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathCompletion Λ.toOpenDomain),
        e a = some (r, ω) ∧ ω ∈ P_Λ.B)
    (A : Set (Set.Ioo (0 : ℝ) (ρ / 4) × HeronDouble P_Λ)) (hA : MeasurableSet A) :
    let E := HeronDouble.liftConeEquiv P_D P_Λ hp (half_pos hρ) e he_apex
      (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_B
    let E' : Metric.ball (HeronDouble.inl p : HeronDouble P_D) (ρ / 4) ≃
        ConePt (HeronDouble P_Λ) (ρ / 4) := by
      have hsub : ρ / 2 / 2 = ρ / 4 := by ring
      exact hsub ▸ E
    sphericalDoubleVol D P_D (Subtype.val '' (E'.symm '' (Option.some '' A))) =
      ((sphericalConeRadialMeasure (k + 2) (ρ / 4)).prod (sphericalDoubleVol Λ P_Λ)) A := by
  exact sphericalDoubleVol_cone_at_radius D Λ P_D P_Λ hPD_B hPΛ_B hρ hρ_lt hC_sub hp e he_apex he_ofPt he_rad he_B
    (ρ / 4) (by ring) A hA

/-- Volume identity with the final radius named before applying the lifted charts. -/
theorem euclideanDoubleVol_cone_at_radius {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    (Λ : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D)]
    [CompactSpace (PathCompletion Λ.toOpenDomain)]
    (P_D : BoundaryPair (PathCompletion D))
    (P_Λ : BoundaryPair (PathCompletion Λ.toOpenDomain))
    (hPD_B : P_D.B = PathCompletion.bdry D)
    (hPΛ_B : P_Λ.B = PathCompletion.bdry Λ.toOpenDomain)
    {x₀ : EuclideanVec (k + 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → x₀ + r • ω.toSphere.1 ∈ D.U)
    {p : PathCompletion D} (hp : p ∈ P_D.B)
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_apex : e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none)
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_rad : ∀ a : Metric.ball p (ρ / 2),
      (e a = none → dist a.1 p = 0) ∧ ∀ r ω, e a = some (r, ω) → dist a.1 p = r.1)
    (he_B : ∀ a : Metric.ball p (ρ / 2),
      a.1 ∈ P_D.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathCompletion Λ.toOpenDomain),
        e a = some (r, ω) ∧ ω ∈ P_Λ.B)
    (r₄ : ℝ) (hsub : ρ / 2 / 2 = r₄)
    (A : Set (Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ)) (hA : MeasurableSet A) :
    let E := HeronDouble.liftConeEquiv P_D P_Λ hp (half_pos hρ) e he_apex
      (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_B
    let E' : Metric.ball (HeronDouble.inl p : HeronDouble P_D) r₄ ≃
        ConePt (HeronDouble P_Λ) r₄ := by
      -- Match the quarter-radius specialization so checking it need not unfold the lifted map.
      have h : ρ / 2 / 2 = r₄ := hsub
      exact h ▸ E
    euclideanDoubleVol D P_D (Subtype.val '' (E'.symm '' (Option.some '' A))) =
      ((euclideanConeRadialMeasure (k + 2) r₄).prod (sphericalDoubleVol Λ P_Λ)) A := by
  have hr₄ : 0 < r₄ := by linarith
  intro E E'
  haveI : SFinite (euclideanConeRadialMeasure (k + 2) r₄) := by
    unfold euclideanConeRadialMeasure
    have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) r₄ → ℝ)
        ((volume.restrict (Ioo 0 r₄)).withDensity (fun r => ENNReal.ofReal (r ^ (k + 1))))) := by
      constructor
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => isOpen_Ioo.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Set.image_univ, Subtype.range_coe, withDensity_apply _ measurableSet_Ioo]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2.le (k + 1))) ?_
      rw [setLIntegral_const, Measure.restrict_apply_self, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    infer_instance
  haveI : IsFiniteMeasure (sphericalDoubleVol Λ P_Λ) := isFiniteMeasure_sphericalDoubleVol Λ P_Λ
  have hE'_symm_some : ∀ (r : Set.Ioo (0 : ℝ) r₄) (ω : PathCompletion Λ.toOpenDomain) (b : Bool),
      (E'.symm (some (r, HeronDouble.mk ω b))).1 =
        HeronDouble.mk (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 b := by
    intro r ω b
    rw [(coneEquiv_radius_cast hsub E).2.1 r (HeronDouble.mk ω b)]
    exact HeronDouble.liftConeEquiv_symm_some P_D P_Λ hp (half_pos hρ) e he_apex
      (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_B
      ⟨r.1, r.2.1, hsub.symm ▸ r.2.2⟩ ω b
  have hE'_ofPt : ∀ (r : Set.Ioo (0 : ℝ) r₄) (ω : PathMetric Λ.toOpenDomain) (b : Bool),
      (E'.symm (some (r, HeronDouble.mk (PathCompletion.ofPt ω) b))).1 =
        HeronDouble.mk (PathCompletion.ofPt
          (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
            PathMetric D)) b := by
    intro r ω b
    rw [hE'_symm_some r (PathCompletion.ofPt ω) b]
    obtain ⟨hx, heq⟩ := he_ofPt ⟨r.1, r.2.1, by linarith [r.2.2]⟩ ω
    have hsym : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, PathCompletion.ofPt ω))).1 =
        PathCompletion.ofPt ⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ := by
      have := congrArg (fun z => (e.symm z).1) heq.symm; simpa using this
    rw [hsym]
  let Ψ : Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 → EuclideanVec (k + 2) :=
    fun rω => x₀ + rω.1.1 • rω.2.1
  let φ_l : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain → Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ :=
    fun rω => (rω.1, HeronDouble.inl (PathCompletion.ofPt rω.2))
  let φ_r : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain → Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ :=
    fun rω => (rω.1, HeronDouble.inr (PathCompletion.ofPt rω.2))
  have hφl_emb : MeasurableEmbedding φ_l := MeasurableEmbedding.id.prodMap (measurableEmbedding_inl_ofPt Λ.toOpenDomain P_Λ)
  have hφr_emb : MeasurableEmbedding φ_r := MeasurableEmbedding.id.prodMap (measurableEmbedding_inr_ofPt Λ.toOpenDomain P_Λ)
  let emb_toS : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain →
      Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 :=
    fun rω => (rω.1, rω.2.val.toSphere)
  have hemb_toS : MeasurableEmbedding emb_toS :=
    MeasurableEmbedding.id.prodMap (isOpenEmbedding_pathMetric_toSphere Λ).measurableEmbedding
  let S_img : Set (HeronDouble P_D) := Subtype.val '' (E'.symm '' (Option.some '' A))
  have hmap_l := (measurableEmbedding_inl_ofPt D P_D).map_apply
    (μ := Measure.comap (fun x : PathMetric D => x.val) (volume : Measure (EuclideanVec (k + 2)))) S_img
  have hmap_r := (measurableEmbedding_inr_ofPt D P_D).map_apply
    (μ := Measure.comap (fun x : PathMetric D => x.val) (volume : Measure (EuclideanVec (k + 2)))) S_img
  have hpre_l : (fun x : PathMetric D => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P_D)) ⁻¹' S_img =
      (fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
        (⟨x₀ + rω.1.1 • rω.2.val.toSphere.1, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
          PathMetric D)) '' (φ_l ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, S_img, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨z, ⟨_, ⟨r, ζ, hrζA, rfl⟩, rfl⟩, hz_eq⟩
      refine Quotient.inductionOn ζ (fun ⟨ω, b⟩ hrζA hz_eq => ?_) hrζA hz_eq
      change (E'.symm (some (r, HeronDouble.mk ω b))).1 = _ at hz_eq
      rw [hE'_symm_some r ω b] at hz_eq
      have hnotB : PathCompletion.ofPt x ∉ P_D.B := by rw [hPD_B]; exact fun h => h ⟨x, rfl⟩
      have hmk := HeronDouble.mk_eq_iff.mp hz_eq
      have hb_false : b = false := by
        rcases hmk.2 with hb | hB
        · exact hb
        · exfalso; exact hnotB (hmk.1 ▸ hB)
      subst hb_false
      have hω_notB : ω ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB => by
        have hxB : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 ∈ P_D.B :=
          (he_B _).mpr (Or.inr ⟨⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω, e.apply_symm_apply _, hPΛ_B.symm ▸ hB⟩)
        exact hnotB (hmk.1 ▸ hxB)
      obtain ⟨ω₀, hω₀⟩ : ω ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hω_notB
      subst hω₀
      refine ⟨r, ω₀, hrζA, ?_⟩
      obtain ⟨hx', heq'⟩ := he_ofPt ⟨r.1, r.2.1, by linarith [r.2.2]⟩ ω₀
      have hsym : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, PathCompletion.ofPt ω₀))).1 =
          PathCompletion.ofPt ⟨x₀ + r.1 • ω₀.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω₀.val ω₀.mem⟩ := by
        have := congrArg (fun a => (e.symm a).1) heq'.symm; simpa using this
      rw [hsym] at hmk
      exact (PathCompletion.isometry_ofPt D).injective hmk.1
    · rintro ⟨r, ω₀, hrωA, rfl⟩
      refine ⟨E'.symm (some (r, HeronDouble.inl (PathCompletion.ofPt ω₀))),
        ⟨some (r, HeronDouble.inl (PathCompletion.ofPt ω₀)), ⟨r, HeronDouble.inl (PathCompletion.ofPt ω₀), hrωA, rfl⟩, rfl⟩, ?_⟩
      exact hE'_ofPt r ω₀ false
  have hpre_r : (fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P_D)) ⁻¹' S_img =
      (fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
        (⟨x₀ + rω.1.1 • rω.2.val.toSphere.1, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
          PathMetric D)) '' (φ_r ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, S_img, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨z, ⟨_, ⟨r, ζ, hrζA, rfl⟩, rfl⟩, hz_eq⟩
      refine Quotient.inductionOn ζ (fun ⟨ω, b⟩ hrζA hz_eq => ?_) hrζA hz_eq
      change (E'.symm (some (r, HeronDouble.mk ω b))).1 = _ at hz_eq
      rw [hE'_symm_some r ω b] at hz_eq
      have hnotB : PathCompletion.ofPt x ∉ P_D.B := by rw [hPD_B]; exact fun h => h ⟨x, rfl⟩
      have hmk := HeronDouble.mk_eq_iff.mp hz_eq
      have hb_true : b = true := by
        rcases hmk.2 with hb | hB
        · exact hb
        · exfalso; exact hnotB (hmk.1 ▸ hB)
      subst hb_true
      have hω_notB : ω ∉ PathCompletion.bdry Λ.toOpenDomain := fun hB => by
        have hxB : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 ∈ P_D.B :=
          (he_B _).mpr (Or.inr ⟨⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω, e.apply_symm_apply _, hPΛ_B.symm ▸ hB⟩)
        exact hnotB (hmk.1 ▸ hxB)
      obtain ⟨ω₀, hω₀⟩ : ω ∈ Set.range (PathCompletion.ofPt : PathMetric Λ.toOpenDomain → _) := by
        simpa [PathCompletion.bdry] using hω_notB
      subst hω₀
      refine ⟨r, ω₀, hrζA, ?_⟩
      obtain ⟨hx', heq'⟩ := he_ofPt ⟨r.1, r.2.1, by linarith [r.2.2]⟩ ω₀
      have hsym : (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, PathCompletion.ofPt ω₀))).1 =
          PathCompletion.ofPt ⟨x₀ + r.1 • ω₀.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω₀.val ω₀.mem⟩ := by
        have := congrArg (fun a => (e.symm a).1) heq'.symm; simpa using this
      rw [hsym] at hmk
      exact (PathCompletion.isometry_ofPt D).injective hmk.1
    · rintro ⟨r, ω₀, hrωA, rfl⟩
      refine ⟨E'.symm (some (r, HeronDouble.inr (PathCompletion.ofPt ω₀))),
        ⟨some (r, HeronDouble.inr (PathCompletion.ofPt ω₀)), ⟨r, HeronDouble.inr (PathCompletion.ofPt ω₀), hrωA, rfl⟩, rfl⟩, ?_⟩
      exact hE'_ofPt r ω₀ true
  have hemb_D := (isOpenEmbedding_pathMetric_euclid D).measurableEmbedding
  have hemb_Λ := (isOpenEmbedding_pathMetric_toSphere Λ).measurableEmbedding
  have hΨ_emb : MeasurableEmbedding Ψ := by
    let e0 := (homeomorphUnitSphereProd (EuclideanVec (k + 2))).symm
    let ι : Set.Ioo (0 : ℝ) r₄ × Metric.sphere (0 : EuclideanVec (k + 2)) 1 →
        Metric.sphere (0 : EuclideanVec (k + 2)) 1 × Set.Ioi (0 : ℝ) := fun x => (x.2, ⟨x.1.1, x.1.2.1⟩)
    have hι_open : Topology.IsOpenEmbedding ι := by
      let swap := Homeomorph.prodComm (Set.Ioo (0 : ℝ) r₄) (Metric.sphere (0 : EuclideanVec (k + 2)) 1)
      let inc : Set.Ioo (0 : ℝ) r₄ → Set.Ioi (0 : ℝ) := fun r => ⟨r.1, r.2.1⟩
      have hinc_open : Topology.IsOpenEmbedding inc :=
        Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
          (continuous_subtypeVal.subtype_mk _) (fun a b h => Subtype.ext (congrArg (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) h))
          (fun U hU => by
            rw [Metric.isOpen_iff] at hU ⊢
            rintro _ ⟨r, hrU, rfl⟩
            obtain ⟨ε, hε, hball⟩ := hU r hrU
            refine ⟨min ε (r₄ - r.1), lt_min hε (sub_pos.mpr r.2.2), fun s hs => ?_⟩
            have hs_lt : s.1 < r₄ := by
              have := Metric.mem_ball.mp hs; rw [Subtype.dist_eq, Real.dist_eq] at this
              linarith [(abs_lt.mp this).2, min_le_right ε (r₄ - r.1)]
            exact ⟨⟨s.1, s.2, hs_lt⟩, hball (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _)), Subtype.ext rfl⟩)
      exact (Topology.IsOpenEmbedding.id.prodMap hinc_open).comp swap.isOpenEmbedding
    have hΨ_eq : Ψ = (fun y => x₀ + y) ∘ Subtype.val ∘ e0 ∘ ι := by
      funext ⟨r, u⟩; simp [Ψ, e0, ι, homeomorphUnitSphereProd]
    rw [hΨ_eq]
    exact (Homeomorph.addLeft x₀).isOpenEmbedding.measurableEmbedding.comp
      ((isOpen_compl_singleton.isOpenEmbedding_subtypeVal.measurableEmbedding).comp
        (e0.isOpenEmbedding.measurableEmbedding.comp hι_open.measurableEmbedding))
  have hsheet_eval : ∀ (B : Set (Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain)),
      MeasurableSet B →
      Measure.comap (fun x : PathMetric D => x.val) (volume : Measure (EuclideanVec (k + 2)))
        ((fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
          (⟨x₀ + rω.1.1 • rω.2.val.toSphere.1, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
            PathMetric D)) '' B) =
      ((euclideanConeRadialMeasure (k + 2) r₄).prod
        (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1)))) B := by
    intro B hB
    have hB_img_meas : MeasurableSet (emb_toS '' B) := hemb_toS.measurableSet_image.mpr hB
    have hD_img_eq : (fun x : PathMetric D => x.val) ''
        ((fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
          (⟨x₀ + rω.1.1 • rω.2.val.toSphere.1, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
            PathMetric D)) '' B) = Ψ '' (emb_toS '' B) := by
      ext u; simp only [Set.mem_image, Prod.exists]; constructor
      · rintro ⟨_, ⟨r, ω, hB', rfl⟩, rfl⟩; exact ⟨r, ω.val.toSphere, ⟨r, ω, hB', rfl⟩, rfl⟩
      · rintro ⟨r, v, ⟨r', ω, hB', heq⟩, rfl⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨_, ⟨r', ω, hB', rfl⟩, rfl⟩
    have hB_D_meas : MeasurableSet ((fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
          (⟨x₀ + rω.1.1 • rω.2.val.toSphere.1, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
            PathMetric D)) '' B) := by
      have hpre_eq : (fun x : PathMetric D => x.val) ⁻¹' (Ψ '' (emb_toS '' B)) =
          (fun rω : Set.Ioo (0 : ℝ) r₄ × PathMetric Λ.toOpenDomain =>
            (⟨x₀ + rω.1.1 • rω.2.val.toSphere.1, hC_sub rω.1.1 rω.1.2.1 (by linarith [rω.1.2.2]) rω.2.val rω.2.mem⟩ :
              PathMetric D)) '' B := by
        rw [← hD_img_eq, Set.preimage_image_eq _ hemb_D.injective]
      rw [← hpre_eq]; exact hemb_D.measurable (hΨ_emb.measurableSet_image.mpr hB_img_meas)
    rw [Measure.comap_apply _ hemb_D.injective (fun s hs => hemb_D.measurableSet_image.mpr hs) _ hB_D_meas, hD_img_eq]
    have hpol := euclidean_polar_measure_eq x₀ (by positivity : 0 < r₄) (emb_toS '' B) hB_img_meas
    have hpol_eq : ((euclideanConeRadialMeasure (k + 2) r₄).prod (sphSurfMeasure (k + 1))) (emb_toS '' B) =
        ((euclideanConeRadialMeasure (k + 2) r₄).prod
          (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1)))) B := by
      haveI : SFinite (sphSurfMeasure (k + 1)) := by
        have : IsFiniteMeasure (sphSurfMeasure (k + 1)) := ⟨sphSurfMeasure_univ_lt_top (k + 1)⟩; infer_instance
      haveI : SFinite (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1))) := by
        have : IsFiniteMeasure (Measure.comap (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) (sphSurfMeasure (k + 1))) := by
          constructor
          rw [Measure.comap_apply _ hemb_Λ.injective (fun s hs => hemb_Λ.measurableSet_image.mpr hs) _ MeasurableSet.univ]
          exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (sphSurfMeasure_univ_lt_top (k + 1))
        infer_instance
      rw [Measure.prod_apply hB_img_meas, Measure.prod_apply hB]
      refine lintegral_congr fun r => ?_
      have hsec_meas : MeasurableSet (Prod.mk r ⁻¹' B) := hB.preimage (measurable_const.prodMk measurable_id)
      have hsec_eq : Prod.mk r ⁻¹' (emb_toS '' B) = (fun x : PathMetric Λ.toOpenDomain => x.val.toSphere) '' (Prod.mk r ⁻¹' B) := by
        ext u; simp only [Set.mem_preimage, Set.mem_image, Prod.exists]
        constructor
        · rintro ⟨r', ω, hB', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨ω, hB', rfl⟩
        · rintro ⟨ω, hB', rfl⟩; exact ⟨r, ω, hB', rfl⟩
      rw [hsec_eq, Measure.comap_apply _ hemb_Λ.injective (fun s hs => hemb_Λ.measurableSet_image.mpr hs) _ hsec_meas]
    exact hpol.trans hpol_eq
  change euclideanDoubleVol D P_D S_img = _
  unfold euclideanDoubleVol
  rw [add_apply, hmap_l, hmap_r, hpre_l, hpre_r,
    hsheet_eval (φ_l ⁻¹' A) (hφl_emb.measurable hA),
    hsheet_eval (φ_r ⁻¹' A) (hφr_emb.measurable hA)]
  let μ_Λ : Measure (PathMetric Λ.toOpenDomain) :=
    Measure.comap (fun x => x.val.toSphere) (sphSurfMeasure (k + 1))
  haveI : IsFiniteMeasure μ_Λ := by
    constructor
    rw [Measure.comap_apply _ hemb_Λ.injective (fun s hs => hemb_Λ.measurableSet_image.mpr hs) _ MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (sphSurfMeasure_univ_lt_top (k + 1))
  have hprod_add : ((euclideanConeRadialMeasure (k + 2) r₄).prod (sphericalDoubleVol Λ P_Λ)) A =
      ((euclideanConeRadialMeasure (k + 2) r₄).prod (Measure.map (fun x => HeronDouble.inl (PathCompletion.ofPt x)) μ_Λ)) A +
      ((euclideanConeRadialMeasure (k + 2) r₄).prod (Measure.map (fun x => HeronDouble.inr (PathCompletion.ofPt x)) μ_Λ)) A := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA, Measure.prod_apply hA, ← lintegral_add_left]
    · rfl
    · exact measurable_measure_prodMk_left hA
  rw [hprod_add]
  congr 1
  · rw [Measure.prod_apply (hφl_emb.measurable hA), Measure.prod_apply hA]
    refine lintegral_congr fun r => ?_
    rw [(measurableEmbedding_inl_ofPt Λ.toOpenDomain P_Λ).map_apply]; rfl
  · rw [Measure.prod_apply (hφr_emb.measurable hA), Measure.prod_apply hA]
    refine lintegral_congr fun r => ?_
    rw [(measurableEmbedding_inr_ofPt Λ.toOpenDomain P_Λ).map_apply]; rfl

/-- Exact cone product volume identity for `euclideanDoubleVol` on a lifted Euclidean cone chart! -/
theorem euclideanDoubleVol_cone {k : ℕ} (D : OpenDomain (euclidAmbient (k + 2)))
    (Λ : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D)]
    [CompactSpace (PathCompletion Λ.toOpenDomain)]
    (P_D : BoundaryPair (PathCompletion D))
    (P_Λ : BoundaryPair (PathCompletion Λ.toOpenDomain))
    (hPD_B : P_D.B = PathCompletion.bdry D)
    (hPΛ_B : P_Λ.B = PathCompletion.bdry Λ.toOpenDomain)
    {x₀ : EuclideanVec (k + 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U → x₀ + r • ω.toSphere.1 ∈ D.U)
    {p : PathCompletion D} (hp : p ∈ P_D.B)
    (e : Metric.ball p (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2))
    (he_apex : e ⟨p, Metric.mem_ball_self (half_pos hρ)⟩ = none)
    (he_ofPt : ∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
      ∃ hx : PathCompletion.ofPt (⟨x₀ + r.1 • ω.val.toSphere.1, hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
          PathMetric D) ∈ Metric.ball p (ρ / 2),
        e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω))
    (he_rad : ∀ a : Metric.ball p (ρ / 2),
      (e a = none → dist a.1 p = 0) ∧ ∀ r ω, e a = some (r, ω) → dist a.1 p = r.1)
    (he_B : ∀ a : Metric.ball p (ρ / 2),
      a.1 ∈ P_D.B ↔ e a = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathCompletion Λ.toOpenDomain),
        e a = some (r, ω) ∧ ω ∈ P_Λ.B)
    (A : Set (Set.Ioo (0 : ℝ) (ρ / 4) × HeronDouble P_Λ)) (hA : MeasurableSet A) :
    let E := HeronDouble.liftConeEquiv P_D P_Λ hp (half_pos hρ) e he_apex
      (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_B
    let E' : Metric.ball (HeronDouble.inl p : HeronDouble P_D) (ρ / 4) ≃
        ConePt (HeronDouble P_Λ) (ρ / 4) := by
      have hsub : ρ / 2 / 2 = ρ / 4 := by ring
      exact hsub ▸ E
    euclideanDoubleVol D P_D (Subtype.val '' (E'.symm '' (Option.some '' A))) =
      ((euclideanConeRadialMeasure (k + 2) (ρ / 4)).prod (sphericalDoubleVol Λ P_Λ)) A := by
  exact euclideanDoubleVol_cone_at_radius D Λ P_D P_Λ hPD_B hPΛ_B hρ hC_sub hp e he_apex he_ofPt he_rad he_B
    (ρ / 4) (by ring) A hA

end DoubleVolumes

/-! ## Section 2: Compactness of Cone Closed Balls (Spherical & Euclidean) -/

section ConeCompactness

/-- If `e : Metric.ball p ρ ≃ ConePt Λ ρ` is a spherical cone isometry over a compact link `Λ`,
    then `Metric.closedBall p (ρ / 2)` is compact! -/
lemma isCompact_closedBall_of_sphericalCone {X Λ : Type*} [MetricSpace X] [MetricSpace Λ]
    [CompactSpace Λ] [Nonempty Λ] {p : X} {ρ : ℝ} (hρ : 0 < ρ)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = sphericalConeDist (e a) (e b)) :
    IsCompact (Metric.closedBall p (ρ / 2)) := by
  let f : Set.Icc (0 : ℝ) (ρ / 2) × Λ → X := fun rω =>
    if hr : 0 < rω.1.1 then
      (e.symm (some (⟨rω.1.1, hr, lt_of_le_of_lt rω.1.2.2 (half_lt_self hρ)⟩, rω.2))).1
    else p
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro ⟨r₀, ω₀⟩ ε hε
    by_cases hr0 : r₀.1 = 0
    · refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, fun ⟨r, ω⟩ hdist => ?_⟩
      have hr_lt : r.1 < ε / 2 := by
        have h1 : dist r r₀ < min (ε / 2) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
        rw [Subtype.dist_eq, Real.dist_eq, hr0, sub_zero, abs_of_nonneg r.2.1] at h1
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hfp : f (r₀, ω₀) = p := by simp [f, hr0]
      rw [hfp]
      by_cases hrp : 0 < r.1
      · simp only [f, hrp, ↓reduceDIte]
        have h := he_isom (e.symm (some (⟨r.1, hrp, lt_of_le_of_lt r.2.2 (half_lt_self hρ)⟩, ω))) ⟨p, Metric.mem_ball_self hρ⟩
        simp only [e.apply_symm_apply, he_apex, sphericalConeDist] at h
        rw [h]; linarith
      · simp only [f, hrp, ↓reduceDIte, dist_self]; exact hε
    · have hr0_pos : 0 < r₀.1 := lt_of_le_of_ne r₀.2.1 (Ne.symm hr0)
      have hcont_cd : Continuous (fun q : ℝ × ℝ × ℝ => sphericalConeDistFormula q.1 q.2.1 q.2.2) := by
        unfold sphericalConeDistFormula
        exact Real.continuous_arccos.comp
          (((Real.continuous_cos.comp continuous_fst).mul
            (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))).add
           (((Real.continuous_sin.comp continuous_fst).mul
             (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
            (Real.continuous_cos.comp ((continuous_snd.comp continuous_snd).min continuous_const))))
      have h0_val : sphericalConeDistFormula r₀.1 r₀.1 0 = 0 := by
        unfold sphericalConeDistFormula
        rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one]
        rw [show Real.cos r₀.1 * Real.cos r₀.1 + Real.sin r₀.1 * Real.sin r₀.1 = 1 by nlinarith [Real.sin_sq_add_cos_sq r₀.1],
          Real.arccos_one]
      obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.continuousAt_iff.mp (hcont_cd.continuousAt (x := (r₀.1, r₀.1, 0))) ε hε
      set δ := min δ₁ (r₀.1 / 2)
      refine ⟨δ, lt_min hδ₁ (half_pos hr0_pos), fun ⟨r, ω⟩ hdist => ?_⟩
      have hr_dist : |r.1 - r₀.1| < δ := by
        have := lt_of_le_of_lt (le_max_left _ _) hdist; rwa [Subtype.dist_eq, Real.dist_eq] at this
      have hω_dist : dist ω ω₀ < δ := lt_of_le_of_lt (le_max_right _ _) hdist
      have hr_pos : 0 < r.1 := by linarith [(abs_lt.mp hr_dist).1, min_le_right δ₁ (r₀.1 / 2)]
      simp only [f, hr_pos, hr0_pos, ↓reduceDIte]
      rw [he_isom, e.apply_symm_apply, e.apply_symm_apply]
      change sphericalConeDistFormula r.1 r₀.1 (dist ω ω₀) < ε
      have harg_dist : dist (r.1, r₀.1, dist ω ω₀) (r₀.1, r₀.1, 0) < δ₁ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          sub_zero, abs_of_nonneg dist_nonneg]
        exact max_lt (lt_of_lt_of_le hr_dist (min_le_left _ _))
          (max_lt hδ₁ (lt_of_lt_of_le hω_dist (min_le_left _ _)))
      have hres := hδ₁_lt harg_dist
      rw [h0_val, Real.dist_eq, sub_zero, abs_of_nonneg (by unfold sphericalConeDistFormula; exact Real.arccos_nonneg _)] at hres
      exact hres
  have him : f '' Set.univ = Metric.closedBall p (ρ / 2) := by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Metric.mem_closedBall]
    constructor
    · rintro ⟨⟨r, ω⟩, rfl⟩
      by_cases hr : 0 < r.1
      · simp only [f, hr, ↓reduceDIte]
        have h := he_isom (e.symm (some (⟨r.1, hr, lt_of_le_of_lt r.2.2 (half_lt_self hρ)⟩, ω))) ⟨p, Metric.mem_ball_self hρ⟩
        simp only [e.apply_symm_apply, he_apex, sphericalConeDist] at h
        rw [h]; exact r.2.2
      · simp only [f, hr, ↓reduceDIte, dist_self]; exact (half_pos hρ).le
    · intro hle
      have hx_ball : x ∈ Metric.ball p ρ := Metric.mem_ball.mpr (lt_of_le_of_lt hle (half_lt_self hρ))
      rcases he : e ⟨x, hx_ball⟩ with _ | ⟨r, ω⟩
      · have hxp : x = p := congrArg Subtype.val (e.injective (he.trans he_apex.symm))
        obtain ⟨ω₀⟩ := ‹Nonempty Λ›
        refine ⟨(⟨0, le_rfl, (half_pos hρ).le⟩, ω₀), ?_⟩
        simp [f, hxp]
      · have hr_le : r.1 ≤ ρ / 2 := by
          have h := he_isom ⟨x, hx_ball⟩ ⟨p, Metric.mem_ball_self hρ⟩
          simp only [he, he_apex, sphericalConeDist] at h; linarith
        refine ⟨(⟨r.1, r.2.1.le, hr_le⟩, ω), ?_⟩
        simp only [f, r.2.1, ↓reduceDIte]
        have heq : (⟨r.1, r.2.1, lt_of_le_of_lt hr_le (half_lt_self hρ)⟩ : Set.Ioo (0 : ℝ) ρ) = r := Subtype.ext rfl
        rw [heq, ← he, e.symm_apply_apply]
  rw [← him]
  exact isCompact_univ.image hf_cont

/-- Euclidean analogue: if `e : Metric.ball p ρ ≃ ConePt Λ ρ` is a Euclidean cone isometry over a
    compact link `Λ`, then `Metric.closedBall p (ρ / 2)` is compact! -/
lemma isCompact_closedBall_of_euclideanCone {X Λ : Type*} [MetricSpace X] [MetricSpace Λ]
    [CompactSpace Λ] [Nonempty Λ] {p : X} {ρ : ℝ} (hρ : 0 < ρ)
    (e : Metric.ball p ρ ≃ ConePt Λ ρ)
    (he_apex : e ⟨p, Metric.mem_ball_self hρ⟩ = none)
    (he_isom : ∀ a b : Metric.ball p ρ, dist a.1 b.1 = euclideanConeDist (e a) (e b)) :
    IsCompact (Metric.closedBall p (ρ / 2)) := by
  let f : Set.Icc (0 : ℝ) (ρ / 2) × Λ → X := fun rω =>
    if hr : 0 < rω.1.1 then
      (e.symm (some (⟨rω.1.1, hr, lt_of_le_of_lt rω.1.2.2 (half_lt_self hρ)⟩, rω.2))).1
    else p
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro ⟨r₀, ω₀⟩ ε hε
    by_cases hr0 : r₀.1 = 0
    · refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, fun ⟨r, ω⟩ hdist => ?_⟩
      have hr_lt : r.1 < ε / 2 := by
        have h1 : dist r r₀ < min (ε / 2) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
        rw [Subtype.dist_eq, Real.dist_eq, hr0, sub_zero, abs_of_nonneg r.2.1] at h1
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hfp : f (r₀, ω₀) = p := by simp [f, hr0]
      rw [hfp]
      by_cases hrp : 0 < r.1
      · simp only [f, hrp, ↓reduceDIte]
        have h := he_isom (e.symm (some (⟨r.1, hrp, lt_of_le_of_lt r.2.2 (half_lt_self hρ)⟩, ω))) ⟨p, Metric.mem_ball_self hρ⟩
        simp only [e.apply_symm_apply, he_apex, euclideanConeDist] at h
        rw [h]; linarith
      · simp only [f, hrp, ↓reduceDIte, dist_self]; exact hε
    · have hr0_pos : 0 < r₀.1 := lt_of_le_of_ne r₀.2.1 (Ne.symm hr0)
      have hcont_cd : Continuous (fun q : ℝ × ℝ × ℝ => euclideanConeDistFormula q.1 q.2.1 q.2.2) := by
        unfold euclideanConeDistFormula
        exact Real.continuous_sqrt.comp
          ((((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))).sub
            ((((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).mul
              (Real.continuous_cos.comp ((continuous_snd.comp continuous_snd).min continuous_const)))))
      have h0_val : euclideanConeDistFormula r₀.1 r₀.1 0 = 0 := by
        unfold euclideanConeDistFormula
        rw [min_eq_left Real.pi_pos.le, Real.cos_zero, mul_one,
          show r₀.1 ^ 2 + r₀.1 ^ 2 - 2 * r₀.1 * r₀.1 = 0 by ring, Real.sqrt_zero]
      obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.continuousAt_iff.mp (hcont_cd.continuousAt (x := (r₀.1, r₀.1, 0))) ε hε
      set δ := min δ₁ (r₀.1 / 2)
      refine ⟨δ, lt_min hδ₁ (half_pos hr0_pos), fun ⟨r, ω⟩ hdist => ?_⟩
      have hr_dist : |r.1 - r₀.1| < δ := by
        have := lt_of_le_of_lt (le_max_left _ _) hdist; rwa [Subtype.dist_eq, Real.dist_eq] at this
      have hω_dist : dist ω ω₀ < δ := lt_of_le_of_lt (le_max_right _ _) hdist
      have hr_pos : 0 < r.1 := by linarith [(abs_lt.mp hr_dist).1, min_le_right δ₁ (r₀.1 / 2)]
      simp only [f, hr_pos, hr0_pos, ↓reduceDIte]
      rw [he_isom, e.apply_symm_apply, e.apply_symm_apply]
      change euclideanConeDistFormula r.1 r₀.1 (dist ω ω₀) < ε
      have harg_dist : dist (r.1, r₀.1, dist ω ω₀) (r₀.1, r₀.1, 0) < δ₁ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          sub_zero, abs_of_nonneg dist_nonneg]
        exact max_lt (lt_of_lt_of_le hr_dist (min_le_left _ _))
          (max_lt hδ₁ (lt_of_lt_of_le hω_dist (min_le_left _ _)))
      have hres := hδ₁_lt harg_dist
      rw [h0_val, Real.dist_eq, sub_zero, abs_of_nonneg (by unfold euclideanConeDistFormula; exact Real.sqrt_nonneg _)] at hres
      exact hres
  have him : f '' Set.univ = Metric.closedBall p (ρ / 2) := by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Metric.mem_closedBall]
    constructor
    · rintro ⟨⟨r, ω⟩, rfl⟩
      by_cases hr : 0 < r.1
      · simp only [f, hr, ↓reduceDIte]
        have h := he_isom (e.symm (some (⟨r.1, hr, lt_of_le_of_lt r.2.2 (half_lt_self hρ)⟩, ω))) ⟨p, Metric.mem_ball_self hρ⟩
        simp only [e.apply_symm_apply, he_apex, euclideanConeDist] at h
        rw [h]; exact r.2.2
      · simp only [f, hr, ↓reduceDIte, dist_self]; exact (half_pos hρ).le
    · intro hle
      have hx_ball : x ∈ Metric.ball p ρ := Metric.mem_ball.mpr (lt_of_le_of_lt hle (half_lt_self hρ))
      rcases he : e ⟨x, hx_ball⟩ with _ | ⟨r, ω⟩
      · have hxp : x = p := congrArg Subtype.val (e.injective (he.trans he_apex.symm))
        obtain ⟨ω₀⟩ := ‹Nonempty Λ›
        refine ⟨(⟨0, le_rfl, (half_pos hρ).le⟩, ω₀), ?_⟩
        simp [f, hxp]
      · have hr_le : r.1 ≤ ρ / 2 := by
          have h := he_isom ⟨x, hx_ball⟩ ⟨p, Metric.mem_ball_self hρ⟩
          simp only [he, he_apex, euclideanConeDist] at h; linarith
        refine ⟨(⟨r.1, r.2.1.le, hr_le⟩, ω), ?_⟩
        simp only [f, r.2.1, ↓reduceDIte]
        have heq : (⟨r.1, r.2.1, lt_of_le_of_lt hr_le (half_lt_self hρ)⟩ : Set.Ioo (0 : ℝ) ρ) = r := Subtype.ext rfl
        rw [heq, ← he, e.symm_apply_apply]
  rw [← him]
  exact isCompact_univ.image hf_cont

end ConeCompactness

/-! ## Section 3: Base Case `k = 1` (`ProperSphericalDomain 1` → Circle of Length `2 α`) -/

section BaseCaseDim1

/-- Canonical `BoundaryPair` of `PathCompletion D.toOpenDomain`. -/
noncomputable def sphBoundaryPair {k : ℕ} (D : ProperSphericalDomain (k + 1))
    [CompactSpace (PathCompletion D.toOpenDomain)]
    (hBne : (PathCompletion.bdry D.toOpenDomain).Nonempty) :
    BoundaryPair (PathCompletion D.toOpenDomain) :=
  ⟨PathCompletion.bdry D.toOpenDomain, PathCompletion.isClosed_bdry D.toOpenDomain, hBne⟩

/-- Canonical `ConeSpaceCore` on the Heron double of `PathCompletion D.toOpenDomain`
    (with `Sigma = inl '' (bdry D \ B_reg)` and `vol = sphericalDoubleVol D P`). -/
noncomputable def sphericalDoubleCore {k : ℕ} (D : ProperSphericalDomain (k + 1))
    (hComp : CompactSpace (PathCompletion D.toOpenDomain))
    (hBne : (PathCompletion.bdry D.toOpenDomain).Nonempty)
    (hBreg_dense : PathCompletion.bdry D.toOpenDomain ⊆ closure { p | IsSphRegBdryPt D p })
    (hBreg_ne : { p | IsSphRegBdryPt D p }.Nonempty)
    (hX_len : IsRegularLengthSpace (PathCompletion D.toOpenDomain)
      (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p }))
    (hClosed_sing : IsClosed (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p })) :
    ConeSpaceCore :=
  letI : CompactSpace (PathCompletion D.toOpenDomain) := hComp
  let P : BoundaryPair (PathCompletion D.toOpenDomain) := sphBoundaryPair D hBne
  haveI : ConnectedSpace (PathCompletion D.toOpenDomain) := by
    rw [connectedSpace_iff_univ]
    exact (PathCompletion.isConnected_compl_bdry D.toOpenDomain).subset_closure (Set.subset_univ _)
      (by rw [(PathCompletion.dense_compl_bdry D.toOpenDomain).closure_eq])
  haveI : ConnectedSpace (HeronDouble P) := HeronDouble.connectedSpace_of_connected P
  have hBreg_sub : { p | IsSphRegBdryPt D p } ⊆ P.B := fun p hp => by
    cases k with
    | zero => exact hp
    | succ _ => exact hp.1
  have hConnDense := HeronDouble.isConnected_and_dense_reg P hBreg_sub hBreg_ne
    (PathCompletion.isConnected_compl_bdry D.toOpenDomain) (PathCompletion.dense_compl_bdry D.toOpenDomain)
  { Carrier := HeronDouble P
    instMetric := inferInstance
    instCompact := inferInstance
    instConnected := inferInstance
    instMeas := inferInstance
    instBorel := inferInstance
    Sigma := HeronDouble.inl '' (P.B \ { p | IsSphRegBdryPt D p })
    isClosed_Sigma := HeronDouble.isClosed_inl_image P hClosed_sing
    isConnected_reg := hConnDense.1
    dense_reg := hConnDense.2
    isLengthSpace := HeronDouble.isRegularLengthSpace_heronDouble P hBreg_sub hBreg_dense hX_len
    vol := sphericalDoubleVol D P
    vol_sigma_zero := measure_mono_null (Set.image_mono Set.diff_subset)
      (sphericalDoubleVol_inl_bdry_zero D P rfl) }

set_option maxHeartbeats 800000 in
/-- **Base case `k = 1`:** For any `D : ProperSphericalDomain 1`, `PathCompletion D` is compact,
    `bdry D` is nonempty (consisting of the two endpoints), and `sphericalDoubleCore` is a compact
    spherical cone `1`-manifold (`IsSphericalConeMfd 1`) with `Sigma = ∅`! -/
theorem dim1_double_data (D : ProperSphericalDomain 1) :
    ∃ (hComp : CompactSpace (PathCompletion D.toOpenDomain))
      (hBne : (PathCompletion.bdry D.toOpenDomain).Nonempty)
      (hBreg_dense : PathCompletion.bdry D.toOpenDomain ⊆ closure { p | IsSphRegBdryPt D p })
      (hBreg_ne : { p | IsSphRegBdryPt D p }.Nonempty)
      (hX_len : IsRegularLengthSpace (PathCompletion D.toOpenDomain)
        (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p }))
      (hClosed_sing : IsClosed (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p })),
      IsSphericalConeMfd 1 (sphericalDoubleCore D hComp hBne hBreg_dense hBreg_ne hX_len hClosed_sing) := by
  obtain ⟨a, b, hab, _, e₁, e₂, he₁1, he₂1, he₁₂, Φ, hΦ_isom, _, hbdry_iff⟩ :=
    dim1_completion_equiv_Icc D
  have hComp : CompactSpace (PathCompletion D.toOpenDomain) := by
    rw [← isCompact_univ_iff]
    have hhomeo : PathCompletion D.toOpenDomain ≃ₜ Set.Icc a b :=
      { toEquiv := Φ
        continuous_toFun := hΦ_isom.continuous
        continuous_invFun := by
          have hin : Isometry Φ.symm := fun x y => by
            have := hΦ_isom (Φ.symm x) (Φ.symm y); simpa using this.symm
          exact hin.continuous }
    have him : hhomeo.symm '' (Set.univ : Set (Set.Icc a b)) = Set.univ := by
      ext p; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨hhomeo p, hhomeo.symm_apply_apply p⟩
    rw [← him]
    exact isCompact_univ.image hhomeo.symm.continuous
  letI : CompactSpace (PathCompletion D.toOpenDomain) := hComp
  let p_a : PathCompletion D.toOpenDomain := Φ.symm ⟨a, le_rfl, hab.le⟩
  let p_b : PathCompletion D.toOpenDomain := Φ.symm ⟨b, hab.le, le_rfl⟩
  have hpa_B : p_a ∈ PathCompletion.bdry D.toOpenDomain :=
    (hbdry_iff p_a).mpr (Or.inl (by simp [p_a]))
  have hpb_B : p_b ∈ PathCompletion.bdry D.toOpenDomain :=
    (hbdry_iff p_b).mpr (Or.inr (by simp [p_b]))
  have hBne : (PathCompletion.bdry D.toOpenDomain).Nonempty := ⟨p_a, hpa_B⟩
  have hBreg_eq : { p | IsSphRegBdryPt D p } = PathCompletion.bdry D.toOpenDomain := rfl
  have hBreg_dense : PathCompletion.bdry D.toOpenDomain ⊆ closure { p | IsSphRegBdryPt D p } :=
    subset_closure
  have hBreg_ne : { p | IsSphRegBdryPt D p }.Nonempty := hBne
  let P : BoundaryPair (PathCompletion D.toOpenDomain) := sphBoundaryPair D hBne
  haveI : ConnectedSpace (PathCompletion D.toOpenDomain) := by
    rw [connectedSpace_iff_univ]
    have hsub : (PathCompletion.bdry D.toOpenDomain)ᶜ ⊆ Set.univ := Set.subset_univ _
    have hcl : Set.univ ⊆ closure (PathCompletion.bdry D.toOpenDomain)ᶜ := by
      rw [(PathCompletion.dense_compl_bdry D.toOpenDomain).closure_eq]
    exact (PathCompletion.isConnected_compl_bdry D.toOpenDomain).subset_closure hsub hcl
  haveI : ConnectedSpace (HeronDouble P) := HeronDouble.connectedSpace_of_connected P
  have hdiff_empty : P.B \ { p | IsSphRegBdryPt D p } = ∅ := Set.sdiff_self
  have hSigma_empty : (HeronDouble.inl '' (P.B \ { p | IsSphRegBdryPt D p }) : Set (HeronDouble P)) = ∅ := by
    rw [hdiff_empty, Set.image_empty]
  have hX_len : IsRegularLengthSpace (PathCompletion D.toOpenDomain) (P.B \ { p | IsSphRegBdryPt D p }) := by
    rw [hdiff_empty]
    -- `PathCompletion D ≃ Icc a b` is isometric to an interval `[a, b]`, so linear interpolation works!
    intro x y ε hε
    let γ : Path x y :=
      { toFun := fun t =>
          ⟨Φ.symm ⟨(1 - (t : ℝ)) * (Φ x.1).1 + (t : ℝ) * (Φ y.1).1, by
            constructor
            · nlinarith [(Φ x.1).2.1, (Φ y.1).2.1, t.2.1, t.2.2]
            · nlinarith [(Φ x.1).2.2, (Φ y.1).2.2, t.2.1, t.2.2]⟩, Set.notMem_empty _⟩
        continuous_toFun := by
          have hin : Isometry Φ.symm := fun u v => by simpa using (hΦ_isom (Φ.symm u) (Φ.symm v)).symm
          refine (hin.continuous.comp ?_).subtype_mk _
          exact (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
            (continuous_subtypeVal.mul continuous_const)).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    refine ⟨γ, ?_⟩
    have hdist_γ : ∀ s t : Set.Icc (0 : ℝ) 1, dist (γ s).1 (γ t).1 = |(s : ℝ) - (t : ℝ)| * |(Φ y.1).1 - (Φ x.1).1| := by
      intro s t
      rw [← hΦ_isom.dist_eq, Subtype.dist_eq, Real.dist_eq]
      have hs : (Φ (γ s).1).1 = (1 - (s : ℝ)) * (Φ x.1).1 + (s : ℝ) * (Φ y.1).1 :=
        congrArg Subtype.val (Φ.apply_symm_apply _)
      have ht : (Φ (γ t).1).1 = (1 - (t : ℝ)) * (Φ x.1).1 + (t : ℝ) * (Φ y.1).1 :=
        congrArg Subtype.val (Φ.apply_symm_apply _)
      rw [hs, ht]
      have hsub : ((1 - (s : ℝ)) * (Φ x.1).1 + (s : ℝ) * (Φ y.1).1) -
          ((1 - (t : ℝ)) * (Φ x.1).1 + (t : ℝ) * (Φ y.1).1) = ((s : ℝ) - (t : ℝ)) * ((Φ y.1).1 - (Φ x.1).1) := by ring
      rw [hsub, abs_mul]
    have hvar : eVariationOn (fun t : ℝ => (γ.extend t).1) (Icc 0 1) ≤ ENNReal.ofReal (dist x.1 y.1) := by
      rw [eVariationOn]; refine iSup_le fun ⟨N, u, hu_mono, hu_mem⟩ => ?_
      have hterm : ∀ i ∈ Finset.range N,
          edist (γ.extend (u (i + 1))).1 (γ.extend (u i)).1 = ENNReal.ofReal ((u (i + 1) - u i) * dist x.1 y.1) := by
        intro i _
        rw [γ.extend_extends' ⟨u (i + 1), hu_mem (i + 1)⟩, γ.extend_extends' ⟨u i, hu_mem i⟩, edist_dist,
          hdist_γ, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]
        have hxy : |(Φ y.1).1 - (Φ x.1).1| = dist x.1 y.1 := by
          have := hΦ_isom.dist_eq x.1 y.1; rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at this; exact this
        rw [hxy]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i))) dist_nonneg)]
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.sum_mul, Finset.sum_range_sub u N]
      have h1 : u N - u 0 ≤ 1 := by linarith [(hu_mem N).2, (hu_mem 0).1]
      nlinarith [dist_nonneg (x := x.1) (y := y.1)]
    exact lt_of_le_of_lt hvar ((ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x.1) (y := y.1)])).mpr (by linarith))
  have hClosed_sing : IsClosed (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p }) := by
    change IsClosed (P.B \ { p | IsSphRegBdryPt D p })
    rw [hdiff_empty]; exact isClosed_empty
  refine ⟨hComp, hBne, hBreg_dense, hBreg_ne, hX_len, hClosed_sing, ?_⟩
  -- Prove `IsSphericalConeMfd 1 (sphericalDoubleCore ...)`!
  refine ⟨hSigma_empty, sphericalDoubleVol_univ_lt_top D P, ?_⟩
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  refine ⟨min L (Real.pi / 2), lt_min hL (by positivity), fun (y : HeronDouble P) => ?_⟩
  set R := min (Real.pi / 4) (min L (Real.pi / 2) / 4)
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  have hR_le_L4 : R ≤ L / 4 := (min_le_right _ _).trans (by linarith [min_le_left L (Real.pi / 2)])
  have hR_le_pi8 : R ≤ Real.pi / 8 := (min_le_right _ _).trans (by linarith [min_le_right L (Real.pi / 2)])
  change HasGlobalSphericalBall 1 (HeronDouble.inl '' (P.B \ { p | IsSphRegBdryPt D p })) y R hR_pos
  refine ⟨by rw [hSigma_empty, Set.compl_empty]; exact Set.subset_univ _, ?_⟩
  -- Exact circle coordinate `u : HeronDouble P → ℝ` in `[0, 2 * L)` with `dist z₁ z₂ = min |u z₁ - u z₂| (2 L - |u z₁ - u z₂|)`!
  let uRaw : PathCompletion D.toOpenDomain × Bool → ℝ := fun q =>
    if q.2 then
      if (Φ q.1).1 = a then 0 else 2 * L - ((Φ q.1).1 - a)
    else (Φ q.1).1 - a
  have huRaw_congr : ∀ q₁ q₂, heronRel P q₁ q₂ → uRaw q₁ = uRaw q₂ := by
    rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨hx, hrel⟩
    subst hx
    rcases hrel with hb | hxB
    · subst hb; rfl
    · rcases (hbdry_iff x₁).mp hxB with ha' | hb'
      · cases b₁ <;> cases b₂ <;> simp [uRaw, ha']
      · have hba : b ≠ a := hab.ne'
        cases b₁ <;> cases b₂ <;> simp [uRaw, hb', hba, L] <;> ring
  let uCoord : HeronDouble P → ℝ := Quotient.lift uRaw huRaw_congr
  have hu_mem : ∀ z : HeronDouble P, 0 ≤ uCoord z ∧ uCoord z < 2 * L := fun z => by
    refine Quotient.inductionOn z fun ⟨x, b⟩ => ?_
    change 0 ≤ uRaw (x, b) ∧ uRaw (x, b) < 2 * L
    cases b
    · simp only [uRaw, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [(Φ x).2.1], by linarith [(Φ x).2.2]⟩
    · simp only [uRaw, ↓reduceIte]
      split_ifs with ha'
      · exact ⟨le_rfl, by linarith⟩
      · have hgt : a < (Φ x).1 := lt_of_le_of_ne (Φ x).2.1 (Ne.symm ha')
        exact ⟨by linarith [(Φ x).2.2], by linarith⟩
  have hcross_formula : ∀ x₁ x₂ : PathCompletion D.toOpenDomain,
      HeronDouble.crossDist P x₁ x₂ = min (((Φ x₁).1 - a) + ((Φ x₂).1 - a)) ((b - (Φ x₁).1) + (b - (Φ x₂).1)) := by
    intro x₁ x₂
    have hda : ∀ x : PathCompletion D.toOpenDomain, dist x p_a = (Φ x).1 - a := fun x => by
      rw [← hΦ_isom.dist_eq]; simp only [p_a, Equiv.apply_symm_apply, Subtype.dist_eq, Real.dist_eq]
      exact abs_of_nonneg (sub_nonneg.mpr (Φ x).2.1)
    have hdb : ∀ x : PathCompletion D.toOpenDomain, dist x p_b = b - (Φ x).1 := fun x => by
      rw [← hΦ_isom.dist_eq]; simp only [p_b, Equiv.apply_symm_apply, Subtype.dist_eq, Real.dist_eq]
      rw [abs_of_nonpos (sub_nonpos.mpr (Φ x).2.2)]; ring
    apply le_antisymm
    · refine le_min ?_ ?_
      · calc HeronDouble.crossDist P x₁ x₂ ≤ dist x₁ p_a + dist p_a x₂ := HeronDouble.crossDist_le P hpa_B
          _ = ((Φ x₁).1 - a) + ((Φ x₂).1 - a) := by rw [dist_comm p_a x₂, hda x₁, hda x₂]
      · calc HeronDouble.crossDist P x₁ x₂ ≤ dist x₁ p_b + dist p_b x₂ := HeronDouble.crossDist_le P hpb_B
          _ = (b - (Φ x₁).1) + (b - (Φ x₂).1) := by rw [dist_comm p_b x₂, hdb x₁, hdb x₂]
    · obtain ⟨w, hwB, hweq⟩ := HeronDouble.crossDist_attained P x₁ x₂
      rw [hweq]
      rcases (hbdry_iff w).mp hwB with hwa | hwb
      · have hwp : w = p_a := Φ.injective (Subtype.ext (by simp [p_a, hwa]))
        rw [hwp, dist_comm p_a x₂, hda x₁, hda x₂]; exact min_le_left _ _
      · have hwp : w = p_b := Φ.injective (Subtype.ext (by simp [p_b, hwb]))
        rw [hwp, dist_comm p_b x₂, hdb x₁, hdb x₂]; exact min_le_right _ _
  have hdist_uCoord : ∀ z₁ z₂ : HeronDouble P,
      dist z₁ z₂ = min |uCoord z₁ - uCoord z₂| (2 * L - |uCoord z₁ - uCoord z₂|) := by
    intro z₁ z₂
    refine Quotient.inductionOn₂ z₁ z₂ fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ => ?_
    change dist (HeronDouble.mk x₁ b₁ : HeronDouble P) (HeronDouble.mk x₂ b₂) =
      min |uRaw (x₁, b₁) - uRaw (x₂, b₂)| (2 * L - |uRaw (x₁, b₁) - uRaw (x₂, b₂)|)
    have hd_same : dist x₁ x₂ = |(Φ x₁).1 - (Φ x₂).1| := by
      rw [← hΦ_isom.dist_eq, Subtype.dist_eq, Real.dist_eq]
    cases b₁ <;> cases b₂
    · rw [HeronDouble.dist_mk_same, hd_same]
      simp only [uRaw, Bool.false_eq_true, ↓reduceIte]
      have hsub : (Φ x₁).1 - a - ((Φ x₂).1 - a) = (Φ x₁).1 - (Φ x₂).1 := by ring
      rw [hsub]
      have hleL : |(Φ x₁).1 - (Φ x₂).1| ≤ L := by
        rw [abs_le]; constructor <;> linarith [(Φ x₁).2.1, (Φ x₁).2.2, (Φ x₂).2.1, (Φ x₂).2.2]
      exact (min_eq_left (by linarith)).symm
    · rw [show dist (HeronDouble.mk x₁ false : HeronDouble P) (HeronDouble.mk x₂ true) =
          HeronDouble.crossDist P x₁ x₂ from HeronDouble.dist_inl_inr x₁ x₂, hcross_formula]
      simp only [uRaw, Bool.false_eq_true, ↓reduceIte]
      split_ifs with ha2
      · rw [ha2, sub_self, add_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr (Φ x₁).2.1)]
        have hle1 : (Φ x₁).1 - a ≤ 2 * L - ((Φ x₁).1 - a) := by linarith [(Φ x₁).2.2]
        have hle2 : (Φ x₁).1 - a ≤ (b - (Φ x₁).1) + (b - a) := by linarith [(Φ x₁).2.2]
        rw [min_eq_left hle1, min_eq_left hle2]
      · have hsub : (Φ x₁).1 - a - (2 * L - ((Φ x₂).1 - a)) = -((b - (Φ x₁).1) + (b - (Φ x₂).1)) := by dsimp only [L]; ring
        rw [hsub, abs_neg, abs_of_nonneg (by linarith [(Φ x₁).2.2, (Φ x₂).2.2])]
        have h2L : 2 * L - ((b - (Φ x₁).1) + (b - (Φ x₂).1)) = ((Φ x₁).1 - a) + ((Φ x₂).1 - a) := by dsimp only [L]; ring
        rw [h2L, min_comm]
    · rw [show dist (HeronDouble.mk x₁ true : HeronDouble P) (HeronDouble.mk x₂ false) =
          HeronDouble.crossDist P x₁ x₂ from HeronDouble.dist_inr_inl x₁ x₂, hcross_formula]
      simp only [uRaw, Bool.false_eq_true, ↓reduceIte]
      split_ifs with ha1
      · rw [ha1, sub_self, zero_add, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (Φ x₂).2.1)]
        have hle1 : (Φ x₂).1 - a ≤ 2 * L - ((Φ x₂).1 - a) := by linarith [(Φ x₂).2.2]
        have hle2 : (Φ x₂).1 - a ≤ (b - a) + (b - (Φ x₂).1) := by linarith [(Φ x₂).2.2]
        rw [min_eq_left hle1, min_eq_left hle2]
      · have hsub : 2 * L - ((Φ x₁).1 - a) - ((Φ x₂).1 - a) = (b - (Φ x₁).1) + (b - (Φ x₂).1) := by dsimp only [L]; ring
        rw [hsub, abs_of_nonneg (by linarith [(Φ x₁).2.2, (Φ x₂).2.2])]
        have h2L : 2 * L - ((b - (Φ x₁).1) + (b - (Φ x₂).1)) = ((Φ x₁).1 - a) + ((Φ x₂).1 - a) := by dsimp only [L]; ring
        rw [h2L, min_comm]
    · rw [HeronDouble.dist_mk_same, hd_same]
      simp only [uRaw, ↓reduceIte]
      by_cases ha1 : (Φ x₁).1 = a <;> by_cases ha2 : (Φ x₂).1 = a <;> simp only [ha1, ha2, ↓reduceIte]
      · simp [hL.le]
      · rw [zero_sub, abs_neg, abs_of_nonpos (sub_nonpos.mpr (Φ x₂).2.1),
          abs_of_nonneg (show 0 ≤ 2 * L - ((Φ x₂).1 - a) by linarith [(Φ x₂).2.2])]
        have h1 : 2 * L - (2 * L - ((Φ x₂).1 - a)) = (Φ x₂).1 - a := by ring
        rw [h1, min_eq_right (by linarith [(Φ x₂).2.2])]; ring
      · rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr (Φ x₁).2.1),
          abs_of_nonneg (show 0 ≤ 2 * L - ((Φ x₁).1 - a) by linarith [(Φ x₁).2.2])]
        have h1 : 2 * L - (2 * L - ((Φ x₁).1 - a)) = (Φ x₁).1 - a := by ring
        rw [h1, min_eq_right (by linarith [(Φ x₁).2.2])]
      · have hsub : 2 * L - ((Φ x₁).1 - a) - (2 * L - ((Φ x₂).1 - a)) = (Φ x₂).1 - (Φ x₁).1 := by ring
        rw [hsub, abs_sub_comm (Φ x₂).1 (Φ x₁).1]
        have hleL : |(Φ x₁).1 - (Φ x₂).1| ≤ L := by
          rw [abs_le]; constructor <;> linarith [(Φ x₁).2.1, (Φ x₁).2.2, (Φ x₂).2.1, (Φ x₂).2.2]
        exact (min_eq_left (by linarith)).symm
  -- Inverse `fromU : [0, 2L) → HeronDouble P` with `uCoord (fromU t) = t`!
  let fromU : { t : ℝ // 0 ≤ t ∧ t < 2 * L } → HeronDouble P := fun t =>
    if ht : t.1 ≤ L then
      HeronDouble.inl (Φ.symm ⟨a + t.1, by linarith [t.2.1], by linarith⟩)
    else
      HeronDouble.inr (Φ.symm ⟨a + (2 * L - t.1), by linarith [t.2.2], by linarith⟩)
  have hu_fromU : ∀ t : { t : ℝ // 0 ≤ t ∧ t < 2 * L }, uCoord (fromU t) = t.1 := fun t => by
    dsimp only [fromU]; split_ifs with ht
    · change uRaw (_, false) = t.1; simp [uRaw]
    · change uRaw (_, true) = t.1
      have hne : a + (2 * L - t.1) ≠ a := by linarith [t.2.2]
      simp [uRaw, hne]
  -- Signed coordinate `s ∈ (-R, R)` around `u₀ = uCoord y`, mapped to `S^1` via `s ↦ cos s • e₁ + sin s • e₂`!
  set u₀ := uCoord y
  have hu₀ := hu_mem y
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁₂
  let rot1 : ℝ → Metric.sphere (0 : EuclideanVec 2) 1 := fun s =>
    ⟨Real.cos s • e₁ + Real.sin s • e₂, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos s • e₁ + Real.sin s • e₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁]
        nlinarith [Real.sin_sq_add_cos_sq s]
      nlinarith [norm_nonneg (Real.cos s • e₁ + Real.sin s • e₂)]⟩
  have hrot1_dist : ∀ s₁ s₂ : ℝ, |s₁ - s₂| ≤ Real.pi → sphericalArcDist (rot1 s₁) (rot1 s₂) = |s₁ - s₂| := by
    intro s₁ s₂ hle
    unfold sphericalArcDist
    have hin : ⟪(rot1 s₁).1, (rot1 s₂).1⟫_ℝ = Real.cos (s₁ - s₂) := by
      simp only [rot1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁1, he₂1, he₁₂, he₂₁, Real.cos_sub]; ring
    rw [hin, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) hle]
  let wrapR : Set.Ioo (-R) R → { t : ℝ // 0 ≤ t ∧ t < 2 * L } := fun s =>
    if hw1 : u₀ + s.1 < 0 then ⟨u₀ + s.1 + 2 * L, by linarith [hu₀.1, s.2.1, hR_le_L4], by linarith⟩
    else if hw2 : 2 * L ≤ u₀ + s.1 then ⟨u₀ + s.1 - 2 * L, by linarith, by linarith [hu₀.2, s.2.2, hR_le_L4]⟩
    else ⟨u₀ + s.1, not_lt.mp hw1, not_le.mp hw2⟩
  have hwrap_dist : ∀ s₁ s₂ : Set.Ioo (-R) R,
      dist (fromU (wrapR s₁)) (fromU (wrapR s₂)) = |s₁.1 - s₂.1| := by
    intro s₁ s₂
    rw [hdist_uCoord, hu_fromU, hu_fromU]
    have hdiff_s : |s₁.1 - s₂.1| < 2 * R := by rw [abs_lt]; constructor <;> linarith [s₁.2.1, s₁.2.2, s₂.2.1, s₂.2.2]
    have hcases : (wrapR s₁).1 - (wrapR s₂).1 = s₁.1 - s₂.1 ∨
        (wrapR s₁).1 - (wrapR s₂).1 = (s₁.1 - s₂.1) + 2 * L ∨
        (wrapR s₁).1 - (wrapR s₂).1 = (s₁.1 - s₂.1) - 2 * L := by
      have hc : ∀ s : Set.Ioo (-R) R, (wrapR s).1 = u₀ + s.1 ∨ (wrapR s).1 = u₀ + s.1 + 2 * L ∨ (wrapR s).1 = u₀ + s.1 - 2 * L := fun s => by
        dsimp only [wrapR]; split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      have hb1 := (wrapR s₁).2; have hb2 := (wrapR s₂).2
      rcases hc s₁ with h1 | h1 | h1 <;> rcases hc s₂ with h2 | h2 | h2
      · left; linarith
      · right; right; linarith
      · right; left; linarith
      · right; left; linarith
      · left; linarith
      · exfalso; linarith [s₁.2.1, s₂.2.2, hR_le_L4]
      · right; right; linarith
      · exfalso; linarith [s₁.2.2, s₂.2.1, hR_le_L4]
      · left; linarith
    have hb1 := (wrapR s₁).2; have hb2 := (wrapR s₂).2
    rcases hcases with heq | heq | heq
    · rw [heq]; exact min_eq_left (by linarith)
    · have hpos : 0 < (wrapR s₁).1 - (wrapR s₂).1 := by linarith [(abs_lt.mp hdiff_s).1, hR_le_L4]
      have hneg_s : s₁.1 - s₂.1 < 0 := by linarith
      rw [abs_of_pos hpos, heq]
      have h2 : 2 * L - (s₁.1 - s₂.1 + 2 * L) = -(s₁.1 - s₂.1) := by ring
      rw [h2, min_eq_right (by linarith [(abs_lt.mp hdiff_s).1, hR_le_L4]), abs_of_neg hneg_s]
    · have hneg : (wrapR s₁).1 - (wrapR s₂).1 < 0 := by linarith [(abs_lt.mp hdiff_s).2, hR_le_L4]
      have hpos_s : 0 < s₁.1 - s₂.1 := by linarith
      rw [abs_of_neg hneg, heq]
      have h2 : 2 * L - -(s₁.1 - s₂.1 - 2 * L) = s₁.1 - s₂.1 := by ring
      rw [h2, min_eq_right (by linarith [(abs_lt.mp hdiff_s).2, hR_le_L4]), abs_of_pos hpos_s]
  have hfromU_0 : fromU (wrapR ⟨0, neg_lt_zero.mpr hR_pos, hR_pos⟩) = y := by
    apply eq_of_dist_eq_zero
    rw [hdist_uCoord, hu_fromU]
    have h0 : (wrapR ⟨0, neg_lt_zero.mpr hR_pos, hR_pos⟩).1 = u₀ := by
      dsimp only [wrapR]
      have h1 : ¬ (u₀ + 0 < 0) := by linarith [hu₀.1]
      have h2 : ¬ (2 * L ≤ u₀ + 0) := by linarith [hu₀.2]
      rw [dif_neg h1, dif_neg h2]; ring
    rw [h0]; change min |u₀ - u₀| (2 * L - |u₀ - u₀|) = 0; simp [hL.le]
  let e_ball : Set.Ioo (-R) R → Metric.ball y R := fun s =>
    ⟨fromU (wrapR s), by
      rw [Metric.mem_ball, ← hfromU_0, hwrap_dist s ⟨0, neg_lt_zero.mpr hR_pos, hR_pos⟩, sub_zero]
      exact abs_lt.mpr s.2⟩
  have he_ball_bij : Function.Bijective e_ball := by
    constructor
    · intro s₁ s₂ h
      have h0 : dist (fromU (wrapR s₁)) (fromU (wrapR s₂)) = 0 := by
        have h' : fromU (wrapR s₁) = fromU (wrapR s₂) := congrArg Subtype.val h
        rw [h', dist_self]
      rw [hwrap_dist] at h0; exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0))
    · rintro ⟨z, hz⟩
      have hd : min |uCoord z - u₀| (2 * L - |uCoord z - u₀|) < R := by
        have := Metric.mem_ball.mp hz; rwa [hdist_uCoord] at this
      have huz := hu_mem z
      rcases le_or_gt |uCoord z - u₀| L with hle | hgt
      · rw [min_eq_left (by linarith)] at hd
        let s : Set.Ioo (-R) R := ⟨uCoord z - u₀, abs_lt.mp hd⟩
        refine ⟨s, Subtype.ext (eq_of_dist_eq_zero ?_)⟩
        change dist (fromU (wrapR s)) z = 0
        rw [hdist_uCoord, hu_fromU]
        have hws : (wrapR s).1 = uCoord z := by
          dsimp only [wrapR, s]
          have h1 : ¬ (u₀ + (uCoord z - u₀) < 0) := by linarith [huz.1]
          have h2 : ¬ (2 * L ≤ u₀ + (uCoord z - u₀)) := by linarith [huz.2]
          rw [dif_neg h1, dif_neg h2]; ring
        rw [hws]; simp [hL.le]
      · rw [min_eq_right (by linarith)] at hd
        rcases le_or_gt u₀ (uCoord z) with hle' | hgt'
        · rw [abs_of_nonneg (sub_nonneg.mpr hle')] at hd hgt
          let s : Set.Ioo (-R) R := ⟨uCoord z - u₀ - 2 * L, by linarith, by linarith⟩
          refine ⟨s, Subtype.ext (eq_of_dist_eq_zero ?_)⟩
          change dist (fromU (wrapR s)) z = 0
          rw [hdist_uCoord, hu_fromU]
          have hws : (wrapR s).1 = uCoord z := by
            dsimp only [wrapR, s]
            have hneg : u₀ + (uCoord z - u₀ - 2 * L) < 0 := by linarith [huz.2]
            rw [dif_pos hneg]; ring
          rw [hws]; simp [hL.le]
        · rw [abs_of_neg (sub_neg.mpr hgt')] at hd hgt
          let s : Set.Ioo (-R) R := ⟨uCoord z - u₀ + 2 * L, by linarith, by linarith⟩
          refine ⟨s, Subtype.ext (eq_of_dist_eq_zero ?_)⟩
          change dist (fromU (wrapR s)) z = 0
          rw [hdist_uCoord, hu_fromU]
          have hws : (wrapR s).1 = uCoord z := by
            dsimp only [wrapR, s]
            have hge2 : 2 * L ≤ u₀ + (uCoord z - u₀ + 2 * L) := by linarith [huz.1]
            rw [dif_neg (by linarith), dif_pos hge2]; ring
          rw [hws]; simp [hL.le]
  let e_sph : Set.Ioo (-R) R → { u : Metric.sphere (0 : EuclideanVec 2) 1 // sphericalArcDist u (rot1 0) < R } :=
    fun s => ⟨rot1 s.1, by
      rw [hrot1_dist s.1 0 (by rw [sub_zero]; exact (abs_lt.mpr s.2).le.trans (by linarith [hR_le_pi8])), sub_zero]
      exact abs_lt.mpr s.2⟩
  have he_sph_bij : Function.Bijective e_sph := by
    constructor
    · intro s₁ s₂ h
      have h0 : sphericalArcDist (rot1 s₁.1) (rot1 s₂.1) = 0 := by
        have h' : rot1 s₁.1 = rot1 s₂.1 := congrArg Subtype.val h
        rw [h', sphericalArcDist_self]
      rw [hrot1_dist _ _ (by rw [abs_le]; constructor <;> linarith [s₁.2.1, s₁.2.2, s₂.2.1, s₂.2.2, hR_le_pi8])] at h0
      exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0))
    · rintro ⟨u, hu⟩
      set α := sphericalArcDist u (rot1 0)
      have hα0 : 0 ≤ α := hd_sphericalArcDist_nonneg _ _
      have hαR : α < R := hu
      have hcos_u : ⟪u.1, e₁⟫_ℝ = Real.cos α := by
        have h := (Real.cos_arccos (hd_inner_mem_Icc_of_sphere u (rot1 0)).1
          (hd_inner_mem_Icc_of_sphere u (rot1 0)).2).symm
        change ⟪u.1, (rot1 0).1⟫_ℝ = Real.cos α at h
        simpa [rot1, Real.cos_zero, Real.sin_zero] using h
      have hdec : ⟪u.1, e₁⟫_ℝ ^ 2 + ⟪u.1, e₂⟫_ℝ ^ 2 = 1 := by
        have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) he₁1
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have hsq2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) he₂1
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have h12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two] at he₁₂
          simpa [RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using he₁₂
        have hdet2 : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 := by
          have hid : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 =
              (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) := by ring
          rw [h12, hsq1, hsq2] at hid; linarith
        have hu01 : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        rcases sq_eq_one_iff.mp hdet2 with hd1 | hdm1
        · have hsum0 : (e₂ 0 + e₁ 1) ^ 2 + (e₂ 1 - e₁ 0) ^ 2 = 0 := by linear_combination hsq1 + hsq2 - 2 * hd1
          have he20 : e₂ 0 = -e₁ 1 := by nlinarith [sq_nonneg (e₂ 0 + e₁ 1), sq_nonneg (e₂ 1 - e₁ 0)]
          have he21 : e₂ 1 = e₁ 0 := by nlinarith [sq_nonneg (e₂ 0 + e₁ 1), sq_nonneg (e₂ 1 - e₁ 0)]
          rw [he20, he21]; linear_combination (u.1 0 ^ 2 + u.1 1 ^ 2) * hsq1 + hu01
        · have hsum0 : (e₂ 0 - e₁ 1) ^ 2 + (e₂ 1 + e₁ 0) ^ 2 = 0 := by linear_combination hsq1 + hsq2 + 2 * hdm1
          have he20 : e₂ 0 = e₁ 1 := by nlinarith [sq_nonneg (e₂ 0 - e₁ 1), sq_nonneg (e₂ 1 + e₁ 0)]
          have he21 : e₂ 1 = -e₁ 0 := by nlinarith [sq_nonneg (e₂ 0 - e₁ 1), sq_nonneg (e₂ 1 + e₁ 0)]
          rw [he20, he21]; linear_combination (u.1 0 ^ 2 + u.1 1 ^ 2) * hsq1 + hu01
      rw [hcos_u] at hdec
      have hsin_sq : ⟪u.1, e₂⟫_ℝ ^ 2 = Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
      let s_val : ℝ := if 0 ≤ ⟪u.1, e₂⟫_ℝ then α else -α
      have hs_mem : s_val ∈ Set.Ioo (-R) R := by dsimp only [s_val]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      refine ⟨⟨s_val, hs_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
      have hsin_val : ⟪u.1, e₂⟫_ℝ = Real.sin s_val := by
        have hsnn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [hR_le_pi8])
        dsimp only [s_val]; split_ifs with hge
        · nlinarith
        · rw [Real.sin_neg]; nlinarith
      have hcos_val : ⟪u.1, e₁⟫_ℝ = Real.cos s_val := by
        dsimp only [s_val]; split_ifs <;> simp [hcos_u, Real.cos_neg]
      have hdiff0 : ‖(rot1 s_val).1 - u.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hu1 : ⟪u.1, u.1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2]; norm_num
        have he1u : ⟪e₁, u.1⟫_ℝ = Real.cos s_val := by rw [real_inner_comm]; exact hcos_val
        have he2u : ⟪e₂, u.1⟫_ℝ = Real.sin s_val := by rw [real_inner_comm]; exact hsin_val
        simp only [rot1, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          he₁1, he₂1, he₁₂, he₂₁, hu1, hcos_val, hsin_val, he1u, he2u]
        nlinarith [Real.sin_sq_add_cos_sq s_val]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  let φ := (Equiv.ofBijective e_ball he_ball_bij).symm.trans (Equiv.ofBijective e_sph he_sph_bij)
  refine ⟨rot1 0, φ, ?_, ?_⟩
  · have h0 : Equiv.ofBijective e_ball he_ball_bij ⟨0, neg_lt_zero.mpr hR_pos, hR_pos⟩ =
        ⟨y, Metric.mem_ball_self hR_pos⟩ := Subtype.ext hfromU_0
    have hsym : (Equiv.ofBijective e_ball he_ball_bij).symm ⟨y, Metric.mem_ball_self hR_pos⟩ =
        ⟨0, neg_lt_zero.mpr hR_pos, hR_pos⟩ := by rw [← h0, Equiv.symm_apply_apply]
    apply Subtype.ext; change (e_sph ((Equiv.ofBijective e_ball he_ball_bij).symm _)).1 = rot1 0
    rw [hsym]
  · intro z₁ z₂
    let s₁ := (Equiv.ofBijective e_ball he_ball_bij).symm z₁
    let s₂ := (Equiv.ofBijective e_ball he_ball_bij).symm z₂
    have hz₁ : z₁ = e_ball s₁ := ((Equiv.ofBijective e_ball he_ball_bij).apply_symm_apply z₁).symm
    have hz₂ : z₂ = e_ball s₂ := ((Equiv.ofBijective e_ball he_ball_bij).apply_symm_apply z₂).symm
    change dist z₁.1 z₂.1 = sphericalArcDist (e_sph s₁).1 (e_sph s₂).1
    rw [hz₁, hz₂]
    change dist (fromU (wrapR s₁)) (fromU (wrapR s₂)) = sphericalArcDist (rot1 s₁.1) (rot1 s₂.1)
    rw [hwrap_dist, hrot1_dist _ _ (by rw [abs_le]; constructor <;> linarith [s₁.2.1, s₁.2.2, s₂.2.1, s₂.2.2, hR_le_pi8])]

end BaseCaseDim1

/-! ## Section 4: Inductive Spherical Doubling (`IsSphericalConeMfd (k + 1)` for all `k`) -/

section InductiveSphericalDoubling

set_option maxHeartbeats 3000000 in
/-- **Main Inductive Spherical Doubling Theorem:**
    For every `k : ℕ` and `D : ProperSphericalDomain (k + 1)`:
    1. `PathCompletion D.toOpenDomain` is compact;
    2. `bdry D` is nonempty and `{ p | IsSphRegBdryPt D p }` is dense (and nonempty) in `bdry D`;
    3. The Heron double `HeronDouble P` with singular locus `Sigma = inl '' (bdry D \ B_reg)` and
       volume measure `sphericalDoubleVol D P` is a compact spherical cone `(k + 1)`-manifold
       (`IsSphericalConeMfd (k + 1)`)! -/
theorem spherical_domain_double_data : ∀ (k : ℕ) (D : ProperSphericalDomain (k + 1)),
    ∃ (hComp : CompactSpace (PathCompletion D.toOpenDomain))
      (hBne : (PathCompletion.bdry D.toOpenDomain).Nonempty)
      (hBreg_dense : PathCompletion.bdry D.toOpenDomain ⊆ closure { p | IsSphRegBdryPt D p })
      (hBreg_ne : { p | IsSphRegBdryPt D p }.Nonempty)
      (hX_len : IsRegularLengthSpace (PathCompletion D.toOpenDomain)
        (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p }))
      (hClosed_sing : IsClosed (PathCompletion.bdry D.toOpenDomain \ { p | IsSphRegBdryPt D p })),
      IsSphericalConeMfd (k + 1) (sphericalDoubleCore D hComp hBne hBreg_dense hBreg_ne hX_len hClosed_sing) := by
  intro k
  induction k with
  | zero => exact dim1_double_data
  | succ k ih =>
    intro D
    -- Step 1: At every `x ∈ frontier D.U`, obtain finitely many local cone charts via `sphere_local_conical_decomp` + `ih` + `sphere_completion_cone_chart`!
    have hfront_cones : ∀ x ∈ frontier D.U,
        ∃ (e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ x.toSphere.1)ᗮ)
          (ρ : ℝ) (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
          (s : ℕ) (_ : 0 < s) (Λ : Fin s → ProperSphericalDomain (k + 1)),
          (∀ a b : Fin s, a ≠ b → Disjoint (Λ a).U (Λ b).U) ∧
          ∃ (hiff : ∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
            sphConePt x e_x r ω ∈ D.U ↔ ∃ a : Fin s, ω ∈ (Λ a).U),
          ∀ a : Fin s,
            ∃ (hComp_a : CompactSpace (PathCompletion (Λ a).toOpenDomain))
              (p_a : PathCompletion D.toOpenDomain)
              (e_a : Metric.ball p_a (ρ / 2) ≃ ConePt (PathCompletion (Λ a).toOpenDomain) (ρ / 2)),
              p_a ∈ PathCompletion.bdry D.toOpenDomain ∧
              PathCompletion.proj D.toOpenDomain p_a = x ∧
              e_a ⟨p_a, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
              (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric (Λ a).toOpenDomain),
                ∃ hx : PathCompletion.ofPt (⟨sphConePt x e_x r.1 ω.val,
                    (hiff r.1 r.2.1 (by linarith [r.2.2]) ω.val).mpr ⟨a, ω.mem⟩⟩ :
                    PathMetric D.toOpenDomain) ∈ Metric.ball p_a (ρ / 2),
                  e_a ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
              (∀ y₁ y₂ : Metric.ball p_a (ρ / 2), dist y₁.1 y₂.1 = sphericalConeDist (e_a y₁) (e_a y₂)) ∧
              (∀ y : Metric.ball p_a (ρ / 2),
                y.1 ∈ PathCompletion.bdry D.toOpenDomain ↔
                  e_a y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion (Λ a).toOpenDomain),
                    e_a y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry (Λ a).toOpenDomain) := by
      intro x hx
      obtain ⟨e_x, ρ, hρ, hρ_lt, s, hs, Λ, hdisj, hiff, hclopen⟩ := sphere_local_conical_decomp D hx
      refine ⟨e_x, ρ, hρ, hρ_lt, s, hs, Λ, hdisj, hiff, fun a => ?_⟩
      obtain ⟨hComp_a, _, _, _, _, _, _⟩ := ih (Λ a)
      letI : CompactSpace (PathCompletion (Λ a).toOpenDomain) := hComp_a
      have hx_notU : x ∉ D.U := fun hxU => hx.2 (by rw [D.isOpen_U.interior_eq]; exact hxU)
      have hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ (Λ a).U → sphConePt x e_x r ω ∈ D.U :=
        fun r hr0 hr ω hω => (hiff r hr0 hr ω).mpr ⟨a, hω⟩
      obtain ⟨p_a, e_a, hp_B, hp_proj, he_apex, he_ofPt, he_isom, he_bdry⟩ :=
        sphere_completion_cone_chart D.toOpenDomain x hx_notU e_x hρ hρ_lt (Λ a).toOpenDomain (Λ a).nonempty_U hC_sub (hclopen a)
      exact ⟨hComp_a, p_a, e_a, hp_B, hp_proj, he_apex, he_ofPt, he_isom, he_bdry⟩
    -- Step 2: Every `q ∈ PathCompletion D` with `dist (proj q) x < ρ / 4` lies in `⋃ a, closedBall p_a (ρ / 4)`!
    -- In particular, EVERY `q ∈ bdry D` equals some `p_a` at `x = proj q`!
    have hbdry_cone : ∀ q ∈ PathCompletion.bdry D.toOpenDomain,
        ∃ (e_x : EuclideanVec (k + 2) ≃ₗᵢ[ℝ] (ℝ ∙ (PathCompletion.proj D.toOpenDomain q).toSphere.1)ᗮ)
          (ρ : ℝ) (hρ : 0 < ρ) (hρ_lt : ρ < Real.pi / 4)
          (Λ : ProperSphericalDomain (k + 1))
          (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
            sphConePt (PathCompletion.proj D.toOpenDomain q) e_x r ω ∈ D.U)
          (e : Metric.ball q (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2)),
          e ⟨q, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
          (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
            ∃ hx : PathCompletion.ofPt (⟨sphConePt (PathCompletion.proj D.toOpenDomain q) e_x r.1 ω.val,
                hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
                PathMetric D.toOpenDomain) ∈ Metric.ball q (ρ / 2),
              e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
          (∀ y₁ y₂ : Metric.ball q (ρ / 2), dist y₁.1 y₂.1 = sphericalConeDist (e y₁) (e y₂)) ∧
          (∀ y : Metric.ball q (ρ / 2),
            y.1 ∈ PathCompletion.bdry D.toOpenDomain ↔
              e y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain),
                e y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry Λ.toOpenDomain) := by
      intro q hqB
      set x := PathCompletion.proj D.toOpenDomain q
      have hx : x ∈ frontier D.U := PathCompletion.proj_mem_frontier_of_mem_bdry D.toOpenDomain hqB
      obtain ⟨e_x, ρ, hρ, hρ_lt, s, hs, Λ, _, hiff, hcones⟩ := hfront_cones x hx
      choose hComp_a p_a e_a hp_B hp_proj he_apex he_ofPt he_isom he_bdry using hcones
      -- Approximate `q` by `ofPt z_n → q`: each `z_n ∈ B(x, ρ/4) ∩ D.U` lies in some sector `a_n : Fin s`!
      have hex_seq : ∀ n : ℕ, ∃ (z : PathMetric D.toOpenDomain) (a : Fin s),
          dist (PathCompletion.ofPt z) q < min (ρ / 4) (1 / ((n : ℝ) + 1)) ∧
          dist (PathCompletion.ofPt z) (p_a a) = dist z.val x := by
        intro n
        set ε := min (ρ / 4) (1 / ((n : ℝ) + 1))
        have hε : 0 < ε := lt_min (by positivity) (by positivity)
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D.toOpenDomain) q) ε hε
        rw [dist_comm] at hz
        have hz_x : dist z.val x < ρ / 4 := by
          calc dist z.val x = dist (PathCompletion.proj D.toOpenDomain (PathCompletion.ofPt z)) x := by rw [PathCompletion.proj_ofPt]
            _ ≤ dist (PathCompletion.ofPt z) q := PathCompletion.dist_proj_le _ _
            _ < ε := hz
            _ ≤ ρ / 4 := min_le_left _ _
        have hz_ne : z.val ≠ x := fun h => hx.2 (by rw [D.isOpen_U.interior_eq, ← h]; exact z.mem)
        obtain ⟨r, ω, hr0, _, hr_eq, hz_eq⟩ := exists_sphConePt_of_mem_ball x e_x hz_ne (by linarith)
        have hr_lt : r < ρ / 2 := by linarith
        obtain ⟨a, hωa⟩ := (hiff r hr0 (by linarith) ω).mp (hz_eq ▸ z.mem)
        obtain ⟨hx_ball, he_eq⟩ := he_ofPt a ⟨r, hr0, hr_lt⟩ ⟨ω, hωa⟩
        have hz_pt : (⟨sphConePt x e_x r ω, (hiff r hr0 (by linarith) ω).mpr ⟨a, hωa⟩⟩ : PathMetric D.toOpenDomain) = z :=
          PathMetric.ext hz_eq.symm
        have hd_pa : dist (PathCompletion.ofPt z) (p_a a) = r := by
          have h := he_isom a ⟨PathCompletion.ofPt _, hx_ball⟩ ⟨p_a a, Metric.mem_ball_self (half_pos hρ)⟩
          simp only [he_eq, he_apex a, sphericalConeDist] at h
          rw [hz_pt] at h; exact h
        exact ⟨z, a, hz, hd_pa.trans hr_eq⟩
      choose zseq aseq hz_dist hz_pa using hex_seq
      -- Pigeonhole on `Fin s`: some `a : Fin s` appears for infinitely many `n`, so `dist q (p_a a) = 0`!
      have hex_a : ∃ a : Fin s, ∀ N : ℕ, ∃ n ≥ N, aseq n = a := by
        by_contra hall; push Not at hall
        choose bound hbound using hall
        set N := (Finset.univ.sup bound) + 1
        exact hbound (aseq N) N (Nat.le_trans (Finset.le_sup (Finset.mem_univ (aseq N))) (Nat.le_succ _)) rfl
      obtain ⟨a, ha_inf⟩ := hex_a
      have hqp_eq : q = p_a a := by
        apply eq_of_dist_eq_zero; apply le_antisymm _ dist_nonneg
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
        obtain ⟨n, hnN, han⟩ := ha_inf N
        have hn_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
          have h1 := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
          nlinarith
        have hzq : dist (PathCompletion.ofPt (zseq n)) q < ε / 2 :=
          lt_of_lt_of_le (hz_dist n) ((min_le_right _ _).trans hn_lt.le)
        have hzx : dist (zseq n).val x ≤ dist (PathCompletion.ofPt (zseq n)) q := by
          simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt (zseq n)) q
        have htri := dist_triangle q (PathCompletion.ofPt (zseq n)) (p_a a)
        have hpa_n : dist (PathCompletion.ofPt (zseq n)) (p_a a) = dist (zseq n).val x := by rw [← han]; exact hz_pa n
        rw [dist_comm q (PathCompletion.ofPt (zseq n)), hpa_n] at htri
        linarith
      subst hqp_eq
      exact ⟨e_x, ρ, hρ, hρ_lt, Λ a, fun r hr0 hr ω hω => (hiff r hr0 hr ω).mpr ⟨a, hω⟩,
        e_a a, he_apex a, he_ofPt a, he_isom a, he_bdry a⟩
    -- Step 3: Prove `CompactSpace (PathCompletion D.toOpenDomain)` by covering compact `closure D.U`!
    have hComp : CompactSpace (PathCompletion D.toOpenDomain) := by
      rw [← isCompact_univ_iff]
      -- For every `x ∈ closure D.U`, find an open ball `B(x, δ_x)` whose `proj`-preimage is contained in a compact set!
      have hloc_comp : ∀ x ∈ closure D.U, ∃ (δ : ℝ) (_ : 0 < δ) (K : Set (PathCompletion D.toOpenDomain)),
          IsCompact K ∧ PathCompletion.proj D.toOpenDomain ⁻¹' Metric.ball x δ ⊆ K := by
        intro x hx_cl
        by_cases hxU : x ∈ D.U
        · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp D.isOpen_U x hxU
          set δ := min (r₀ / 2) (Real.pi / 8)
          have hδ : 0 < δ := lt_min (half_pos hr₀) (by positivity)
          have h2δ_sub : Metric.ball x (2 * δ) ⊆ D.U :=
            (Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) (Real.pi / 8)])).trans hball
          have hcl_sub : Metric.closedBall x δ ⊆ D.U :=
            (Metric.closedBall_subset_ball (by linarith)).trans h2δ_sub
          let ι : Metric.closedBall x δ → PathCompletion D.toOpenDomain :=
            fun y => PathCompletion.ofPt ⟨y.1, hcl_sub y.2⟩
          have hι_cont : Continuous ι :=
            (PathCompletion.isometry_ofPt D.toOpenDomain).continuous.comp
              ((PathMetric.toSubtypeHomeo D.toOpenDomain).symm.continuous.comp
                (continuous_subtypeVal.subtype_mk fun y => hcl_sub y.2))
          have hK_comp : IsCompact (ι '' Set.univ) := by
            have : CompactSpace (Metric.closedBall x δ) := isCompact_iff_compactSpace.mp isClosed_closedBall.isCompact
            exact isCompact_univ.image hι_cont
          refine ⟨δ, hδ, ι '' Set.univ, hK_comp, fun q hq => ?_⟩
          have hqU : PathCompletion.proj D.toOpenDomain q ∈ D.U :=
            h2δ_sub (Metric.ball_subset_ball (by linarith) hq)
          obtain ⟨z, hz⟩ : q ∈ Set.range (PathCompletion.ofPt : PathMetric D.toOpenDomain → _) :=
            (PathCompletion.range_ofPt_eq_preimage D.toOpenDomain).symm ▸ hqU
          have hz_ball : z.val ∈ Metric.ball x δ := by
            simpa [Set.mem_preimage, ← hz, PathCompletion.proj_ofPt] using hq
          have hz_cl : z.val ∈ Metric.closedBall x δ := Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz_ball).le
          refine ⟨⟨z.val, hz_cl⟩, Set.mem_univ _, ?_⟩
          change PathCompletion.ofPt ⟨z.val, hcl_sub hz_cl⟩ = q
          rw [← hz]
        · have hx_fr : x ∈ frontier D.U := ⟨hx_cl, by rwa [D.isOpen_U.interior_eq]⟩
          obtain ⟨e_x, ρ, hρ, hρ_lt, s, hs, Λ, _, hiff, hcones⟩ := hfront_cones x hx_fr
          choose hComp_a p_a e_a hp_B hp_proj he_apex he_ofPt he_isom he_bdry using hcones
          let K : Set (PathCompletion D.toOpenDomain) := ⋃ a : Fin s, Metric.closedBall (p_a a) (ρ / 4)
          have hK_comp : IsCompact K := isCompact_iUnion fun a => by
            letI : CompactSpace (PathCompletion (Λ a).toOpenDomain) := hComp_a a
            haveI : Nonempty (PathCompletion (Λ a).toOpenDomain) :=
              let ⟨ω, hω⟩ := (Λ a).nonempty_U; ⟨PathCompletion.ofPt ⟨ω, hω⟩⟩
            have h := isCompact_closedBall_of_sphericalCone (half_pos hρ) (e_a a) (he_apex a) (he_isom a)
            simpa [show ρ / 2 / 2 = ρ / 4 by ring] using h
          refine ⟨ρ / 4, by positivity, K, hK_comp, fun q hq => ?_⟩
          have hq_dist : dist (PathCompletion.proj D.toOpenDomain q) x < ρ / 4 := Metric.mem_ball.mp hq
          set gap := ρ / 4 - dist (PathCompletion.proj D.toOpenDomain q) x
          have hgap : 0 < gap := sub_pos.mpr hq_dist
          have hex_seq : ∀ n : ℕ, ∃ (z : PathMetric D.toOpenDomain) (a : Fin s),
              dist (PathCompletion.ofPt z) q < min gap (1 / ((n : ℝ) + 1)) ∧
              dist (PathCompletion.ofPt z) (p_a a) < ρ / 4 := by
            intro n
            set ε := min gap (1 / ((n : ℝ) + 1))
            have hε : 0 < ε := lt_min hgap (by positivity)
            obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D.toOpenDomain) q) ε hε
            rw [dist_comm] at hz
            have hz_x : dist z.val x < ρ / 4 := by
              have h1 : dist z.val (PathCompletion.proj D.toOpenDomain q) < ρ / 4 - dist (PathCompletion.proj D.toOpenDomain q) x :=
                lt_of_le_of_lt (by simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt z) q)
                  (lt_of_lt_of_le hz (min_le_left _ _))
              linarith [dist_triangle z.val (PathCompletion.proj D.toOpenDomain q) x]
            have hz_ne : z.val ≠ x := fun h => hxU (h ▸ z.mem)
            obtain ⟨r, ω, hr0, _, hr_eq, hz_eq⟩ := exists_sphConePt_of_mem_ball x e_x hz_ne (by linarith)
            obtain ⟨a, hωa⟩ := (hiff r hr0 (by linarith) ω).mp (hz_eq ▸ z.mem)
            obtain ⟨hx_ball, he_eq⟩ := he_ofPt a ⟨r, hr0, by linarith⟩ ⟨ω, hωa⟩
            have hz_pt : (⟨sphConePt x e_x r ω, (hiff r hr0 (by linarith) ω).mpr ⟨a, hωa⟩⟩ : PathMetric D.toOpenDomain) = z :=
          PathMetric.ext hz_eq.symm
            have hd_pa : dist (PathCompletion.ofPt z) (p_a a) = r := by
              have h := he_isom a ⟨PathCompletion.ofPt _, hx_ball⟩ ⟨p_a a, Metric.mem_ball_self (half_pos hρ)⟩
              simp only [he_eq, he_apex a, sphericalConeDist] at h; rw [hz_pt] at h; exact h
            exact ⟨z, a, hz, by linarith⟩
          choose zseq aseq hz_dist hz_pa using hex_seq
          have hex_a : ∃ a : Fin s, ∀ N : ℕ, ∃ n ≥ N, aseq n = a := by
            by_contra hall; push Not at hall
            choose bound hbound using hall
            set N := (Finset.univ.sup bound) + 1
            exact hbound (aseq N) N (Nat.le_trans (Finset.le_sup (Finset.mem_univ (aseq N))) (Nat.le_succ _)) rfl
          obtain ⟨a, ha_inf⟩ := hex_a
          refine Set.mem_iUnion.mpr ⟨a, Metric.mem_closedBall.mpr (le_of_forall_pos_le_add fun ε hε => ?_)⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          obtain ⟨n, hnN, han⟩ := ha_inf N
          have hn_lt : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
            have h1 := (div_lt_iff₀ hε).mp hN
            have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
            nlinarith
          have htri := dist_triangle q (PathCompletion.ofPt (zseq n)) (p_a a)
          have hpa_n : dist (PathCompletion.ofPt (zseq n)) (p_a a) < ρ / 4 := by rw [← han]; exact hz_pa n
          rw [dist_comm q (PathCompletion.ofPt (zseq n))] at htri
          linarith [lt_of_lt_of_le (hz_dist n) ((min_le_right _ _).trans hn_lt.le)]
      choose δ hδ K hK_comp hK_sub using fun x : closure D.U => hloc_comp x.1 x.2
      have hcov : closure D.U ⊆ ⋃ x : closure D.U, Metric.ball x.1 (δ x) := fun y hy =>
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
      obtain ⟨F, hF⟩ := isClosed_closure.isCompact.elim_finite_subcover (fun x : closure D.U => Metric.ball x.1 (δ x))
        (fun x => Metric.isOpen_ball) hcov
      have huniv_sub : (Set.univ : Set (PathCompletion D.toOpenDomain)) ⊆ ⋃ x ∈ F, K x := fun q _ => by
        obtain ⟨x, hxF, hqx⟩ := Set.mem_iUnion₂.mp (hF (PathCompletion.proj_mem_closure D.toOpenDomain q))
        exact Set.mem_iUnion₂.mpr ⟨x, hxF, hK_sub x hqx⟩
      exact (F.isCompact_biUnion fun x _ => hK_comp x).of_isClosed_subset isClosed_univ huniv_sub
    letI : CompactSpace (PathCompletion D.toOpenDomain) := hComp
    -- Step 4: `bdry D` is nonempty, and `{ p | IsSphRegBdryPt D p }` is dense (hence nonempty) in `bdry D`!
    have hfront_ne : (frontier D.U).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hcl : IsClosed D.U := by
        rw [← closure_eq_iff_isClosed]; apply Set.Subset.antisymm _ subset_closure
        intro u hu; by_contra hnot
        have : u ∈ frontier D.U := ⟨hu, by rwa [D.isOpen_U.interior_eq]⟩
        rw [hemp] at this; exact this
      have hclopen : IsClopen D.U := ⟨hcl, D.isOpen_U⟩
      have hconn_S : IsConnected (Set.univ : Set (ArcSphere (k + 2))) := isConnected_univ_arcSphere (by omega)
      haveI : ConnectedSpace (ArcSphere (k + 2)) := connectedSpace_iff_univ.mpr hconn_S
      rcases isClopen_iff.mp hclopen with h0 | h1
      · obtain ⟨u, hu⟩ := D.nonempty_U; rw [h0] at hu; exact hu
      · exact D.ne_univ h1
    have hBne : (PathCompletion.bdry D.toOpenDomain).Nonempty := by
      obtain ⟨x, hx⟩ := hfront_ne
      obtain ⟨_, _, _, _, _, hs, _, _, _, hcones⟩ := hfront_cones x hx
      obtain ⟨_, p₀, _, hp₀B, _, _, _, _, _⟩ := hcones ⟨0, hs⟩
      exact ⟨p₀, hp₀B⟩
    have hBreg_dense : PathCompletion.bdry D.toOpenDomain ⊆ closure { p | IsSphRegBdryPt D p } := by
      intro q hqB
      obtain ⟨e_x, ρ, hρ, hρ_lt, Λ, hC_sub, e, he_apex, he_ofPt, he_isom, he_bdry⟩ := hbdry_cone q hqB
      obtain ⟨_, _, _, ⟨ζ, hζReg⟩, _, _, _⟩ := ih Λ
      have hζB : ζ ∈ PathCompletion.bdry Λ.toOpenDomain := by
        cases k with
        | zero => exact hζReg
        | succ _ => exact hζReg.1
      rw [Metric.mem_closure_iff]; intro ε hε
      set r := min (ρ / 4) (ε / 2)
      have hr0 : 0 < r := lt_min (by positivity) (half_pos hε)
      have hr_lt : r < ρ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      let r_sub : Set.Ioo (0 : ℝ) (ρ / 2) := ⟨r, hr0, hr_lt⟩
      refine ⟨(e.symm (some (r_sub, ζ))).1, ?_, ?_⟩
      · exact (isSphRegBdryPt_iff_cone D Λ hρ hρ_lt hC_sub e he_apex he_ofPt he_isom he_bdry r_sub hζB).mpr hζReg
      · rw [dist_comm]
        have h := he_isom (e.symm (some (r_sub, ζ))) ⟨q, Metric.mem_ball_self (half_pos hρ)⟩
        simp only [e.apply_symm_apply, he_apex, sphericalConeDist] at h
        rw [h]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    have hBreg_ne : { p | IsSphRegBdryPt D p }.Nonempty := by
      obtain ⟨q, hqB⟩ := hBne
      obtain ⟨q', hq'reg, _⟩ := Metric.mem_closure_iff.mp (hBreg_dense hqB) 1 one_pos
      exact ⟨q', hq'reg⟩
    -- Step 5: Construct `core : ConeSpaceCore` on `HeronDouble P` and verify `IsSphericalConeMfd (k + 2) core`!
    let P : BoundaryPair (PathCompletion D.toOpenDomain) := sphBoundaryPair D hBne
    let Sigma : Set (HeronDouble P) := HeronDouble.inl '' (P.B \ { p | IsSphRegBdryPt D p })
    let core : ConeSpaceCore := sphericalDoubleCore D hComp hBne hBreg_dense hBreg_ne
      (isRegularLengthSpace_diff_sphReg D) (isClosed_sphSing D)
    refine ⟨hComp, hBne, hBreg_dense, hBreg_ne, isRegularLengthSpace_diff_sphReg D, isClosed_sphSing D, ?_, ?_⟩
    · -- (A) Regular points `y ∉ Sigma`: `HasGlobalSphericalBall (k + 2)`!
      intro (y : HeronDouble P) hy
      change y ∉ Sigma at hy
      refine Quotient.inductionOn y (fun ⟨p, b⟩ hy => ?_) hy
      change (HeronDouble.mk p b : HeronDouble P) ∉ Sigma at hy
      change ∃ (r : ℝ) (hr : 0 < r), r ≤ Real.pi / 4 ∧ sphericalDoubleVol D P (Metric.ball (HeronDouble.mk p b : HeronDouble P) r) < ⊤ ∧
        HasGlobalSphericalBall (k + 2) Sigma (HeronDouble.mk p b : HeronDouble P) r hr
      by_cases hpB : p ∈ PathCompletion.bdry D.toOpenDomain
      · -- Regular boundary point: `IsSphRegBdryPt D p`!
        have hpReg : IsSphRegBdryPt D p := by
          by_contra hnr
          apply hy
          exact ⟨p, ⟨hpB, hnr⟩, by cases b; rfl; exact HeronDouble.inl_eq_inr_of_mem hpB⟩
        have hmk_eq : (HeronDouble.mk p b : HeronDouble P) = HeronDouble.inl p := by
          cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem hpB).symm
        rw [hmk_eq] at hy ⊢
        rcases hpReg with ⟨_, ρ, hρ, hρ_lt, n, hn, hnp, e, he_center, he_isom, he_B, _⟩
        obtain ⟨φ, hφ_center, hφ_isom⟩ := HeronDouble.heronDouble_sphericalHalfBall P hpB hρ
          (lt_trans hρ_lt (by linarith [Real.pi_pos])) hn hnp e he_center he_isom he_B
        obtain ⟨r_open, hr_open, hball_open⟩ := Metric.isOpen_iff.mp core.isClosed_Sigma.isOpen_compl
          (HeronDouble.inl p) hy
        set r := min (ρ / 2) r_open
        have hr : 0 < r := lt_min (half_pos hρ) hr_open
        have hr_le : r ≤ Real.pi / 4 := (min_le_left _ _).trans (by linarith)
        have hvol_lt : core.vol (Metric.ball (HeronDouble.inl p) r) < ⊤ :=
          lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (sphericalDoubleVol_univ_lt_top D P)
        refine ⟨r, hr, hr_le, hvol_lt, (Metric.ball_subset_ball (min_le_right _ _)).trans hball_open,
          (PathCompletion.proj D.toOpenDomain p).toSphere, ?_⟩
        -- Restrict `φ` to `Metric.ball (inl p) r`!
        have hsub : Metric.ball (HeronDouble.inl p : HeronDouble P) r ⊆ Metric.ball (HeronDouble.inl p) (ρ / 2) :=
          Metric.ball_subset_ball (min_le_left _ _)
        let φ_r : Metric.ball (HeronDouble.inl p : HeronDouble P) r ≃
            { u : Metric.sphere (0 : EuclideanVec (k + 3)) 1 //
                sphericalArcDist u (PathCompletion.proj D.toOpenDomain p).toSphere < r } :=
          { toFun := fun a => ⟨(φ ⟨a.1, hsub a.2⟩).1, by
              have h := hφ_isom ⟨a.1, hsub a.2⟩ ⟨HeronDouble.inl p, Metric.mem_ball_self (half_pos hρ)⟩
              rw [hφ_center] at h; rw [← h]; exact Metric.mem_ball.mp a.2⟩
            invFun := fun u =>
              let a := φ.symm ⟨u.1, lt_of_lt_of_le u.2 (min_le_left _ _)⟩
              ⟨a.1, by
                rw [Metric.mem_ball]
                have h := hφ_isom a ⟨HeronDouble.inl p, Metric.mem_ball_self (half_pos hρ)⟩
                have ha_eq : (φ a).1 = u.1 := congrArg Subtype.val (φ.apply_symm_apply _)
                rw [h, ha_eq, hφ_center]; exact u.2⟩
            left_inv := fun a => by
              apply Subtype.ext; dsimp only
              exact congrArg Subtype.val ((φ.symm_apply_eq).mpr (Subtype.ext rfl))
            right_inv := fun u => by
              apply Subtype.ext; dsimp only
              simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
        refine ⟨φ_r, Subtype.ext (by change (φ _).1 = _; exact congrArg Subtype.val hφ_center),
          fun a₁ a₂ => hφ_isom ⟨a₁.1, hsub a₁.2⟩ ⟨a₂.1, hsub a₂.2⟩⟩
      · -- Interior point `p = ofPt x`: open ball in `D.U`!
        obtain ⟨x, hx⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D.toOpenDomain → _) := by
          simpa [PathCompletion.bdry] using hpB
        subst hx
        obtain ⟨r₀, hr₀, hball_U⟩ := Metric.isOpen_iff.mp D.isOpen_U x.val x.mem
        set r := min (r₀ / 2) (Real.pi / 4)
        have hr : 0 < r := lt_min (half_pos hr₀) (by positivity)
        have hr_le : r ≤ Real.pi / 4 := min_le_right _ _
        have h2r_sub : Metric.ball x.val (2 * r) ⊆ D.U :=
          (Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) (Real.pi / 4)])).trans hball_U
        have hdist_B : ∀ w ∈ PathCompletion.bdry D.toOpenDomain, 2 * r ≤ dist (PathCompletion.ofPt x) w := fun w hw => by
          have hw_notU : PathCompletion.proj D.toOpenDomain w ∉ D.U :=
            fun hU => (PathCompletion.proj_mem_frontier_of_mem_bdry D.toOpenDomain hw).2
              (by rw [D.toOpenDomain.isOpen_U.interior_eq]; exact hU)
          have hge : 2 * r ≤ dist x.val (PathCompletion.proj D.toOpenDomain w) := by
            by_contra hlt; push Not at hlt
            rw [dist_comm] at hlt; exact hw_notU (h2r_sub (Metric.mem_ball.mpr hlt))
          exact hge.trans (by simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt x) w)
        -- Every point `z ∈ Metric.ball (mk (ofPt x) b) r` has the SAME sheet `b` and lies in `ofPt '' B(x, r)`!
        have hsame_sheet : ∀ z ∈ Metric.ball (HeronDouble.mk (PathCompletion.ofPt x) b : HeronDouble P) r,
            ∃ w : PathMetric D.toOpenDomain, z = HeronDouble.mk (PathCompletion.ofPt w) b ∧ dist w.val x.val < r := by
          intro z hz
          refine Quotient.inductionOn z (fun ⟨q, b'⟩ hz => ?_) hz
          change (HeronDouble.mk q b' : HeronDouble P) ∈ Metric.ball (HeronDouble.mk (PathCompletion.ofPt x) b) r at hz
          have hq_dist : dist q (PathCompletion.ofPt x) < r := by
            have h1 := Metric.mem_ball.mp hz
            exact lt_of_le_of_lt (HeronDouble.dist_fold_le (HeronDouble.mk q b') (HeronDouble.mk (PathCompletion.ofPt x) b)) h1
          have hqx : dist (PathCompletion.proj D.toOpenDomain q) x.val < r :=
            lt_of_le_of_lt (by simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le q (PathCompletion.ofPt x)) hq_dist
          have hqU : PathCompletion.proj D.toOpenDomain q ∈ D.U := h2r_sub (Metric.mem_ball.mpr (by linarith))
          obtain ⟨w, hw⟩ : q ∈ Set.range (PathCompletion.ofPt : PathMetric D.toOpenDomain → _) :=
            (PathCompletion.range_ofPt_eq_preimage D.toOpenDomain).symm ▸ hqU
          subst hw
          have hb_eq : b' = b := by
            by_contra hne
            have hcross : HeronDouble.crossDist P (PathCompletion.ofPt w) (PathCompletion.ofPt x) < r := by
              have h1 := Metric.mem_ball.mp hz
              cases b <;> cases b'
              · exact absurd rfl hne
              · rwa [show dist (HeronDouble.mk _ true : HeronDouble P) (HeronDouble.mk _ false) = _ from HeronDouble.dist_inr_inl _ _] at h1
              · rwa [show dist (HeronDouble.mk _ false : HeronDouble P) (HeronDouble.mk _ true) = _ from HeronDouble.dist_inl_inr _ _] at h1
              · exact absurd rfl hne
            obtain ⟨u, huB, hueq⟩ := HeronDouble.crossDist_attained P (PathCompletion.ofPt w) (PathCompletion.ofPt x)
            have hge := hdist_B u huB; rw [dist_comm] at hge
            linarith [dist_nonneg (x := PathCompletion.ofPt w) (y := u)]
          subst hb_eq
          exact ⟨w, rfl, by rwa [PathCompletion.proj_ofPt] at hqx⟩
        have hball_sub_compl : Metric.ball (HeronDouble.mk (PathCompletion.ofPt x) b : HeronDouble P) r ⊆ Sigmaᶜ := by
          intro z hz ⟨q, ⟨hqB, _⟩, heq⟩
          obtain ⟨w, rfl, _⟩ := hsame_sheet z hz
          have hqw : q = PathCompletion.ofPt w := (HeronDouble.mk_eq_iff.mp heq).1
          rw [hqw] at hqB; exact hqB ⟨w, rfl⟩
        have hvol_lt : sphericalDoubleVol D P (Metric.ball (HeronDouble.mk (PathCompletion.ofPt x) b : HeronDouble P) r) < ⊤ :=
          lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (sphericalDoubleVol_univ_lt_top D P)
        have hr_sub : Metric.ball x.val r ⊆ D.toOpenDomain.U := (Metric.ball_subset_ball (by linarith)).trans h2r_sub
        refine ⟨r, hr, hr_le, hvol_lt, hball_sub_compl, x.val.toSphere, ?_⟩
        let φ : Metric.ball (HeronDouble.mk (PathCompletion.ofPt x) b : HeronDouble P) r ≃
            { u : Metric.sphere (0 : EuclideanVec (k + 3)) 1 // sphericalArcDist u x.val.toSphere < r } :=
          { toFun := fun z => ⟨(PathCompletion.proj D.toOpenDomain (HeronDouble.fold z.1)).toSphere, by
              obtain ⟨w, hw_eq, hwx⟩ := hsame_sheet z.1 z.2
              rw [hw_eq, HeronDouble.fold_mk, PathCompletion.proj_ofPt]; exact hwx⟩
            invFun := fun u =>
              let hu_ball : (⟨u.1⟩ : ArcSphere (k + 2)) ∈ Metric.ball x.val r :=
                Metric.mem_ball.mpr (by change sphericalArcDist u.1 x.val.toSphere < r; exact u.2)
              let w : PathMetric D.toOpenDomain := ⟨⟨u.1⟩, hr_sub hu_ball⟩
              ⟨HeronDouble.mk (PathCompletion.ofPt w) b, by
                rw [Metric.mem_ball, HeronDouble.dist_mk_same, (PathCompletion.isometry_ofPt D.toOpenDomain).dist_eq]
                have hdist := PathMetric.dist_eq_on_ball (D := D.toOpenDomain) (x₀ := x.val) (r := r) hr
                  (show r ≤ (sphereAmbient (k + 2)).R_max / 2 by change r ≤ Real.pi / 2 / 2; linarith)
                  hr_sub (x := w) (y := x) hu_ball (Metric.mem_ball_self hr)
                rw [hdist]
                exact u.2⟩
            left_inv := fun z => by
              apply Subtype.ext; dsimp only
              obtain ⟨w, hw_eq, _⟩ := hsame_sheet z.1 z.2
              have hval : (⟨(PathCompletion.proj D.toOpenDomain (HeronDouble.fold z.1)).toSphere⟩ : ArcSphere (k + 2)) = w.val := by
                rw [hw_eq, HeronDouble.fold_mk, PathCompletion.proj_ofPt]
              exact (congrArg (fun p => HeronDouble.mk (PathCompletion.ofPt p) b) (PathMetric.ext hval)).trans hw_eq.symm
            right_inv := fun u => by
              apply Subtype.ext; dsimp only
              rw [HeronDouble.fold_mk, PathCompletion.proj_ofPt] }
        refine ⟨φ, Subtype.ext (by simp [φ, HeronDouble.fold_mk, PathCompletion.proj_ofPt]), fun z₁ z₂ => ?_⟩
        obtain ⟨w₁, hw₁, hw₁x⟩ := hsame_sheet z₁.1 z₁.2
        obtain ⟨w₂, hw₂, hw₂x⟩ := hsame_sheet z₂.1 z₂.2
        change dist z₁.1 z₂.1 =
          sphericalArcDist (PathCompletion.proj D.toOpenDomain (HeronDouble.fold z₁.1)).toSphere
            (PathCompletion.proj D.toOpenDomain (HeronDouble.fold z₂.1)).toSphere
        rw [hw₁, hw₂, HeronDouble.dist_mk_same, (PathCompletion.isometry_ofPt D.toOpenDomain).dist_eq,
          HeronDouble.fold_mk, HeronDouble.fold_mk, PathCompletion.proj_ofPt, PathCompletion.proj_ofPt]
        exact PathMetric.dist_eq_on_ball (D := D.toOpenDomain) (x₀ := x.val) (r := r) hr
          (show r ≤ (sphereAmbient (k + 2)).R_max / 2 by change r ≤ Real.pi / 2 / 2; linarith)
          hr_sub (Metric.mem_ball.mpr hw₁x) (Metric.mem_ball.mpr hw₂x)
    · -- (B) Singular points `q ∈ Sigma`: `SphericalConeChart core (k + 2) q link`!
      rintro q ⟨p, ⟨hpB, hp_notReg⟩, rfl⟩
      obtain ⟨e_x, ρ, hρ, hρ_lt, Λ, hC_sub, e, he_apex, he_ofPt, he_isom, he_bdry⟩ := hbdry_cone p hpB
      obtain ⟨hComp_Λ, hBne_Λ, hBreg_dense_Λ, hBreg_ne_Λ, hX_len_Λ, hClosed_sing_Λ, hMfd_Λ⟩ := ih Λ
      letI : CompactSpace (PathCompletion Λ.toOpenDomain) := hComp_Λ
      let P_Λ : BoundaryPair (PathCompletion Λ.toOpenDomain) := sphBoundaryPair Λ hBne_Λ
      let link : ConeSpaceCore :=
        sphericalDoubleCore Λ hComp_Λ hBne_Λ hBreg_dense_Λ hBreg_ne_Λ hX_len_Λ hClosed_sing_Λ
      have he_rad : ∀ a : Metric.ball p (ρ / 2),
          (e a = none → dist a.1 p = 0) ∧ ∀ r ω, e a = some (r, ω) → dist a.1 p = r.1 := fun a => by
        have h := he_isom a ⟨p, Metric.mem_ball_self (half_pos hρ)⟩; rw [he_apex] at h
        exact ⟨fun h' => by simpa [h', sphericalConeDist] using h,
               fun r ω h' => by simpa [h', sphericalConeDist] using h⟩
      let E := HeronDouble.liftConeEquiv P P_Λ hpB (half_pos hρ) e he_apex
        (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_bdry
      -- Keep the endpoint abstract while checking the laws of the transported chart.
      obtain ⟨r₄, hr₄, hsub4⟩ : ∃ r₄ : ℝ, 0 < r₄ ∧ ρ / 2 / 2 = r₄ := ⟨ρ / 4, by positivity, by ring⟩
      let E4 : Metric.ball (HeronDouble.inl p : HeronDouble P) r₄ ≃ ConePt (HeronDouble P_Λ) r₄ :=
        hsub4 ▸ E
      have hE4_apex : E4 ⟨HeronDouble.inl p, Metric.mem_ball_self (by positivity)⟩ = none :=
        (coneEquiv_radius_cast hsub4 E).1 (by positivity) (by positivity)
          (HeronDouble.liftConeEquiv_map_apex P P_Λ hpB (half_pos hρ) e he_apex
            (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_bdry)
      have hE4_isom : ∀ a b : Metric.ball (HeronDouble.inl p : HeronDouble P) r₄,
          dist a.1 b.1 = sphericalConeDist (E4 a) (E4 b) :=
        (coneEquiv_radius_cast hsub4 E).2.2.1
          (HeronDouble.liftConeEquiv_isom_spherical P P_Λ hpB (half_pos hρ) (by linarith) e he_apex he_isom he_bdry)
      have hE4_symm_some : ∀ (r : Set.Ioo (0 : ℝ) r₄) (ω : PathCompletion Λ.toOpenDomain) (b : Bool),
          (E4.symm (some (r, HeronDouble.mk ω b))).1 =
            HeronDouble.mk (e.symm (some (⟨r.1, r.2.1, by linarith [r.2.2]⟩, ω))).1 b := fun r ω b => by
        rw [(coneEquiv_radius_cast hsub4 E).2.1 r (HeronDouble.mk ω b)]
        exact HeronDouble.liftConeEquiv_symm_some P P_Λ hpB (half_pos hρ) e he_apex
          (fun a => by cases h' : e a with | none => exact (he_rad a).1 h' | some rω => exact (he_rad a).2 rω.1 rω.2 h') he_bdry
          ⟨r.1, r.2.1, hsub4.symm ▸ r.2.2⟩ ω b
      have hE4_sig : ∀ a : Metric.ball (HeronDouble.inl p : HeronDouble P) r₄,
          a.1 ∈ Sigma ↔
            E4 a = none ∨ ∃ q : Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ,
              E4 a = some q ∧ q.2 ∈ HeronDouble.inl '' (P_Λ.B \ { ζ | IsSphRegBdryPt Λ ζ }) := by
        intro a
        rw [← E4.symm_apply_apply a]
        generalize E4 a = ca
        rw [E4.apply_symm_apply]
        cases ca with
        | none =>
          have hap : (E4.symm none).1 = HeronDouble.inl p := by
            have := congrArg (fun z => (E4.symm z).1) hE4_apex.symm; simpa using this
          rw [hap]; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨p, ⟨hpB, hp_notReg⟩, rfl⟩⟩
        | some rζ =>
          rcases rζ with ⟨r, ζ⟩
          refine Quotient.inductionOn ζ fun ⟨ω, b⟩ => ?_
          change (E4.symm (some (r, HeronDouble.mk ω b))).1 ∈ Sigma ↔
            some (r, HeronDouble.mk ω b) = none ∨ ∃ q : Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ,
              some (r, HeronDouble.mk ω b) = some q ∧ q.2 ∈ HeronDouble.inl '' (P_Λ.B \ { ζ | IsSphRegBdryPt Λ ζ })
          rw [hE4_symm_some r ω b]
          let r' : Set.Ioo (0 : ℝ) (ρ / 2) := ⟨r.1, r.2.1, by linarith [r.2.2]⟩
          let q_sub := e.symm (some (r', ω))
          simp only [Option.some.injEq, reduceCtorEq, false_or, exists_eq_left']
          constructor
          · rintro ⟨w, ⟨hwB, hw_notReg⟩, heq⟩
            have hwk : w = q_sub.1 := (HeronDouble.mk_eq_iff.mp heq).1
            rw [hwk] at hwB hw_notReg
            have hωB : ω ∈ PathCompletion.bdry Λ.toOpenDomain := by
              rcases (he_bdry q_sub).mp hwB with hnone | ⟨r₁, ω₁, hsome, hω₁B⟩
              · rw [e.apply_symm_apply] at hnone; cases hnone
              · rw [e.apply_symm_apply] at hsome; cases hsome; exact hω₁B
            have hω_notReg : ¬ IsSphRegBdryPt Λ ω := fun hreg =>
              hw_notReg ((isSphRegBdryPt_iff_cone D Λ hρ hρ_lt hC_sub e he_apex he_ofPt he_isom he_bdry r' hωB).mpr hreg)
            exact ⟨ω, ⟨hωB, hω_notReg⟩, by cases b; rfl; exact HeronDouble.inl_eq_inr_of_mem hωB⟩
          · rintro ⟨ω', ⟨hω'B, hω'_notReg⟩, heq⟩
            have hωeq : ω' = ω := (HeronDouble.mk_eq_iff.mp heq).1
            subst hωeq
            have hqB : q_sub.1 ∈ PathCompletion.bdry D.toOpenDomain :=
              (he_bdry q_sub).mpr (Or.inr ⟨r', ω', e.apply_symm_apply _, hω'B⟩)
            have hq_notReg : ¬ IsSphRegBdryPt D q_sub.1 := fun hreg =>
              hω'_notReg ((isSphRegBdryPt_iff_cone D Λ hρ hρ_lt hC_sub e he_apex he_ofPt he_isom he_bdry r' hω'B).mp hreg)
            exact ⟨q_sub.1, ⟨hqB, hq_notReg⟩, by cases b; rfl; exact HeronDouble.inl_eq_inr_of_mem hqB⟩
      have hE4_vol : ∀ A : Set (Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ), MeasurableSet A →
          sphericalDoubleVol D P (Subtype.val '' (E4.symm '' (Option.some '' A))) =
            ((sphericalConeRadialMeasure (k + 2) r₄).prod (sphericalDoubleVol Λ P_Λ)) A := fun A hA =>
        sphericalDoubleVol_cone_at_radius D Λ P P_Λ rfl rfl hρ hρ_lt hC_sub hpB e he_apex he_ofPt he_rad he_bdry r₄ hsub4 A hA
      exact ⟨link, hMfd_Λ, ⟨{
        ρ := r₄
        hρ_pos := hr₄
        hρ_lt := by linarith
        toCone := E4
        map_apex := hE4_apex
        isom := hE4_isom
        sigma_iff := hE4_sig
        vol_cone := hE4_vol }⟩⟩

end InductiveSphericalDoubling

end PolyhedralBilliards

end
