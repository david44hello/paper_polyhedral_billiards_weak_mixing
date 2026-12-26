-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.UnitTangentFlow
public import PolyhedralBilliards.DevelopingHolonomy
public import PolyhedralBilliards.LocalPlaneWave
public import PolyhedralBilliards.HaarCocycle
public import PolyhedralBilliards.ConeWeakMixing
public import PolyhedralBilliards.PolytopeDouble
public import PolyhedralBilliards.DoubleHolonomy

/-!
# Theorem 1.2(b)–(c): Complete Classification of `L²` Eigenfunctions and Weak Mixing on Flat Cone Manifolds (§5.1)

Combines:
- Theorem 1.2(a) (`HasLocalPlaneWave`: `f(x, v) = c_V(v) exp(i λ ⟪x, v⟫)` on every connected
  flat chart ball `B ⊂ c.target`),
- `DevelopingHolonomy` (`exists_flat_developing_and_holonomy`: universal cover `M̃°`, affine
  holonomy `hol : π₁(M°, x₀) →* SO(d) ⋉ ℝ^d`, and developing map `dev : M̃° → ℝ^d`),
- `HaarCocycle` (Lemma 5.1 Haar cocycle rigidity + Lemma 5.2 spectral weak mixing),
- `ConeWeakMixing` (Section 5.1 complete-geodesic boundedness obstruction + deck cocycle cancellation),
- `PolytopeDouble` (nonconstant sphere invariant for non-transitive compact subgroups)
to prove **Theorem 1.2(b)** and **Theorem 1.2(c)** end-to-end on arbitrary `FlatConeMfd d hd`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

section Theorem12bc

variable {d : ℕ} {hd : 2 ≤ d}

/-- Linear holonomy subgroup `Hol(M°) ≤ SO(d) ≤ O(ℝ^d)` induced by an affine holonomy
    homomorphism `hol : π₁(M°, x₀) →* AffOrth d`. -/
noncomputable def holonomyLinearSubgroup {M : FlatConeMfd d hd} {x₀ : MReg M}
    (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d) :
    Subgroup (OrthGroup (EuclideanVec d)) :=
  Subgroup.map ((AffOrth.linearProj d).comp hol) ⊤

/-- Local plane-wave property (conclusion of Theorem 1.2(a)) on a flat cone manifold `M`:
    on every open ball `B(y₀, r) ⊆ c.target` of every flat chart `c ∈ M.charts`, the chart
    pullback of `f` equals `c_B(v) exp(i λ ⟪y, v⟫)` a.e. for some `c_B ∈ L²(S^{d-1}, σ)`. -/
def HasLocalPlaneWave (M : FlatConeMfd d hd) {ν : Measure (UnitTangent M)}
    (lam : ℝ) (f : Lp ℂ 2 ν) : Prop :=
  ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y₀ : EuclideanVec d) (r : ℝ), 0 < r → Metric.ball y₀ r ⊆ c.target →
    ∃ c_B : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
      MemLp c_B 2 (sphereProbMeasure d) ∧
      ∀ᵐ p ∂((volume.restrict (Metric.ball y₀ r)).prod (sphereProbMeasure d)),
        ∀ (hy : p.1 ∈ c.target),
          f (utMk M c hc ⟨c.invFun p.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
              (c.invMapsTo hy) p.2) =
            c_B p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))

section Helpers

variable {d : ℕ} {hd : 2 ≤ d}

/-! ### A. Flat Chart, Volume, and Unit Tangent Bundle Helpers -/

private lemma flatChart_continuousAt_toFun (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) {x : M.core.Carrier} (hx : x ∈ c.source) :
    ContinuousAt c.toFun x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr_pos, _, hisom⟩ := c.localIsom x hx
  refine ⟨min r ε, lt_min hr_pos hε, fun y hy => ?_⟩
  have hyr : y ∈ Metric.ball x r := lt_of_lt_of_le hy (min_le_left _ _)
  rw [hisom y hyr x (Metric.mem_ball_self hr_pos)]
  exact lt_of_lt_of_le hy (min_le_right _ _)

private lemma flatChart_continuousOn_toFun (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) :
    ContinuousOn c.toFun c.source := fun _ hx =>
  (flatChart_continuousAt_toFun M c hx).continuousWithinAt

private lemma flatChart_invFun_image_eq (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) {B : Set (EuclideanVec d)} (hB : B ⊆ c.target) :
    c.invFun '' B = c.source ∩ c.toFun ⁻¹' B := by
  ext a
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨y, hyB, rfl⟩
    exact ⟨c.invMapsTo (hB hyB), by rw [c.right_inv y (hB hyB)]; exact hyB⟩
  · rintro ⟨ha, hfa⟩
    exact ⟨c.toFun a, hfa, c.left_inv a ha⟩

private lemma flatChart_toFun_image_eq (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) {E : Set M.core.Carrier} (hE : E ⊆ c.source) :
    c.toFun '' E = c.target ∩ c.invFun ⁻¹' E := by
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨a, haE, rfl⟩
    exact ⟨c.mapsTo (hE haE), by rw [c.left_inv a (hE haE)]; exact haE⟩
  · rintro ⟨hy, hiy⟩
    exact ⟨c.invFun y, hiy, c.right_inv y hy⟩

private lemma flatChart_isOpen_invFun_image (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) {B : Set (EuclideanVec d)}
    (hB_open : IsOpen B) (hB : B ⊆ c.target) :
    IsOpen (c.invFun '' B) := by
  rw [flatChart_invFun_image_eq M c hB]
  exact (flatChart_continuousOn_toFun M c).isOpen_inter_preimage c.isOpen_source hB_open

private lemma flatChart_measurableSet_toFun_image (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) {E : Set M.core.Carrier}
    (hE_meas : MeasurableSet E) (hE : E ⊆ c.source) :
    MeasurableSet (c.toFun '' E) := by
  rw [flatChart_toFun_image_eq M c hE]
  have hcont_sub : Continuous (fun y : { y : EuclideanVec d // y ∈ c.target } => c.invFun y.1) :=
    c.continuousOn_invFun.domRestrict
  have hmeas_sub : MeasurableSet { y : { y : EuclideanVec d // y ∈ c.target } | c.invFun y.1 ∈ E } :=
    hE_meas.preimage hcont_sub.measurable
  have hemb : MeasurableEmbedding (Subtype.val : { y : EuclideanVec d // y ∈ c.target } → EuclideanVec d) :=
    MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet
  have heq : c.target ∩ c.invFun ⁻¹' E =
      Subtype.val '' { y : { y : EuclideanVec d // y ∈ c.target } | c.invFun y.1 ∈ E } := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨hy, hiy⟩; exact ⟨y, hy, hiy, rfl⟩
    · rintro ⟨_, hy, hiy, rfl⟩; exact ⟨hy, hiy⟩
  rw [heq]
  exact hemb.measurableSet_image.mpr hmeas_sub

private lemma flatChart_exists_ball_subset (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) {x : M.core.Carrier} (hx : x ∈ c.source)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, Metric.ball (c.toFun x) ρ ⊆ c.target ∧
      c.invFun '' Metric.ball (c.toFun x) ρ ⊆ Metric.ball x r := by
  have hy : c.toFun x ∈ c.target := c.mapsTo hx
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.isOpen_iff.mp c.isOpen_target (c.toFun x) hy
  have hcontAt : ContinuousAt c.invFun (c.toFun x) :=
    c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds hy)
  have hnhds : c.invFun ⁻¹' Metric.ball x r ∈ 𝓝 (c.toFun x) :=
    hcontAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [c.left_inv x hx]; exact Metric.mem_ball_self hr))
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₁
  · rintro _ ⟨y, hyB, rfl⟩
    exact hρ₂ (Metric.ball_subset_ball (min_le_right _ _) hyB)

private lemma vol_univ_ne_zero (M : FlatConeMfd d hd) : M.core.vol Set.univ ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := M.core.isConnected_reg.nonempty
  obtain ⟨c₀, hc₀, hx₀c⟩ := M.oriented_atlas.1 x₀ hx₀
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp c₀.isOpen_target (c₀.toFun x₀) (c₀.mapsTo hx₀c)
  set U : Set M.core.Carrier := c₀.invFun '' Metric.ball (c₀.toFun x₀) ρ
  have hU_open : IsOpen U := flatChart_isOpen_invFun_image M c₀ Metric.isOpen_ball hρ_sub
  have hU_sub : U ⊆ c₀.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c₀.invMapsTo (hρ_sub hy)
  have hU_img : c₀.toFun '' U = Metric.ball (c₀.toFun x₀) ρ := by
    ext y
    simp only [U, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [c₀.right_inv w (hρ_sub hw)]
    · intro hy
      exact ⟨c₀.invFun y, ⟨y, hy, rfl⟩, c₀.right_inv y (hρ_sub hy)⟩
  have hvolU : M.core.vol U = volume (Metric.ball (c₀.toFun x₀) ρ) := by
    rw [M.vol_chart c₀ hc₀ U hU_open.measurableSet hU_sub, hU_img]
  have hpos : 0 < M.core.vol U := by
    rw [hvolU]
    exact Metric.measure_ball_pos volume (c₀.toFun x₀) hρ_pos
  exact (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ U))).ne'

private lemma vol_univ_ne_top (M : FlatConeMfd d hd) (hne : FlatBounds M) :
    M.core.vol Set.univ ≠ ⊤ :=
  (hne).1.ne

def utOfChart (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    UnitTangent M :=
  utMk M c hc ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
    (c.invMapsTo hy) v

private lemma utProj_utOfChart (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    (utProj M (utOfChart M c hc y hy v)).1 = c.invFun y := rfl

private lemma utChartEquiv_utOfChart (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    (utChartEquiv M c hc ⟨utOfChart M c hc y hy v, c.invMapsTo hy⟩).2 = v := by
  have h := (utChartEquiv M c hc).right_inv
    (⟨⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩, c.invMapsTo hy⟩, v)
  exact congrArg Prod.snd h

private lemma utOfChart_utChartEquiv (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (z : UnitTangent M) (hz : (utProj M z).1 ∈ c.source) :
    utOfChart M c hc (c.toFun (utProj M z).1) (c.mapsTo hz)
      (utChartEquiv M c hc ⟨z, hz⟩).2 = z := by
  have hleft := (utChartEquiv M c hc).left_inv ⟨z, hz⟩
  have hinv : c.invFun (c.toFun (utProj M z).1) = (utProj M z).1 := c.left_inv _ hz
  have hpt : (⟨c.invFun (c.toFun (utProj M z).1),
      Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (c.mapsTo hz))⟩ : MReg M) = utProj M z :=
    Subtype.ext hinv
  have hmk : utOfChart M c hc (c.toFun (utProj M z).1) (c.mapsTo hz) (utChartEquiv M c hc ⟨z, hz⟩).2 =
      ((utChartEquiv M c hc).symm (utChartEquiv M c hc ⟨z, hz⟩)).1 := by
    unfold utOfChart utMk
    apply Quotient.sound
    refine ⟨hpt, ?_⟩
    simp only [hinv, chartRot_self M hc hz, orthSphereMap_one]
  rw [hmk]
  exact congrArg Subtype.val hleft

private lemma utMk_chart_change (M : FlatConeMfd d hd)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d} (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utMk M c₁ hc₁ x hx₁ v =
      utMk M c₂ hc₂ x hx₂ (orthSphereMap (chartRot M c₁ c₂ x.1) v) :=
  Quotient.sound ⟨rfl, rfl⟩

private lemma utChartEquiv_snd_chart_change (M : FlatConeMfd d hd)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d} (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    (z : UnitTangent M) (hz₁ : (utProj M z).1 ∈ c₁.source) (hz₂ : (utProj M z).1 ∈ c₂.source) :
    (utChartEquiv M c₂ hc₂ ⟨z, hz₂⟩).2 =
      orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2 := by
  have h1 : z = utMk M c₁ hc₁ (utProj M z) hz₁ (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2 := by
    have hl := (utChartEquiv M c₁ hc₁).left_inv ⟨z, hz₁⟩
    exact (congrArg Subtype.val hl).symm
  have h2 : z = utMk M c₂ hc₂ (utProj M z) hz₂
      (orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2) :=
    h1.trans (utMk_chart_change M hc₁ hc₂ (utProj M z) hz₁ hz₂ _)
  have h3 := (utChartEquiv M c₂ hc₂).right_inv
    (⟨utProj M z, hz₂⟩,
      orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2)
  have h4 : (⟨z, hz₂⟩ : { w : UnitTangent M // (utProj M w).1 ∈ c₂.source }) =
      (utChartEquiv M c₂ hc₂).symm
        (⟨utProj M z, hz₂⟩,
          orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2) :=
    Subtype.ext h2
  rw [h4]
  exact congrArg Prod.snd h3

private lemma continuous_utMk_chart (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Continuous (fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
      utMk M c hc xv.1.1 xv.1.2 xv.2) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup (fun (c' : { c' // c' ∈ M.charts }) =>
    TopologicalSpace.coinduced
      (fun xv : { x : MReg M // x.1 ∈ c'.1.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        utMk M c'.1 c'.2 xv.1.1 xv.1.2 xv.2) inferInstance) ⟨c, hc⟩

private lemma continuous_utProj (M : FlatConeMfd d hd) : Continuous (utProj M) := by
  rw [continuous_iff_coinduced_le]
  change TopologicalSpace.coinduced (utProj M)
    (⨆ c : { c // c ∈ M.charts },
      TopologicalSpace.coinduced
        (fun xv : { x : MReg M // x.1 ∈ c.1.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
          utMk M c.1 c.2 xv.1.1 xv.1.2 xv.2) inferInstance) ≤ _
  rw [coinduced_iSup]
  refine iSup_le fun c => ?_
  rw [coinduced_compose]
  rw [← continuous_iff_coinduced_le]
  exact continuous_subtypeVal.comp continuous_fst

private lemma continuous_utOfChart_sub (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Continuous (fun p : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 =>
      utOfChart M c hc p.1.1 p.1.2 p.2) := by
  have h1 : Continuous (fun y : { y : EuclideanVec d // y ∈ c.target } =>
      (⟨⟨c.invFun y.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo y.2)⟩,
        c.invMapsTo y.2⟩ : { x : MReg M // x.1 ∈ c.source })) :=
    Continuous.subtype_mk (Continuous.subtype_mk c.continuousOn_invFun.domRestrict _) _
  exact (continuous_utMk_chart M c hc).comp (h1.prodMap continuous_id)

/-- Null-set transfer between `ν` on `utProj ⁻¹' (c.invFun '' B)` and
    `(volume.restrict B).prod (sphereProbMeasure d)` for measurable `S ⊆ UnitTangent M`. -/
private lemma nu_chart_eq_zero_iff (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {B : Set (EuclideanVec d)} (hB_meas : MeasurableSet B) (hB : B ⊆ c.target)
    {S : Set (UnitTangent M)} (hS_meas : MeasurableSet S) :
    ν { z | (utProj M z).1 ∈ c.invFun '' B ∧ z ∈ S } = 0 ↔
      ((volume.restrict B).prod (sphereProbMeasure d))
        { p | ∃ hy : p.1 ∈ B, utOfChart M c hc p.1 (hB hy) p.2 ∈ S } = 0 := by
  set A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    { p | ∃ hy : p.1 ∈ B, utOfChart M c hc p.1 (hB hy) p.2 ∈ S }
  have hA_sub : A ⊆ c.target ×ˢ Set.univ := by
    rintro ⟨y, v⟩ ⟨hy, _⟩
    exact ⟨hB hy, Set.mem_univ v⟩
  have hA_sub_B : A ⊆ B ×ˢ Set.univ := by
    rintro ⟨y, v⟩ ⟨hy, _⟩
    exact ⟨hy, Set.mem_univ v⟩
  have hA_meas : MeasurableSet A := by
    let ψ : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 →
        UnitTangent M := fun p => utOfChart M c hc p.1.1 p.1.2 p.2
    have hψ_meas : Measurable ψ := (continuous_utOfChart_sub M c hc).measurable
    let T : Set ({ y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1) :=
      (ψ ⁻¹' S) ∩ { p | p.1.1 ∈ B }
    have hT_meas : MeasurableSet T :=
      (hS_meas.preimage hψ_meas).inter
        (hB_meas.preimage (continuous_subtypeVal.measurable.comp measurable_fst))
    let emb : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := Prod.map Subtype.val id
    have hemb : MeasurableEmbedding emb :=
      (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
    have hA_eq : A = emb '' T := by
      ext ⟨y, v⟩
      simp only [A, T, emb, ψ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff,
        Set.mem_preimage]
      constructor
      · rintro ⟨hyB, hS⟩
        exact ⟨(⟨y, hB hyB⟩, v), ⟨hS, hyB⟩, rfl⟩
      · rintro ⟨⟨⟨y', hy'⟩, v'⟩, ⟨hS, hyB⟩, hEq⟩
        have hyEq : y' = y := congrArg Prod.fst hEq
        have hvEq : v' = v := congrArg Prod.snd hEq
        subst hyEq; subst hvEq
        exact ⟨hyB, hS⟩
    rw [hA_eq]
    exact hemb.measurableSet_image.mpr hT_meas
  have hset_eq : { z : UnitTangent M | (utProj M z).1 ∈ c.invFun '' B ∧ z ∈ S } =
      { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } := by
    ext z
    simp only [Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨⟨y, hyB, hyz⟩, hzS⟩
      have hz : (utProj M z).1 ∈ c.source := hyz ▸ c.invMapsTo (hB hyB)
      refine ⟨hz, ?_, ?_⟩
      · rw [← hyz, c.right_inv y (hB hyB)]; exact hyB
      · convert hzS using 1
        exact utOfChart_utChartEquiv M c hc z hz
    · rintro ⟨hz, hyB, hS⟩
      refine ⟨⟨c.toFun (utProj M z).1, hyB, c.left_inv _ hz⟩, ?_⟩
      rwa [utOfChart_utChartEquiv M c hc z hz] at hS
  rw [hset_eq, hν_chart c hc A hA_meas hA_sub]
  have hprod_eq : ((volume.restrict B).prod (sphereProbMeasure d)) A =
      (volume.prod (sphereProbMeasure d)) A := by
    have : (volume.restrict B).prod (sphereProbMeasure d) =
        (volume.prod (sphereProbMeasure d)).restrict (B ×ˢ Set.univ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
    rw [this, Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hA_sub_B]
  rw [hprod_eq]
  have hinv_ne0 : (M.core.vol Set.univ)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (vol_univ_ne_top M hne)
  exact mul_eq_zero.trans (or_iff_right hinv_ne0)

/-- Transfer `ν`-a.e. equality on `UnitTangent M` to a.e. equality on a chart ball `B × S^{d-1}`. -/
private lemma ae_chart_of_ae_nu (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {B : Set (EuclideanVec d)} (hB_meas : MeasurableSet B) (hB : B ⊆ c.target)
    {P : UnitTangent M → Prop} (hP : ∀ᵐ z ∂ν, P z) :
    ∀ᵐ p ∂((volume.restrict B).prod (sphereProbMeasure d)),
      ∀ hy : p.1 ∈ B, P (utOfChart M c hc p.1 (hB hy) p.2) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hnull := (nu_chart_eq_zero_iff M hne hν_chart c hc hB_meas hB hN_meas).mp
    (measure_mono_null (fun _ h => h.2) hN_zero)
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro p hp
  simp only [Set.mem_ofPred_eq, not_forall] at hp
  obtain ⟨hyB, hnotP⟩ := hp
  exact ⟨hyB, hN_sub hnotP⟩

/-! ### B. Universal Cover, Deck Action, Path Truncation, and Local Developing Map Helpers -/

private lemma deckAct_trans {X : Type*} [TopologicalSpace X] {x₀ : X}
    (γ : FundamentalGroup X x₀) (z : FlatUniversalCover X x₀) {y : X} (α : Path (ucProj z) y) :
    (⟨y, (deckAct γ z).2.trans ⟦α⟧⟩ : FlatUniversalCover X x₀) =
      deckAct γ ⟨y, z.2.trans ⟦α⟧⟩ := by
  rcases z with ⟨x, p⟩
  dsimp only [deckAct, ucProj] at *
  congr 1
  exact Path.Homotopic.Quotient.trans_assoc (FundamentalGroup.toPath (x := x₀) γ⁻¹) p ⟦α⟧

private lemma exists_deckAct_of_ucProj_eq {X : Type*} [TopologicalSpace X] {x₀ : X}
    (z₁ z₂ : FlatUniversalCover X x₀) (h : ucProj z₁ = ucProj z₂) :
    ∃ γ : FundamentalGroup X x₀, deckAct γ z₁ = z₂ := by
  rcases z₁ with ⟨x₁, p₁⟩
  rcases z₂ with ⟨x₂, p₂⟩
  change x₁ = x₂ at h
  subst h
  let γ : FundamentalGroup X x₀ := (FundamentalGroup.fromPath (p₂.trans p₁.symm))⁻¹
  refine ⟨γ, ?_⟩
  have hto : FundamentalGroup.toPath (x := x₀) γ⁻¹ = p₂.trans p₁.symm := by
    simp only [γ, inv_inv]
  simp only [deckAct, hto]
  congr 1
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

private def pathTruncate {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (t : unitInterval) : Path x₀ (γ t) where
  toFun s := γ ⟨s.1 * t.1, ⟨mul_nonneg s.2.1 t.2.1,
    (mul_le_mul_of_nonneg_right s.2.2 t.2.1).trans (by simpa using t.2.2)⟩⟩
  continuous_toFun := γ.continuous.comp
    (Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _)
  source' := by
    have h0 : (⟨(0 : unitInterval).1 * t.1, ⟨mul_nonneg (0 : unitInterval).2.1 t.2.1,
        (mul_le_mul_of_nonneg_right (0 : unitInterval).2.2 t.2.1).trans (by simpa using t.2.2)⟩⟩ :
        unitInterval) = 0 := Subtype.ext (zero_mul _)
    change γ ⟨(0 : unitInterval).1 * t.1, _⟩ = x₀
    rw [h0]; exact γ.source
  target' := by
    have h1 : (⟨(1 : unitInterval).1 * t.1, ⟨mul_nonneg (1 : unitInterval).2.1 t.2.1,
        (mul_le_mul_of_nonneg_right (1 : unitInterval).2.2 t.2.1).trans (by simpa using t.2.2)⟩⟩ :
        unitInterval) = t := Subtype.ext (one_mul _)
    change γ ⟨(1 : unitInterval).1 * t.1, _⟩ = γ t
    rw [h1]

private def pathSub {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (t₀ t : unitInterval) : Path (γ t₀) (γ t) where
  toFun s := γ ⟨(1 - s.1) * t₀.1 + s.1 * t.1,
    ⟨by nlinarith [s.2.1, s.2.2, t₀.2.1, t.2.1], by nlinarith [s.2.1, s.2.2, t₀.2.2, t.2.2]⟩⟩
  continuous_toFun := γ.continuous.comp
    (Continuous.subtype_mk
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)) _)
  source' := by
    congr 1; exact Subtype.ext (by simp)
  target' := by
    congr 1; exact Subtype.ext (by simp)

private lemma pathTruncate_zero {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) :
    (⟨γ 0, ⟦pathTruncate γ 0⟧⟩ : FlatUniversalCover X x₀) = ucBase x₀ := by
  refine Sigma.ext γ.source ?_
  have hcast : ∀ (y : X) (h : y = x₀) (p : Path x₀ y),
      HEq (⟦p⟧ : Path.Homotopic.Quotient x₀ y) (⟦p.cast rfl h.symm⟧ : Path.Homotopic.Quotient x₀ x₀) := by
    intro y h p; subst h; rfl
  refine (hcast (γ 0) γ.source (pathTruncate γ 0)).trans (heq_of_eq ?_)
  change ⟦(pathTruncate γ 0).cast rfl γ.source.symm⟧ = ⟦Path.refl x₀⟧
  apply Quotient.sound
  exact ⟨{
    toFun := fun _ => x₀
    continuous_toFun := continuous_const
    map_zero_left := fun s => by
      change x₀ = γ ⟨s.1 * (0 : unitInterval).1, _⟩
      calc x₀ = γ 0 := γ.source.symm
        _ = γ ⟨s.1 * (0 : unitInterval).1, _⟩ := congrArg γ (Subtype.ext (by simp))
    map_one_left := fun _ => rfl
    prop' := fun _ _ h => by
      rcases h with rfl | rfl
      · change x₀ = ((pathTruncate γ 0).cast rfl γ.source.symm) 0
        rw [Path.source]
      · change x₀ = ((pathTruncate γ 0).cast rfl γ.source.symm) 1
        rw [Path.target]
  }⟩

private lemma pathTruncate_one {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) :
    (⟨γ 1, ⟦pathTruncate γ 1⟧⟩ : FlatUniversalCover X x₀) = ⟨x₁, ⟦γ⟧⟩ := by
  refine Sigma.ext γ.target ?_
  have hcast : ∀ (y : X) (h : y = x₁) (p : Path x₀ y),
      HEq (⟦p⟧ : Path.Homotopic.Quotient x₀ y) (⟦p.cast rfl h.symm⟧ : Path.Homotopic.Quotient x₀ x₁) := by
    intro y h p; subst h; rfl
  refine (hcast (γ 1) γ.target (pathTruncate γ 1)).trans (heq_of_eq ?_)
  apply Quotient.sound
  exact ⟨{
    toFun := fun p => γ p.2
    continuous_toFun := γ.continuous.comp continuous_snd
    map_zero_left := fun s => by
      change γ s = γ ⟨s.1 * (1 : unitInterval).1, _⟩
      congr 1; exact Subtype.ext (by simp)
    map_one_left := fun _ => rfl
    prop' := fun _ _ h => by
      rcases h with rfl | rfl
      · change γ 0 = ((pathTruncate γ 1).cast rfl γ.target.symm) 0
        exact γ.source.trans (Path.source _).symm
      · change γ 1 = ((pathTruncate γ 1).cast rfl γ.target.symm) 1
        exact γ.target.trans (Path.target _).symm
  }⟩

private lemma pathTruncate_trans_pathSub {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (t₀ t : unitInterval) :
    Path.Homotopic.Quotient.trans
      (⟦pathTruncate γ t₀⟧ : Path.Homotopic.Quotient x₀ (γ t₀)) ⟦pathSub γ t₀ t⟧ =
      ⟦pathTruncate γ t⟧ := by
  change ⟦(pathTruncate γ t₀).trans (pathSub γ t₀ t)⟧ = ⟦pathTruncate γ t⟧
  apply Quotient.sound
  let a : unitInterval → ℝ := fun s =>
    if s.1 ≤ 2⁻¹ then (2 * s.1) * t₀.1
    else (1 - (2 * s.1 - 1)) * t₀.1 + (2 * s.1 - 1) * t.1
  let b : unitInterval → ℝ := fun s => s.1 * t.1
  have ha_cont : Continuous a := by
    refine Continuous.if_le
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
      (((continuous_const.sub ((continuous_const.mul continuous_subtypeVal).sub continuous_const)).mul
        continuous_const).add
        (((continuous_const.mul continuous_subtypeVal).sub continuous_const).mul continuous_const))
      continuous_subtypeVal continuous_const ?_
    intro s hs
    rw [hs]; ring
  have ha_mem : ∀ s : unitInterval, a s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
    dsimp only [a]
    split_ifs with h
    · exact ⟨by nlinarith [s.2.1, t₀.2.1], by nlinarith [s.2.1, t₀.2.2]⟩
    · exact ⟨by nlinarith [s.2.2, t₀.2.1, t.2.1], by nlinarith [s.2.2, t₀.2.2, t.2.2]⟩
  have hb_mem : ∀ s : unitInterval, b s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg s.2.1 t.2.1, (mul_le_mul_of_nonneg_right s.2.2 t.2.1).trans (by simpa using t.2.2)⟩
  refine ⟨{
    toFun := fun p => γ ⟨(1 - p.1.1) * a p.2 + p.1.1 * b p.2,
      ⟨by nlinarith [p.1.2.1, p.1.2.2, (ha_mem p.2).1, (hb_mem p.2).1],
       by nlinarith [p.1.2.1, p.1.2.2, (ha_mem p.2).2, (hb_mem p.2).2]⟩⟩
    continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (ha_cont.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).mul
          ((continuous_subtypeVal.comp continuous_snd).mul continuous_const))) _)
    map_zero_left := fun s => by
      change γ ⟨(1 - 0) * a s + 0 * b s, _⟩ = ((pathTruncate γ t₀).trans (pathSub γ t₀ t)) s
      rw [Path.trans_apply]
      split_ifs with h
      · have h' : s.1 ≤ 2⁻¹ := by linarith
        simp only [pathTruncate, Path.coe_mk_mk]
        congr 1; apply Subtype.ext; simp [a, h']
      · have h' : ¬ s.1 ≤ 2⁻¹ := by linarith
        simp only [pathSub, Path.coe_mk_mk]
        congr 1; apply Subtype.ext; simp [a, h']
    map_one_left := fun s => by
      change γ ⟨(1 - 1) * a s + 1 * b s, _⟩ = pathTruncate γ t s
      simp only [pathTruncate, Path.coe_mk_mk]
      congr 1; apply Subtype.ext; simp [b]
    prop' := fun u s hs => by
      rcases hs with rfl | rfl
      · change γ ⟨(1 - u.1) * a 0 + u.1 * b 0, _⟩ = ((pathTruncate γ t₀).trans (pathSub γ t₀ t)) 0
        rw [Path.source]
        calc γ ⟨(1 - u.1) * a 0 + u.1 * b 0, _⟩ = γ 0 :=
              congrArg γ (Subtype.ext (by simp [a, b]))
          _ = x₀ := γ.source
      · change γ ⟨(1 - u.1) * a 1 + u.1 * b 1, _⟩ = ((pathTruncate γ t₀).trans (pathSub γ t₀ t)) 1
        rw [Path.target]
        congr 1
        apply Subtype.ext
        have ha1 : a 1 = t.1 := by
          simp only [a, Set.Icc.coe_one]
          rw [ite_eq_right (by intro h; norm_num at h)]; ring
        have hb1 : b 1 = t.1 := by simp [b]
        change (1 - u.1) * a 1 + u.1 * b 1 = t.1
        rw [ha1, hb1]; ring
  }⟩

private def radialPathInChart (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d)
    {y₀ : EuclideanVec d} {ρ : ℝ} (hρ : Metric.ball y₀ ρ ⊆ c.target)
    {y₁ y₂ : EuclideanVec d} (hy₁ : y₁ ∈ Metric.ball y₀ ρ) (hy₂ : y₂ ∈ Metric.ball y₀ ρ) :
    Path (⟨c.invFun y₁, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hρ hy₁))⟩ : MReg M)
      ⟨c.invFun y₂, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hρ hy₂))⟩ where
  toFun s :=
    let y : EuclideanVec d := (1 - s.1) • y₁ + s.1 • y₂
    have hyB : y ∈ Metric.ball y₀ ρ :=
      convex_ball y₀ ρ hy₁ hy₂ (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 s.1)
    ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hρ hyB))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hline : Continuous (fun s : unitInterval => (1 - s.1) • y₁ + s.1 • y₂) :=
      ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
        (continuous_subtypeVal.smul continuous_const)
    exact c.continuousOn_invFun.comp_continuous hline fun s =>
      hρ (convex_ball y₀ ρ hy₁ hy₂ (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 s.1))
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

private lemma radialPathInChart_mem (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d)
    {y₀ : EuclideanVec d} {ρ : ℝ} (hρ : Metric.ball y₀ ρ ⊆ c.target)
    {y₁ y₂ : EuclideanVec d} (hy₁ : y₁ ∈ Metric.ball y₀ ρ) (hy₂ : y₂ ∈ Metric.ball y₀ ρ)
    (s : unitInterval) :
    (radialPathInChart M c hρ hy₁ hy₂ s).1 ∈ c.invFun '' Metric.ball y₀ ρ :=
  ⟨(1 - s.1) • y₁ + s.1 • y₂,
    convex_ball y₀ ρ hy₁ hy₂ (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 s.1), rfl⟩

/-- Local developing map predicate at `(z, c, r, g)`. -/
def IsLocalDev (M : FlatConeMfd d hd) {x₀ : MReg M}
    (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
    (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d)
    (r : ℝ) (g : AffOrth d) : Prop :=
  0 < r ∧ g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
  Metric.ball (ucProj z).1 r ⊆ c.source ∧
  ∀ (y : MReg M) (α : Path (ucProj z) y),
    (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
    dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)

private lemma isLocalDev_shrink (M : FlatConeMfd d hd) {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    {z : FlatUniversalCover (MReg M) x₀} {c : FlatChart M.core.Carrier M.core.Sigma d}
    {r : ℝ} {g : AffOrth d} (hld : IsLocalDev M dev z c r g)
    {y : MReg M} (α : Path (ucProj z) y)
    (hα : ∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) :
    ∃ r' > 0, Metric.ball y.1 r' ⊆ Metric.ball (ucProj z).1 r ∧
      IsLocalDev M dev ⟨y, z.2.trans ⟦α⟧⟩ c r' g := by
  have hy_ball : y.1 ∈ Metric.ball (ucProj z).1 r := by
    have := hα 1; rwa [α.target] at this
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y.1 hy_ball
  refine ⟨r', hr'_pos, hr'_sub, hr'_pos, hld.2.1, hr'_sub.trans hld.2.2.1, fun w β hβ => ?_⟩
  let β' : Path y w := β
  have hpath : ∀ t, ((α.trans β') t).1 ∈ Metric.ball (ucProj z).1 r := fun t => by
    rw [Path.trans_apply]
    split_ifs
    · exact hα _
    · exact hr'_sub (hβ _)
  have hEq : (⟨w, (z.2.trans ⟦α⟧).trans ⟦β'⟧⟩ : FlatUniversalCover (MReg M) x₀) =
      ⟨w, z.2.trans ⟦α.trans β'⟧⟩ := by
    congr 1; exact Path.Homotopic.Quotient.trans_assoc z.2 ⟦α⟧ ⟦β'⟧
  rw [show (⟨w, (⟨y, z.2.trans ⟦α⟧⟩ : FlatUniversalCover (MReg M) x₀).2.trans ⟦β⟧⟩ :
      FlatUniversalCover (MReg M) x₀) = ⟨w, z.2.trans ⟦α.trans β'⟧⟩ from hEq]
  exact hld.2.2.2 w (α.trans β') hpath

private lemma isLocalDev_deckAct (M : FlatConeMfd d hd) {x₀ : MReg M}
    {hol : FundamentalGroup (MReg M) x₀ →* AffOrth d}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    (hdev_rot : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdev_deck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    {z : FlatUniversalCover (MReg M) x₀} {c : FlatChart M.core.Carrier M.core.Sigma d}
    {r : ℝ} {g : AffOrth d} (hld : IsLocalDev M dev z c r g)
    (γ : FundamentalGroup (MReg M) x₀) :
    IsLocalDev M dev (deckAct γ z) c r (hol γ * g) := by
  refine ⟨hld.1, (SpecialOrthGroup _).mul_mem (hdev_rot γ) hld.2.1, hld.2.2.1, fun y α hα => ?_⟩
  let α' : Path (ucProj z) y := α
  have hEq : (⟨y, (deckAct γ z).2.trans ⟦α⟧⟩ : FlatUniversalCover (MReg M) x₀) =
      deckAct γ ⟨y, z.2.trans ⟦α'⟧⟩ := deckAct_trans γ z α'
  rw [hEq, hdev_deck, hld.2.2.2 y α' hα, affApply_mul]

/-- If two local developing maps `(c₁, g₁)` and `(c₂, g₂)` agree on a chart around `z`,
    then `g₂.rot * chartRot M c₁ c₂ (ucProj z).1 = g₁.rot` and on a small ball around
    `c₁.toFun (ucProj z).1`, `affApply g₂ (c₂.toFun (c₁.invFun y)) = affApply g₁ y`. -/
private lemma isLocalDev_chart_rel (M : FlatConeMfd d hd) {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    {z : FlatUniversalCover (MReg M) x₀}
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d} (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {r₁ r₂ : ℝ} {g₁ g₂ : AffOrth d}
    (hld₁ : IsLocalDev M dev z c₁ r₁ g₁) (hld₂ : IsLocalDev M dev z c₂ r₂ g₂) :
    g₂.rot * chartRot M c₁ c₂ (ucProj z).1 = g₁.rot ∧
    ∃ ρ > 0, Metric.ball (c₁.toFun (ucProj z).1) ρ ⊆ c₁.target ∧
      c₁.invFun '' Metric.ball (c₁.toFun (ucProj z).1) ρ ⊆
        Metric.ball (ucProj z).1 (min r₁ r₂) ∧
      ∀ y ∈ Metric.ball (c₁.toFun (ucProj z).1) ρ,
        chartRot M c₁ c₂ (c₁.invFun y) = chartRot M c₁ c₂ (ucProj z).1 ∧
        affApply g₂ (c₂.toFun (c₁.invFun y)) = affApply g₁ y := by
  have hx₁ : (ucProj z).1 ∈ c₁.source := hld₁.2.2.1 (Metric.mem_ball_self hld₁.1)
  have hx₂ : (ucProj z).1 ∈ c₂.source := hld₂.2.2.1 (Metric.mem_ball_self hld₂.1)
  have htrans := Classical.choose_spec (flatChart_transition_unique M hc₁ hc₂ ⟨hx₁, hx₂⟩).exists
  have hR_eq : Classical.choose (flatChart_transition_unique M hc₁ hc₂ ⟨hx₁, hx₂⟩).exists =
      chartRot M c₁ c₂ (ucProj z).1 := by
    simp only [chartRot, hc₁, hc₂, Set.mem_inter_iff, hx₁, hx₂, and_self, dite_true]
  obtain ⟨_, rt, t, hrt_pos, hrt_sub, hrt_eq⟩ := htrans
  rw [hR_eq] at hrt_eq
  obtain ⟨rlc, hrlc_pos, _, hrlc_eq⟩ := chartRot_locally_const M hc₁ hc₂ ⟨hx₁, hx₂⟩
  set R := chartRot M c₁ c₂ (ucProj z).1
  set rmin := min (min r₁ r₂) (min rt rlc)
  have hrmin_pos : 0 < rmin := lt_min (lt_min hld₁.1 hld₂.1) (lt_min hrt_pos hrlc_pos)
  obtain ⟨ρ, hρ_pos, hρ_tgt, hρ_src⟩ := flatChart_exists_ball_subset M c₁ hx₁ hrmin_pos
  have hdev_eq : ∀ y ∈ Metric.ball (c₁.toFun (ucProj z).1) ρ,
      affApply g₂ (c₂.toFun (c₁.invFun y)) = affApply g₁ y := by
    intro y hy
    let α := radialPathInChart M c₁ hρ_tgt (Metric.mem_ball_self hρ_pos) hy
    have hα_src : ∀ s, (α s).1 ∈ Metric.ball (ucProj z).1 rmin := fun s =>
      hρ_src (radialPathInChart_mem M c₁ hρ_tgt (Metric.mem_ball_self hρ_pos) hy s)
    have hα₁ : ∀ s, (α s).1 ∈ Metric.ball (ucProj z).1 r₁ := fun s =>
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hα_src s)
    have hα₂ : ∀ s, (α s).1 ∈ Metric.ball (ucProj z).1 r₂ := fun s =>
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hα_src s)
    have hsrc_pt : ucProj z =
        (⟨c₁.invFun (c₁.toFun (ucProj z).1),
          Set.disjoint_left.mp c₁.disjoint_sigma (c₁.invMapsTo (hρ_tgt (Metric.mem_ball_self hρ_pos)))⟩ :
          MReg M) := Subtype.ext (c₁.left_inv _ hx₁).symm
    let α' : Path (ucProj z)
        ⟨c₁.invFun y, Set.disjoint_left.mp c₁.disjoint_sigma (c₁.invMapsTo (hρ_tgt hy))⟩ :=
      α.cast hsrc_pt rfl
    have hα'₁ : ∀ s, (α' s).1 ∈ Metric.ball (ucProj z).1 r₁ := fun s => hα₁ s
    have hα'₂ : ∀ s, (α' s).1 ∈ Metric.ball (ucProj z).1 r₂ := fun s => hα₂ s
    have heq1 := hld₁.2.2.2 _ α' hα'₁
    have heq2 := hld₂.2.2.2 _ α' hα'₂
    rw [c₁.right_inv y (hρ_tgt hy)] at heq1
    exact heq2.symm.trans heq1
  have haff_eq : g₂ * ⟨R, t⟩ = g₁ := by
    refine affApply_eq_of_eqOn_ball (y₀ := c₁.toFun (ucProj z).1) hρ_pos fun y hy => ?_
    rw [affApply_mul]
    have hy_rt : c₁.invFun y ∈ Metric.ball (ucProj z).1 rt :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hρ_src ⟨y, hy, rfl⟩)
    have htr := hrt_eq (c₁.invFun y) hy_rt
    rw [c₁.right_inv y (hρ_tgt hy)] at htr
    change affApply g₂ (orthApply R y + t) = affApply g₁ y
    rw [← htr]
    exact hdev_eq y hy
  refine ⟨congrArg AffOrth.rot haff_eq, ρ, hρ_pos, hρ_tgt,
    hρ_src.trans (Metric.ball_subset_ball (min_le_left _ _)), fun y hy => ⟨?_, hdev_eq y hy⟩⟩
  have hy_rlc : c₁.invFun y ∈ Metric.ball (ucProj z).1 rlc :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hρ_src ⟨y, hy, rfl⟩)
  exact hrlc_eq (c₁.invFun y) hy_rlc

/-! ### C. Global Plane-Wave Representation Lemma (shared by `λ ≠ 0` and `λ = 0`) -/

/-- `MemLp` witness for the globalized sphere profile. -/
private lemma planeWaveGlobalProfile_memLp (lam : ℝ) (g : AffOrth d)
    (c_B : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
    (hc_B : MemLp c_B 2 (sphereProbMeasure d)) :
    MemLp (fun u : Metric.sphere (0 : EuclideanVec d) 1 =>
      c_B (orthSphereMap g.rot⁻¹ u) *
        Complex.exp (-Complex.I * (lam : ℂ) * (⟪g.trans, u.1⟫_ℝ : ℂ))) 2 (sphereProbMeasure d) := by
  have hmem1 : MemLp (fun u : Metric.sphere (0 : EuclideanVec d) 1 =>
      c_B (orthSphereMap g.rot⁻¹ u)) 2 (sphereProbMeasure d) :=
    hc_B.comp_measurePreserving (haar_measurePreserving_orthSphereMap g.rot⁻¹)
  have hphase_cont : Continuous (fun u : Metric.sphere (0 : EuclideanVec d) 1 =>
      Complex.exp (-Complex.I * (lam : ℂ) * (⟪g.trans, u.1⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((innerSL ℝ g.trans).continuous.comp continuous_subtypeVal)))
  refine hmem1.mono (hmem1.aestronglyMeasurable.mul hphase_cont.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul]
  have h1 : -Complex.I * (lam : ℂ) * (⟪g.trans, u.1⟫_ℝ : ℂ) =
      ((-(lam * ⟪g.trans, u.1⟫_ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The globalized sphere profile `u ↦ c_B (g.rot⁻¹ u) * exp (-i λ ⟨g.trans, u⟩)` in `L²(S^{d-1}, σ)`. -/
private noncomputable def planeWaveGlobalProfile (lam : ℝ) (g : AffOrth d)
    (c_B : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
    (hc_B : MemLp c_B 2 (sphereProbMeasure d)) :
    Lp ℂ 2 (sphereProbMeasure d) :=
  (planeWaveGlobalProfile_memLp lam g c_B hc_B).toLp _

private lemma planeWaveGlobalProfile_ae (lam : ℝ) (g : AffOrth d)
    (c_B : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
    (hc_B : MemLp c_B 2 (sphereProbMeasure d)) :
    ∀ᵐ u ∂(sphereProbMeasure d),
      planeWaveGlobalProfile lam g c_B hc_B u =
        c_B (orthSphereMap g.rot⁻¹ u) *
          Complex.exp (-Complex.I * (lam : ℂ) * (⟪g.trans, u.1⟫_ℝ : ℂ)) :=
  (planeWaveGlobalProfile_memLp lam g c_B hc_B).coeFn_toLp

/-- Algebra converting local plane-wave formula into developed coordinates. -/
private lemma planeWave_to_dev_eq (lam : ℝ) (g : AffOrth d)
    (c_B : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) (C : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
    (y : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1)
    (hC : C (orthSphereMap g.rot v) =
      c_B (orthSphereMap g.rot⁻¹ (orthSphereMap g.rot v)) *
        Complex.exp (-Complex.I * (lam : ℂ) * (⟪g.trans, (orthSphereMap g.rot v).1⟫_ℝ : ℂ))) :
    c_B v * Complex.exp (Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ)) =
      C (orthSphereMap g.rot v) *
        Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g y, (orthSphereMap g.rot v).1⟫_ℝ : ℂ)) := by
  rw [hC, orthSphereMap_inv_apply, mul_assoc (c_B v), ← Complex.exp_add]
  congr 1; congr 1
  have hinner : ⟪affApply g y, (orthSphereMap g.rot v).1⟫_ℝ =
      ⟪y, v.1⟫_ℝ + ⟪g.trans, (orthSphereMap g.rot v).1⟫_ℝ := by
    change ⟪orthApply g.rot y + g.trans, orthApply g.rot v.1⟫_ℝ = _
    rw [inner_add_left, haar_orthApply_inner]; rfl
  rw [hinner, Complex.ofReal_add]
  ring

/-- Given `HasLocalPlaneWave M lam f` on a chart ball `B = ball y₀ ρ ⊆ c.target` and an affine map
    `g`, there exists `C : Lp ℂ 2 σ` representing `f` on `B × S^{d-1}` in developed coordinates. -/
private lemma exists_dev_profile_on_ball (M : FlatConeMfd d hd)
    {ν : Measure (UnitTangent M)} {lam : ℝ} {f : Lp ℂ 2 ν}
    (hf : HasLocalPlaneWave M lam f)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y₀ : EuclideanVec d) (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_sub : Metric.ball y₀ ρ ⊆ c.target)
    (g : AffOrth d) :
    ∃ C : Lp ℂ 2 (sphereProbMeasure d),
      ∀ᵐ p ∂((volume.restrict (Metric.ball y₀ ρ)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c.target,
          f (utOfChart M c hc p.1 hy p.2) =
            C (orthSphereMap g.rot p.2) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g p.1, (orthSphereMap g.rot p.2).1⟫_ℝ : ℂ)) := by
  obtain ⟨c_B, hc_B, hrep⟩ := hf c hc y₀ ρ hρ_pos hρ_sub
  let C : Lp ℂ 2 (sphereProbMeasure d) := planeWaveGlobalProfile lam g c_B hc_B
  refine ⟨C, ?_⟩
  have hC_rot : ∀ᵐ v ∂(sphereProbMeasure d),
      C (orthSphereMap g.rot v) =
        c_B (orthSphereMap g.rot⁻¹ (orthSphereMap g.rot v)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (⟪g.trans, (orthSphereMap g.rot v).1⟫_ℝ : ℂ)) :=
    (haar_measurePreserving_orthSphereMap g.rot).quasiMeasurePreserving.ae
      (planeWaveGlobalProfile_ae lam g c_B hc_B)
  have hC_prod : ∀ᵐ p ∂((volume.restrict (Metric.ball y₀ ρ)).prod (sphereProbMeasure d)),
      C (orthSphereMap g.rot p.2) =
        c_B (orthSphereMap g.rot⁻¹ (orthSphereMap g.rot p.2)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (⟪g.trans, (orthSphereMap g.rot p.2).1⟫_ℝ : ℂ)) :=
    Measure.quasiMeasurePreserving_snd.ae hC_rot
  filter_upwards [hrep, hC_prod] with p hp hCp hy
  exact (hp hy).trans (planeWave_to_dev_eq lam g c_B C p.1 p.2 hCp)

/-- On a nonempty open overlap `B₀ ⊆ B₁` mapping into `c₂.invFun '' B₂`, if two profiles `C₁, C₂`
    represent `f` in compatible charts `(c₁, g₁)` and `(c₂, g₂)`, then `C₁ = C₂` in `L²(σ)`. -/
private lemma profile_eq_of_overlap (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {lam : ℝ} {f : Lp ℂ 2 ν}
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d} (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {g₁ g₂ : AffOrth d} {C₁ C₂ : Lp ℂ 2 (sphereProbMeasure d)}
    {B₁ B₂ B₀ : Set (EuclideanVec d)}
    (hB₁_sub : B₁ ⊆ c₁.target) (hB₂_sub : B₂ ⊆ c₂.target)
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ B₁)
    (hB₀_img : c₁.invFun '' B₀ ⊆ c₂.invFun '' B₂)
    (hrot : ∀ y ∈ B₀, g₂.rot * chartRot M c₁ c₂ (c₁.invFun y) = g₁.rot)
    (haff : ∀ y ∈ B₀, affApply g₂ (c₂.toFun (c₁.invFun y)) = affApply g₁ y)
    (hrep₁ : ∀ᵐ p ∂((volume.restrict B₁).prod (sphereProbMeasure d)),
      ∀ hy : p.1 ∈ c₁.target,
        f (utOfChart M c₁ hc₁ p.1 hy p.2) =
          C₁ (orthSphereMap g₁.rot p.2) *
            Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₁ p.1, (orthSphereMap g₁.rot p.2).1⟫_ℝ : ℂ)))
    (hrep₂ : ∀ᵐ p ∂((volume.restrict B₂).prod (sphereProbMeasure d)),
      ∀ hy : p.1 ∈ c₂.target,
        f (utOfChart M c₂ hc₂ p.1 hy p.2) =
          C₂ (orthSphereMap g₂.rot p.2) *
            Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₂ p.1, (orthSphereMap g₂.rot p.2).1⟫_ℝ : ℂ))) :
    C₁ = C₂ := by
  have hB₀_tgt : B₀ ⊆ c₁.target := hB₀_sub.trans hB₁_sub
  let f₀ : UnitTangent M → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : UnitTangent M → ℂ) =ᵐ[ν] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  let C₁₀ : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := (Lp.aestronglyMeasurable C₁).mk C₁
  have hC₁₀_meas : Measurable C₁₀ := (Lp.aestronglyMeasurable C₁).stronglyMeasurable_mk.measurable
  have hC₁₀_ae : (C₁ : _ → ℂ) =ᵐ[sphereProbMeasure d] C₁₀ := (Lp.aestronglyMeasurable C₁).ae_eq_mk
  let C₂₀ : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := (Lp.aestronglyMeasurable C₂).mk C₂
  have hC₂₀_meas : Measurable C₂₀ := (Lp.aestronglyMeasurable C₂).stronglyMeasurable_mk.measurable
  have hC₂₀_ae : (C₂ : _ → ℂ) =ᵐ[sphereProbMeasure d] C₂₀ := (Lp.aestronglyMeasurable C₂).ae_eq_mk
  let P₁ : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun p =>
    C₁₀ (orthSphereMap g₁.rot p.2) *
      Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₁ p.1, (orthSphereMap g₁.rot p.2).1⟫_ℝ : ℂ))
  let P₂ : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun p =>
    C₂₀ (orthSphereMap g₂.rot p.2) *
      Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₂ p.1, (orthSphereMap g₂.rot p.2).1⟫_ℝ : ℂ))
  have hP₁_meas : Measurable P₁ := by
    have h1 : Measurable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        C₁₀ (orthSphereMap g₁.rot p.2)) :=
      hC₁₀_meas.comp ((haar_continuous_orthSphereMap g₁.rot).measurable.comp measurable_snd)
    have h2 : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₁ p.1, (orthSphereMap g₁.rot p.2).1⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (Continuous.inner ((affApply_isometry g₁).continuous.comp continuous_fst)
          (continuous_subtypeVal.comp ((haar_continuous_orthSphereMap g₁.rot).comp continuous_snd)))))
    exact h1.mul h2.measurable
  have hP₂_meas : Measurable P₂ := by
    have h1 : Measurable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        C₂₀ (orthSphereMap g₂.rot p.2)) :=
      hC₂₀_meas.comp ((haar_continuous_orthSphereMap g₂.rot).measurable.comp measurable_snd)
    have h2 : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₂ p.1, (orthSphereMap g₂.rot p.2).1⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (Continuous.inner ((affApply_isometry g₂).continuous.comp continuous_fst)
          (continuous_subtypeVal.comp ((haar_continuous_orthSphereMap g₂.rot).comp continuous_snd)))))
    exact h1.mul h2.measurable
  let V₀ : Set M.core.Carrier := c₁.invFun '' B₀
  have hV₀_open : IsOpen V₀ := flatChart_isOpen_invFun_image M c₁ hB₀_open hB₀_tgt
  have hV₀_sub₂ : V₀ ⊆ c₂.source := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hB₀_img hx
    exact c₂.invMapsTo (hB₂_sub hy)
  let B₂' : Set (EuclideanVec d) := c₂.toFun '' V₀
  have hB₂'_meas : MeasurableSet B₂' :=
    flatChart_measurableSet_toFun_image M c₂ hV₀_open.measurableSet hV₀_sub₂
  have hB₂'_sub : B₂' ⊆ B₂ := by
    rintro _ ⟨x, hxV₀, rfl⟩
    obtain ⟨y, hyB₂, rfl⟩ := hB₀_img hxV₀
    rwa [c₂.right_inv y (hB₂_sub hyB₂)]
  have hB₂'_tgt : B₂' ⊆ c₂.target := hB₂'_sub.trans hB₂_sub
  -- Helper: chart-lift bad set has `ν`-measure zero.
  let A₁ : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    { p | ∃ hy : p.1 ∈ B₀, f₀ (utOfChart M c₁ hc₁ p.1 (hB₀_tgt hy) p.2) ≠ P₁ p }
  let A₂ : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    { p | ∃ hy : p.1 ∈ B₂', f₀ (utOfChart M c₂ hc₂ p.1 (hB₂'_tgt hy) p.2) ≠ P₂ p }
  have hA₁_meas : MeasurableSet A₁ := by
    let ψ : { y : EuclideanVec d // y ∈ c₁.target } × Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
      fun p => f₀ (utOfChart M c₁ hc₁ p.1.1 p.1.2 p.2)
    have hψ_meas : Measurable ψ := hf₀_meas.comp (continuous_utOfChart_sub M c₁ hc₁).measurable
    let emb : { y : EuclideanVec d // y ∈ c₁.target } × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := Prod.map Subtype.val id
    have hemb : MeasurableEmbedding emb :=
      (MeasurableEmbedding.subtypeVal c₁.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
    let T : Set ({ y : EuclideanVec d // y ∈ c₁.target } × Metric.sphere (0 : EuclideanVec d) 1) :=
      { p | p.1.1 ∈ B₀ ∧ ψ p ≠ P₁ (emb p) }
    have hT_meas : MeasurableSet T :=
      (hB₀_open.measurableSet.preimage (continuous_subtypeVal.measurable.comp measurable_fst)).inter
        (measurableSet_eq_fun hψ_meas (hP₁_meas.comp hemb.measurable)).compl
    have hEq : A₁ = emb '' T := by
      ext ⟨y, v⟩
      simp only [A₁, T, emb, ψ, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hy, hne⟩; exact ⟨(⟨y, hB₀_tgt hy⟩, v), ⟨hy, hne⟩, rfl⟩
      · rintro ⟨⟨⟨y', hy'⟩, v'⟩, ⟨hy, hne⟩, hEq⟩
        have hyEq : y' = y := congrArg Prod.fst hEq
        have hvEq : v' = v := congrArg Prod.snd hEq
        subst hyEq; subst hvEq
        exact ⟨hy, hne⟩
    rw [hEq]; exact hemb.measurableSet_image.mpr hT_meas
  have hA₂_meas : MeasurableSet A₂ := by
    let ψ : { y : EuclideanVec d // y ∈ c₂.target } × Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
      fun p => f₀ (utOfChart M c₂ hc₂ p.1.1 p.1.2 p.2)
    have hψ_meas : Measurable ψ := hf₀_meas.comp (continuous_utOfChart_sub M c₂ hc₂).measurable
    let emb : { y : EuclideanVec d // y ∈ c₂.target } × Metric.sphere (0 : EuclideanVec d) 1 →
        EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := Prod.map Subtype.val id
    have hemb : MeasurableEmbedding emb :=
      (MeasurableEmbedding.subtypeVal c₂.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
    let T : Set ({ y : EuclideanVec d // y ∈ c₂.target } × Metric.sphere (0 : EuclideanVec d) 1) :=
      { p | p.1.1 ∈ B₂' ∧ ψ p ≠ P₂ (emb p) }
    have hT_meas : MeasurableSet T :=
      (hB₂'_meas.preimage (continuous_subtypeVal.measurable.comp measurable_fst)).inter
        (measurableSet_eq_fun hψ_meas (hP₂_meas.comp hemb.measurable)).compl
    have hEq : A₂ = emb '' T := by
      ext ⟨y, v⟩
      simp only [A₂, T, emb, ψ, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hy, hne⟩; exact ⟨(⟨y, hB₂'_tgt hy⟩, v), ⟨hy, hne⟩, rfl⟩
      · rintro ⟨⟨⟨y', hy'⟩, v'⟩, ⟨hy, hne⟩, hEq⟩
        have hyEq : y' = y := congrArg Prod.fst hEq
        have hvEq : v' = v := congrArg Prod.snd hEq
        subst hyEq; subst hvEq
        exact ⟨hy, hne⟩
    rw [hEq]; exact hemb.measurableSet_image.mpr hT_meas
  have hA₁_zero : (volume.prod (sphereProbMeasure d)) A₁ = 0 := by
    have hA₁_sub_prod : A₁ ⊆ B₀ ×ˢ Set.univ := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hres_eq : (volume.prod (sphereProbMeasure d)) A₁ =
        ((volume.restrict B₀).prod (sphereProbMeasure d)) A₁ := by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hA₁_meas,
        Set.inter_eq_left.mpr hA₁_sub_prod]
    rw [hres_eq]
    have hmono : (volume.restrict B₀).prod (sphereProbMeasure d) ≤
        (volume.restrict B₁).prod (sphereProbMeasure d) :=
      Measure.prod_mono (Measure.restrict_mono hB₀_sub le_rfl) le_rfl
    have hrep₁' := ae_mono hmono hrep₁
    have hff₀ := ae_chart_of_ae_nu M hne hν_chart c₁ hc₁ hB₀_open.measurableSet hB₀_tgt hf₀_ae
    have hC₁_prod : ∀ᵐ p ∂((volume.restrict B₀).prod (sphereProbMeasure d)),
        C₁ (orthSphereMap g₁.rot p.2) = C₁₀ (orthSphereMap g₁.rot p.2) :=
      Measure.quasiMeasurePreserving_snd.ae
        ((haar_measurePreserving_orthSphereMap g₁.rot).quasiMeasurePreserving.ae hC₁₀_ae)
    have hae : ∀ᵐ p ∂((volume.restrict B₀).prod (sphereProbMeasure d)), p ∉ A₁ := by
      filter_upwards [hrep₁', hff₀, hC₁_prod] with p hp1 hp2 hp3
      rintro ⟨hy, hne⟩
      apply hne
      rw [← hp2 hy, hp1 (hB₀_tgt hy), hp3]
    simpa [ae_iff] using hae
  have hA₂_zero : (volume.prod (sphereProbMeasure d)) A₂ = 0 := by
    have hA₂_sub_prod : A₂ ⊆ B₂' ×ˢ Set.univ := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hres_eq : (volume.prod (sphereProbMeasure d)) A₂ =
        ((volume.restrict B₂').prod (sphereProbMeasure d)) A₂ := by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hA₂_meas,
        Set.inter_eq_left.mpr hA₂_sub_prod]
    rw [hres_eq]
    have hmono : (volume.restrict B₂').prod (sphereProbMeasure d) ≤
        (volume.restrict B₂).prod (sphereProbMeasure d) :=
      Measure.prod_mono (Measure.restrict_mono hB₂'_sub le_rfl) le_rfl
    have hrep₂' := ae_mono hmono hrep₂
    have hff₀ := ae_chart_of_ae_nu M hne hν_chart c₂ hc₂ hB₂'_meas hB₂'_tgt hf₀_ae
    have hC₂_prod : ∀ᵐ p ∂((volume.restrict B₂').prod (sphereProbMeasure d)),
        C₂ (orthSphereMap g₂.rot p.2) = C₂₀ (orthSphereMap g₂.rot p.2) :=
      Measure.quasiMeasurePreserving_snd.ae
        ((haar_measurePreserving_orthSphereMap g₂.rot).quasiMeasurePreserving.ae hC₂₀_ae)
    have hae : ∀ᵐ p ∂((volume.restrict B₂').prod (sphereProbMeasure d)), p ∉ A₂ := by
      filter_upwards [hrep₂', hff₀, hC₂_prod] with p hp1 hp2 hp3
      rintro ⟨hy, hne⟩
      apply hne
      rw [← hp2 hy, hp1 (hB₂'_tgt hy), hp3]
    simpa [ae_iff] using hae
  let Sdiff : Set (Metric.sphere (0 : EuclideanVec d) 1) :=
    { v | C₁₀ (orthSphereMap g₁.rot v) ≠ C₂₀ (orthSphereMap g₁.rot v) }
  have hSdiff_meas : MeasurableSet Sdiff :=
    (measurableSet_eq_fun
      (hC₁₀_meas.comp (haar_continuous_orthSphereMap g₁.rot).measurable)
      (hC₂₀_meas.comp (haar_continuous_orthSphereMap g₁.rot).measurable)).compl
  let Adiff : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := B₀ ×ˢ Sdiff
  have hAdiff_meas : MeasurableSet Adiff := hB₀_open.measurableSet.prod hSdiff_meas
  have hAdiff_sub : Adiff ⊆ c₁.target ×ˢ Set.univ :=
    Set.prod_mono hB₀_tgt (Set.subset_univ _)
  let lift₁ : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) → Set (UnitTangent M) :=
    fun A => { z | ∃ hz : (utProj M z).1 ∈ c₁.source,
      (c₁.toFun (utProj M z).1, (utChartEquiv M c₁ hc₁ ⟨z, hz⟩).2) ∈ A }
  let lift₂ : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) → Set (UnitTangent M) :=
    fun A => { z | ∃ hz : (utProj M z).1 ∈ c₂.source,
      (c₂.toFun (utProj M z).1, (utChartEquiv M c₂ hc₂ ⟨z, hz⟩).2) ∈ A }
  have hsub_lift : lift₁ Adiff ⊆ lift₁ A₁ ∪ lift₂ A₂ := by
    rintro z ⟨hz₁, hyB₀, hvdiff⟩
    set y₁ := c₁.toFun (utProj M z).1
    set v₁ := (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2
    have hinv₁ : c₁.invFun y₁ = (utProj M z).1 := c₁.left_inv _ hz₁
    have hxV₀ : (utProj M z).1 ∈ V₀ := ⟨y₁, hyB₀, hinv₁⟩
    have hz₂ : (utProj M z).1 ∈ c₂.source := hV₀_sub₂ hxV₀
    set y₂ := c₂.toFun (utProj M z).1
    set v₂ := (utChartEquiv M c₂ hc₂ ⟨z, hz₂⟩).2
    have hy₂_mem : y₂ ∈ B₂' := ⟨(utProj M z).1, hxV₀, rfl⟩
    have hv₂_eq : orthSphereMap g₂.rot v₂ = orthSphereMap g₁.rot v₁ := by
      rw [show v₂ = orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) v₁ from
        utChartEquiv_snd_chart_change M hc₁ hc₂ z hz₁ hz₂, ← orthSphereMap_mul, ← hinv₁,
        hrot y₁ hyB₀]
    have haff_eq : affApply g₂ y₂ = affApply g₁ y₁ := by
      have := haff y₁ hyB₀
      rwa [hinv₁] at this
    have hP_ne : P₁ (y₁, v₁) ≠ P₂ (y₂, v₂) := by
      simp only [P₁, P₂, hv₂_eq, haff_eq]
      intro hEq
      exact hvdiff (mul_right_cancel₀ (Complex.exp_ne_zero _) hEq)
    by_cases h1 : f₀ z = P₁ (y₁, v₁)
    · right
      refine ⟨hz₂, hy₂_mem, ?_⟩
      have hz_eq2 : utOfChart M c₂ hc₂ y₂ (hB₂'_tgt hy₂_mem) v₂ = z :=
        utOfChart_utChartEquiv M c₂ hc₂ z hz₂
      rw [hz_eq2, h1]; exact hP_ne
    · left
      refine ⟨hz₁, hyB₀, ?_⟩
      have hz_eq1 : utOfChart M c₁ hc₁ y₁ (hB₀_tgt hyB₀) v₁ = z :=
        utOfChart_utChartEquiv M c₁ hc₁ z hz₁
      rw [hz_eq1]; exact h1
  have hν_A₁ : ν (lift₁ A₁) = 0 := by
    rw [hν_chart c₁ hc₁ A₁ hA₁_meas (fun _ ⟨hy, _⟩ => ⟨hB₀_tgt hy, Set.mem_univ _⟩), hA₁_zero, mul_zero]
  have hν_A₂ : ν (lift₂ A₂) = 0 := by
    rw [hν_chart c₂ hc₂ A₂ hA₂_meas (fun _ ⟨hy, _⟩ => ⟨hB₂'_tgt hy, Set.mem_univ _⟩), hA₂_zero, mul_zero]
  have hν_Adiff : ν (lift₁ Adiff) = 0 :=
    measure_mono_null hsub_lift (measure_union_null hν_A₁ hν_A₂)
  rw [hν_chart c₁ hc₁ Adiff hAdiff_meas hAdiff_sub, Measure.prod_prod] at hν_Adiff
  have hinv_ne0 : (M.core.vol Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (vol_univ_ne_top M hne)
  have hB₀_pos : volume B₀ ≠ 0 := hB₀_open.measure_ne_zero volume hB₀_ne
  have hSdiff_zero : sphereProbMeasure d Sdiff = 0 := by
    rcases mul_eq_zero.mp hν_Adiff with h | h
    · exact absurd h hinv_ne0
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hB₀_pos
      · exact h'
  have hC_ae_rot : ∀ᵐ v ∂(sphereProbMeasure d),
      C₁₀ (orthSphereMap g₁.rot v) = C₂₀ (orthSphereMap g₁.rot v) := by
    rw [ae_iff]; exact hSdiff_zero
  have hC_ae : ∀ᵐ u ∂(sphereProbMeasure d), C₁₀ u = C₂₀ u := by
    have h := (haar_measurePreserving_orthSphereMap g₁.rot⁻¹).quasiMeasurePreserving.ae hC_ae_rot
    filter_upwards [h] with u hu
    simpa [orthSphereMap_apply_inv] using hu
  apply Lp.ext
  filter_upwards [hC₁₀_ae, hC₂₀_ae, hC_ae] with u h1 h2 h3
  rw [h1, h2, h3]

/-- Helper for `global_plane_wave_profile` part (3): if `f` vanishes a.e. on every local
    developing ball around every `x ∈ M°`, then `f = 0` in `L²(SM°, ν)`. -/
private lemma eq_zero_of_local_zero (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {f : Lp ℂ 2 ν}
    (hloc : ∀ x : MReg M, ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (ρ : ℝ), x.1 ∈ c.source ∧ 0 < ρ ∧ Metric.ball (c.toFun x.1) ρ ⊆ c.target ∧
      ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun x.1) ρ)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c.target, f (utOfChart M c hc p.1 hy p.2) = 0) :
    f = 0 := by
  let f₀ : UnitTangent M → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : UnitTangent M → ℂ) =ᵐ[ν] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hS_meas : MeasurableSet { w : UnitTangent M | f₀ w ≠ 0 } :=
    (measurableSet_eq_fun hf₀_meas measurable_const).compl
  have hcov_pt : ∀ x : MReg M, ∃ V : Set M.core.Carrier,
      IsOpen V ∧ x.1 ∈ V ∧ V ⊆ M.core.Sigmaᶜ ∧
      ν { w : UnitTangent M | (utProj M w).1 ∈ V ∧ f₀ w ≠ 0 } = 0 := by
    intro x
    obtain ⟨c, hc, ρ, hxc, hρ_pos, hρ_tgt, hzero⟩ := hloc x
    let B : Set (EuclideanVec d) := Metric.ball (c.toFun x.1) ρ
    let V : Set M.core.Carrier := c.invFun '' B
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hB_tgt : B ⊆ c.target := hρ_tgt
    refine ⟨V, flatChart_isOpen_invFun_image M c Metric.isOpen_ball hB_tgt,
      ⟨c.toFun x.1, Metric.mem_ball_self hρ_pos, c.left_inv _ hxc⟩,
      fun _ ⟨y, hy, hx⟩ => hx ▸ Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hB_tgt hy)), ?_⟩
    change ν { w : UnitTangent M | (utProj M w).1 ∈ c.invFun '' B ∧ w ∈ { w | f₀ w ≠ 0 } } = 0
    rw [nu_chart_eq_zero_iff M hne hν_chart c hc hB_meas hB_tgt hS_meas, ← compl_mem_ae_iff]
    have hff₀ := ae_chart_of_ae_nu M hne hν_chart c hc hB_meas hB_tgt hf₀_ae
    have hzero' : ∀ᵐ p ∂((volume.restrict B).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c.target, f (utOfChart M c hc p.1 hy p.2) = 0 := hzero
    filter_upwards [hzero', hff₀] with p hp1 hp2
    rintro ⟨hy, hne0⟩
    exact hne0 (by rw [← hp2 hy, hp1 (hB_tgt hy)])
  choose V hV_open hV_mem hV_sub hV_null using hcov_pt
  have hsc : SecondCountableTopology M.core.Carrier := inferInstance
  obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  have hunion : (⋃ x ∈ s, V x) = M.core.Sigmaᶜ := by
    rw [hs_eq]
    ext y
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    exact ⟨fun ⟨x, hy⟩ => hV_sub x hy, fun hy => ⟨⟨y, hy⟩, hV_mem ⟨y, hy⟩⟩⟩
  have hnull_all : ν { w : UnitTangent M | f₀ w ≠ 0 } = 0 := by
    have hsub_all : { w : UnitTangent M | f₀ w ≠ 0 } ⊆
        ⋃ x ∈ s, { w : UnitTangent M | (utProj M w).1 ∈ V x ∧ f₀ w ≠ 0 } := by
      intro w hw
      have hmem : (utProj M w).1 ∈ ⋃ x ∈ s, V x := by rw [hunion]; exact (utProj M w).2
      rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxs, hwx⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxs, hwx, hw⟩
    exact measure_mono_null hsub_all ((measure_biUnion_null_iff hs_cnt).mpr fun x _ => hV_null x)
  apply Lp.ext
  filter_upwards [hf₀_ae, Lp.coeFn_zero ℂ 2 ν, ae_iff.mpr (by simpa using hnull_all)] with w h1 h2 h3
  rw [h1, h2]; exact h3

/-- **Global plane-wave representation lemma (shared by `λ ≠ 0` and `λ = 0`):**
    Given `HasLocalPlaneWave M lam f` and a flat developing map `(hol, dev)` at basepoint `x₀`,
    there exists a single sphere profile `C₀ ∈ L²(S^{d-1}, σ)` representing `f` on every local
    developing chart ball, satisfying the affine cocycle equation (5.1) for `hol`, and nonzero
    whenever `f ≠ 0`. -/
private theorem global_plane_wave_profile (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {x₀ : MReg M}
    {hol : FundamentalGroup (MReg M) x₀ →* AffOrth d}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    (hdev_rot : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdev_deck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source →
      ∃ (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g)
    {lam : ℝ} {f : Lp ℂ 2 ν} (hf : HasLocalPlaneWave M lam f) :
    ∃ C₀ : Lp ℂ 2 (sphereProbMeasure d),
      -- (1) Represents `f` on every local developing chart ball:
      (∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d)
        (hc : c ∈ M.charts) (r : ℝ) (g : AffOrth d),
        IsLocalDev M dev z c r g →
        ∀ (ρ : ℝ) (_hρ_pos : 0 < ρ) (_hρ_tgt : Metric.ball (c.toFun (ucProj z).1) ρ ⊆ c.target),
          c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ ⊆ Metric.ball (ucProj z).1 r →
          ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d)),
            ∀ hy : p.1 ∈ c.target,
              f (utOfChart M c hc p.1 hy p.2) =
                C₀ (orthSphereMap g.rot p.2) *
                  Complex.exp (Complex.I * (lam : ℂ) *
                    (⟪affApply g p.1, (orthSphereMap g.rot p.2).1⟫_ℝ : ℂ))) ∧
      -- (2) Affine holonomy cocycle equation (5.1):
      (∀ γ : FundamentalGroup (MReg M) x₀, ∀ᵐ v ∂(sphereProbMeasure d),
        C₀ v = C₀ (orthSphereMap (hol γ).rot⁻¹ v) *
          Complex.exp (-Complex.I * (lam : ℂ) * (⟪(hol γ).trans, v.1⟫_ℝ : ℂ))) ∧
      -- (3) Nonvanishing:
      (f ≠ 0 → C₀ ≠ 0) := by
  -- For each `z : FlatUniversalCover (MReg M) x₀`, choose a canonical local chart + profile `prof z`.
  have hex_prof : ∀ z : FlatUniversalCover (MReg M) x₀,
      ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (_hc : c ∈ M.charts)
        (r : ℝ) (g : AffOrth d) (ρ : ℝ) (C : Lp ℂ 2 (sphereProbMeasure d)),
        IsLocalDev M dev z c r g ∧ 0 < ρ ∧
        Metric.ball (c.toFun (ucProj z).1) ρ ⊆ c.target ∧
        c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ ⊆ Metric.ball (ucProj z).1 r ∧
        ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d)),
          ∀ hy : p.1 ∈ c.target,
            f (utOfChart M c _hc p.1 hy p.2) =
              C (orthSphereMap g.rot p.2) *
                Complex.exp (Complex.I * (lam : ℂ) *
                  (⟪affApply g p.1, (orthSphereMap g.rot p.2).1⟫_ℝ : ℂ)) := by
    intro z
    obtain ⟨c, hc, hzc⟩ := M.oriented_atlas.1 (ucProj z).1 (ucProj z).2
    obtain ⟨r, g, hld⟩ := hdev_local z c hc hzc
    obtain ⟨ρ, hρ_pos, hρ_tgt, hρ_src⟩ := flatChart_exists_ball_subset M c hzc hld.1
    obtain ⟨C, hC⟩ := exists_dev_profile_on_ball M hf c hc (c.toFun (ucProj z).1) ρ hρ_pos hρ_tgt g
    exact ⟨c, hc, r, g, ρ, C, hld, hρ_pos, hρ_tgt, hρ_src, hC⟩
  -- Uniqueness at any fixed `z`: any two valid local representations at `z` have the same `C`.
  have huniq_at_z : ∀ (z : FlatUniversalCover (MReg M) x₀)
      (c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d) (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
      (r₁ r₂ : ℝ) (g₁ g₂ : AffOrth d) (ρ₁ ρ₂ : ℝ) (C₁ C₂ : Lp ℂ 2 (sphereProbMeasure d)),
      IsLocalDev M dev z c₁ r₁ g₁ → IsLocalDev M dev z c₂ r₂ g₂ →
      0 < ρ₁ → 0 < ρ₂ →
      Metric.ball (c₁.toFun (ucProj z).1) ρ₁ ⊆ c₁.target →
      Metric.ball (c₂.toFun (ucProj z).1) ρ₂ ⊆ c₂.target →
      (∀ᵐ p ∂((volume.restrict (Metric.ball (c₁.toFun (ucProj z).1) ρ₁)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c₁.target,
          f (utOfChart M c₁ hc₁ p.1 hy p.2) =
            C₁ (orthSphereMap g₁.rot p.2) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₁ p.1, (orthSphereMap g₁.rot p.2).1⟫_ℝ : ℂ))) →
      (∀ᵐ p ∂((volume.restrict (Metric.ball (c₂.toFun (ucProj z).1) ρ₂)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c₂.target,
          f (utOfChart M c₂ hc₂ p.1 hy p.2) =
            C₂ (orthSphereMap g₂.rot p.2) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₂ p.1, (orthSphereMap g₂.rot p.2).1⟫_ℝ : ℂ))) →
      C₁ = C₂ := by
    intro z c₁ c₂ hc₁ hc₂ r₁ r₂ g₁ g₂ ρ₁ ρ₂ C₁ C₂ hld₁ hld₂ hρ₁ hρ₂ hB₁ hB₂ hrep₁ hrep₂
    obtain ⟨hrot0, ρ₀, hρ₀_pos, hρ₀_tgt, _, hrel⟩ := isLocalDev_chart_rel M hc₁ hc₂ hld₁ hld₂
    have hx₁ : (ucProj z).1 ∈ c₁.source := hld₁.2.2.1 (Metric.mem_ball_self hld₁.1)
    have hx₂ : (ucProj z).1 ∈ c₂.source := hld₂.2.2.1 (Metric.mem_ball_self hld₂.1)
    have hV₂_open : IsOpen (c₂.invFun '' Metric.ball (c₂.toFun (ucProj z).1) ρ₂) :=
      flatChart_isOpen_invFun_image M c₂ Metric.isOpen_ball hB₂
    have hx_in_V₂ : (ucProj z).1 ∈ c₂.invFun '' Metric.ball (c₂.toFun (ucProj z).1) ρ₂ :=
      ⟨c₂.toFun (ucProj z).1, Metric.mem_ball_self hρ₂, c₂.left_inv _ hx₂⟩
    obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.isOpen_iff.mp hV₂_open (ucProj z).1 hx_in_V₂
    obtain ⟨ρ₃, hρ₃_pos, _, hρ₃_src⟩ := flatChart_exists_ball_subset M c₁ hx₁ hr_in_pos
    set ρ := min (min ρ₁ ρ₀) ρ₃
    have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁ hρ₀_pos) hρ₃_pos
    refine profile_eq_of_overlap M hne hν_chart hc₁ hc₂ hB₁ hB₂ Metric.isOpen_ball
      ⟨c₁.toFun (ucProj z).1, Metric.mem_ball_self hρ_pos⟩
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) ?_ ?_ ?_ hrep₁ hrep₂
    · exact (Set.image_mono (Metric.ball_subset_ball (min_le_right _ _))).trans
        (hρ₃_src.trans hr_in_sub)
    · intro y hy
      have hy₀ : y ∈ Metric.ball (c₁.toFun (ucProj z).1) ρ₀ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy
      rw [(hrel y hy₀).1, hrot0]
    · intro y hy
      have hy₀ : y ∈ Metric.ball (c₁.toFun (ucProj z).1) ρ₀ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy
      exact (hrel y hy₀).2
  -- Define canonical `prof z : Lp ℂ 2 σ`.
  let prof : FlatUniversalCover (MReg M) x₀ → Lp ℂ 2 (sphereProbMeasure d) := fun z =>
    (hex_prof z).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hprof_eq_any : ∀ (z : FlatUniversalCover (MReg M) x₀)
      (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (r : ℝ) (g : AffOrth d) (ρ : ℝ) (C : Lp ℂ 2 (sphereProbMeasure d)),
      IsLocalDev M dev z c r g → 0 < ρ →
      Metric.ball (c.toFun (ucProj z).1) ρ ⊆ c.target →
      (∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c.target,
          f (utOfChart M c hc p.1 hy p.2) =
            C (orthSphereMap g.rot p.2) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g p.1, (orthSphereMap g.rot p.2).1⟫_ℝ : ℂ))) →
      C = prof z := by
    intro z c hc r g ρ C hld hρ hB hrep
    have hs := (hex_prof z).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact huniq_at_z z c _ hc _ r _ g _ ρ _ C (prof z) hld hs.1 hρ hs.2.1 hB hs.2.2.1 hrep hs.2.2.2.2
  -- Local constancy: if `α` stays inside a small `hdev_local` ball around `z`, then `prof ⟨y, z.2.trans ⟦α⟧⟩ = prof z`.
  have hprof_local_const : ∀ z : FlatUniversalCover (MReg M) x₀,
      ∃ r > 0, ∀ (y : MReg M) (α : Path (ucProj z) y),
        (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
        prof ⟨y, z.2.trans ⟦α⟧⟩ = prof z := by
    intro z
    obtain ⟨c, hc, hzc⟩ := M.oriented_atlas.1 (ucProj z).1 (ucProj z).2
    obtain ⟨r_dev, g, hld⟩ := hdev_local z c hc hzc
    obtain ⟨ρ, hρ_pos, hρ_tgt, hρ_src⟩ := flatChart_exists_ball_subset M c hzc hld.1
    obtain ⟨C, hC_rep⟩ := exists_dev_profile_on_ball M hf c hc (c.toFun (ucProj z).1) ρ hρ_pos hρ_tgt g
    have hC_eq : C = prof z := hprof_eq_any z c hc r_dev g ρ C hld hρ_pos hρ_tgt hC_rep
    have hV_open : IsOpen (c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ) :=
      flatChart_isOpen_invFun_image M c Metric.isOpen_ball hρ_tgt
    have hz_in_V : (ucProj z).1 ∈ c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ :=
      ⟨c.toFun (ucProj z).1, Metric.mem_ball_self hρ_pos, c.left_inv _ hzc⟩
    obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.isOpen_iff.mp hV_open (ucProj z).1 hz_in_V
    refine ⟨min r_dev r_in, lt_min hld.1 hr_in_pos, fun y α hα => ?_⟩
    have hα_dev : ∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r_dev := fun t =>
      Metric.ball_subset_ball (min_le_left _ _) (hα t)
    obtain ⟨r', hr'_pos, _, hld'⟩ := isLocalDev_shrink M hld α hα_dev
    have hy_in_V : y.1 ∈ c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ := by
      have := hα 1; rw [α.target] at this
      exact hr_in_sub (Metric.ball_subset_ball (min_le_right _ _) this)
    have hcy_in_B : c.toFun y.1 ∈ Metric.ball (c.toFun (ucProj z).1) ρ := by
      obtain ⟨w, hwB, hwy⟩ := hy_in_V
      rwa [← hwy, c.right_inv w (hρ_tgt hwB)]
    obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (c.toFun y.1) hcy_in_B
    have hmono : (volume.restrict (Metric.ball (c.toFun y.1) ρ')).prod (sphereProbMeasure d) ≤
        (volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d) :=
      Measure.prod_mono (Measure.restrict_mono hρ'_sub le_rfl) le_rfl
    have hC_rep' := ae_mono hmono hC_rep
    have hC_eq' : C = prof ⟨y, z.2.trans ⟦α⟧⟩ :=
      hprof_eq_any ⟨y, z.2.trans ⟦α⟧⟩ c hc r' g ρ' C hld' hρ'_pos (hρ'_sub.trans hρ_tgt) hC_rep'
    exact hC_eq'.symm.trans hC_eq
  -- Global constancy: `prof z = prof (ucBase x₀)` for EVERY `z : FlatUniversalCover (MReg M) x₀`!
  have hprof_const : ∀ z : FlatUniversalCover (MReg M) x₀, prof z = prof (ucBase x₀) := by
    intro z
    rcases z with ⟨x, q⟩
    induction q using Quotient.ind with
    | _ γ =>
      let h : unitInterval → Lp ℂ 2 (sphereProbMeasure d) := fun t => prof ⟨γ t, ⟦pathTruncate γ t⟧⟩
      have hloc : IsLocallyConstant h := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro t₀
        obtain ⟨r, hr_pos, hconst⟩ := hprof_local_const ⟨γ t₀, ⟦pathTruncate γ t₀⟧⟩
        have hcont : Continuous (fun t : unitInterval => (γ t).1) :=
          continuous_subtypeVal.comp γ.continuous
        have hnhds : { t : unitInterval | (γ t).1 ∈ Metric.ball (γ t₀).1 r } ∈ 𝓝 t₀ :=
          (Metric.isOpen_ball.preimage hcont).mem_nhds (Metric.mem_ball_self hr_pos)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
        refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht => ?_
        have hpath : ∀ s : unitInterval, (pathSub γ t₀ t s).1 ∈ Metric.ball (γ t₀).1 r := by
          intro s
          apply hδ
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
          change |((1 - s.1) * t₀.1 + s.1 * t.1) - t₀.1| < δ
          have hrew : ((1 - s.1) * t₀.1 + s.1 * t.1) - t₀.1 = s.1 * (t.1 - t₀.1) := by ring
          rw [hrew, abs_mul, abs_of_nonneg s.2.1]
          calc s.1 * |t.1 - t₀.1| ≤ 1 * |t.1 - t₀.1| :=
                mul_le_mul_of_nonneg_right s.2.2 (abs_nonneg _)
            _ = |t.1 - t₀.1| := one_mul _
            _ < δ := ht
        have heq_z : (⟨γ t, ⟦pathTruncate γ t⟧⟩ : FlatUniversalCover (MReg M) x₀) =
            ⟨γ t, Path.Homotopic.Quotient.trans
              (⟦pathTruncate γ t₀⟧ : Path.Homotopic.Quotient x₀ (γ t₀)) ⟦pathSub γ t₀ t⟧⟩ := by
          congr 1; exact (pathTruncate_trans_pathSub γ t₀ t).symm
        show prof ⟨γ t, ⟦pathTruncate γ t⟧⟩ = prof ⟨γ t₀, ⟦pathTruncate γ t₀⟧⟩
        rw [heq_z]
        exact hconst (γ t) (pathSub γ t₀ t) hpath
      have h10 : h 1 = h 0 := hloc.apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ 1) (Set.mem_univ 0)
      change prof ⟨γ 1, ⟦pathTruncate γ 1⟧⟩ = prof ⟨γ 0, ⟦pathTruncate γ 0⟧⟩ at h10
      rwa [pathTruncate_one γ, pathTruncate_zero γ] at h10
  obtain ⟨C₀, hC₀_def⟩ : ∃ C₀ : Lp ℂ 2 (sphereProbMeasure d), C₀ = prof (ucBase x₀) := ⟨_, rfl⟩
  have hprof_const' : ∀ z : FlatUniversalCover (MReg M) x₀, prof z = C₀ := fun z =>
    (hprof_const z).trans hC₀_def.symm
  refine ⟨C₀, ?_, ?_, ?_⟩
  · -- (1) Represents `f` on every local developing chart ball.
    intro z c hc r g hld ρ hρ_pos hρ_tgt _
    obtain ⟨C, hC_rep⟩ := exists_dev_profile_on_ball M hf c hc (c.toFun (ucProj z).1) ρ hρ_pos hρ_tgt g
    have hC_eq : C = C₀ := (hprof_eq_any z c hc r g ρ C hld hρ_pos hρ_tgt hC_rep).trans (hprof_const' z)
    rwa [hC_eq] at hC_rep
  · -- (2) Affine holonomy cocycle equation (5.1).
    intro γ
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x₀.1 x₀.2
    obtain ⟨r, g₀, hld₀⟩ := hdev_local (ucBase x₀) c hc hxc
    obtain ⟨ρ, hρ_pos, hρ_tgt, _⟩ := flatChart_exists_ball_subset M c hxc hld₀.1
    obtain ⟨c_B, hc_B, hrep⟩ := hf c hc (c.toFun x₀.1) ρ hρ_pos hρ_tgt
    let C_base : Lp ℂ 2 (sphereProbMeasure d) := planeWaveGlobalProfile lam g₀ c_B hc_B
    let g₁ : AffOrth d := hol γ * g₀
    let C_deck : Lp ℂ 2 (sphereProbMeasure d) := planeWaveGlobalProfile lam g₁ c_B hc_B
    have hC_base_rep : ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun x₀.1) ρ)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c.target,
          f (utOfChart M c hc p.1 hy p.2) =
            C_base (orthSphereMap g₀.rot p.2) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₀ p.1, (orthSphereMap g₀.rot p.2).1⟫_ℝ : ℂ)) := by
      have hrot_ae := (haar_measurePreserving_orthSphereMap g₀.rot).quasiMeasurePreserving.ae
        (planeWaveGlobalProfile_ae lam g₀ c_B hc_B)
      filter_upwards [hrep, Measure.quasiMeasurePreserving_snd.ae hrot_ae] with p hp hCp hy
      exact (hp hy).trans (planeWave_to_dev_eq lam g₀ c_B C_base p.1 p.2 hCp)
    have hC_deck_rep : ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun x₀.1) ρ)).prod (sphereProbMeasure d)),
        ∀ hy : p.1 ∈ c.target,
          f (utOfChart M c hc p.1 hy p.2) =
            C_deck (orthSphereMap g₁.rot p.2) *
              Complex.exp (Complex.I * (lam : ℂ) * (⟪affApply g₁ p.1, (orthSphereMap g₁.rot p.2).1⟫_ℝ : ℂ)) := by
      have hrot_ae := (haar_measurePreserving_orthSphereMap g₁.rot).quasiMeasurePreserving.ae
        (planeWaveGlobalProfile_ae lam g₁ c_B hc_B)
      filter_upwards [hrep, Measure.quasiMeasurePreserving_snd.ae hrot_ae] with p hp hCp hy
      exact (hp hy).trans (planeWave_to_dev_eq lam g₁ c_B C_deck p.1 p.2 hCp)
    have hld₁ : IsLocalDev M dev (deckAct γ (ucBase x₀)) c r g₁ :=
      isLocalDev_deckAct M hdev_rot hdev_deck hld₀ γ
    have hC_base_eq : C_base = C₀ :=
      (hprof_eq_any (ucBase x₀) c hc r g₀ ρ C_base hld₀ hρ_pos hρ_tgt hC_base_rep).trans hC₀_def.symm
    have hC_deck_eq : C_deck = C₀ :=
      (hprof_eq_any (deckAct γ (ucBase x₀)) c hc r g₁ ρ C_deck hld₁ hρ_pos hρ_tgt hC_deck_rep).trans
        (hprof_const' (deckAct γ (ucBase x₀)))
    have hbase_ae : (C₀ : _ → ℂ) =ᵐ[sphereProbMeasure d]
        fun u => c_B (orthSphereMap g₀.rot⁻¹ u) *
          Complex.exp (-Complex.I * (lam : ℂ) * (⟪g₀.trans, u.1⟫_ℝ : ℂ)) := by
      rw [← hC_base_eq]; exact planeWaveGlobalProfile_ae lam g₀ c_B hc_B
    have hdeck_ae : (C₀ : _ → ℂ) =ᵐ[sphereProbMeasure d]
        fun u => c_B (orthSphereMap g₁.rot⁻¹ u) *
          Complex.exp (-Complex.I * (lam : ℂ) * (⟪g₁.trans, u.1⟫_ℝ : ℂ)) := by
      rw [← hC_deck_eq]; exact planeWaveGlobalProfile_ae lam g₁ c_B hc_B
    have hbase_rot := (haar_measurePreserving_orthSphereMap (hol γ).rot⁻¹).quasiMeasurePreserving.ae hbase_ae
    filter_upwards [hdeck_ae, hbase_rot] with v hv1 hv2
    rw [hv1, hv2]
    have hrot_inv : orthSphereMap g₁.rot⁻¹ v =
        orthSphereMap g₀.rot⁻¹ (orthSphereMap (hol γ).rot⁻¹ v) := by
      change orthSphereMap ((hol γ).rot * g₀.rot)⁻¹ v = _
      rw [mul_inv_rev, orthSphereMap_mul]
    have htrans_inner : ⟪g₁.trans, v.1⟫_ℝ =
        ⟪g₀.trans, (orthSphereMap (hol γ).rot⁻¹ v).1⟫_ℝ + ⟪(hol γ).trans, v.1⟫_ℝ := by
      change ⟪orthApply (hol γ).rot g₀.trans + (hol γ).trans, v.1⟫_ℝ = _
      rw [inner_add_left, orthApply_inner_left]
      rfl
    rw [hrot_inv, htrans_inner, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  · -- (3) Nonvanishing: if `C₀ = 0`, then `f = 0` via countable open cover of `MReg M`.
    intro hf_ne hC₀_zero
    apply hf_ne
    refine eq_zero_of_local_zero M hne hν_chart fun x => ?_
    obtain ⟨α, _⟩ := M.core.isLengthSpace x₀ x 1 one_pos
    let z : FlatUniversalCover (MReg M) x₀ := ⟨x, ⟦α⟧⟩
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x.1 x.2
    obtain ⟨r, g, hld⟩ := hdev_local z c hc hxc
    obtain ⟨ρ, hρ_pos, hρ_tgt, _⟩ := flatChart_exists_ball_subset M c hxc hld.1
    obtain ⟨C, hC_rep⟩ := exists_dev_profile_on_ball M hf c hc (c.toFun x.1) ρ hρ_pos hρ_tgt g
    have hC_zero : C = 0 :=
      (hprof_eq_any z c hc r g ρ C hld hρ_pos hρ_tgt hC_rep).trans
        ((hprof_const' z).trans hC₀_zero)
    refine ⟨c, hc, ρ, hxc, hρ_pos, hρ_tgt, ?_⟩
    have hC0_ae : ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun x.1) ρ)).prod (sphereProbMeasure d)),
        C (orthSphereMap g.rot p.2) = 0 := by
      rw [hC_zero]
      exact Measure.quasiMeasurePreserving_snd.ae
        ((haar_measurePreserving_orthSphereMap g.rot).quasiMeasurePreserving.ae
          (Lp.coeFn_zero ℂ 2 (sphereProbMeasure d)))
    filter_upwards [hC_rep, hC0_ae] with p hp1 hp2 hy
    rw [hp1 hy, hp2, zero_mul]

/-! ### D. Helpers for `theorem_1_2_b_zero`: Continuity of `utChartEquiv`, `devVel`, and Haar Averaging -/

private lemma continuous_utChartEquiv_snd (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Continuous (fun z : { w : UnitTangent M // (utProj M w).1 ∈ c.source } =>
      (utChartEquiv M c hc z).2) := by
  rw [continuous_def]
  intro W hW_open
  let U : Set (UnitTangent M) :=
    { w | ∃ hw : (utProj M w).1 ∈ c.source, (utChartEquiv M c hc ⟨w, hw⟩).2 ∈ W }
  have hpre_eq : (fun z : { w : UnitTangent M // (utProj M w).1 ∈ c.source } =>
      (utChartEquiv M c hc z).2) ⁻¹' W = Subtype.val ⁻¹' U := by
    ext ⟨w, hw⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, U]
    exact ⟨fun h => ⟨hw, h⟩, fun ⟨_, h⟩ => h⟩
  rw [hpre_eq]
  refine IsOpen.preimage continuous_subtypeVal ?_
  change @IsOpen (UnitTangent M)
    (⨆ c' : { c' // c' ∈ M.charts },
      TopologicalSpace.coinduced
        (fun xv : { x : MReg M // x.1 ∈ c'.1.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
          utMk M c'.1 c'.2 xv.1.1 xv.1.2 xv.2) inferInstance) U
  rw [isOpen_iSup_iff]
  rintro ⟨c', hc'⟩
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  rintro ⟨⟨x, hx'⟩, v⟩ hxU
  rcases hxU with ⟨hx, hvW⟩
  have hvW' : orthSphereMap (chartRot M c' c x.1) v ∈ W := by
    have hch := utChartEquiv_snd_chart_change M hc' hc (utMk M c' hc' x hx' v) hx' hx
    have hself : (utChartEquiv M c' hc' ⟨utMk M c' hc' x hx' v, hx'⟩).2 = v :=
      congrArg Prod.snd ((utChartEquiv M c' hc').right_inv (⟨x, hx'⟩, v))
    change (utChartEquiv M c hc ⟨utMk M c' hc' x hx' v, hx⟩).2 ∈ W at hvW
    rwa [hch, hself] at hvW
  obtain ⟨r, hr_pos, hr_sub, hr_const⟩ := chartRot_locally_const M hc' hc ⟨hx', hx⟩
  set R := chartRot M c' c x.1
  let Ox : Set { a : MReg M // a.1 ∈ c'.source } := { a | a.1.1 ∈ Metric.ball x.1 r }
  let Ov : Set (Metric.sphere (0 : EuclideanVec d) 1) := orthSphereMap R ⁻¹' W
  have hOx_open : IsOpen Ox :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp continuous_subtypeVal)
  have hOv_open : IsOpen Ov := hW_open.preimage (haar_continuous_orthSphereMap R)
  refine Filter.mem_of_superset ((hOx_open.prod hOv_open).mem_nhds ⟨Metric.mem_ball_self hr_pos, hvW'⟩) ?_
  rintro ⟨⟨a, ha'⟩, w⟩ ⟨ha_ball, hw_mem⟩
  have ha_c : a.1 ∈ c.source := (hr_sub ha_ball).2
  refine ⟨ha_c, ?_⟩
  have hch := utChartEquiv_snd_chart_change M hc' hc (utMk M c' hc' a ha' w) ha' ha_c
  have hself : (utChartEquiv M c' hc' ⟨utMk M c' hc' a ha' w, ha'⟩).2 = w :=
    congrArg Prod.snd ((utChartEquiv M c' hc').right_inv (⟨a, ha'⟩, w))
  change (utChartEquiv M c hc ⟨utMk M c' hc' a ha' w, ha_c⟩).2 ∈ W
  rw [hch, hself]
  change orthSphereMap (chartRot M c' c a.1) w ∈ W
  rw [hr_const a.1 ha_ball]
  exact hw_mem

/-- Canonical developed velocity `devVel z w hw ∈ S^{d-1}` at a lift `z` over `utProj M w`. -/
private noncomputable def devVel (M : FlatConeMfd d hd) {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g)
    (z : FlatUniversalCover (MReg M) x₀) (w : UnitTangent M) (hw : utProj M w = ucProj z) :
    Metric.sphere (0 : EuclideanVec d) 1 :=
  let h := M.oriented_atlas.1 (ucProj z).1 (ucProj z).2
  let c := h.choose
  let hc := h.choose_spec.1
  let hzc := h.choose_spec.2
  let hld := hdev_local z c hc hzc
  let g := hld.choose_spec.choose
  orthSphereMap g.rot (utChartEquiv M c hc ⟨w, hw.symm ▸ hzc⟩).2

private lemma devVel_eq_of_isLocalDev (M : FlatConeMfd d hd) {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g)
    (z : FlatUniversalCover (MReg M) x₀) (w : UnitTangent M) (hw : utProj M w = ucProj z)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (r : ℝ) (g : AffOrth d) (hld : IsLocalDev M dev z c r g) :
    devVel M hdev_local z w hw =
      orthSphereMap g.rot (utChartEquiv M c hc ⟨w, hw.symm ▸ hld.2.2.1 (Metric.mem_ball_self hld.1)⟩).2 := by
  unfold devVel
  set h := M.oriented_atlas.1 (ucProj z).1 (ucProj z).2
  set c₀ := h.choose
  set hc₀ := h.choose_spec.1
  set hzc₀ := h.choose_spec.2
  set hld₀_ex := hdev_local z c₀ hc₀ hzc₀
  set r₀ := hld₀_ex.choose
  set g₀ := hld₀_ex.choose_spec.choose
  have hld₀ : IsLocalDev M dev z c₀ r₀ g₀ := hld₀_ex.choose_spec.choose_spec
  have hrel := (isLocalDev_chart_rel M hc₀ hc hld₀ hld).1
  have hrel_w : g.rot * chartRot M c₀ c (utProj M w).1 = g₀.rot := by
    rw [hw]; exact hrel
  have hch := utChartEquiv_snd_chart_change M hc₀ hc w (hw.symm ▸ hzc₀)
    (hw.symm ▸ hld.2.2.1 (Metric.mem_ball_self hld.1))
  rw [hch, ← orthSphereMap_mul, hrel_w]

private lemma devVel_deckAct (M : FlatConeMfd d hd) {x₀ : MReg M}
    {hol : FundamentalGroup (MReg M) x₀ →* AffOrth d}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    (hdev_rot : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdev_deck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g)
    (γ : FundamentalGroup (MReg M) x₀) (z : FlatUniversalCover (MReg M) x₀)
    (w : UnitTangent M) (hw : utProj M w = ucProj z) :
    devVel M hdev_local (deckAct γ z) w hw =
      orthSphereMap (hol γ).rot (devVel M hdev_local z w hw) := by
  obtain ⟨c, hc, hzc⟩ := M.oriented_atlas.1 (ucProj z).1 (ucProj z).2
  obtain ⟨r, g, hld⟩ := hdev_local z c hc hzc
  have hld' : IsLocalDev M dev (deckAct γ z) c r (hol γ * g) :=
    isLocalDev_deckAct M hdev_rot hdev_deck hld γ
  rw [devVel_eq_of_isLocalDev M hdev_local (deckAct γ z) w hw c hc r (hol γ * g) hld',
      devVel_eq_of_isLocalDev M hdev_local z w hw c hc r g hld, ← orthSphereMap_mul]
  rfl

/-- Haar-averaged continuous functions are dense in `sphereInvariantSubspace d Γ`:
    for any `c ∈ L²(S^{d-1}, σ)^Γ` and `ε > 0`, there is a continuous pointwise `clos(Γ)`-invariant
    function `φ_avg : C(S^{d-1}, ℂ)` with `‖φ_avg.toLp - c‖ < ε`. -/
private lemma exists_continuous_invariant_approx {d : ℕ} (hd : 2 ≤ d)
    (Γ : Subgroup (OrthGroup (EuclideanVec d)))
    {c : Lp ℂ 2 (sphereProbMeasure d)} (hc : c ∈ sphereInvariantSubspace d Γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ),
      (∀ g ∈ Γ.topologicalClosure, ∀ v, φ (orthSphereMap g v) = φ v) ∧
      ‖ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ - c‖ < ε := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (sphereProbMeasure d) := isProbabilityMeasure_sphereProbMeasure (by omega)
  set G : Subgroup (OrthGroup (EuclideanVec d)) := Γ.topologicalClosure
  have hG_closed : IsClosed (G : Set (OrthGroup (EuclideanVec d))) := Γ.isClosed_topologicalClosure
  have : CompactSpace G := compactSpace_closedSubgroup_orthGroup G hG_closed
  let _instMeasG : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μG : Measure G := Measure.haarMeasure K₀
  have : μG.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure K₀
  have : IsProbabilityMeasure μG := ⟨by simpa [μG, K₀] using Measure.haarMeasure_self (K₀ := K₀)⟩
  -- Pick continuous `ψ` within `ε` of `c` in `L²(S^{d-1}, σ)`.
  have hdense : DenseRange
      (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ :
        C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) →L[ℂ] Lp ℂ 2 (sphereProbMeasure d)) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) (by norm_num)
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp hdense c ε hε
  have hψ_norm : ‖ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ ψ - c‖ < ε := by
    simpa [dist_eq_norm, norm_sub_rev] using hψ_dist
  -- Haar average `φ_avg(v) = ∫ g : G, ψ (orthSphereMap g.1⁻¹ v) ∂μG`.
  let φ_fun : Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
    fun v => ∫ g : G, ψ (orthSphereMap g.1⁻¹ v) ∂μG
  have hact_cont : Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × G =>
      orthSphereMap p.2.1⁻¹ p.1) :=
    continuous_orthSphereMap_uncurry.comp
      ((continuous_inv.comp (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_fst)
  obtain ⟨M_ψ, hM_ψ⟩ := isCompact_univ.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hφ_cont : Continuous φ_fun := by
    refine continuous_of_dominated (μ := μG) (bound := fun _ => M_ψ) ?_ ?_ (integrable_const M_ψ) ?_
    · intro v
      exact (ψ.continuous.comp
        (hact_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · intro v
      filter_upwards with g
      exact hM_ψ _ (Set.mem_univ _)
    · filter_upwards with g
      exact ψ.continuous.comp (hact_cont.comp (continuous_id.prodMk continuous_const))
  let φ : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) := ⟨φ_fun, hφ_cont⟩
  refine ⟨φ, ?_, ?_⟩
  · -- Pointwise `G`-invariance of `φ`.
    intro h hhG v
    let hG : G := ⟨h, hhG⟩
    change ∫ g : G, ψ (orthSphereMap g.1⁻¹ (orthSphereMap hG.1 v)) ∂μG =
      ∫ g : G, ψ (orthSphereMap g.1⁻¹ v) ∂μG
    calc ∫ g : G, ψ (orthSphereMap g.1⁻¹ (orthSphereMap hG.1 v)) ∂μG
        = ∫ g : G, ψ (orthSphereMap (hG * g).1⁻¹ (orthSphereMap hG.1 v)) ∂μG :=
          (integral_mul_left_eq_self
            (fun g : G => ψ (orthSphereMap g.1⁻¹ (orthSphereMap hG.1 v))) hG).symm
      _ = ∫ g : G, ψ (orthSphereMap g.1⁻¹ v) ∂μG := by
          refine integral_congr_ae (.of_forall fun g => ?_)
          dsimp only
          congr 1
          change orthSphereMap (hG.1 * g.1)⁻¹ (orthSphereMap hG.1 v) = orthSphereMap g.1⁻¹ v
          rw [mul_inv_rev, orthSphereMap_mul, orthSphereMap_inv_apply]
  · -- `‖φ.toLp - c‖ ≤ ‖ψ.toLp - c‖ < ε` via Cauchy-Schwarz and Tonelli.
    have hc_G : IsSphereInvariant G c := isSphereInvariant_topologicalClosure (by omega) Γ hc
    set c₀ : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := (Lp.aestronglyMeasurable c).mk c
    have hc₀_meas : StronglyMeasurable c₀ := (Lp.aestronglyMeasurable c).stronglyMeasurable_mk
    have hc₀_ae : (c : _ → ℂ) =ᵐ[sphereProbMeasure d] c₀ := (Lp.aestronglyMeasurable c).ae_eq_mk
    have hinv_c₀ : ∀ g : G, ∀ᵐ v ∂(sphereProbMeasure d),
        c₀ (orthSphereMap g.1⁻¹ v) = c₀ v := by
      intro g
      have hg := hc_G g.1⁻¹ (G.inv_mem g.2)
      filter_upwards [hg, hc₀_ae,
        (haar_measurePreserving_orthSphereMap g.1⁻¹).quasiMeasurePreserving.ae hc₀_ae] with v h1 h2 h3
      rw [← h3, h1, h2]
    have hF_meas : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × G =>
        ‖c₀ (orthSphereMap p.2.1⁻¹ p.1) - c₀ p.1‖ₑ) :=
      ((hc₀_meas.measurable.comp hact_cont.measurable).sub
        (hc₀_meas.measurable.comp measurable_fst)).eNorm
    have htonelli0 : ∫⁻ v, (∫⁻ g : G, ‖c₀ (orthSphereMap g.1⁻¹ v) - c₀ v‖ₑ ∂μG)
        ∂(sphereProbMeasure d) = 0 := by
      rw [lintegral_lintegral_swap hF_meas.aemeasurable]
      have hinner0 : ∀ g : G, ∫⁻ v, ‖c₀ (orthSphereMap g.1⁻¹ v) - c₀ v‖ₑ
          ∂(sphereProbMeasure d) = 0 := by
        intro g
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hinv_c₀ g] with v hv
        simp [hv]
      simp [hinner0]
    have hae_v : ∀ᵐ v ∂(sphereProbMeasure d),
        ∀ᵐ g : G ∂μG, c₀ (orthSphereMap g.1⁻¹ v) = c₀ v := by
      have hv0 := (lintegral_eq_zero_iff (hF_meas.lintegral_prod_right')).mp htonelli0
      filter_upwards [hv0] with v hv
      have hg0 := (lintegral_eq_zero_iff
        (hF_meas.comp (measurable_const.prodMk measurable_id))).mp hv
      filter_upwards [hg0] with g hg
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hg)
    -- Bound `eLpNorm (φ.toLp - c) 2 σ ≤ eLpNorm (ψ.toLp - c) 2 σ`.
    have hle_norm : ‖ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ - c‖ ≤
        ‖ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ ψ - c‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat, one_div]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hLHS_eq : ∫⁻ v, ‖(ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ - c) v‖ₑ ^ (2 : ℝ)
            ∂(sphereProbMeasure d) =
          ∫⁻ v, ‖φ_fun v - c₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ) c,
          ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) φ,
          hc₀_ae] with v h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; rfl
      have hRHS_eq : ∫⁻ v, ‖(ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ ψ - c) v‖ₑ ^ (2 : ℝ)
            ∂(sphereProbMeasure d) =
          ∫⁻ v, ‖ψ v - c₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ ψ) c,
          ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) ψ,
          hc₀_ae] with v h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [hLHS_eq, hRHS_eq]
      have hdiff_meas : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × G =>
          ‖ψ (orthSphereMap p.2.1⁻¹ p.1) - c₀ (orthSphereMap p.2.1⁻¹ p.1)‖ₑ ^ (2 : ℝ)) :=
        (((ψ.continuous.measurable.comp hact_cont.measurable).sub
          (hc₀_meas.measurable.comp hact_cont.measurable)).eNorm).pow_const 2
      have hpt_le : ∀ᵐ v ∂(sphereProbMeasure d),
          ‖φ_fun v - c₀ v‖ₑ ^ (2 : ℝ) ≤
            ∫⁻ g : G, ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ ^ (2 : ℝ) ∂μG := by
        filter_upwards [hae_v] with v hv
        have hconst_int : c₀ v = ∫ _g : G, c₀ v ∂μG := by rw [integral_const]; simp
        have hψ_int : Integrable (fun g : G => ψ (orthSphereMap g.1⁻¹ v)) μG :=
          (ψ.continuous.comp (hact_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsub_eq : φ_fun v - c₀ v =
            ∫ g : G, (ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)) ∂μG := by
          calc φ_fun v - c₀ v
              = (∫ g : G, ψ (orthSphereMap g.1⁻¹ v) ∂μG) - ∫ _g : G, c₀ v ∂μG := by
                rw [← hconst_int]
            _ = ∫ g : G, (ψ (orthSphereMap g.1⁻¹ v) - c₀ v) ∂μG :=
                (integral_sub hψ_int (integrable_const _)).symm
            _ = ∫ g : G, (ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)) ∂μG :=
                integral_congr_ae (hv.mono fun g hg => by dsimp only; rw [hg])
        have h1 : ‖φ_fun v - c₀ v‖ₑ ≤
            ∫⁻ g : G, ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ ∂μG := by
          rw [hsub_eq]
          exact eNorm_integral_le_lintegral_eNorm _
        have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
        have hgm : AEMeasurable (fun g : G =>
            ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ) μG :=
          (((ψ.continuous.measurable.comp (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable).sub
            (hc₀_meas.measurable.comp (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable)).eNorm).aemeasurable
        have hcs : ∫⁻ g : G, ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ ∂μG ≤
            (∫⁻ g : G, ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ ^ (2 : ℝ) ∂μG) ^ (1 / 2 : ℝ) := by
          have := ENNReal.lintegral_mul_le_Lp_mul_Lq μG hconj hgm (aemeasurable_const (b := (1 : ℝ≥0∞)))
          simpa using this
        have hpow := ENNReal.rpow_le_rpow (h1.trans hcs) (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul] at hpow
        simpa using hpow
      calc ∫⁻ v, ‖φ_fun v - c₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)
          ≤ ∫⁻ v, (∫⁻ g : G, ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ ^ (2 : ℝ) ∂μG)
              ∂(sphereProbMeasure d) := lintegral_mono_ae hpt_le
        _ = ∫⁻ g : G, (∫⁻ v, ‖ψ (orthSphereMap g.1⁻¹ v) - c₀ (orthSphereMap g.1⁻¹ v)‖ₑ ^ (2 : ℝ)
              ∂(sphereProbMeasure d)) ∂μG := lintegral_lintegral_swap hdiff_meas.aemeasurable
        _ = ∫⁻ _g : G, (∫⁻ v, ‖ψ v - c₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ∂μG := by
            refine lintegral_congr fun g => ?_
            exact (haar_measurePreserving_orthSphereMap g.1⁻¹).lintegral_comp_emb
              (orthSphereHomeomorph g.1⁻¹).measurableEmbedding
              (fun w => ‖ψ w - c₀ w‖ₑ ^ (2 : ℝ))
        _ = ∫⁻ v, ‖ψ v - c₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
            rw [lintegral_const, measure_univ, mul_one]
    exact lt_of_le_of_lt hle_norm hψ_norm

end Helpers

/-- **Theorem 1.2(b) (`λ ≠ 0`): Absence of nonzero `L²` eigenfunctions for all `λ ≠ 0`.**
    Given `ν`, `Φ` from `exists_liouville_and_geodesic_flow` and `hol, dev` from
    `exists_flat_developing_and_holonomy`, if every eigenfunction `f ∈ E_λ(Φ)` satisfies
    `HasLocalPlaneWave M lam f` (Theorem 1.2(a)), then `Φ.eigenspace lam = ⊥` for all `λ ≠ 0`! -/
theorem theorem_1_2_b_nonzero (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    -- Chart product property of `ν` (from `exists_liouville_and_geodesic_flow`):
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    -- Existence of at least one complete flat geodesic (from `exists_liouville_and_geodesic_flow`):
    (hgeo : ∃ γ : ℝ → MReg M, IsFlatGeodesic M.charts γ)
    -- Theorem 1.2(a):
    (h12a : ∀ (lam : ℝ) (f : Lp ℂ 2 ν), f ∈ Φ.eigenspace lam → HasLocalPlaneWave M lam f)
    (lam : ℝ) (hlam : lam ≠ 0) :
    Φ.eigenspace lam = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hf_ne
  obtain ⟨x₀_val, hx₀_reg⟩ := M.core.isConnected_reg.nonempty
  let x₀ : MReg M := ⟨x₀_val, hx₀_reg⟩
  obtain ⟨c₀, hc₀, hx₀c⟩ := M.oriented_atlas.1 x₀.1 x₀.2
  obtain ⟨hol, dev, hdev_rot, _, hdev_deck, hdev_local, hdev_var, hdev_geo⟩ :=
    exists_flat_developing_and_holonomy M.charts M.oriented_atlas x₀ c₀ hc₀ hx₀c
  obtain ⟨C₀, _, hcoc_γ, hC₀_ne⟩ := global_plane_wave_profile M hne hν_chart hdev_rot hdev_deck
    (fun z c hc hz => by
      obtain ⟨r, g, hr, hrot, hsub, heq⟩ := hdev_local z c hc hz
      exact ⟨r, g, hr, hrot, hsub, heq⟩)
    (h12a lam f hf)
  -- Apply Lemma 5.1(b) to `Γ̃ = hol.range` to obtain a common fixed point `q₀ ∈ ℝ^d`.
  have hcoc_sub : ∀ p ∈ hol.range, ∀ᵐ v ∂(sphereProbMeasure d),
      C₀ v = C₀ (orthSphereMap p.rot⁻¹ v) *
        Complex.exp (-Complex.I * (lam : ℂ) * (⟪p.trans, v.1⟫_ℝ : ℂ)) := by
    rintro p ⟨γ, rfl⟩
    exact hcoc_γ γ
  obtain ⟨q₀, hq₀_fix⟩ := (lemma_5_1_haar_cocycle_subgroup hd hol.range C₀ (hC₀_ne hf_ne) lam
    hcoc_sub).2.1 hlam
  -- Deck invariance of `z ↦ ‖dev z - q₀‖` descends to `D : MReg M → ℝ`.
  have hdist_deck : ∀ z₁ z₂ : FlatUniversalCover (MReg M) x₀,
      ucProj z₁ = ucProj z₂ → ‖dev z₁ - q₀‖ = ‖dev z₂ - q₀‖ := by
    intro z₁ z₂ hproj
    obtain ⟨γ, rfl⟩ := exists_deckAct_of_ucProj_eq z₁ z₂ hproj
    rw [hdev_deck]
    exact (dev_dist_deck_invariant (hol γ).rot (hol γ).trans q₀ (dev z₁)
      (hq₀_fix (hol γ) ⟨γ, rfl⟩)).symm
  let D : MReg M → ℝ := fun x =>
    ‖dev ⟨x, ⟦(M.core.isLengthSpace x₀ x 1 one_pos).choose⟧⟩ - q₀‖
  have hD_eq : ∀ z : FlatUniversalCover (MReg M) x₀, D (ucProj z) = ‖dev z - q₀‖ := fun z =>
    hdist_deck ⟨ucProj z, ⟦(M.core.isLengthSpace x₀ (ucProj z) 1 one_pos).choose⟧⟩ z rfl
  -- Uniform upper bound on `D` via `isLengthSpace`, compactness of `M`, and `hdev_var`.
  let diam : ℝ := Metric.diam (Set.univ : Set M.core.Carrier)
  have hD_bdd : ∀ x : MReg M, D x ≤ D x₀ + diam + 1 := by
    refine uniform_bound_of_path_lip D x₀ diam fun x => ?_
    obtain ⟨α, hα_var⟩ := M.core.isLengthSpace x₀ x 1 one_pos
    have hfin : eVariationOn (fun t : ℝ => (α.extend t).1) (Icc 0 1) ≠ ⊤ :=
      ne_top_of_lt (hα_var.trans_le le_top)
    have hdist_le : dist x₀.1 x.1 ≤ diam :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    have hL_le : (eVariationOn (fun t : ℝ => (α.extend t).1) (Icc 0 1)).toReal ≤ diam + 1 := by
      have h1 : (eVariationOn (fun t : ℝ => (α.extend t).1) (Icc 0 1)).toReal ≤
          (ENNReal.ofReal (dist x₀.1 x.1 + 1)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hα_var.le
      rw [ENNReal.toReal_ofReal (by linarith [dist_nonneg (x := x₀.1) (y := x.1)])] at h1
      linarith
    refine ⟨(eVariationOn (fun t : ℝ => (α.extend t).1) (Icc 0 1)).toReal, hL_le, ?_⟩
    rw [show D x = ‖dev ⟨x, ⟦α⟧⟩ - q₀‖ from hD_eq ⟨x, ⟦α⟧⟩,
        show D x₀ = ‖dev (ucBase x₀) - q₀‖ from hD_eq (ucBase x₀)]
    calc |‖dev ⟨x, ⟦α⟧⟩ - q₀‖ - ‖dev (ucBase x₀) - q₀‖|
        ≤ ‖(dev ⟨x, ⟦α⟧⟩ - q₀) - (dev (ucBase x₀) - q₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖dev ⟨x, ⟦α⟧⟩ - dev (ucBase x₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ (eVariationOn (fun t : ℝ => (α.extend t).1) (Icc 0 1)).toReal := hdev_var x α hfin
  -- Lift the complete flat geodesic `γ` and apply `complete_geodesic_obstruction`.
  obtain ⟨γ, hγ⟩ := hgeo
  obtain ⟨β, _⟩ := M.core.isLengthSpace x₀ (γ 0) 1 one_pos
  obtain ⟨γtilde, y₀, v, hv, _, _, hline⟩ := hdev_geo γ hγ ⟨γ 0, ⟦β⟧⟩ rfl
  exact complete_geodesic_obstruction ucProj dev D (D x₀ + diam + 1) hD_bdd q₀ hD_eq
    γtilde y₀ v hv hline

/-- Common inner lemma of Theorem 1.2(b) at `λ = 0`: an isometry `e` such that `e f` represents `f`
    on EVERY local developing chart ball. -/
theorem theorem_1_2_b_zero_profile (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (hflow_straight : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      ∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀)
    (x₀ : MReg M)
    (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
    (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
    (hdev_rot : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdev_deck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source →
      ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
        g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
        Metric.ball (ucProj z).1 r ⊆ c.source ∧
        (∀ (y : MReg M) (α : Path (ucProj z) y),
          (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
          dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)))
    (h12a : ∀ f : Lp ℂ 2 ν, f ∈ Φ.eigenspace 0 → HasLocalPlaneWave M 0 f) :
    ∃ e : Φ.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (holonomyLinearSubgroup hol),
      ∀ f : Φ.eigenspace 0,
        ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d)
          (hc : c ∈ M.charts) (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g →
          ∀ (ρ : ℝ), 0 < ρ → Metric.ball (c.toFun (ucProj z).1) ρ ⊆ c.target →
            c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ ⊆ Metric.ball (ucProj z).1 r →
            ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d)),
              ∀ hy : p.1 ∈ c.target,
                f.1 (utOfChart M c hc p.1 hy p.2) = (e f).1 (orthSphereMap g.rot p.2) := by
  have hdev_local' : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g :=
    fun z c hc hz => by
      obtain ⟨r, g, hr, hrot, hsub, heq⟩ := hdev_local z c hc hz
      exact ⟨r, g, hr, hrot, hsub, heq⟩
  -- Step 1: Build a countable open cover of `M°` by local developing chart balls.
  have hpt_ball : ∀ x : MReg M,
      ∃ (z : FlatUniversalCover (MReg M) x₀)
        (c : FlatChart M.core.Carrier M.core.Sigma d) (_hc : c ∈ M.charts)
        (r : ℝ) (g : AffOrth d) (ρ : ℝ),
        ucProj z = x ∧ IsLocalDev M dev z c r g ∧ 0 < ρ ∧
        Metric.ball (c.toFun x.1) ρ ⊆ c.target ∧
        c.invFun '' Metric.ball (c.toFun x.1) ρ ⊆ Metric.ball x.1 r := by
    intro x
    obtain ⟨α, _⟩ := M.core.isLengthSpace x₀ x 1 one_pos
    let z : FlatUniversalCover (MReg M) x₀ := ⟨x, ⟦α⟧⟩
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x.1 x.2
    obtain ⟨r, g, hld⟩ := hdev_local' z c hc hxc
    obtain ⟨ρ, hρ_pos, hρ_tgt, hρ_src⟩ := flatChart_exists_ball_subset M c hxc hld.1
    exact ⟨z, c, hc, r, g, ρ, rfl, hld, hρ_pos, hρ_tgt, hρ_src⟩
  choose zP cP hcP rP gP ρP hzP_proj hldP hρP_pos hρP_tgt hρP_src using hpt_ball
  let VP : MReg M → Set M.core.Carrier := fun x =>
    (cP x).invFun '' Metric.ball ((cP x).toFun x.1) (ρP x)
  have hVP_open : ∀ x : MReg M, IsOpen (VP x) := fun x =>
    flatChart_isOpen_invFun_image M (cP x) Metric.isOpen_ball (hρP_tgt x)
  have hVP_mem : ∀ x : MReg M, x.1 ∈ VP x := fun x => by
    have hxc : x.1 ∈ (cP x).source := by
      have := (hldP x).2.2.1 (Metric.mem_ball_self (hldP x).1)
      rwa [hzP_proj x] at this
    exact ⟨(cP x).toFun x.1, Metric.mem_ball_self (hρP_pos x), (cP x).left_inv x.1 hxc⟩
  have hVP_sub_src : ∀ x : MReg M, VP x ⊆ (cP x).source := fun x => by
    have hld := (hldP x).2.2.1
    rw [hzP_proj x] at hld
    exact (hρP_src x).trans hld
  have hVP_sub_reg : ∀ x : MReg M, VP x ⊆ M.core.Sigmaᶜ := fun x _ hy =>
    Set.disjoint_left.mp (cP x).disjoint_sigma (hVP_sub_src x hy)
  have hsc : SecondCountableTopology M.core.Carrier := inferInstance
  obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable VP hVP_open
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hmem : x₀.1 ∈ ⋃ x : MReg M, VP x := Set.mem_iUnion.mpr ⟨x₀, hVP_mem x₀⟩
    rw [← hs_eq, hemp] at hmem
    simp at hmem
  obtain ⟨seq, hseq_range⟩ := hs_cnt.exists_eq_range hs_ne
  let V : ℕ → Set M.core.Carrier := fun n => VP (seq n)
  have hV_union : (⋃ n : ℕ, V n) = M.core.Sigmaᶜ := by
    have h1 : (⋃ n : ℕ, V n) = ⋃ x ∈ s, VP x := by
      rw [hseq_range]
      ext y; simp [V]
    rw [h1, hs_eq]
    ext y
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    exact ⟨fun ⟨x, hy⟩ => hVP_sub_reg x hy, fun hy => ⟨⟨y, hy⟩, hVP_mem ⟨y, hy⟩⟩⟩
  -- Disjointify `V` into measurable pieces `E n ⊆ V n ⊆ (cP (seq n)).source`.
  let E : ℕ → Set M.core.Carrier := disjointed V
  have hE_meas : ∀ n, MeasurableSet (E n) := MeasurableSet.disjointed fun n => (hVP_open (seq n)).measurableSet
  have hE_disj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed V
  have hE_sub_V : ∀ n, E n ⊆ V n := disjointed_subset V
  have hE_sub_src : ∀ n, E n ⊆ (cP (seq n)).source := fun n => (hE_sub_V n).trans (hVP_sub_src (seq n))
  have hE_union : (⋃ n : ℕ, E n) = M.core.Sigmaᶜ := (iUnion_disjointed (f := V)).trans hV_union
  let W : ℕ → Set (UnitTangent M) := fun n => { w | (utProj M w).1 ∈ E n }
  have hW_meas : ∀ n, MeasurableSet (W n) := fun n =>
    (hE_meas n).preimage (continuous_subtypeVal.measurable.comp (continuous_utProj M).measurable)
  have hW_disj : Pairwise (Function.onFun Disjoint W) := fun i j hij =>
    Set.disjoint_left.mpr fun w hwi hwj => Set.disjoint_left.mp (hE_disj hij) hwi hwj
  have hW_cover : ∀ w : UnitTangent M, ∃ n : ℕ, w ∈ W n := fun w => by
    have hmem : (utProj M w).1 ∈ ⋃ n : ℕ, E n := by rw [hE_union]; exact (utProj M w).2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact ⟨n, hn⟩
  let idx : UnitTangent M → ℕ := fun w => Nat.find (hW_cover w)
  have hidx_mem : ∀ w : UnitTangent M, w ∈ W (idx w) := fun w => Nat.find_spec (hW_cover w)
  have hidx_eq : ∀ w : UnitTangent M, ∀ n : ℕ, w ∈ W n → idx w = n := fun w n hwn => by
    by_contra hne_idx
    exact Set.disjoint_left.mp (hW_disj hne_idx) (hidx_mem w) hwn
  -- Step 2: Define the global parallel-transported velocity map `velMap : UnitTangent M → S^{d-1}`.
  let velMap : UnitTangent M → Metric.sphere (0 : EuclideanVec d) 1 := fun w =>
    let n := idx w
    orthSphereMap (gP (seq n)).rot
      (utChartEquiv M (cP (seq n)) (hcP (seq n)) ⟨w, hE_sub_src n (hidx_mem w)⟩).2
  have hvelMap_on_W : ∀ (n : ℕ) (w : UnitTangent M) (hw : w ∈ W n),
      velMap w = orthSphereMap (gP (seq n)).rot
        (utChartEquiv M (cP (seq n)) (hcP (seq n)) ⟨w, hE_sub_src n hw⟩).2 := by
    intro n w hw
    have hcongr : ∀ m₁ m₂ (hm : m₁ = m₂)
        (h₁ : (utProj M w).1 ∈ (cP (seq m₁)).source)
        (h₂ : (utProj M w).1 ∈ (cP (seq m₂)).source),
        orthSphereMap (gP (seq m₁)).rot
          (utChartEquiv M (cP (seq m₁)) (hcP (seq m₁)) ⟨w, h₁⟩).2 =
        orthSphereMap (gP (seq m₂)).rot
          (utChartEquiv M (cP (seq m₂)) (hcP (seq m₂)) ⟨w, h₂⟩).2 := by
      rintro m₁ _ rfl _ _; rfl
    exact hcongr (idx w) n (hidx_eq w n hw) _ _
  -- Measurability of `velMap`.
  have hvelMap_meas : Measurable velMap := by
    intro S hS_meas
    have hpre_eq : velMap ⁻¹' S = ⋃ n : ℕ, (W n ∩ { w | ∃ hw : (utProj M w).1 ∈ (cP (seq n)).source,
        orthSphereMap (gP (seq n)).rot
          (utChartEquiv M (cP (seq n)) (hcP (seq n)) ⟨w, hw⟩).2 ∈ S }) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hwS
        refine ⟨idx w, hidx_mem w, hE_sub_src (idx w) (hidx_mem w), hwS⟩
      · rintro ⟨n, hwn, _, hwS⟩
        rwa [hvelMap_on_W n w hwn]
    rw [hpre_eq]
    refine MeasurableSet.iUnion fun n => (hW_meas n).inter ?_
    let U_n : Set (UnitTangent M) := { w | (utProj M w).1 ∈ (cP (seq n)).source }
    have hU_open : IsOpen U_n :=
      (cP (seq n)).isOpen_source.preimage (continuous_subtypeVal.comp (continuous_utProj M))
    have hemb : MeasurableEmbedding (Subtype.val : { w : UnitTangent M // w ∈ U_n } → UnitTangent M) :=
      MeasurableEmbedding.subtypeVal hU_open.measurableSet
    have hcont_n : Continuous (fun z : { w : UnitTangent M // (utProj M w).1 ∈ (cP (seq n)).source } =>
        orthSphereMap (gP (seq n)).rot (utChartEquiv M (cP (seq n)) (hcP (seq n)) z).2) :=
      (haar_continuous_orthSphereMap _).comp (continuous_utChartEquiv_snd M (cP (seq n)) (hcP (seq n)))
    have hT_meas : MeasurableSet
        { z : { w : UnitTangent M // (utProj M w).1 ∈ (cP (seq n)).source } |
          orthSphereMap (gP (seq n)).rot (utChartEquiv M (cP (seq n)) (hcP (seq n)) z).2 ∈ S } :=
      hS_meas.preimage hcont_n.measurable
    have himg : { w : UnitTangent M | ∃ hw : (utProj M w).1 ∈ (cP (seq n)).source,
        orthSphereMap (gP (seq n)).rot (utChartEquiv M (cP (seq n)) (hcP (seq n)) ⟨w, hw⟩).2 ∈ S } =
        Subtype.val '' { z : { w : UnitTangent M // w ∈ U_n } |
          orthSphereMap (gP (seq n)).rot (utChartEquiv M (cP (seq n)) (hcP (seq n)) z).2 ∈ S } := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, U_n]
      exact ⟨fun ⟨hw, hS⟩ => ⟨w, hw, hS, rfl⟩, fun ⟨_, hw, hS, hEq⟩ => hEq ▸ ⟨hw, hS⟩⟩
    rw [himg]
    exact hemb.measurableSet_image.mpr hT_meas
  -- Step 3: `velMap` is measure-preserving from `ν` to `sphereProbMeasure d`!
  have hvelMap_mp : MeasurePreserving velMap ν (sphereProbMeasure d) := by
    refine ⟨hvelMap_meas, ?_⟩
    ext S hS_meas
    rw [Measure.map_apply hvelMap_meas hS_meas]
    have hpre_eq : velMap ⁻¹' S = ⋃ n : ℕ, (W n ∩ velMap ⁻¹' S) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨idx w, hidx_mem w, h⟩
      · rintro ⟨_, _, h⟩; exact h
    have hdisj_pre : Pairwise (Function.onFun Disjoint fun n => W n ∩ velMap ⁻¹' S) := fun i j hij =>
      (hW_disj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_pre : ∀ n, MeasurableSet (W n ∩ velMap ⁻¹' S) := fun n =>
      (hW_meas n).inter (hvelMap_meas hS_meas)
    rw [hpre_eq, measure_iUnion hdisj_pre hmeas_pre]
    have hpiece : ∀ n : ℕ,
        ν (W n ∩ velMap ⁻¹' S) = (M.core.vol Set.univ)⁻¹ * (M.core.vol (E n) * sphereProbMeasure d S) := by
      intro n
      let c := cP (seq n)
      let hc := hcP (seq n)
      let A_n : Set (EuclideanVec d) := c.toFun '' E n
      let S_n : Set (Metric.sphere (0 : EuclideanVec d) 1) := orthSphereMap (gP (seq n)).rot ⁻¹' S
      have hA_n_meas : MeasurableSet A_n :=
        flatChart_measurableSet_toFun_image M c (hE_meas n) (hE_sub_src n)
      have hS_n_meas : MeasurableSet S_n :=
        (haar_continuous_orthSphereMap _).measurable hS_meas
      have hA_n_sub : A_n ⊆ c.target := fun _ ⟨a, ha, hy⟩ => hy ▸ c.mapsTo (hE_sub_src n ha)
      have hset_eq : W n ∩ velMap ⁻¹' S =
          { z | ∃ (hz : (utProj M z).1 ∈ c.source),
                (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A_n ×ˢ S_n } := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, A_n, S_n, W]
        constructor
        · rintro ⟨hzE, hzS⟩
          refine ⟨hE_sub_src n hzE, ⟨(utProj M z).1, hzE, rfl⟩, ?_⟩
          rw [← hvelMap_on_W n z hzE]
          exact hzS
        · rintro ⟨hz_src, ⟨a, haE, ha_eq⟩, hvS⟩
          have hz_eq_a : (utProj M z).1 = a := by
            have := congrArg c.invFun ha_eq
            rw [c.left_inv a (hE_sub_src n haE), c.left_inv _ hz_src] at this
            exact this.symm
          have hzE : (utProj M z).1 ∈ E n := hz_eq_a.symm ▸ haE
          refine ⟨hzE, ?_⟩
          rw [hvelMap_on_W n z hzE]
          exact hvS
      rw [hset_eq, hν_chart c hc (A_n ×ˢ S_n) (hA_n_meas.prod hS_n_meas)
            (Set.prod_mono hA_n_sub (Set.subset_univ _)),
          Measure.prod_prod,
          (haar_measurePreserving_orthSphereMap (gP (seq n)).rot).measure_preimage hS_meas.nullMeasurableSet,
          M.vol_chart c hc (E n) (hE_meas n) (hE_sub_src n)]
    simp_rw [hpiece, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have hsum_vol : (∑' n : ℕ, M.core.vol (E n)) = M.core.vol Set.univ := by
      rw [← measure_iUnion hE_disj hE_meas, hE_union]
      have hadd := measure_add_measure_compl (μ := M.core.vol) M.core.isClosed_Sigma.measurableSet
      rw [M.core.vol_sigma_zero, zero_add] at hadd
      exact hadd
    rw [hsum_vol, ← mul_assoc,
        ENNReal.inv_mul_cancel (vol_univ_ne_zero M) (vol_univ_ne_top M hne), one_mul]
  -- Step 4: On every piece `W n`, `velMap w` equals `devVel` for the radial lift in `V n`.
  have hvelMap_eq_devVel : ∀ w : UnitTangent M,
      ∃ z : FlatUniversalCover (MReg M) x₀, ∃ hw : utProj M w = ucProj z,
        velMap w = devVel M hdev_local' z w hw := by
    intro w
    let n := idx w
    have hwn : w ∈ W n := hidx_mem w
    have hwV : (utProj M w).1 ∈ V n := hE_sub_V n hwn
    obtain ⟨y, hyB, hyw⟩ := hwV
    let c := cP (seq n)
    have hxc : (seq n).1 ∈ c.source := by
      have := (hldP (seq n)).2.2.1 (Metric.mem_ball_self (hldP (seq n)).1)
      rwa [hzP_proj (seq n)] at this
    let α0 := radialPathInChart M c (hρP_tgt (seq n))
      (Metric.mem_ball_self (hρP_pos (seq n))) hyB
    have hsrc_eq : ucProj (zP (seq n)) =
        (⟨c.invFun (c.toFun (seq n).1),
          Set.disjoint_left.mp c.disjoint_sigma
            (c.invMapsTo (hρP_tgt (seq n) (Metric.mem_ball_self (hρP_pos (seq n)))))⟩ : MReg M) := by
      rw [hzP_proj (seq n)]
      exact Subtype.ext (c.left_inv _ hxc).symm
    have htgt_eq : utProj M w =
        (⟨c.invFun y,
          Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hρP_tgt (seq n) hyB))⟩ : MReg M) :=
      Subtype.ext hyw.symm
    let α : Path (ucProj (zP (seq n))) (utProj M w) := α0.cast hsrc_eq htgt_eq
    have hα_ball : ∀ t, (α t).1 ∈ Metric.ball (ucProj (zP (seq n))).1 (rP (seq n)) := fun t => by
      have hmem : (α t).1 ∈ Metric.ball (seq n).1 (rP (seq n)) :=
        hρP_src (seq n) (radialPathInChart_mem M c (hρP_tgt (seq n))
          (Metric.mem_ball_self (hρP_pos (seq n))) hyB t)
      convert hmem using 1
      rw [hzP_proj (seq n)]
    obtain ⟨r', _, _, hld'⟩ := isLocalDev_shrink M (hldP (seq n)) α hα_ball
    refine ⟨⟨utProj M w, (zP (seq n)).2.trans ⟦α⟧⟩, rfl, ?_⟩
    rw [devVel_eq_of_isLocalDev M hdev_local' _ w rfl c (hcP (seq n)) r' (gP (seq n)) hld']
  -- Step 5: Flow equivariance of `velMap` on the regular set `ℛ`.
  obtain ⟨ℛ, hℛ_meas, hℛ_null, hℛ_inv, hℛ_straight⟩ := hflow_straight
  have hvelMap_flow_equiv : ∀ w ∈ ℛ, ∀ T : ℝ,
      ∃ γ : FundamentalGroup (MReg M) x₀,
        velMap (Φ.flow T w) = orthSphereMap (hol γ).rot (velMap w) := by
    intro w hwℛ T
    -- Trajectory `t ↦ utProj M (Φ.flow t w)` is continuous on `ℝ`.
    have htraj_val_cont : Continuous (fun t : ℝ => (utProj M (Φ.flow t w)).1) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (Φ.flow t₀ w)).1 (utProj M (Φ.flow t₀ w)).2
      obtain ⟨δ, hδ_pos, hδ⟩ := hℛ_straight w hwℛ t₀ c hc h₀
      set y₀ := c.toFun (utProj M (Φ.flow t₀ w)).1
      set v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ w, h₀⟩).2
      let line : ℝ → EuclideanVec d := fun t => y₀ + (t - t₀) • v₀.1
      have hline_cont : Continuous line :=
        continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      have hinv_cont : ContinuousAt c.invFun (line t₀) := by
        have h0 : line t₀ = y₀ := by simp [line]
        rw [h0]
        exact c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo h₀))
      have hcomp_cont : ContinuousAt (c.invFun ∘ line) t₀ :=
        hinv_cont.comp hline_cont.continuousAt
      have hev : (fun t : ℝ => (utProj M (Φ.flow t w)).1) =ᶠ[𝓝 t₀] (c.invFun ∘ line) := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht => ?_
        rw [Metric.mem_ball, Real.dist_eq] at ht
        obtain ⟨ht_src, ht_pos, _⟩ := hδ t ht
        change (utProj M (Φ.flow t w)).1 = c.invFun (y₀ + (t - t₀) • v₀.1)
        rw [← ht_pos, c.left_inv _ ht_src]
      exact hcomp_cont.congr hev.symm
    have htraj_cont : Continuous (fun t : ℝ => utProj M (Φ.flow t w)) :=
      Continuous.subtype_mk htraj_val_cont _
    let α : Path (utProj M w) (utProj M (Φ.flow T w)) :=
      { toFun := fun s => utProj M (Φ.flow (s.1 * T) w)
        continuous_toFun := htraj_cont.comp (continuous_subtypeVal.mul continuous_const)
        source' := by simp [Φ.flow_zero]
        target' := by simp }
    obtain ⟨⟨x_w, p_w⟩, hw_proj, hvel_w⟩ := hvelMap_eq_devVel w
    change utProj M w = x_w at hw_proj
    subst hw_proj
    let z_w : FlatUniversalCover (MReg M) x₀ := ⟨utProj M w, p_w⟩
    let z_s : unitInterval → FlatUniversalCover (MReg M) x₀ := fun s =>
      ⟨α s, p_w.trans ⟦pathTruncate α s⟧⟩
    let u : unitInterval → Metric.sphere (0 : EuclideanVec d) 1 := fun s =>
      devVel M hdev_local' (z_s s) (Φ.flow (s.1 * T) w) rfl
    have hu_loc : IsLocallyConstant u := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s₀
      obtain ⟨c, hc, hs₀_src⟩ := M.oriented_atlas.1 (α s₀).1 (α s₀).2
      obtain ⟨r, g, hld⟩ := hdev_local' (z_s s₀) c hc hs₀_src
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hℛ_straight w hwℛ (s₀.1 * T) c hc hs₀_src
      have hα_cont : Continuous (fun s : unitInterval => (α s).1) :=
        continuous_subtypeVal.comp α.continuous
      have hnhds1 : { s : unitInterval | (α s).1 ∈ Metric.ball (α s₀).1 r } ∈ 𝓝 s₀ :=
        (Metric.isOpen_ball.preimage hα_cont).mem_nhds (Metric.mem_ball_self hld.1)
      have hnhds2 : { s : unitInterval | |s.1 * T - s₀.1 * T| < δ₁ } ∈ 𝓝 s₀ := by
        have hcont_t : Continuous (fun s : unitInterval => |s.1 * T - s₀.1 * T|) :=
          ((continuous_subtypeVal.mul continuous_const).sub continuous_const).abs
        exact (isOpen_lt hcont_t continuous_const).mem_nhds (by simpa using hδ₁_pos)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds s₀ hδ_pos) fun s hs => ?_
      have hpath : ∀ τ : unitInterval, (pathSub α s₀ s τ).1 ∈ Metric.ball (α s₀).1 r := by
        intro τ
        have hmem : (⟨(1 - τ.1) * s₀.1 + τ.1 * s.1,
            ⟨by nlinarith [τ.2.1, τ.2.2, s₀.2.1, s.2.1],
             by nlinarith [τ.2.1, τ.2.2, s₀.2.2, s.2.2]⟩⟩ : unitInterval) ∈ Metric.ball s₀ δ := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ⊢
          change |((1 - τ.1) * s₀.1 + τ.1 * s.1) - s₀.1| < δ
          have hrew : ((1 - τ.1) * s₀.1 + τ.1 * s.1) - s₀.1 = τ.1 * (s.1 - s₀.1) := by ring
          rw [hrew, abs_mul, abs_of_nonneg τ.2.1]
          calc τ.1 * |s.1 - s₀.1| ≤ 1 * |s.1 - s₀.1| :=
                mul_le_mul_of_nonneg_right τ.2.2 (abs_nonneg _)
            _ = |s.1 - s₀.1| := one_mul _
            _ < δ := hs
        exact (hδ hmem).1
      obtain ⟨r', _, _, hld'⟩ := isLocalDev_shrink M hld (pathSub α s₀ s) hpath
      have hz_eq : z_s s = ⟨α s, (z_s s₀).2.trans ⟦pathSub α s₀ s⟧⟩ := by
        dsimp only [z_s]
        congr 1
        have hassoc := Path.Homotopic.Quotient.trans_assoc p_w
          (⟦pathTruncate α s₀⟧ : Path.Homotopic.Quotient (utProj M w) (α s₀))
          (⟦pathSub α s₀ s⟧ : Path.Homotopic.Quotient (α s₀) (α s))
        rw [hassoc, pathTruncate_trans_pathSub α s₀ s]
      have hld_s : IsLocalDev M dev (z_s s) c r' g := hz_eq ▸ hld'
      have ht_vel := (hδ₁ (s.1 * T) (hδ hs).2).2.2
      show devVel M hdev_local' (z_s s) (Φ.flow (s.1 * T) w) rfl =
        devVel M hdev_local' (z_s s₀) (Φ.flow (s₀.1 * T) w) rfl
      rw [devVel_eq_of_isLocalDev M hdev_local' (z_s s) (Φ.flow (s.1 * T) w) rfl c hc r' g hld_s,
          devVel_eq_of_isLocalDev M hdev_local' (z_s s₀) (Φ.flow (s₀.1 * T) w) rfl c hc r g hld]
      congr 1
    have hu10 : u 1 = u 0 := hu_loc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 1) (Set.mem_univ 0)
    -- Relate `u 0` to `velMap w` and `u 1` to `velMap (Φ.flow T w)`.
    have hz0_eq : z_s 0 = z_w := by
      refine Sigma.ext α.source ?_
      have hq : ∀ (b : MReg M) (hb : b = utProj M w) (p : Path (utProj M w) b),
          (∀ s, p s = utProj M w) →
          HEq (p_w.trans (⟦p⟧ : Path.Homotopic.Quotient (utProj M w) b)) p_w := by
        intro b hb p hp
        subst hb
        apply heq_of_eq
        have hprefl : (⟦p⟧ : Path.Homotopic.Quotient (utProj M w) (utProj M w)) =
            Path.Homotopic.Quotient.refl (utProj M w) := by
          apply Quotient.sound
          exact ⟨{
            toFun := fun _ => utProj M w
            continuous_toFun := continuous_const
            map_zero_left := fun s => (hp s).symm
            map_one_left := fun _ => rfl
            prop' := fun _ _ h => by
              rcases h with rfl | rfl
              · exact (hp 0).symm
              · exact (hp 1).symm
          }⟩
        rw [hprefl, Path.Homotopic.Quotient.trans_refl]
      have hconst0 : ∀ s : unitInterval, pathTruncate α 0 s = utProj M w := fun s => by
        change utProj M (Φ.flow ((s.1 * (0 : unitInterval).1) * T) w) = utProj M w
        simp [Φ.flow_zero]
      exact hq (α 0) α.source (pathTruncate α 0) hconst0
    have hu0_eq : u 0 = velMap w := by
      rw [hvel_w]
      dsimp only [u]
      have hflow0 : Φ.flow ((0 : unitInterval).1 * T) w = w := by simp [Φ.flow_zero]
      have hdev_congr : ∀ (z₁ z₂ : FlatUniversalCover (MReg M) x₀) (w₁ w₂ : UnitTangent M)
          (h₁ : utProj M w₁ = ucProj z₁) (h₂ : utProj M w₂ = ucProj z₂),
          z₁ = z₂ → w₁ = w₂ → devVel M hdev_local' z₁ w₁ h₁ = devVel M hdev_local' z₂ w₂ h₂ := by
        intro z₁ z₂ w₁ w₂ h₁ h₂ hz hw; subst hz; subst hw; rfl
      exact hdev_congr (z_s 0) z_w (Φ.flow ((0 : unitInterval).1 * T) w) w rfl rfl hz0_eq hflow0
    obtain ⟨z_end, hend_proj, hvel_end⟩ := hvelMap_eq_devVel (Φ.flow T w)
    have hproj_end : ucProj (z_s 1) = ucProj z_end := by
      change utProj M (Φ.flow ((1 : unitInterval).1 * T) w) = ucProj z_end
      simpa using hend_proj
    obtain ⟨γ, hγ⟩ := exists_deckAct_of_ucProj_eq (z_s 1) z_end hproj_end
    refine ⟨γ, ?_⟩
    rw [hvel_end, ← hu0_eq, ← hu10]
    have hflow1 : Φ.flow ((1 : unitInterval).1 * T) w = Φ.flow T w := by simp
    have hdev_congr : ∀ (z₁ z₂ : FlatUniversalCover (MReg M) x₀) (w₁ w₂ : UnitTangent M)
        (h₁ : utProj M w₁ = ucProj z₁) (h₂ : utProj M w₂ = ucProj z₂),
        z₁ = z₂ → w₁ = w₂ → devVel M hdev_local' z₁ w₁ h₁ = devVel M hdev_local' z₂ w₂ h₂ := by
      intro z₁ z₂ w₁ w₂ h₁ h₂ hz hw; subst hz; subst hw; rfl
    have h1 : devVel M hdev_local' z_end (Φ.flow T w) hend_proj =
        devVel M hdev_local' (deckAct γ (z_s 1)) (Φ.flow ((1 : unitInterval).1 * T) w) rfl :=
      hdev_congr _ _ _ _ _ _ hγ.symm hflow1.symm
    rw [h1, devVel_deckAct M hdev_rot hdev_deck hdev_local' γ (z_s 1) (Φ.flow ((1 : unitInterval).1 * T) w) rfl]
  -- Step 6: `lpPullback velMap hvelMap_mp` maps `sphereInvariantSubspace d Γ` into `Φ.eigenspace 0`.
  set Γ := holonomyLinearSubgroup hol
  let pull : Lp ℂ 2 (sphereProbMeasure d) →ₗᵢ[ℂ] Lp ℂ 2 ν :=
    { toFun := Lp.compMeasurePreserving velMap hvelMap_mp
      map_add' := (Lp.compMeasurePreserving velMap hvelMap_mp).map_add
      map_smul' := fun r f => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (r • f) hvelMap_mp,
          Lp.coeFn_smul r (Lp.compMeasurePreserving velMap hvelMap_mp f),
          hvelMap_mp.quasiMeasurePreserving.ae (Lp.coeFn_smul r f),
          Lp.coeFn_compMeasurePreserving f hvelMap_mp] with w h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]
      norm_map' := fun f => Lp.norm_compMeasurePreserving f hvelMap_mp }
  have hpull_mem : ∀ c : sphereInvariantSubspace d Γ, pull c.1 ∈ Φ.eigenspace 0 := by
    intro c
    -- First show `Φ.eigenspace 0` is closed in `Lp ℂ 2 ν`.
    have heig_closed : IsClosed (Φ.eigenspace 0 : Set (Lp ℂ 2 ν)) := by
      have hEq : (Φ.eigenspace 0 : Set (Lp ℂ 2 ν)) =
          ⋂ t : ℝ, { f : Lp ℂ 2 ν | Φ.koopmanOp t f = f } := by
        ext f
        simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
        change (∀ t : ℝ, Φ.koopmanOp t f = Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) • f) ↔ _
        simp
      rw [hEq]
      exact isClosed_iInter fun t => isClosed_eq (Φ.koopmanOp t).continuous continuous_id
    -- Show `pull c.1 ∈ closure (Φ.eigenspace 0)` via Haar-averaged continuous approximations.
    change pull c.1 ∈ (Φ.eigenspace 0 : Set (Lp ℂ 2 ν))
    rw [← heig_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨φ, hφ_inv, hφ_close⟩ := exists_continuous_invariant_approx hd Γ c.2 hε
    let fφ : Lp ℂ 2 ν := pull (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ)
    have hfφ_mem : fφ ∈ Φ.eigenspace 0 := by
      intro T
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
      apply Lp.ext
      have h1 := coeFn_koopmanOp Φ T fφ
      have h2 := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ) hvelMap_mp
      have h3 := (Φ.measurePreserving T).quasiMeasurePreserving.ae h2
      have hφ_ae := ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) φ
      have h4 := hvelMap_mp.quasiMeasurePreserving.ae hφ_ae
      have h5 := (Φ.measurePreserving T).quasiMeasurePreserving.ae h4
      have hℛ_ae : ∀ᵐ w ∂ν, w ∈ ℛ := by
        rw [ae_iff]; exact hℛ_null
      filter_upwards [h1, h2, h3, h4, h5, hℛ_ae] with w hw1 hw2 hw3 hw4 hw5 hwℛ
      change (Φ.koopmanOp T fφ) w = fφ w
      rw [hw1]
      change (Lp.compMeasurePreserving velMap hvelMap_mp _) (Φ.flow T w) = _ at hw3
      change (Lp.compMeasurePreserving velMap hvelMap_mp _) w = _ at hw2
      rw [show fφ (Φ.flow T w) = (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ) (velMap (Φ.flow T w)) from hw3,
          show fφ w = (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ) (velMap w) from hw2,
          hw5, hw4]
      obtain ⟨γ, hγ⟩ := hvelMap_flow_equiv w hwℛ T
      rw [hγ]
      have hrot_mem : (hol γ).rot ∈ Γ.topologicalClosure :=
        Subgroup.le_topologicalClosure Γ ⟨γ, trivial, rfl⟩
      exact hφ_inv (hol γ).rot hrot_mem (velMap w)
    refine ⟨fφ, hfφ_mem, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    change ‖pull (ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ φ) - pull c.1‖ < ε
    rw [← map_sub, pull.norm_map]
    exact hφ_close
  let Ψ : sphereInvariantSubspace d Γ →ₗᵢ[ℂ] Φ.eigenspace 0 :=
    { toFun := fun c => ⟨pull c.1, hpull_mem c⟩
      map_add' := fun a b => Subtype.ext (map_add pull a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul pull r a.1)
      norm_map' := fun a => pull.norm_map a.1 }
  -- Step 7: Surjectivity of `Ψ` via `global_plane_wave_profile` at `lam = 0`!
  have hΨ_prof : ∀ f : Φ.eigenspace 0, ∃ c₁ : sphereInvariantSubspace d Γ, Ψ c₁ = f ∧
        ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d)
          (hc : c ∈ M.charts) (r : ℝ) (g : AffOrth d), IsLocalDev M dev z c r g →
          ∀ (ρ : ℝ), 0 < ρ → Metric.ball (c.toFun (ucProj z).1) ρ ⊆ c.target →
            c.invFun '' Metric.ball (c.toFun (ucProj z).1) ρ ⊆ Metric.ball (ucProj z).1 r →
            ∀ᵐ p ∂((volume.restrict (Metric.ball (c.toFun (ucProj z).1) ρ)).prod (sphereProbMeasure d)),
              ∀ hy : p.1 ∈ c.target,
                f.1 (utOfChart M c hc p.1 hy p.2) = c₁.1 (orthSphereMap g.rot p.2) := by
    rintro ⟨f, hf⟩
    obtain ⟨C₀, hC₀_rep, hC₀_coc, _⟩ := global_plane_wave_profile M hne hν_chart hdev_rot hdev_deck
      hdev_local' (h12a f hf)
    have hC₀_inv : C₀ ∈ sphereInvariantSubspace d Γ := by
      rintro R ⟨γ, -, rfl⟩
      have hcoc := hC₀_coc γ⁻¹
      filter_upwards [hcoc] with v hv
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at hv
      have hrot_eq : (hol γ⁻¹).rot⁻¹ = (hol γ).rot := by
        rw [map_inv]; exact inv_inv (hol γ).rot
      change C₀ (orthSphereMap (hol γ).rot v) = C₀ v
      rw [← hrot_eq]
      exact hv.symm
    refine ⟨⟨C₀, hC₀_inv⟩, Subtype.ext ?_, ?_⟩
    swap
    · intro z c hc r g hld ρ hρ_pos hρ_tgt hρ_src
      filter_upwards [hC₀_rep z c hc r g hld ρ hρ_pos hρ_tgt hρ_src] with p hp hy
      have hp' := hp hy
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at hp'
      exact hp'
    change pull C₀ = f
    -- Show `pull C₀ = f` a.e. on each piece `W n`, hence globally.
    let f₀ : UnitTangent M → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hf₀_ae : (f : UnitTangent M → ℂ) =ᵐ[ν] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
    let g₀ : UnitTangent M → ℂ := (Lp.aestronglyMeasurable (pull C₀)).mk (pull C₀)
    have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable (pull C₀)).stronglyMeasurable_mk.measurable
    have hg₀_ae : (pull C₀ : UnitTangent M → ℂ) =ᵐ[ν] g₀ := (Lp.aestronglyMeasurable (pull C₀)).ae_eq_mk
    have hS_meas : MeasurableSet { w : UnitTangent M | g₀ w ≠ f₀ w } :=
      (measurableSet_eq_fun hg₀_meas hf₀_meas).compl
    have hpiece_null : ∀ n : ℕ, ν { w : UnitTangent M | w ∈ W n ∧ g₀ w ≠ f₀ w } = 0 := by
      intro n
      let c := cP (seq n)
      let hc := hcP (seq n)
      let A_n : Set (EuclideanVec d) := c.toFun '' E n
      have hA_n_meas : MeasurableSet A_n :=
        flatChart_measurableSet_toFun_image M c (hE_meas n) (hE_sub_src n)
      have hA_n_sub_B : A_n ⊆ Metric.ball (c.toFun (seq n).1) (ρP (seq n)) := by
        rintro _ ⟨a, haE, rfl⟩
        obtain ⟨y, hyB, rfl⟩ := hE_sub_V n haE
        rwa [c.right_inv y (hρP_tgt (seq n) hyB)]
      have hA_n_tgt : A_n ⊆ c.target := hA_n_sub_B.trans (hρP_tgt (seq n))
      have hE_eq_img : c.invFun '' A_n = E n := by
        rw [flatChart_invFun_image_eq M c hA_n_tgt]
        ext a
        simp only [Set.mem_inter_iff, Set.mem_preimage, A_n, Set.mem_image]
        constructor
        · rintro ⟨ha_src, a', ha'E, hEq⟩
          have := congrArg c.invFun hEq
          rw [c.left_inv a' (hE_sub_src n ha'E), c.left_inv a ha_src] at this
          rwa [← this]
        · intro haE
          exact ⟨hE_sub_src n haE, a, haE, rfl⟩
      have hset_eq : { w : UnitTangent M | w ∈ W n ∧ g₀ w ≠ f₀ w } =
          { z : UnitTangent M | (utProj M z).1 ∈ c.invFun '' A_n ∧ z ∈ { w | g₀ w ≠ f₀ w } } := by
        ext w; simp [W, hE_eq_img]
      rw [hset_eq, nu_chart_eq_zero_iff M hne hν_chart c hc hA_n_meas hA_n_tgt hS_meas]
      have hrep_n := hC₀_rep (zP (seq n)) c hc (rP (seq n)) (gP (seq n)) (hldP (seq n))
        (ρP (seq n)) (hρP_pos (seq n))
        (by rw [hzP_proj (seq n)]; exact hρP_tgt (seq n))
        (by rw [hzP_proj (seq n)]; exact hρP_src (seq n))
      rw [hzP_proj (seq n)] at hrep_n
      have hmono : (volume.restrict A_n).prod (sphereProbMeasure d) ≤
          (volume.restrict (Metric.ball (c.toFun (seq n).1) (ρP (seq n)))).prod (sphereProbMeasure d) :=
        Measure.prod_mono (Measure.restrict_mono hA_n_sub_B le_rfl) le_rfl
      have hrep_An := ae_mono hmono hrep_n
      have hff₀ := ae_chart_of_ae_nu M hne hν_chart c hc hA_n_meas hA_n_tgt hf₀_ae
      have hgg₀ := ae_chart_of_ae_nu M hne hν_chart c hc hA_n_meas hA_n_tgt hg₀_ae
      have hpull_ae : (pull C₀ : UnitTangent M → ℂ) =ᵐ[ν] fun w => C₀ (velMap w) :=
        Lp.coeFn_compMeasurePreserving C₀ hvelMap_mp
      have hpull_An := ae_chart_of_ae_nu M hne hν_chart c hc hA_n_meas hA_n_tgt hpull_ae
      have hae : ∀ᵐ p ∂((volume.restrict A_n).prod (sphereProbMeasure d)),
          ¬ ∃ hy : p.1 ∈ A_n, g₀ (utOfChart M c hc p.1 (hA_n_tgt hy) p.2) ≠
            f₀ (utOfChart M c hc p.1 (hA_n_tgt hy) p.2) := by
        filter_upwards [hrep_An, hff₀, hgg₀, hpull_An] with p hp1 hp2 hp3 hp4
        rintro ⟨hy, hne_gf⟩
        apply hne_gf
        rw [← hp3 hy, ← hp2 hy, hp4 hy, hp1 (hA_n_tgt hy)]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        have hw_in : utOfChart M c hc p.1 (hA_n_tgt hy) p.2 ∈ W n := by
          change c.invFun p.1 ∈ E n
          rw [← hE_eq_img]
          exact ⟨p.1, hy, rfl⟩
        rw [hvelMap_on_W n _ hw_in, utChartEquiv_utOfChart]
      exact measure_mono_null (fun _ hp => not_not.mpr hp) (ae_iff.mp hae)
    have hall_null : ν { w : UnitTangent M | g₀ w ≠ f₀ w } = 0 := by
      have hsub : { w : UnitTangent M | g₀ w ≠ f₀ w } ⊆
          ⋃ n : ℕ, { w : UnitTangent M | w ∈ W n ∧ g₀ w ≠ f₀ w } := fun w hw =>
        Set.mem_iUnion.mpr ⟨idx w, hidx_mem w, hw⟩
      exact measure_mono_null hsub (measure_iUnion_null hpiece_null)
    apply Lp.ext
    filter_upwards [hg₀_ae, hf₀_ae, ae_iff.mpr (by simpa using hall_null)] with w h1 h2 h3
    rw [h1, h2, h3]
  have hΨ_surj : Function.Surjective Ψ := fun f =>
    let ⟨c₁, hc₁, _⟩ := hΨ_prof f; ⟨c₁, hc₁⟩
  let e := LinearIsometryEquiv.ofSurjective Ψ hΨ_surj
  refine ⟨e.symm, fun f => ?_⟩
  obtain ⟨c₁, hc₁, hrep⟩ := hΨ_prof f
  have hec : e.symm f = c₁ := by rw [← hc₁]; exact e.symm_apply_apply c₁
  rw [hec]
  exact hrep

/-- **Theorem 1.2(b) (`λ = 0`): Isometric identification `E_0(Φ) ≃ₗᵢ[ℂ] L²(S^{d-1}, σ)^{Hol(M°)}`.** -/
theorem theorem_1_2_b_zero (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (hflow_straight : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      ∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀)
    (x₀ : MReg M) (c₀ : FlatChart M.core.Carrier M.core.Sigma d) (hc₀ : c₀ ∈ M.charts)
    (hx₀ : x₀.1 ∈ c₀.source)
    (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
    (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
    (hdev_rot : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdev_base : dev (ucBase x₀) = c₀.toFun x₀.1)
    (hdev_deck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source →
      ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
        g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
        Metric.ball (ucProj z).1 r ⊆ c.source ∧
        (∀ (y : MReg M) (α : Path (ucProj z) y),
          (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
          dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)))
    (h12a : ∀ f : Lp ℂ 2 ν, f ∈ Φ.eigenspace 0 → HasLocalPlaneWave M 0 f) :
    Nonempty (Φ.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (holonomyLinearSubgroup hol)) := by
  have _ := hc₀
  have _ := hx₀
  have _ := hdev_base
  obtain ⟨e, _⟩ := theorem_1_2_b_zero_profile M hne Φ hν_chart hflow_straight x₀ hol dev
    hdev_rot hdev_deck hdev_local h12a
  exact ⟨e⟩

/-- A preconnected flat chart domain is path connected in `M°`: any `x ∈ c.source` is joined inside
    `c.source` to `c.invFun y` for every `y ∈ c.target`. -/
private lemma exists_path_in_preconnected_chart (M : FlatConeMfd d hd)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hpre : IsPreconnected c.source)
    {x : MReg M} (hx : x.1 ∈ c.source) {y : EuclideanVec d} (hy : y ∈ c.target) :
    ∃ α : Path x (⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ : MReg M),
      ∀ t, (α t).1 ∈ c.source := by
  have himg : c.toFun '' c.source = c.target := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩; exact c.mapsTo ha
    · intro hv; exact ⟨c.invFun v, c.invMapsTo hv, c.right_inv v hv⟩
  have htgt_pre : IsPreconnected c.target := by
    rw [← himg]; exact hpre.image _ (flatChart_continuousOn_toFun M c)
  have hpath : IsPathConnected c.target :=
    c.isOpen_target.isConnected_iff_isPathConnected.mp ⟨⟨y, hy⟩, htgt_pre⟩
  obtain ⟨γ, hγ⟩ := hpath.joinedIn (c.toFun x.1) (c.mapsTo hx) y hy
  let β : Path (⟨c.invFun (c.toFun x.1),
        Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (c.mapsTo hx))⟩ : MReg M)
      ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ :=
    { toFun := fun t =>
        ⟨c.invFun (γ t), Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hγ t))⟩
      continuous_toFun :=
        Continuous.subtype_mk (c.continuousOn_invFun.comp_continuous γ.continuous hγ) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  exact ⟨β.cast (Subtype.ext (c.left_inv _ hx).symm) rfl, fun t => c.invMapsTo (hγ t)⟩

/-- **Theorem 1.2(b) (`λ = 0`), canonical form:** if `c₀.source` is preconnected and `dev` is
    normalized to `c₀` at the basepoint, then the isometry `e_M` can be chosen so that every
    `f ∈ E_0(Φ)` is, in the chart `c₀`, the direction-only function `e_M f` itself. -/
theorem theorem_1_2_b_zero_canonical (M : FlatConeMfd d hd) (hne : FlatBounds M)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (hflow_straight : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      ∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀)
    (x₀ : MReg M) (c₀ : FlatChart M.core.Carrier M.core.Sigma d) (hc₀ : c₀ ∈ M.charts)
    (hx₀ : x₀.1 ∈ c₀.source)
    (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
    (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
    (hdev_rot : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdev_deck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hdev_local : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source →
      ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
        g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
        Metric.ball (ucProj z).1 r ⊆ c.source ∧
        (∀ (y : MReg M) (α : Path (ucProj z) y),
          (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
          dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)))
    (hc₀_pre : IsPreconnected c₀.source)
    (hbase1 : HasDevChartAff dev (ucBase x₀) c₀ 1)
    (h12a : ∀ f : Lp ℂ 2 ν, f ∈ Φ.eigenspace 0 → HasLocalPlaneWave M 0 f) :
    ∃ e_M : Φ.eigenspace 0 ≃ₗᵢ[ℂ] sphereInvariantSubspace d (holonomyLinearSubgroup hol),
      ∀ f : Φ.eigenspace 0, ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c₀.source),
        f.1 z = (e_M f).1 (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2 := by
  obtain ⟨e, he⟩ := theorem_1_2_b_zero_profile M hne Φ hν_chart hflow_straight x₀ hol dev
    hdev_rot hdev_deck hdev_local h12a
  refine ⟨e, fun f => ?_⟩
  have hloc : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ g, HasDevChartAff dev z c g := by
    intro z c hc hz
    obtain ⟨r, g, hr, hrot, hsub, heq⟩ := hdev_local z c hc hz
    exact ⟨g, hrot, r, hr, hsub, heq⟩
  -- Step 1: around every `y ∈ c₀.target` the profile of `f` in `c₀` is `e f`, with rotation `1`.
  have hball : ∀ y : { y : EuclideanVec d // y ∈ c₀.target }, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ p ∂((volume.restrict (Metric.ball y.1 ρ)).prod (sphereProbMeasure d)),
        ∀ hy' : p.1 ∈ c₀.target, f.1 (utOfChart M c₀ hc₀ p.1 hy' p.2) = (e f).1 p.2 := by
    rintro ⟨y, hy⟩
    obtain ⟨α, hα⟩ := exists_path_in_preconnected_chart M c₀ hc₀_pre hx₀ hy
    obtain ⟨hSO, r, hr, hsub, heq⟩ :=
      hasDevChartAff_const_in_chart hloc hc₀ (ucBase x₀).2 α hα hbase1
    let z : FlatUniversalCover (MReg M) x₀ := ⟨_, (ucBase x₀).2.trans ⟦α⟧⟩
    have hld : IsLocalDev M dev z c₀ r 1 := ⟨hr, hSO, hsub, heq⟩
    have hz_src : (ucProj z).1 ∈ c₀.source := c₀.invMapsTo hy
    have hz_to : c₀.toFun (ucProj z).1 = y := c₀.right_inv y hy
    obtain ⟨ρ, hρ_pos, hρ_tgt, hρ_src⟩ := flatChart_exists_ball_subset M c₀ hz_src hr
    have hrep := he f z c₀ hc₀ r 1 hld ρ hρ_pos hρ_tgt hρ_src
    rw [hz_to] at hrep
    refine ⟨ρ, hρ_pos, ?_⟩
    filter_upwards [hrep] with p hp hy'
    rw [hp hy']
    change (e f).1 (orthSphereMap 1 p.2) = (e f).1 p.2
    rw [orthSphereMap_one]
  choose ρ hρ_pos hρ_ae using hball
  -- Step 2: patch countably many balls: the bad set in `c₀.target × S^{d-1}` is null.
  let bad : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
    { p | ¬ ∀ hy' : p.1 ∈ c₀.target, f.1 (utOfChart M c₀ hc₀ p.1 hy' p.2) = (e f).1 p.2 }
  obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : { y : EuclideanVec d // y ∈ c₀.target } => Metric.ball y.1 (ρ y))
    (fun _ => Metric.isOpen_ball)
  have hbad_null : (volume.prod (sphereProbMeasure d)) bad = 0 := by
    have hcover : bad ⊆ ⋃ y ∈ s, bad ∩ (Metric.ball y.1 (ρ y) ×ˢ Set.univ) := by
      intro p hp
      have hp_tgt : p.1 ∈ c₀.target := by
        by_contra hnot
        exact hp fun hy' => absurd hy' hnot
      have hmem : p.1 ∈ ⋃ y ∈ s, Metric.ball y.1 (ρ y) := by
        rw [hs_eq]
        exact Set.mem_iUnion.mpr ⟨⟨p.1, hp_tgt⟩, Metric.mem_ball_self (hρ_pos _)⟩
      obtain ⟨y, hys, hy⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion₂.mpr ⟨y, hys, hp, hy, Set.mem_univ _⟩
    refine measure_mono_null hcover ((measure_biUnion_null_iff hs_cnt).mpr fun y _ => ?_)
    have hnull := ae_iff.mp (hρ_ae y)
    rw [Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_apply' (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)] at hnull
    exact hnull
  -- Step 3: transfer to `ν` through the Liouville chart formula.
  obtain ⟨bad', hbad_sub, hbad'_meas, hbad'_null⟩ := exists_measurable_superset_of_null hbad_null
  have hνbad := hν_chart c₀ hc₀ (bad' ∩ c₀.target ×ˢ Set.univ)
    (hbad'_meas.inter (c₀.isOpen_target.measurableSet.prod MeasurableSet.univ)) Set.inter_subset_right
  rw [measure_mono_null Set.inter_subset_left hbad'_null, mul_zero] at hνbad
  have hν_ae := ae_iff.mpr (show ν { z | ¬ ¬ ∃ (hz : (utProj M z).1 ∈ c₀.source),
      (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) ∈
        bad' ∩ c₀.target ×ˢ Set.univ } = 0 by simpa only [not_not] using hνbad)
  filter_upwards [hν_ae] with z hz hz_src
  by_contra hne_f
  refine hz ⟨hz_src, hbad_sub ?_, c₀.mapsTo hz_src, Set.mem_univ _⟩
  intro hall
  have heq := hall (c₀.mapsTo hz_src)
  rw [utOfChart_utChartEquiv M c₀ hc₀ z hz_src] at heq
  exact hne_f heq

/-- The regular flow trajectories give at least one complete flat geodesic in `M°`. -/
theorem exists_isFlatGeodesic_of_flow_straight (M : FlatConeMfd d hd)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hflow_straight : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      ∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀) :
    ∃ γ : ℝ → MReg M, IsFlatGeodesic M.charts γ := by
  obtain ⟨ℛ, _, hℛ_null, _, hℛ_straight⟩ := hflow_straight
  have hℛ_ne : ℛ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.compl_empty, measure_univ] at hℛ_null
    exact one_ne_zero hℛ_null
  obtain ⟨w, hw⟩ := hℛ_ne
  refine ⟨fun t => utProj M (Φ.flow t w), ?_, fun t₀ => ?_⟩
  · refine Continuous.subtype_mk (f := fun t : ℝ => (utProj M (Φ.flow t w)).1) ?_ _
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (Φ.flow t₀ w)).1 (utProj M (Φ.flow t₀ w)).2
    obtain ⟨δ, hδ_pos, hδ⟩ := hℛ_straight w hw t₀ c hc h₀
    set y₀ := c.toFun (utProj M (Φ.flow t₀ w)).1
    set v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ w, h₀⟩).2
    let line : ℝ → EuclideanVec d := fun t => y₀ + (t - t₀) • v₀.1
    have hline_cont : Continuous line :=
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    have hinv_cont : ContinuousAt c.invFun (line t₀) := by
      have h0 : line t₀ = y₀ := by simp [line]
      rw [h0]
      exact c.continuousOn_invFun.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo h₀))
    have hcomp_cont : ContinuousAt (c.invFun ∘ line) t₀ :=
      hinv_cont.comp hline_cont.continuousAt
    refine hcomp_cont.congr (Filter.EventuallyEq.symm ?_)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨ht_src, ht_pos, _⟩ := hδ t ht
    change (utProj M (Φ.flow t w)).1 = c.invFun (y₀ + (t - t₀) • v₀.1)
    rw [← ht_pos, c.left_inv _ ht_src]
  · obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (Φ.flow t₀ w)).1 (utProj M (Φ.flow t₀ w)).2
    obtain ⟨δ, hδ_pos, hδ⟩ := hℛ_straight w hw t₀ c hc h₀
    refine ⟨c, hc, δ, (utChartEquiv M c hc ⟨Φ.flow t₀ w, h₀⟩).2.1, hδ_pos,
      mem_sphere_zero_iff_norm.mp (utChartEquiv M c hc ⟨Φ.flow t₀ w, h₀⟩).2.2, fun t ht => ?_⟩
    obtain ⟨ht_src, ht_pos, _⟩ := hδ t ht
    exact ⟨ht_src, ht_pos⟩

/-- **Theorem 1.2(c): Equivalence of weak mixing, ergodicity, and transitivity of
    `clos(Hol(M°))` on `S^{d-1}`.** -/
theorem theorem_1_2_c (M : FlatConeMfd d hd)
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hSC : Φ.StronglyContinuousKoopman)
    (x₀ : MReg M)
    (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
    (h12b_nz : ∀ lam : ℝ, lam ≠ 0 → Φ.eigenspace lam = ⊥)
    (h12b_0 : Nonempty (Φ.eigenspace 0 ≃ₗᵢ[ℂ]
      sphereInvariantSubspace d (holonomyLinearSubgroup hol))) :
    (Φ.IsWeaklyMixing ↔ Φ.IsErgodic) ∧
    (Φ.IsErgodic ↔ ActsTransitivelyOnSphere (holonomyLinearSubgroup hol).topologicalClosure) := by
  have : NeZero d := ⟨by omega⟩
  set Γ : Subgroup (OrthGroup (EuclideanVec d)) := holonomyLinearSubgroup hol
  set G : Subgroup (OrthGroup (EuclideanVec d)) := Γ.topologicalClosure
  obtain ⟨e⟩ := h12b_0
  have hWM_to_Erg : Φ.IsWeaklyMixing → Φ.IsErgodic :=
    MeasurePreservingFlow.isErgodic_of_isWeaklyMixing Φ
  have hErg_to_Trans : Φ.IsErgodic → ActsTransitivelyOnSphere G := by
    intro hErg
    by_contra hnt
    obtain ⟨h, hcont, hinv_G, hnot_const⟩ :=
      exists_nonconst_sphere_invariant_of_not_transitive G Γ.isClosed_topologicalClosure hnt
    let ch : Lp ℂ 2 (sphereProbMeasure d) :=
      ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ ⟨h, hcont⟩
    have hch_ae : (ch : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] h :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ) ⟨h, hcont⟩
    have hch_mem : ch ∈ sphereInvariantSubspace d Γ := by
      intro g hg
      have hgG : g ∈ G := Subgroup.le_topologicalClosure Γ hg
      filter_upwards [hch_ae,
        (haar_measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae hch_ae] with v h1 h2
      rw [h2, h1]
      exact hinv_G g hgG v
    let c1 : Lp ℂ 2 (sphereProbMeasure d) := constLp (sphereProbMeasure d) 1
    have hc1_mem : c1 ∈ sphereInvariantSubspace d Γ := by
      intro g _
      filter_upwards [coeFn_constLp (μ := sphereProbMeasure d) (1 : ℂ),
        (haar_measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae
          (coeFn_constLp (μ := sphereProbMeasure d) (1 : ℂ))] with v h1 h2
      rw [h2, h1]
    have hc1_ne : (⟨c1, hc1_mem⟩ : sphereInvariantSubspace d Γ) ≠ 0 := by
      intro h0
      have hc10 : c1 = 0 := congrArg Subtype.val h0
      have h10 : ∀ᵐ _v ∂(sphereProbMeasure d), (1 : ℂ) = 0 := by
        filter_upwards [coeFn_constLp (μ := sphereProbMeasure d) (1 : ℂ),
          hc10 ▸ Lp.coeFn_zero ℂ 2 (sphereProbMeasure d)] with v h1 h2
        exact h1.symm.trans h2
      have hne0 : (sphereProbMeasure d) Set.univ ≠ 0 := by simp
      have hsub : (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) ⊆
          { _v | (1 : ℂ) ≠ 0 } := fun _ _ => one_ne_zero
      exact hne0 (measure_mono_null hsub (ae_iff.mp h10))
    let f1 : Φ.eigenspace 0 := e.symm ⟨c1, hc1_mem⟩
    let fh : Φ.eigenspace 0 := e.symm ⟨ch, hch_mem⟩
    obtain ⟨a1, ha1⟩ := MeasurePreservingFlow.ae_const_of_mem_eigenspace_zero_of_isErgodic Φ hErg f1.2
    obtain ⟨ah, hah⟩ := MeasurePreservingFlow.ae_const_of_mem_eigenspace_zero_of_isErgodic Φ hErg fh.2
    have hf1_eq : f1.1 = a1 • constLp ν 1 := by
      apply Lp.ext
      filter_upwards [ha1, Lp.coeFn_smul a1 (constLp ν 1), coeFn_constLp (μ := ν) (1 : ℂ)] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
    have hfh_eq : fh.1 = ah • constLp ν 1 := by
      apply Lp.ext
      filter_upwards [hah, Lp.coeFn_smul ah (constLp ν 1), coeFn_constLp (μ := ν) (1 : ℂ)] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
    have ha1_ne : a1 ≠ 0 := by
      intro ha10
      apply hc1_ne
      have hf10 : f1 = 0 := Subtype.ext (by rw [hf1_eq, ha10, zero_smul]; rfl)
      have := congrArg e hf10
      simpa [f1] using this
    have hfh_smul : fh = (ah / a1) • f1 := by
      apply Subtype.ext
      change fh.1 = (ah / a1) • f1.1
      rw [hfh_eq, hf1_eq, smul_smul, div_mul_cancel₀ _ ha1_ne]
    have hch_smul : (⟨ch, hch_mem⟩ : sphereInvariantSubspace d Γ) = (ah / a1) • ⟨c1, hc1_mem⟩ := by
      have := congrArg e hfh_smul
      simpa [fh, f1] using this
    have hch_eq : ch = (ah / a1) • c1 := congrArg Subtype.val hch_smul
    apply hnot_const
    refine ⟨ah / a1, ?_⟩
    have hcoe : (ch : _ → ℂ) =ᵐ[sphereProbMeasure d] ((ah / a1) • c1 : Lp ℂ 2 (sphereProbMeasure d)) := by
      rw [hch_eq]
    filter_upwards [hch_ae, hcoe, Lp.coeFn_smul (ah / a1) c1,
      coeFn_constLp (μ := sphereProbMeasure d) (1 : ℂ)] with v h1 h2 h3 h4
    rw [← h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one]
  have hTrans_to_WM : ActsTransitivelyOnSphere G → Φ.IsWeaklyMixing := by
    intro htrans
    refine lemma_5_2_wm_spectral Φ hSC fun lam f hf => ?_
    by_cases hlam : lam = 0
    · subst hlam
      -- Every element of `sphereInvariantSubspace d Γ` is a.e. constant via Lemma 5.1(c).
      have hsp_const : ∀ c : sphereInvariantSubspace d Γ,
          ∃ a : ℂ, c.1 = a • constLp (sphereProbMeasure d) 1 := by
        intro c
        by_cases hc0 : c.1 = 0
        · refine ⟨0, by rw [hc0, zero_smul]⟩
        · let S : Set (OrthGroup (EuclideanVec d) × EuclideanVec d) := { p | p.1 ∈ Γ ∧ p.2 = 0 }
          have h1 : ((1 : OrthGroup (EuclideanVec d)), (0 : EuclideanVec d)) ∈ S := ⟨Γ.one_mem, rfl⟩
          have hmul : ∀ p ∈ S, ∀ q ∈ S, (p.1 * q.1, orthApply p.1 q.2 + p.2) ∈ S :=
            fun p hp q hq => ⟨Γ.mul_mem hp.1 hq.1, by simp [hp.2, hq.2]⟩
          have hinv : ∀ p ∈ S, (p.1⁻¹, -(orthApply p.1⁻¹ p.2)) ∈ S :=
            fun p hp => ⟨Γ.inv_mem hp.1, by simp [hp.2]⟩
          have hproj : affineLinearProj S h1 hmul hinv = Γ := by
            ext R
            simp only [affineLinearProj, Subgroup.mem_mk, Set.mem_ofPred_eq, S]
            exact ⟨fun ⟨_, hR, _⟩ => hR, fun hR => ⟨0, hR, rfl⟩⟩
          have hcoc : ∀ p ∈ S, ∀ᵐ v ∂(sphereProbMeasure d),
              c.1 v = c.1 (orthSphereMap p.1⁻¹ v) *
                Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (⟪p.2, v.1⟫_ℝ : ℂ)) := by
            intro p hp
            filter_upwards [c.2 p.1⁻¹ (Γ.inv_mem hp.1)] with v hv
            simp [hv]
          have htrans' : ActsTransitivelyOnSphere
              (affineLinearProj S h1 hmul hinv).topologicalClosure := by
            rwa [hproj]
          obtain ⟨a, ha⟩ := (lemma_5_1_haar_cocycle hd S h1 hmul hinv c.1 hc0 0 hcoc).2.2 rfl htrans'
          refine ⟨a, ?_⟩
          apply Lp.ext
          filter_upwards [ha, Lp.coeFn_smul a (constLp (sphereProbMeasure d) 1),
            coeFn_constLp (μ := sphereProbMeasure d) (1 : ℂ)] with v h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
      have hf1_mem : constLp ν 1 ∈ Φ.eigenspace 0 := fun t => by
        simp [koopmanOp_constLp]
      obtain ⟨af, haf⟩ := hsp_const (e ⟨f, hf⟩)
      obtain ⟨a1, ha1⟩ := hsp_const (e ⟨constLp ν 1, hf1_mem⟩)
      have ha1_ne : a1 ≠ 0 := by
        intro ha10
        have he0 : e ⟨constLp ν 1, hf1_mem⟩ = 0 := Subtype.ext (by rw [ha1, ha10, zero_smul]; rfl)
        have hf10 : (⟨constLp ν 1, hf1_mem⟩ : Φ.eigenspace 0) = 0 :=
          e.injective (by simpa using he0)
        have h10 : constLp ν 1 = 0 := congrArg Subtype.val hf10
        have hae : ∀ᵐ _x ∂ν, (1 : ℂ) = 0 := by
          filter_upwards [coeFn_constLp (μ := ν) (1 : ℂ),
            h10 ▸ Lp.coeFn_zero ℂ 2 ν] with x h1 h2
          exact h1.symm.trans h2
        have hne0 : ν Set.univ ≠ 0 := by simp
        exact hne0 (measure_mono_null (fun _ _ => one_ne_zero) (ae_iff.mp hae))
      have he_eq : e ⟨f, hf⟩ = e ((af / a1) • ⟨constLp ν 1, hf1_mem⟩) := by
        rw [map_smul]
        apply Subtype.ext
        change (e ⟨f, hf⟩).1 = (af / a1) • (e ⟨constLp ν 1, hf1_mem⟩).1
        rw [haf, ha1, smul_smul, div_mul_cancel₀ _ ha1_ne]
      have hf_eq : f = (af / a1) • constLp ν 1 := congrArg Subtype.val (e.injective he_eq)
      refine ⟨af / a1, ?_⟩
      have hcoe : (f : UnitTangent M → ℂ) =ᵐ[ν] ((af / a1) • constLp ν 1 : Lp ℂ 2 ν) := by rw [hf_eq]
      filter_upwards [hcoe, Lp.coeFn_smul (af / a1) (constLp ν 1),
        coeFn_constLp (μ := ν) (1 : ℂ)] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
    · have hf0 : f = 0 := by
        have hmem : f ∈ (⊥ : Submodule ℂ (Lp ℂ 2 ν)) := h12b_nz lam hlam ▸ hf
        exact hmem
      refine ⟨0, ?_⟩
      rw [hf0]
      exact Lp.coeFn_zero ℂ 2 ν
  exact ⟨⟨hWM_to_Erg, fun h => hTrans_to_WM (hErg_to_Trans h)⟩,
    ⟨hErg_to_Trans, fun h => hWM_to_Erg (hTrans_to_WM h)⟩⟩

end Theorem12bc

end PolyhedralBilliards

end
