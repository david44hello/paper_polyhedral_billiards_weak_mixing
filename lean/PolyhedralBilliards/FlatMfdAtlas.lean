-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeGeometry
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.UnitTangentFlow
public import PolyhedralBilliards.HaarCocycle
public import PolyhedralBilliards.SphereHarmonics
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Flat Cone Manifold Atlas, Measure Disintegration, Partitions of Unity, and Harmonic Projections

Provides the geometric and measure-theoretic infrastructure on `UnitTangent M` for a compact
oriented flat polyhedral cone `d`-manifold `M : FlatConeMfd d hd` (`d ≥ 2`):
1. Basic properties of `distToSigma`, `M.core.vol Set.univ`, and chart maps `utChartFwd` / `utChartInv`.
2. Chart change-of-variables for `ν` (from `hν_chart`) and positivity of `ν` on nonempty open sets.
3. Countable chart cover, measurable frame assignment, and finite smooth partitions of unity on
   compact subsets of `M°`.
4. Euclidean ball rigidity (`isometry_ball_affine`) and oriented global Euclidean ball charts
   compatible with `M.charts` (from `HasGlobalEuclideanBall`).
5. Strong continuity of the Koopman group `Φ.StronglyContinuousKoopman` from `hν_chart` + `hflow_reg`.
6. Orthonormal polynomial basis for `sphereHarmonicSubspace d j` and global fiberwise spherical
   harmonic projections `projHarmonic M ν j : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter

section FlatMfdBasics

variable {d : ℕ} {hd : 2 ≤ d}

lemma neZero_of_two_le (hd : 2 ≤ d) : NeZero d := ⟨by omega⟩

/-- On a flat cone manifold with the regular scale, `distToSigma M x > 0` for every `x ∈ M°`. -/
lemma distToSigma_pos (M : FlatConeMfd d hd) (hne : FlatBounds M) (x : MReg M) :
    0 < distToSigma M x := by
  unfold distToSigma
  rcases lt_or_eq_of_le (regularScale_nonneg (x := x.1) (s := M.core.Sigma)) with h | h
  · exact h
  · exfalso
    have hmem : x.1 ∈ closure M.core.Sigma :=
      mem_closure_of_regularScale_zero h.symm
    rw [M.core.isClosed_Sigma.closure_eq] at hmem
    exact x.2 hmem

lemma lipschitzWith_distToSigma (M : FlatConeMfd d hd) :
    LipschitzWith 1 (distToSigma M) := by
  intro x y
  exact lipschitz_regularScale_pt M.core.Sigma x.1 y.1

lemma continuous_distToSigma (M : FlatConeMfd d hd) :
    Continuous (distToSigma M) :=
  (lipschitzWith_distToSigma M).continuous

lemma distToSigma_sub_le (M : FlatConeMfd d hd) (x y : MReg M) :
    |distToSigma M x - distToSigma M y| ≤ dist x.1 y.1 := by
  have h := (lipschitzWith_distToSigma M).dist_le_mul x y
  simpa [Real.dist_eq, Subtype.dist_eq] using h

lemma isCompact_infDist_ge (M : FlatConeMfd d hd) (δ : ℝ) :
    IsCompact { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } :=
  (isClosed_le continuous_const (continuous_regularScale_pt M.core.Sigma)).isCompact

/-- Total volume of `M` is strictly positive (since `M°` is nonempty and locally Euclidean). -/
lemma vol_univ_pos (M : FlatConeMfd d hd) : 0 < M.core.vol Set.univ := by
  have : NeZero d := neZero_of_two_le hd
  obtain ⟨x, hx⟩ := M.core.isConnected_reg.nonempty
  obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x hx
  have hopen : IsOpen c.target := c.isOpen_target
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (c.toFun x) (c.mapsTo hxc)
  set A : Set M.core.Carrier := c.invFun '' Metric.ball (c.toFun x) r
  have hA_sub : A ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.invMapsTo (hball hy)
  have hA_eq_pre : A = c.source ∩ c.toFun ⁻¹' Metric.ball (c.toFun x) r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c.invMapsTo (hball hy), by rw [Set.mem_preimage, c.right_inv y (hball hy)]; exact hy⟩
    · rintro ⟨hzs, hzb⟩
      exact ⟨c.toFun z, hzb, c.left_inv z hzs⟩
  have hcont_toFun : ContinuousOn c.toFun c.source := by
    intro a ha
    obtain ⟨ρ, hρ, hsub, hisom⟩ := c.localIsom a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min ρ ε, lt_min hρ hε, fun b _ hba => ?_⟩
    have hb_ball : b ∈ Metric.ball a ρ := lt_of_lt_of_le hba (min_le_left _ _)
    rw [hisom b hb_ball a (Metric.mem_ball_self hρ)]
    exact lt_of_lt_of_le hba (min_le_right _ _)
  have hA_open : IsOpen A := by
    rw [hA_eq_pre]
    exact hcont_toFun.isOpen_inter_preimage c.isOpen_source Metric.isOpen_ball
  have himg : c.toFun '' A = Metric.ball (c.toFun x) r := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [c.right_inv w (hball hw)]; exact hw
    · intro hy
      exact ⟨c.invFun y, ⟨y, hy, rfl⟩, c.right_inv y (hball hy)⟩
  have hvolA : M.core.vol A = volume (Metric.ball (c.toFun x) r) := by
    rw [M.vol_chart c hc A hA_open.measurableSet hA_sub, himg]
  have hball_pos : 0 < volume (Metric.ball (c.toFun x) r) :=
    Metric.measure_ball_pos volume (c.toFun x) hr
  exact lt_of_lt_of_le hball_pos (hvolA ▸ measure_mono (Set.subset_univ A))

lemma vol_univ_lt_top (M : FlatConeMfd d hd) (hne : FlatBounds M) :
    M.core.vol Set.univ < ⊤ :=
  (hne).1

lemma vol_univ_ne_zero (M : FlatConeMfd d hd) : M.core.vol Set.univ ≠ 0 :=
  (vol_univ_pos M).ne'

lemma vol_univ_ne_top (M : FlatConeMfd d hd) (hne : FlatBounds M) :
    M.core.vol Set.univ ≠ ⊤ :=
  (vol_univ_lt_top M hne).ne

lemma vol_univ_toReal_pos (M : FlatConeMfd d hd) (hne : FlatBounds M) :
    0 < (M.core.vol Set.univ).toReal :=
  ENNReal.toReal_pos (vol_univ_ne_zero M) (vol_univ_ne_top M hne)

/-- Continuity of `c.toFun` on `c.source` from `c.localIsom`. -/
lemma FlatChart.continuousOn_toFun {X : Type*} [MetricSpace X] {Sigma : Set X} {d : ℕ}
    (c : FlatChart X Sigma d) : ContinuousOn c.toFun c.source := by
  intro a ha
  obtain ⟨ρ, hρ, _, hisom⟩ := c.localIsom a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min ρ ε, lt_min hρ hε, fun b _ hba => ?_⟩
  have hb_ball : b ∈ Metric.ball a ρ := lt_of_lt_of_le hba (min_le_left _ _)
  rw [hisom b hb_ball a (Metric.mem_ball_self hρ)]
  exact lt_of_lt_of_le hba (min_le_right _ _)

/-- `c.toFun` maps open subsets of `c.source` to open subsets of `c.target`. -/
lemma FlatChart.isOpen_image {X : Type*} [MetricSpace X] {Sigma : Set X} {d : ℕ}
    (c : FlatChart X Sigma d) {U : Set X} (hU : IsOpen U) (hUs : U ⊆ c.source) :
    IsOpen (c.toFun '' U) := by
  have heq : c.toFun '' U = c.target ∩ c.invFun ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c.mapsTo (hUs hx), by rw [Set.mem_preimage, c.left_inv x (hUs hx)]; exact hx⟩
    · rintro ⟨hyt, hxu⟩
      exact ⟨c.invFun y, hxu, c.right_inv y hyt⟩
  rw [heq]
  exact c.continuousOn_invFun.isOpen_inter_preimage c.isOpen_target hU

/-- `c.invFun` maps open subsets of `c.target` to open subsets of `c.source`. -/
lemma FlatChart.isOpen_inv_image {X : Type*} [MetricSpace X] {Sigma : Set X} {d : ℕ}
    (c : FlatChart X Sigma d) {V : Set (EuclideanVec d)} (hV : IsOpen V) (hVt : V ⊆ c.target) :
    IsOpen (c.invFun '' V) := by
  have heq : c.invFun '' V = c.source ∩ c.toFun ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c.invMapsTo (hVt hy), by rw [Set.mem_preimage, c.right_inv y (hVt hy)]; exact hy⟩
    · rintro ⟨hxs, hyv⟩
      exact ⟨c.toFun x, hyv, c.left_inv x hxs⟩
  rw [heq]
  exact c.continuousOn_toFun.isOpen_inter_preimage c.isOpen_source hV

end FlatMfdBasics

/-! ## Section 2: Unit Tangent Bundle Chart Maps, Topology, and Measure Pullback -/

section UnitTangentCharts

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- The domain `S(c.source) ⊆ UnitTangent M` of a flat chart `c`. -/
def utChartDomain (c : FlatChart M.core.Carrier M.core.Sigma d) : Set (UnitTangent M) :=
  { z | (utProj M z).1 ∈ c.source }

/-- Chart inverse map `(y, v) ∈ c.target × S^{d-1} ↦ z ∈ UnitTangent M`. -/
def utChartInv (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    UnitTangent M :=
  utMk M c hc ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
    (c.invMapsTo hy) v

/-- Chart forward map `z ∈ S(c.source) ↦ (c.toFun (π z), v_c) ∈ c.target × S^{d-1}`. -/
noncomputable def utChartFwd (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (z : UnitTangent M) (hz : (utProj M z).1 ∈ c.source) :
    EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
  (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2)

lemma utProj_utMk (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (x : MReg M) (hx : x.1 ∈ c.source) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utProj M (utMk M c hc x hx v) = x := rfl

lemma utProj_utChartInv (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    (utProj M (utChartInv M c hc y hy v)).1 = c.invFun y := rfl

lemma utChartInv_mem_domain (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    (utProj M (utChartInv M c hc y hy v)).1 ∈ c.source :=
  c.invMapsTo hy

lemma utChartEquiv_utMk_self (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (x : MReg M) (hx : x.1 ∈ c.source) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utChartEquiv M c hc ⟨utMk M c hc x hx v, hx⟩ = (⟨x, hx⟩, v) :=
  (utChartEquiv M c hc).right_inv (⟨x, hx⟩, v)

lemma utChartEquiv_utMk_change_chart (c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d)
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utChartEquiv M c₂ hc₂ ⟨utMk M c₁ hc₁ x hx₁ v, hx₂⟩ =
      (⟨x, hx₂⟩, orthSphereMap (chartRot M c₁ c₂ x.1) v) := by
  have hmk : utMk M c₁ hc₁ x hx₁ v = utMk M c₂ hc₂ x hx₂ (orthSphereMap (chartRot M c₁ c₂ x.1) v) := by
    apply Quotient.sound
    exact ⟨rfl, rfl⟩
  have hsub : (⟨utMk M c₁ hc₁ x hx₁ v, hx₂⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c₂.source }) =
      ⟨utMk M c₂ hc₂ x hx₂ (orthSphereMap (chartRot M c₁ c₂ x.1) v), hx₂⟩ :=
    Subtype.ext hmk
  rw [hsub, utChartEquiv_utMk_self]

lemma utChartEquiv_transition (c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d)
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    (z : UnitTangent M) (hz₁ : (utProj M z).1 ∈ c₁.source) (hz₂ : (utProj M z).1 ∈ c₂.source) :
    (utChartEquiv M c₂ hc₂ ⟨z, hz₂⟩).2 =
      orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2 := by
  have hz_eq : z = utMk M c₁ hc₁ (utProj M z) hz₁ (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2 := by
    have h := (utChartEquiv M c₁ hc₁).left_inv ⟨z, hz₁⟩
    exact (congrArg Subtype.val h).symm
  have hsub : (⟨z, hz₂⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c₂.source }) =
      ⟨utMk M c₁ hc₁ (utProj M z) hz₁ (utChartEquiv M c₁ hc₁ ⟨z, hz₁⟩).2, hz₂⟩ :=
    Subtype.ext hz_eq
  rw [hsub, utChartEquiv_utMk_change_chart]

lemma utChartFwd_utChartInv (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (hy : y ∈ c.target) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utChartFwd M c hc (utChartInv M c hc y hy v) (utChartInv_mem_domain M c hc y hy v) = (y, v) := by
  unfold utChartFwd utChartInv
  rw [utChartEquiv_utMk_self]
  exact Prod.ext (c.right_inv y hy) rfl

lemma utMk_congr (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {x₁ x₂ : MReg M} (hx₁ : x₁.1 ∈ c.source) (hx₂ : x₂.1 ∈ c.source)
    (v : Metric.sphere (0 : EuclideanVec d) 1) (hx : x₁ = x₂) :
    utMk M c hc x₁ hx₁ v = utMk M c hc x₂ hx₂ v := by
  subst hx; rfl

lemma utChartInv_utChartFwd (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (z : UnitTangent M) (hz : (utProj M z).1 ∈ c.source) :
    utChartInv M c hc (utChartFwd M c hc z hz).1 (c.mapsTo hz) (utChartFwd M c hc z hz).2 = z := by
  unfold utChartInv utChartFwd
  have hpt : (⟨c.invFun (c.toFun (utProj M z).1),
      Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (c.mapsTo hz))⟩ : MReg M) = utProj M z :=
    Subtype.ext (c.left_inv (utProj M z).1 hz)
  have hleft := congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hz⟩)
  exact (utMk_congr M c hc _ hz _ hpt).trans hleft

/-- Continuity of `utProj M : UnitTangent M → MReg M`. -/
lemma continuous_utProj : Continuous (utProj M) := by
  rw [continuous_iSup_dom]
  intro c
  rw [continuous_coinduced_dom]
  exact continuous_subtypeVal.comp continuous_fst

/-- `utChartDomain M c` is open in `UnitTangent M`. -/
lemma isOpen_utChartDomain (c : FlatChart M.core.Carrier M.core.Sigma d) :
    IsOpen (utChartDomain M c) :=
  (c.isOpen_source.preimage continuous_subtypeVal).preimage (continuous_utProj M)

/-- The chart embedding `(c.source ∩ M°) × S^{d-1} → UnitTangent M` is continuous. -/
lemma continuous_utMk_chart (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Continuous (fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
      utMk M c hc xv.1.1 xv.1.2 xv.2) := by
  have hle : TopologicalSpace.coinduced
      (fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        utMk M c hc xv.1.1 xv.1.2 xv.2) inferInstance ≤
      instTopologicalSpaceUnitTangent M :=
    le_iSup (fun c' : { c' : FlatChart M.core.Carrier M.core.Sigma d // c' ∈ M.charts } =>
      TopologicalSpace.coinduced
        (fun xv : { x : MReg M // x.1 ∈ c'.1.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
          utMk M c'.1 c'.2 xv.1.1 xv.1.2 xv.2) inferInstance) ⟨c, hc⟩
  exact continuous_iff_coinduced_le.mpr hle

/-- Openness of the image of an open subset of `c.source × S^{d-1}` in `UnitTangent M`. -/
lemma isOpen_image_utMk (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {U : Set ({ x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1)}
    (hU : IsOpen U) :
    IsOpen ((fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
      utMk M c hc xv.1.1 xv.1.2 xv.2) '' U) := by
  rw [isOpen_iSup_iff]
  rintro ⟨c', hc'⟩
  rw [isOpen_coinduced]
  -- Preimage in `c'` is `{ (x, v) | x ∈ c.source ∧ (x, R_{c', c}(x) v) ∈ U }`
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨⟨x, hx'⟩, v⟩ hmem
  rcases hmem with ⟨⟨⟨x₁, hx₁⟩, v₁⟩, hUmem, heq⟩
  have hxeq : x₁ = x := congrArg (utProj M) heq
  cases hxeq
  have hv_eq : v₁ = orthSphereMap (chartRot M c' c x.1) v := by
    have hsub : (⟨utMk M c hc x hx₁ v₁, hx₁⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) =
        ⟨utMk M c' hc' x hx' v, hx₁⟩ := Subtype.ext heq
    have h := congrArg (fun z => (utChartEquiv M c hc z).2) hsub
    rw [utChartEquiv_utMk_self, utChartEquiv_utMk_change_chart M c' c hc' hc] at h
    exact h
  obtain ⟨r, hr, hball_sub, hrot_const⟩ := chartRot_locally_const M hc' hc ⟨hx', hx₁⟩
  set R : OrthGroup (EuclideanVec d) := chartRot M c' c x.1
  set V_base : Set ({ y : MReg M // y.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1) :=
    { p | p.1.1.1 ∈ Metric.ball x.1 r }
  have hV_open : IsOpen V_base :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))
  have hcont_map : ContinuousOn
      (fun p : { y : MReg M // y.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        (p.1.1.1, orthSphereMap R p.2))
      V_base :=
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
      ((haar_continuous_orthSphereMap R).comp continuous_snd) |>.continuousOn
  have h1_ind : Topology.IsInducing (Subtype.val : MReg M → M.core.Carrier) := ⟨rfl⟩
  have h2_ind : Topology.IsInducing (Subtype.val : { y : MReg M // y.1 ∈ c.source } → MReg M) := ⟨rfl⟩
  have hind : Topology.IsInducing
      (Prod.map ((Subtype.val : MReg M → M.core.Carrier) ∘ (Subtype.val : { y : MReg M // y.1 ∈ c.source } → MReg M))
        (id : Metric.sphere (0 : EuclideanVec d) 1 → Metric.sphere (0 : EuclideanVec d) 1)) :=
    (h1_ind.comp h2_ind).prodMap Topology.IsInducing.id
  rw [hind.isOpen_iff] at hU
  rcases hU with ⟨W, hW_open, hW_eq⟩
  set N : Set ({ y : MReg M // y.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1) :=
    V_base ∩ (fun p => (p.1.1.1, orthSphereMap R p.2)) ⁻¹' W
  refine ⟨N, ?_, ?_, ?_⟩
  · rintro ⟨⟨y, hy'⟩, w⟩ ⟨hyball, hyW⟩
    have hyb : y.1 ∈ Metric.ball x.1 r := hyball
    have hyc : y.1 ∈ c.source := (hball_sub hyb).2
    have hrot : chartRot M c' c y.1 = R := hrot_const y.1 hyb
    have hmemU : (⟨y, hyc⟩, orthSphereMap R w) ∈ U := by
      rw [← hW_eq]; exact hyW
    refine ⟨(⟨y, hyc⟩, orthSphereMap R w), hmemU, ?_⟩
    apply Quotient.sound
    refine ⟨rfl, ?_⟩
    have hmul := chartRot_mul M hc' hc hc' hy' hyc hy'
    rw [chartRot_self M hc' hy', hrot] at hmul
    apply Subtype.ext
    change w.1 = orthApply (chartRot M c c' y.1) (orthApply R w.1)
    change w.1 = orthApply (chartRot M c c' y.1 * R) w.1
    rw [hmul]; simp
  · exact hcont_map.isOpen_inter_preimage hV_open hW_open
  · refine ⟨(Metric.mem_ball_self hr : x.1 ∈ Metric.ball x.1 r), ?_⟩
    change (x.1, orthSphereMap R v) ∈ W
    rw [← hv_eq]
    have : (⟨x, hx₁⟩, v₁) ∈ Prod.map ((Subtype.val : MReg M → M.core.Carrier) ∘
        (Subtype.val : { y : MReg M // y.1 ∈ c.source } → MReg M))
        (id : Metric.sphere (0 : EuclideanVec d) 1 → Metric.sphere (0 : EuclideanVec d) 1) ⁻¹' W := by
      rw [hW_eq]; exact hUmem
    exact this

/-- Homeomorphism between `utChartDomain M c` and `c.target × S^{d-1}`! -/
noncomputable def utChartHomeomorph (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    utChartDomain M c ≃ₜ { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 where
  toFun z := (⟨c.toFun (utProj M z.1).1, c.mapsTo z.2⟩, (utChartEquiv M c hc z).2)
  invFun p := ⟨utChartInv M c hc p.1.1 p.1.2 p.2, utChartInv_mem_domain M c hc p.1.1 p.1.2 p.2⟩
  left_inv z := Subtype.ext (utChartInv_utChartFwd M c hc z.1 z.2)
  right_inv p := by
    refine Prod.ext (Subtype.ext (c.right_inv p.1.1 p.1.2)) ?_
    change (utChartEquiv M c hc ⟨utMk M c hc
      ⟨c.invFun p.1.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo p.1.2)⟩
      (c.invMapsTo p.1.2) p.2, c.invMapsTo p.1.2⟩).2 = p.2
    rw [utChartEquiv_utMk_self]
  continuous_invFun := by
    apply Continuous.subtype_mk
    let g : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 →
        { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 :=
      fun p => (⟨⟨c.invFun p.1.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo p.1.2)⟩,
        c.invMapsTo p.1.2⟩, p.2)
    have hg : Continuous g := by
      refine Continuous.prodMk ?_ continuous_snd
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact c.continuousOn_invFun.comp_continuous (continuous_subtypeVal.comp continuous_fst)
        (fun p => p.1.2)
    exact (continuous_utMk_chart M c hc).comp hg
  continuous_toFun := by
    rw [continuous_def]
    intro V hV
    -- Rewrite preimage as image under `invFun` inside `utChartDomain M c`
    let g : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 →
        { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 :=
      fun p => (⟨c.toFun p.1.1.1, c.mapsTo p.1.2⟩, p.2)
    have hg : Continuous g := by
      refine Continuous.prodMk ?_ continuous_snd
      refine Continuous.subtype_mk ?_ _
      exact c.continuousOn_toFun.comp_continuous
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))
        (fun p => p.1.2)
    have hU_open : IsOpen (g ⁻¹' V) := hV.preimage hg
    have himg_open : IsOpen ((fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        utMk M c hc xv.1.1 xv.1.2 xv.2) '' (g ⁻¹' V)) :=
      isOpen_image_utMk M c hc hU_open
    have hpre_eq :
        (fun z : utChartDomain M c =>
          (⟨c.toFun (utProj M z.1).1, c.mapsTo z.2⟩, (utChartEquiv M c hc z).2)) ⁻¹' V =
        Subtype.val ⁻¹' ((fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
          utMk M c hc xv.1.1 xv.1.2 xv.2) '' (g ⁻¹' V)) := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hmem
        refine ⟨(⟨utProj M z, hz⟩, (utChartEquiv M c hc ⟨z, hz⟩).2), hmem, ?_⟩
        exact congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hz⟩)
      · rintro ⟨⟨⟨x, hx⟩, v⟩, hmem, heq⟩
        obtain rfl : z = utMk M c hc x hx v := heq.symm
        change (⟨c.toFun x.1, c.mapsTo hx⟩, (utChartEquiv M c hc ⟨utMk M c hc x hx v, hx⟩).2) ∈ V
        rw [utChartEquiv_utMk_self]
        exact hmem
    rw [hpre_eq]
    exact himg_open.preimage continuous_subtypeVal

/-- Exact measure-scaling equivalence on a chart `c ∈ M.charts` from `hν_chart`. -/
lemma chart_measure_comap {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) :
    Measure.map (fun z : utChartDomain M c =>
      (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2))
      (Measure.comap Subtype.val ν) =
    (M.core.vol Set.univ)⁻¹ • ((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
    fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
  have hfwd_cont : Continuous fwd :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd |>.comp
      (utChartHomeomorph M c hc).continuous
  ext A hA
  rw [Measure.map_apply hfwd_cont.measurable hA,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M c).measurableSet).measurableSet_image.mpr hs)
      ν (hfwd_cont.measurable hA)]
  have hA' : MeasurableSet (A ∩ (c.target ×ˢ Set.univ)) :=
    hA.inter (c.isOpen_target.measurableSet.prod MeasurableSet.univ)
  have himg : Subtype.val '' (fwd ⁻¹' A) =
      { z | ∃ (hz : (utProj M z).1 ∈ c.source),
          (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A ∩ (c.target ×ˢ Set.univ) } := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, and_true, Subtype.exists]
    constructor
    · rintro ⟨w, hw, hmem, rfl⟩
      exact ⟨hw, hmem, c.mapsTo hw⟩
    · rintro ⟨hz, hmem, _⟩
      exact ⟨z, hz, hmem, rfl⟩
  rw [himg, hν_chart c hc _ hA' Set.inter_subset_right, smul_apply, smul_eq_mul]
  congr 1
  rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict,
    Measure.restrict_apply hA, Measure.restrict_univ]

/-- `lintegral` change-of-variables over a flat chart `c ∈ M.charts`. -/
lemma lintegral_chart_domain {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in utChartDomain M c,
      (if hz : (utProj M z).1 ∈ c.source then F (utChartFwd M c hc z hz) else 0) ∂ν =
    (M.core.vol Set.univ)⁻¹ *
      ∫⁻ p, F p ∂((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
    fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
  have hfwd_cont : Continuous fwd :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd |>.comp
      (utChartHomeomorph M c hc).continuous
  have hmap := chart_measure_comap M hν_chart c hc
  have hlhs :
      ∫⁻ z in utChartDomain M c,
        (if hz : (utProj M z).1 ∈ c.source then F (utChartFwd M c hc z hz) else 0) ∂ν =
      ∫⁻ z : utChartDomain M c, F (fwd z) ∂(Measure.comap Subtype.val ν) := by
    rw [← lintegral_subtype_comap (isOpen_utChartDomain M c).measurableSet]
    refine lintegral_congr fun z => ?_
    rcases z with ⟨z, hz⟩
    have hz' : (utProj M z).1 ∈ c.source := hz
    simp only [hz', ↓reduceDIte, fwd, utChartFwd]
    rfl
  rw [hlhs, ← lintegral_map hF hfwd_cont.measurable, hmap, lintegral_smul_measure]
  rfl

/-- Bochner `integral` change-of-variables over a flat chart `c ∈ M.charts`. -/
lemma integral_chart_domain {ν : Measure (UnitTangent M)}
    (_hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitTangent M → E)
    (hg_supp : ∀ z, (utProj M z).1 ∉ c.source → g z = 0) :
    ∫ z, g z ∂ν =
      (M.core.vol Set.univ).toReal⁻¹ •
        ∫ p, (if hy : p.1 ∈ c.target then g (utChartInv M c hc p.1 hy p.2) else 0)
          ∂((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
    fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
  have hfwd_cont : Continuous fwd :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd |>.comp
      (utChartHomeomorph M c hc).continuous
  let F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → E :=
    fun p => if hy : p.1 ∈ c.target then g (utChartInv M c hc p.1 hy p.2) else 0
  have hcomp : ∀ z : utChartDomain M c, F (fwd z) = g z.1 := by
    intro z
    simp only [F, fwd, c.mapsTo z.2, ↓reduceDIte]
    exact congrArg g (utChartInv_utChartFwd M c hc z.1 z.2)
  have hdom : ∫ z, g z ∂ν = ∫ z in utChartDomain M c, g z ∂ν := by
    rw [← integral_indicator (isOpen_utChartDomain M c).measurableSet]
    congr 1; ext z
    by_cases hz : (utProj M z).1 ∈ c.source
    · exact (Set.indicator_of_mem (s := utChartDomain M c) hz g).symm
    · rw [Set.indicator_of_notMem (s := utChartDomain M c) hz, hg_supp z hz]
  rw [hdom]
  rw [← integral_subtype_comap (isOpen_utChartDomain M c).measurableSet g]
  have hfwd_emb : MeasurableEmbedding fwd := by
    let hhomeo := utChartHomeomorph M c hc
    have hsub_emb : MeasurableEmbedding
        (fun p : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 =>
          (p.1.1, p.2)) :=
      (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).prodMap MeasurableEmbedding.id
    have heq : fwd = (fun p : { y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1 =>
        (p.1.1, p.2)) ∘ hhomeo := funext fun ⟨z, hz⟩ => rfl
    rw [heq]
    exact hsub_emb.comp hhomeo.measurableEmbedding
  have heq_int : ∫ z : utChartDomain M c, g z.1 ∂(Measure.comap Subtype.val ν) =
      ∫ p, F p ∂(Measure.map fwd (Measure.comap Subtype.val ν)) := by
    rw [hfwd_emb.integral_map F]
    congr 1; ext z; exact (hcomp z).symm
  rw [heq_int, chart_measure_comap M hν_chart c hc, integral_smul_measure]
  congr 1
  exact ENNReal.toReal_inv (M.core.vol Set.univ)

/-- Every nonempty open subset of `S^{d-1}` (`d ≥ 1`) has strictly positive `sphereProbMeasure d`. -/
lemma sphereProbMeasure_open_pos {d : ℕ} [NeZero d]
    {U : Set (Metric.sphere (0 : EuclideanVec d) 1)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < sphereProbMeasure d U := by
  by_contra h
  have h0 : sphereProbMeasure d U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  obtain ⟨v₀, hv₀⟩ := hne
  have hcover : (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) ⊆
      ⋃ g : OrthGroup (EuclideanVec d), orthSphereMap g ⁻¹' U := by
    intro v _
    obtain ⟨g, -, hg⟩ := orthGroup_actsTransitivelyOnSphere v v₀
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    change orthSphereMap g v ∈ U
    have : orthSphereMap g v = v₀ := Subtype.ext hg
    rw [this]; exact hv₀
  have hopen : ∀ g : OrthGroup (EuclideanVec d), IsOpen (orthSphereMap g ⁻¹' U) :=
    fun g => hU.preimage (haar_continuous_orthSphereMap g)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  have h1 : sphereProbMeasure d Set.univ ≤
      ∑ g ∈ s, sphereProbMeasure d (orthSphereMap g ⁻¹' U) :=
    (measure_mono hs).trans (measure_biUnion_finset_le _ _)
  have hterm : ∀ g ∈ s, sphereProbMeasure d (orthSphereMap g ⁻¹' U) = 0 := fun g _ => by
    rw [(haar_measurePreserving_orthSphereMap g).measure_preimage hU.measurableSet.nullMeasurableSet, h0]
  rw [Finset.sum_eq_zero hterm, measure_univ] at h1
  exact one_ne_zero (le_antisymm h1 zero_le)

/-- Every nonempty open subset of `UnitTangent M` has strictly positive `ν`-measure. -/
lemma liouville_open_pos {ν : Measure (UnitTangent M)} (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {U : Set (UnitTangent M)} (hU : IsOpen U) (hUne : U.Nonempty) :
    0 < ν U := by
  have : NeZero d := neZero_of_two_le hd
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨c, hc, hzc⟩ := M.oriented_atlas.1 (utProj M z₀).1 (utProj M z₀).2
  set W : Set (utChartDomain M c) := Subtype.val ⁻¹' U
  have hW_open : IsOpen W := hU.preimage continuous_subtypeVal
  set V : Set ({ y : EuclideanVec d // y ∈ c.target } × Metric.sphere (0 : EuclideanVec d) 1) :=
    (utChartHomeomorph M c hc).symm ⁻¹' W
  have hV_open : IsOpen V := hW_open.preimage (utChartHomeomorph M c hc).symm.continuous
  set p₀ := utChartHomeomorph M c hc ⟨z₀, hzc⟩
  have hp₀ : p₀ ∈ V := by
    change (utChartHomeomorph M c hc).symm (utChartHomeomorph M c hc ⟨z₀, hzc⟩) ∈ W
    rw [(utChartHomeomorph M c hc).symm_apply_apply]
    exact hz₀
  rw [isOpen_prod_iff] at hV_open
  obtain ⟨V₁, V₂, hV₁, hV₂, hp₁, hp₂, hprod⟩ := hV_open p₀.1 p₀.2 hp₀
  set U₁ : Set (EuclideanVec d) := Subtype.val '' V₁
  have hU₁_open : IsOpen U₁ := c.isOpen_target.isOpenMap_subtypeVal V₁ hV₁
  have hU₁_sub : U₁ ⊆ c.target := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hU₁_ne : U₁.Nonempty := ⟨p₀.1.1, p₀.1, hp₁, rfl⟩
  have hA_sub : U₁ ×ˢ V₂ ⊆ c.target ×ˢ Set.univ := Set.prod_mono hU₁_sub (Set.subset_univ _)
  have hA_meas : MeasurableSet (U₁ ×ˢ V₂) := hU₁_open.measurableSet.prod hV₂.measurableSet
  have hU_ge : { z | ∃ (hz : (utProj M z).1 ∈ c.source),
      (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ U₁ ×ˢ V₂ } ⊆ U := by
    rintro z ⟨hz, hy, hv⟩
    rcases hy with ⟨y', hy', hy'eq⟩
    have hp_mem : (y', (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ V := hprod ⟨hy', hv⟩
    have hzeq : (⟨z, hz⟩ : utChartDomain M c) =
        (utChartHomeomorph M c hc).symm (y', (utChartEquiv M c hc ⟨z, hz⟩).2) := by
      have h1 : utChartHomeomorph M c hc ⟨z, hz⟩ = (y', (utChartEquiv M c hc ⟨z, hz⟩).2) :=
        Prod.ext (Subtype.ext (by exact hy'eq.symm)) rfl
      rw [← h1, (utChartHomeomorph M c hc).symm_apply_apply]
    have : (⟨z, hz⟩ : utChartDomain M c) ∈ W := hzeq ▸ hp_mem
    exact this
  have hpos_vol : 0 < volume U₁ := hU₁_open.measure_pos volume hU₁_ne
  have hpos_sph : 0 < sphereProbMeasure d V₂ := sphereProbMeasure_open_pos hV₂ ⟨p₀.2, hp₂⟩
  have hpos_prod : 0 < (volume.prod (sphereProbMeasure d)) (U₁ ×ˢ V₂) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hpos_vol.ne' hpos_sph.ne'
  have hinv_pos : 0 < (M.core.vol Set.univ)⁻¹ :=
    ENNReal.inv_pos.mpr (vol_univ_ne_top M hne)
  calc 0 < (M.core.vol Set.univ)⁻¹ * (volume.prod (sphereProbMeasure d)) (U₁ ×ˢ V₂) :=
        ENNReal.mul_pos hinv_pos.ne' hpos_prod.ne'
    _ = ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
          (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ U₁ ×ˢ V₂ } :=
        (hν_chart c hc (U₁ ×ˢ V₂) hA_meas hA_sub).symm
    _ ≤ ν U := measure_mono hU_ge

/-- A continuous function on `UnitTangent M` that vanishes `ν`-a.e. vanishes everywhere. -/
lemma eq_zero_of_continuous_of_ae_zero {ν : Measure (UnitTangent M)} (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {E : Type*} [NormedAddCommGroup E] {u : UnitTangent M → E}
    (hu_cont : Continuous u) (hu_ae : u =ᵐ[ν] 0) (z : UnitTangent M) : u z = 0 := by
  by_contra hne0
  have hopen : IsOpen { w : UnitTangent M | u w ≠ 0 } :=
    isOpen_ne.preimage hu_cont
  have hpos := liouville_open_pos M hne hν_chart hopen ⟨z, hne0⟩
  have hzero : ν { w : UnitTangent M | u w ≠ 0 } = 0 :=
    ae_iff.mp hu_ae
  exact hpos.ne' hzero

end UnitTangentCharts

/-! ## Section 3: Countable Cover, Frame Partition, and Smooth Partitions of Unity -/

section PartitionsOfUnity

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Chart expression of a real function `φ : MReg M → ℝ` in chart `c`. -/
noncomputable def chartRepReal (c : FlatChart M.core.Carrier M.core.Sigma d)
    (φ : MReg M → ℝ) (y : EuclideanVec d) : ℝ :=
  if hy : y ∈ c.target then
    φ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
  else 0

/-- Smooth bump function on `M°` supported in `c.invFun '' ball y r` and equal to `1` on
    `c.invFun '' closedBall y (r / 2)`. -/
noncomputable def chartBumpOnM (c : FlatChart M.core.Carrier M.core.Sigma d)
    (y : EuclideanVec d) (r : ℝ) (hr : 0 < r) (x : MReg M) : ℝ :=
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  if x.1 ∈ c.source then b (c.toFun x.1) else 0

lemma chartBumpOnM_bounds (c : FlatChart M.core.Carrier M.core.Sigma d)
    (y : EuclideanVec d) (r : ℝ) (hr : 0 < r) (x : MReg M) :
    0 ≤ chartBumpOnM M c y r hr x ∧ chartBumpOnM M c y r hr x ≤ 1 := by
  unfold chartBumpOnM
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change 0 ≤ (if x.1 ∈ c.source then b (c.toFun x.1) else 0) ∧
    (if x.1 ∈ c.source then b (c.toFun x.1) else 0) ≤ 1
  split_ifs
  · exact ⟨b.nonneg, b.le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma chartBumpOnM_eq_one_of_mem (c : FlatChart M.core.Carrier M.core.Sigma d)
    (y : EuclideanVec d) (r : ℝ) (hr : 0 < r)
    (hcb : Metric.closedBall y r ⊆ c.target)
    {x : MReg M} (hx : x.1 ∈ c.invFun '' Metric.ball y (r / 2)) :
    chartBumpOnM M c y r hr x = 1 := by
  rcases hx with ⟨w, hw, hwx⟩
  have hwt : w ∈ c.target :=
    hcb (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self hr.le)) hw)
  have hxs : x.1 ∈ c.source := hwx ▸ c.invMapsTo hwt
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change (if x.1 ∈ c.source then b (c.toFun x.1) else 0) = 1
  simp only [hxs, ↓reduceIte]
  have hto : c.toFun x.1 = w := by rw [← hwx, c.right_inv w hwt]
  rw [hto]
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)

lemma chartBumpOnM_eq_zero_of_notMem (c : FlatChart M.core.Carrier M.core.Sigma d)
    (y : EuclideanVec d) (r : ℝ) (hr : 0 < r)
    (_hcb : Metric.closedBall y r ⊆ c.target)
    {x : MReg M} (hx : x.1 ∉ c.invFun '' Metric.ball y r) :
    chartBumpOnM M c y r hr x = 0 := by
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  change (if x.1 ∈ c.source then b (c.toFun x.1) else 0) = 0
  split_ifs with hxs
  · apply b.zero_of_le_dist
    by_contra hlt
    push Not at hlt
    have hmem : c.toFun x.1 ∈ Metric.ball y r := hlt
    exact hx ⟨c.toFun x.1, hmem, c.left_inv x.1 hxs⟩
  · rfl

lemma isSmoothCompactOnM_chartBumpOnM (hne : FlatBounds M)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (y : EuclideanVec d) (r : ℝ) (hr : 0 < r)
    (hcb : Metric.closedBall y r ⊆ c.target) :
    IsSmoothCompactOnM M (chartBumpOnM M c y r hr) := by
  set K₀ : Set M.core.Carrier := c.invFun '' Metric.closedBall y r
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_closedBall y r).image_of_continuousOn (c.continuousOn_invFun.mono hcb)
  have hK₀_sub : K₀ ⊆ c.source := by
    rintro _ ⟨w, hw, rfl⟩; exact c.invMapsTo (hcb hw)
  have hK₀_ne : K₀.Nonempty := ⟨c.invFun y, y, Metric.mem_closedBall_self hr.le, rfl⟩
  constructor
  · -- Support away from `Σ`
    obtain ⟨x₀, hx₀, hx₀_min⟩ := hK₀_compact.exists_isMinOn hK₀_ne
      (continuous_regularScale_pt M.core.Sigma).continuousOn
    have hx₀_reg : x₀ ∉ M.core.Sigma := Set.disjoint_left.mp c.disjoint_sigma (hK₀_sub hx₀)
    have hδ_pos : 0 < distToSigma M ⟨x₀, hx₀_reg⟩ := distToSigma_pos M hne ⟨x₀, hx₀_reg⟩
    refine ⟨distToSigma M ⟨x₀, hx₀_reg⟩, hδ_pos, fun x hx => ?_⟩
    apply chartBumpOnM_eq_zero_of_notMem M c y r hr hcb
    intro hxmem
    have hxK : x.1 ∈ K₀ := by
      rcases hxmem with ⟨w, hw, hwx⟩
      exact ⟨w, Metric.ball_subset_closedBall hw, hwx⟩
    have hle : distToSigma M ⟨x₀, hx₀_reg⟩ ≤ distToSigma M x := hx₀_min hxK
    linarith
  · -- Smooth in every chart `c' ∈ M.charts`
    intro c' hc'
    refine ContDiffOn.of_le ?_ le_rfl
    intro w hw
    let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    set x' : M.core.Carrier := c'.invFun w
    have hx's' : x' ∈ c'.source := c'.invMapsTo hw
    by_cases hx's : x' ∈ c.source
    · -- Overlap case: affine transition `c.toFun (c'.invFun z) = orthApply R z + t`
      obtain ⟨ρ, R, t, hρ, _, hball_sub, haff⟩ := M.oriented_atlas.2 c' hc' c hc x' ⟨hx's', hx's⟩
      -- Find `η > 0` such that `ball w η ⊆ c'.target` and `c'.invFun '' ball w η ⊆ ball x' ρ`
      have hopen_pre : IsOpen (c'.target ∩ c'.invFun ⁻¹' Metric.ball x' ρ) :=
        c'.continuousOn_invFun.isOpen_inter_preimage c'.isOpen_target Metric.isOpen_ball
      have hw_mem : w ∈ c'.target ∩ c'.invFun ⁻¹' Metric.ball x' ρ :=
        ⟨hw, Metric.mem_ball_self hρ⟩
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hopen_pre w hw_mem
      have hev : (fun z : EuclideanVec d =>
            if hz : z ∈ c'.target then
              chartBumpOnM M c y r hr ⟨c'.invFun z, Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hz)⟩
            else 0) =ᶠ[𝓝 w] (fun z => b (orthApply R z + t)) := by
        filter_upwards [Metric.ball_mem_nhds w hη] with z hz
        have hzt : z ∈ c'.target := (hη_sub hz).1
        have hzb : c'.invFun z ∈ Metric.ball x' ρ := (hη_sub hz).2
        have hzs : c'.invFun z ∈ c.source := (hball_sub hzb).2
        simp only [hzt, ↓reduceDIte, chartBumpOnM, hzs, ↓reduceIte]
        have htr := haff (c'.invFun z) hzb
        rw [c'.right_inv z hzt] at htr
        rw [htr]
      have hcd_aff : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanVec d => b (orthApply R z + t)) :=
        b.contDiff.comp ((R.1.val.contDiff).add contDiff_const)
      exact (hcd_aff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
    · -- Outside `c.source`, hence outside closed compact `K₀`, so locally zero
      have hx'_notK : x' ∉ K₀ := fun h => hx's (hK₀_sub h)
      have hopen_pre : IsOpen (c'.target ∩ c'.invFun ⁻¹' K₀ᶜ) :=
        c'.continuousOn_invFun.isOpen_inter_preimage c'.isOpen_target hK₀_compact.isClosed.isOpen_compl
      have hw_mem : w ∈ c'.target ∩ c'.invFun ⁻¹' K₀ᶜ := ⟨hw, hx'_notK⟩
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hopen_pre w hw_mem
      have hev : (fun z : EuclideanVec d =>
            if hz : z ∈ c'.target then
              chartBumpOnM M c y r hr ⟨c'.invFun z, Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hz)⟩
            else 0) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds w hη] with z hz
        have hzt : z ∈ c'.target := (hη_sub hz).1
        have hz_notK : c'.invFun z ∉ K₀ := (hη_sub hz).2
        simp only [hzt, ↓reduceDIte]
        apply chartBumpOnM_eq_zero_of_notMem M c y r hr hcb
        intro hmem
        rcases hmem with ⟨u, hu, hu_eq⟩
        exact hz_notK ⟨u, Metric.ball_subset_closedBall hu, hu_eq⟩
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

lemma isSmoothCompactOnM_mul_smooth (φ ψ : MReg M → ℝ)
    (hφ : IsSmoothCompactOnM M φ)
    (hψ : ∀ c ∈ M.charts, ContDiffOn ℝ (⊤ : ℕ∞) (chartRepReal M c ψ) c.target) :
    IsSmoothCompactOnM M (fun x => φ x * ψ x) := by
  refine ⟨?_, ?_⟩
  · rcases hφ.1 with ⟨δ, hδ, hsupp⟩
    exact ⟨δ, hδ, fun x hx => by dsimp only; rw [hsupp x hx, zero_mul]⟩
  · intro c hc
    have h1 := hφ.2 c hc
    have h2 := hψ c hc
    refine (h1.mul h2).congr fun y hy => ?_
    simp [chartRepReal, hy]

/-- Partition-of-unity telescoping identity: `1 - ∑_{i < n} b_i ∏_{j < i} (1 - b_j) = ∏_{i < n} (1 - b_i)`. -/
private lemma one_sub_sum_prod_partition (n : ℕ) (b : ℕ → ℝ) :
    1 - ∑ i ∈ Finset.range n, b i * ∏ j ∈ Finset.range i, (1 - b j) =
      ∏ i ∈ Finset.range n, (1 - b i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    linarith

/-- Every compact subset of `M°` admits a finite smooth partition of unity subordinate to
    small flat balls inside `M.charts`. -/
theorem exists_finite_smooth_partition_of_unity (hne : FlatBounds M)
    (K : Set M.core.Carrier) (hK_compact : IsCompact K) (hK_reg : K ⊆ M.core.Sigmaᶜ) :
    ∃ (N : ℕ) (c : Fin N → FlatChart M.core.Carrier M.core.Sigma d)
      (hc : ∀ i, c i ∈ M.charts)
      (y : Fin N → EuclideanVec d) (r : Fin N → ℝ)
      (hr : ∀ i, 0 < r i)
      (hball : ∀ i, Metric.closedBall (y i) (r i) ⊆ (c i).target)
      (χ : Fin N → MReg M → ℝ),
      (∀ i, IsSmoothCompactOnM M (χ i)) ∧
      (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      (∀ i (x : MReg M), x.1 ∉ (c i).invFun '' Metric.ball (y i) (r i) → χ i x = 0) ∧
      (∀ x : MReg M, x.1 ∈ K → ∑ i : Fin N, χ i x = 1) := by
  have hpt : ∀ x ∈ K, ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (_ : c ∈ M.charts)
      (_ : x ∈ c.source) (r : ℝ), 0 < r ∧ Metric.closedBall (c.toFun x) r ⊆ c.target := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x (hK_reg hx)
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp c.isOpen_target (c.toFun x) (c.mapsTo hxc)
    refine ⟨c, hc, hxc, R / 2, half_pos hR, ?_⟩
    exact (Metric.closedBall_subset_ball (half_lt_self hR)).trans hsub
  let getC : K → FlatChart M.core.Carrier M.core.Sigma d := fun x => Classical.choose (hpt x.1 x.2)
  have getC_mem : ∀ x : K, getC x ∈ M.charts := fun x =>
    Classical.choose (Classical.choose_spec (hpt x.1 x.2))
  have getC_src : ∀ x : K, x.1 ∈ (getC x).source := fun x =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hpt x.1 x.2)))
  let getR : K → ℝ := fun x =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpt x.1 x.2))))
  have getR_pos : ∀ x : K, 0 < getR x := fun x =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpt x.1 x.2))))).1
  have getR_cb : ∀ x : K, Metric.closedBall ((getC x).toFun x.1) (getR x) ⊆ (getC x).target := fun x =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpt x.1 x.2))))).2
  let U : K → Set M.core.Carrier := fun x =>
    (getC x).invFun '' Metric.ball ((getC x).toFun x.1) (getR x / 2)
  have hU_open : ∀ x : K, IsOpen (U x) := fun x =>
    (getC x).isOpen_inv_image Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self (getR_pos x).le))).trans (getR_cb x))
  have hK_cov : K ⊆ ⋃ x : K, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact ⟨(getC ⟨x, hx⟩).toFun x, Metric.mem_ball_self (half_pos (getR_pos ⟨x, hx⟩)),
      (getC ⟨x, hx⟩).left_inv x (getC_src ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover U hU_open hK_cov
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let c : Fin s.card → FlatChart M.core.Carrier M.core.Sigma d := fun i => getC (e i).1
  let hc : ∀ i, c i ∈ M.charts := fun i => getC_mem (e i).1
  let y : Fin s.card → EuclideanVec d := fun i => (getC (e i).1).toFun (e i).1.1
  let r : Fin s.card → ℝ := fun i => getR (e i).1
  let hr : ∀ i, 0 < r i := fun i => getR_pos (e i).1
  let hball : ∀ i, Metric.closedBall (y i) (r i) ⊆ (c i).target := fun i => getR_cb (e i).1
  let b : Fin s.card → MReg M → ℝ := fun i => chartBumpOnM M (c i) (y i) (r i) (hr i)
  let χ : Fin s.card → MReg M → ℝ := fun i x =>
    b i x * ∏ j : Fin s.card with j.1 < i.1, (1 - b j x)
  have hb_smooth : ∀ i, IsSmoothCompactOnM M (b i) := fun i =>
    isSmoothCompactOnM_chartBumpOnM M hne (c i) (hc i) (y i) (r i) (hr i) (hball i)
  have hb_bounds : ∀ i x, 0 ≤ b i x ∧ b i x ≤ 1 := fun i x =>
    chartBumpOnM_bounds M (c i) (y i) (r i) (hr i) x
  refine ⟨s.card, c, hc, y, r, hr, hball, χ, ?_, ?_, ?_, ?_⟩
  · intro i
    apply isSmoothCompactOnM_mul_smooth M (b i)
      (fun x => ∏ j : Fin s.card with j.1 < i.1, (1 - b j x)) (hb_smooth i)
    intro c' hc'
    have hprod_cd : ∀ (t : Finset (Fin s.card)),
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w => ∏ j ∈ t, (1 - chartRepReal M c' (b j) w)) c'.target := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert a t' ha ih =>
        have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => 1 - chartRepReal M c' (b a) w) c'.target :=
          contDiffOn_const.sub ((hb_smooth a).2 c' hc')
        refine (h1.mul ih).congr fun w _ => ?_
        simp [Finset.prod_insert ha]
    refine (hprod_cd (Finset.univ.filter fun j : Fin s.card => j.1 < i.1)).congr fun w hw => ?_
    simp [chartRepReal, hw]
  · intro i x
    have hprod_ge : 0 ≤ ∏ j : Fin s.card with j.1 < i.1, (1 - b j x) :=
      Finset.prod_nonneg fun j _ => by linarith [(hb_bounds j x).2]
    have hprod_le : ∏ j : Fin s.card with j.1 < i.1, (1 - b j x) ≤ 1 := by
      have h : ∀ (t : Finset (Fin s.card)), ∏ j ∈ t, (1 - b j x) ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t' ha ih =>
          rw [Finset.prod_insert ha]
          have h1 : 0 ≤ 1 - b a x := by linarith [(hb_bounds a x).2]
          have h2 : 1 - b a x ≤ 1 := by linarith [(hb_bounds a x).1]
          calc (1 - b a x) * ∏ j ∈ t', (1 - b j x)
              ≤ (1 - b a x) * 1 := mul_le_mul_of_nonneg_left ih h1
            _ ≤ 1 := by linarith
      exact h _
    refine ⟨mul_nonneg (hb_bounds i x).1 hprod_ge, ?_⟩
    calc b i x * ∏ j : Fin s.card with j.1 < i.1, (1 - b j x)
        ≤ b i x * 1 := mul_le_mul_of_nonneg_left hprod_le (hb_bounds i x).1
      _ ≤ 1 := by linarith [(hb_bounds i x).2]
  · intro i x hx
    have h0 : b i x = 0 := chartBumpOnM_eq_zero_of_notMem M (c i) (y i) (r i) (hr i) (hball i) hx
    simp only [χ, h0, zero_mul]
  · intro x hxK
    let bNat : ℕ → ℝ := fun k => if hk : k < s.card then b ⟨k, hk⟩ x else 0
    have hsum_eq : ∑ i : Fin s.card, χ i x =
        ∑ k ∈ Finset.range s.card, bNat k * ∏ j ∈ Finset.range k, (1 - bNat j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => bNat k * ∏ j ∈ Finset.range k, (1 - bNat j)) s.card]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [χ, bNat, i.2, ↓reduceDIte]
      congr 1
      refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < i.1 := Finset.mem_range.mp hm
        exact ⟨⟨m, hmk.trans i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
      · intro j _; simp [j.2]
    rw [hsum_eq]
    have htel := one_sub_sum_prod_partition s.card bNat
    have hmemU := hs hxK
    rcases Set.mem_iUnion₂.mp hmemU with ⟨p, hp, hxp⟩
    let i : Fin s.card := e.symm ⟨p, hp⟩
    have hei : (e i).1 = p := by simp [i]
    have hxp' : x.1 ∈ (c i).invFun '' Metric.ball (y i) (r i / 2) := by
      simpa only [c, y, r, hei] using hxp
    have hbi1 : b i x = 1 :=
      chartBumpOnM_eq_one_of_mem M (c i) (y i) (r i) (hr i) (hball i) hxp'
    have hprod0 : ∏ k ∈ Finset.range s.card, (1 - bNat k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr i.2) ?_
      simp [bNat, i.2, hbi1]
    linarith

/-- Countable open cover of `M° = M \ Σ` by charts in `M.charts`. -/
lemma exists_countable_chart_cover :
    ∃ (c : ℕ → FlatChart M.core.Carrier M.core.Sigma d),
      (∀ n, c n ∈ M.charts) ∧ ∀ x : MReg M, ∃ n : ℕ, x.1 ∈ (c n).source := by
  let S : Set (Set M.core.Carrier) := { U | ∃ c ∈ M.charts, U = c.source }
  obtain ⟨T, hTcount, hTS, hTeq⟩ := TopologicalSpace.isOpen_sUnion_countable S (by
    rintro _ ⟨c, _, rfl⟩; exact c.isOpen_source)
  have hcov : M.core.Sigmaᶜ ⊆ ⋃₀ T := by
    rw [hTeq]
    intro x hx
    obtain ⟨c, hc, hxc⟩ := M.oriented_atlas.1 x hx
    exact ⟨c.source, ⟨c, hc, rfl⟩, hxc⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := M.core.isConnected_reg.nonempty
    rcases hcov hx with ⟨U, hUT, _⟩
    exact ⟨U, hUT⟩
  obtain ⟨U_seq, hU_eq⟩ := hTcount.exists_eq_range hTne
  have hex_c : ∀ n : ℕ, ∃ c ∈ M.charts, U_seq n = c.source := by
    intro n
    have hmem : U_seq n ∈ T := hU_eq ▸ Set.mem_range_self n
    exact hTS hmem
  refine ⟨fun n => Classical.choose (hex_c n),
    fun n => (Classical.choose_spec (hex_c n)).1, fun x => ?_⟩
  rcases hcov x.2 with ⟨U, hUT, hxU⟩
  rw [hU_eq] at hUT
  rcases hUT with ⟨n, rfl⟩
  exact ⟨n, by rw [← (Classical.choose_spec (hex_c n)).2]; exact hxU⟩

/-- Canonical countable chart sequence covering `M°`. -/
noncomputable def atlasSeq : ℕ → FlatChart M.core.Carrier M.core.Sigma d :=
  Classical.choose (exists_countable_chart_cover M)

lemma atlasSeq_mem (n : ℕ) : atlasSeq M n ∈ M.charts :=
  (Classical.choose_spec (exists_countable_chart_cover M)).1 n

lemma atlasSeq_cover (x : MReg M) : ∃ n : ℕ, x.1 ∈ (atlasSeq M n).source :=
  (Classical.choose_spec (exists_countable_chart_cover M)).2 x

/-- Disjoint Borel partition index `frameIdx M x := Nat.find (atlasSeq_cover M x)`. -/
noncomputable def frameIdx (x : MReg M) : ℕ :=
  Nat.find (atlasSeq_cover M x)

/-- Canonical measurable chart at `x ∈ M°`. -/
noncomputable def frameChart (x : MReg M) : FlatChart M.core.Carrier M.core.Sigma d :=
  atlasSeq M (frameIdx M x)

lemma frameChart_mem (x : MReg M) : frameChart M x ∈ M.charts :=
  atlasSeq_mem M (frameIdx M x)

lemma mem_frameChart_source (x : MReg M) : x.1 ∈ (frameChart M x).source :=
  Nat.find_spec (atlasSeq_cover M x)

/-- The `n`-th piece of the disjoint Borel partition of `M°`. -/
def framePiece (n : ℕ) : Set (MReg M) :=
  { x : MReg M | frameIdx M x = n }

lemma measurableSet_framePiece (n : ℕ) : MeasurableSet (framePiece M n) := by
  have heq : framePiece M n =
      { x : MReg M | x.1 ∈ (atlasSeq M n).source } \
        ⋃ k < n, { x : MReg M | x.1 ∈ (atlasSeq M k).source } := by
    ext x
    simp only [framePiece, frameIdx, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      Nat.find_eq_iff, not_exists]
  rw [heq]
  refine ((atlasSeq M n).isOpen_source.preimage continuous_subtypeVal).measurableSet.diff ?_
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
    ((atlasSeq M k).isOpen_source.preimage continuous_subtypeVal).measurableSet

end PartitionsOfUnity

/-! ## Section 4: Euclidean Ball Rigidity & Oriented Global Euclidean Ball Charts -/

section GlobalBallCharts

variable {d : ℕ} {hd : 2 ≤ d}

/-- Any distance-preserving map from an open ball `B(0, r) ⊆ ℝ^d` (`r > 0`) to `ℝ^d` is an
    affine orthogonal isometry `a ↦ R a + t` (`R ∈ O(d)`). -/
theorem isometry_ball_affine (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (f : Metric.ball (0 : EuclideanVec d) r → EuclideanVec d)
    (hisom : ∀ a b : Metric.ball (0 : EuclideanVec d) r, dist (f a) (f b) = dist a.1 b.1) :
    ∃ (R : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
      ∀ a : Metric.ball (0 : EuclideanVec d) r, f a = orthApply R a.1 + t := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set z₀ : Metric.ball (0 : EuclideanVec d) r := ⟨0, Metric.mem_ball_self hr⟩
  set t : EuclideanVec d := f z₀
  let g : Metric.ball (0 : EuclideanVec d) r → EuclideanVec d := fun a => f a - t
  have hg0 : g z₀ = 0 := sub_self t
  have hg_isom : ∀ a b : Metric.ball (0 : EuclideanVec d) r, dist (g a) (g b) = dist a.1 b.1 := by
    intro a b
    dsimp only [g]
    rw [dist_sub_right]
    exact hisom a b
  have hg_norm : ∀ a : Metric.ball (0 : EuclideanVec d) r, ‖g a‖ = ‖a.1‖ := by
    intro a
    have h := hg_isom a z₀
    rw [hg0, dist_zero_right, dist_zero_right] at h
    exact h
  have hg_inner : ∀ a b : Metric.ball (0 : EuclideanVec d) r, ⟪g a, g b⟫_ℝ = ⟪a.1, b.1⟫_ℝ := by
    intro a b
    have h1 := norm_sub_sq_real (g a) (g b)
    have h2 := norm_sub_sq_real a.1 b.1
    have hd_eq : ‖g a - g b‖ = ‖a.1 - b.1‖ := by
      simpa only [dist_eq_norm] using hg_isom a b
    rw [hg_norm a, hg_norm b, hd_eq] at h1
    linarith
  have hr2 : 0 < r / 2 := half_pos hr
  have hr2_lt : r / 2 < r := half_lt_self hr
  let u : Fin d → Metric.ball (0 : EuclideanVec d) r := fun i =>
    ⟨(r / 2) • EuclideanSpace.single i (1 : ℝ), by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr2.le,
        PiLp.norm_single, norm_one, mul_one]
      exact hr2_lt⟩
  let w : Fin d → EuclideanVec d := fun i => (2 / r) • g (u i)
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hg_inner]
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsingle : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        if i = j then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [hsingle]
    have hscale : (2 / r) * ((2 / r) * ((r / 2) * (r / 2))) = 1 := by
      field_simp [hr.ne']
    split_ifs <;> nlinarith
  let b_std := EuclideanSpace.basisFun (Fin d) ℝ
  let b_w : OrthonormalBasis (Fin d) ℝ (EuclideanVec d) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hw_orth (by
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanVec d) := by
        rw [finrank_euclideanSpace_fin, Fintype.card_fin]
      exact Submodule.orthogonal_eq_bot_iff.mpr
        (hw_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard))
  let L : EuclideanVec d ≃ₗᵢ[ℝ] EuclideanVec d := b_std.equiv b_w (Equiv.refl (Fin d))
  let R : OrthGroup (EuclideanVec d) :=
    ⟨⟨L.toContinuousLinearMap, L.symm.toContinuousLinearMap,
      by ext x; simp, by ext x; simp⟩, L.norm_map⟩
  refine ⟨R, t, fun a => ?_⟩
  have hga : g a = orthApply R a.1 := by
    apply b_w.repr.injective
    ext i
    have hwi : b_w i = w i := by simp [b_w]
    rw [b_w.repr_apply_apply, b_w.repr_apply_apply, hwi]
    have h1 : ⟪w i, g a⟫_ℝ = a.1 i := by
      simp only [w, inner_smul_left, RCLike.conj_to_real, hg_inner, u,
        EuclideanSpace.inner_single_left, one_mul]
      field_simp [hr.ne']
    have h2 : ⟪w i, orthApply R a.1⟫_ℝ = a.1 i := by
      have hR : orthApply R a.1 = L a.1 := rfl
      rw [hR, ← hwi]
      have hLi : L (b_std i) = b_w i := by simp [L]
      rw [← hLi, L.inner_map_map]
      simp [b_std, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    rw [h1, h2]
  dsimp only [g] at hga
  exact eq_add_of_sub_eq hga

/-- Determinant of any orthogonal transformation is `±1`. -/
lemma orthDet_sq_eq_one (R : OrthGroup (EuclideanVec d)) : orthDet R ^ 2 = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b R.1.val.toLinearMap
  have hM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∀ l k, M k l = (orthApply R (b l)) k := by
      intro l k
      simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rfl
    have hsum : ∑ k : Fin d, M.transpose i k * M k j = ⟪orthApply R (b i), orthApply R (b j)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_apply, hcol i k, hcol j k, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hsum, haar_orthApply_inner]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hdet : M.det * M.det = 1 := by
    calc M.det * M.det = M.transpose.det * M.det := by rw [Matrix.det_transpose]
      _ = (M.transpose * M).det := (Matrix.det_mul M.transpose M).symm
      _ = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [hM]
      _ = 1 := Matrix.det_one
  have heq : orthDet R = M.det := (LinearMap.det_toMatrix b R.1.val.toLinearMap).symm
  rw [heq, sq]
  exact hdet

lemma orthDet_eq_one_or_neg_one (R : OrthGroup (EuclideanVec d)) :
    orthDet R = 1 ∨ orthDet R = -1 := by
  have h := orthDet_sq_eq_one R
  have hfac : (orthDet R - 1) * (orthDet R + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right; linarith

private lemma orthDet_mul (R₁ R₂ : OrthGroup (EuclideanVec d)) :
    orthDet (R₁ * R₂) = orthDet R₁ * orthDet R₂ := by
  change LinearMap.det (R₁.1.val.toLinearMap.comp R₂.1.val.toLinearMap) =
    LinearMap.det R₁.1.val.toLinearMap * LinearMap.det R₂.1.val.toLinearMap
  exact LinearMap.det_comp _ _

/-- Determinant of a coordinate reflection across `e_0` is `-1` (for `d ≥ 1`). -/
lemma orthDet_coordRefl (_hd1 : 1 ≤ d) :
    let e0 : EuclideanVec d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    orthDet (reflOrth e0 he0) = -1 := by
  intro e0 he0
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b (reflOrth e0 he0).1.val.toLinearMap
  have hdiag : M = Matrix.diagonal (fun i : Fin d => if i = ⟨0, by omega⟩ then (-1 : ℝ) else 1) := by
    ext i j
    rw [Matrix.diagonal_apply]
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
    change (reflCLM e0 (EuclideanSpace.single j (1 : ℝ))) i = _
    rw [reflCLM_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.single_apply]
    by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩ <;> by_cases hij : i = j <;>
      simp_all; norm_num
  have hdet : orthDet (reflOrth e0 he0) = M.det := (LinearMap.det_toMatrix b _).symm
  rw [hdet, hdiag, Matrix.det_diagonal]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter (fun x : Fin d => x = ⟨0, by omega⟩)).card = 1 := by
    have : Finset.univ.filter (fun x : Fin d => x = ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
      ext x; simp
    rw [this]; simp
  rw [hcard, pow_one]

/-- An oriented global Euclidean ball chart `B_M(x, R) ≃ B_{ℝ^d}(0, R)` compatible with `M.charts`. -/
structure OrientedBallChart (M : FlatConeMfd d hd) (x : M.core.Carrier) (R : ℝ) where
  chart : FlatChart M.core.Carrier M.core.Sigma d
  source_eq : chart.source = Metric.ball x R
  target_eq : chart.target = Metric.ball (0 : EuclideanVec d) R
  toFun_center : chart.toFun x = 0
  globalIsom : ∀ a ∈ Metric.ball x R, ∀ b ∈ Metric.ball x R,
    dist (chart.toFun a) (chart.toFun b) = dist a b
  oriented_compat : ∀ c ∈ M.charts, ∀ p ∈ chart.source ∩ c.source,
    ∃ (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
      0 < ρ ∧ Q ∈ SpecialOrthGroup (EuclideanVec d) ∧
      Metric.ball p ρ ⊆ chart.source ∩ c.source ∧
      ∀ z ∈ Metric.ball p ρ, c.toFun z = orthApply Q (chart.toFun z) + t

/-- Uniqueness of the `O(d)` transition on an overlap between two locally isometric maps on a ball. -/
lemma affine_transition_rot_unique {x : EuclideanVec d} {r : ℝ} (hr : 0 < r)
    {R₁ R₂ : OrthGroup (EuclideanVec d)} {t₁ t₂ : EuclideanVec d}
    (heq : ∀ z ∈ Metric.ball x r, orthApply R₁ z + t₁ = orthApply R₂ z + t₂) :
    R₁ = R₂ := by
  have hx : orthApply R₁ x + t₁ = orthApply R₂ x + t₂ := heq x (Metric.mem_ball_self hr)
  have hlin : ∀ u : EuclideanVec d, ‖u‖ < r → orthApply R₁ u = orthApply R₂ u := by
    intro u hu
    have hmem : x + u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu
    have hxu := heq (x + u) hmem
    simp only [orthApply_add] at hxu
    have : orthApply R₁ u + (orthApply R₁ x + t₁) = orthApply R₂ u + (orthApply R₂ x + t₂) := by
      abel_nf at hxu ⊢; exact hxu
    rw [hx] at this
    exact add_right_cancel this
  apply Subtype.ext
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro u
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set s : ℝ := (r / 2) / ‖u‖
    have hs : 0 < s := div_pos (half_pos hr) hpos
    have hsu : ‖s • u‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      simp only [s, div_mul_cancel₀ _ hpos.ne']
      exact half_lt_self hr
    have h := hlin (s • u) hsu
    simp only [orthApply_smul] at h
    exact smul_right_injective (EuclideanVec d) hs.ne' h

/-- From `HasGlobalEuclideanBall d M.core.Sigma x R hR`, construct an `OrientedBallChart M x R`
    compatible with `M.charts` via `SO(d) ⋉ ℝ^d` transitions. -/
theorem exists_oriented_ball_chart (M : FlatConeMfd d hd) {x : M.core.Carrier} {R : ℝ}
    (hR : 0 < R) (hball : HasGlobalEuclideanBall d M.core.Sigma x R hR) :
    Nonempty (OrientedBallChart M x R) := by
  rcases hball with ⟨hball_reg, φ, hφ0, hφ_isom⟩
  -- Build a raw `FlatChart` from any `ψ : ball x R ≃ ball 0 R` preserving `0` and `dist`
  let mkChart : (ψ : Metric.ball x R ≃ Metric.ball (0 : EuclideanVec d) R) →
      ψ ⟨x, Metric.mem_ball_self hR⟩ = ⟨0, Metric.mem_ball_self hR⟩ →
      (∀ a b, dist a.1 b.1 = dist (ψ a).1 (ψ b).1) →
      FlatChart M.core.Carrier M.core.Sigma d := fun ψ _ hψ_isom =>
    { source := Metric.ball x R
      target := Metric.ball (0 : EuclideanVec d) R
      isOpen_source := Metric.isOpen_ball
      isOpen_target := Metric.isOpen_ball
      disjoint_sigma := Set.disjoint_left.mpr fun a ha => hball_reg ha
      toFun := fun a => if ha : a ∈ Metric.ball x R then (ψ ⟨a, ha⟩).1 else 0
      invFun := fun y => if hy : y ∈ Metric.ball (0 : EuclideanVec d) R then (ψ.symm ⟨y, hy⟩).1 else x
      mapsTo := fun a ha => by simp only [ha, ↓reduceDIte]; exact (ψ ⟨a, ha⟩).2
      invMapsTo := fun y hy => by simp only [hy, ↓reduceDIte]; exact (ψ.symm ⟨y, hy⟩).2
      left_inv := fun a ha => by
        simp only [ha, ↓reduceDIte, (ψ ⟨a, ha⟩).2]
        exact congrArg Subtype.val (ψ.symm_apply_apply ⟨a, ha⟩)
      right_inv := fun y hy => by
        simp only [hy, ↓reduceDIte, (ψ.symm ⟨y, hy⟩).2]
        exact congrArg Subtype.val (ψ.apply_symm_apply ⟨y, hy⟩)
      continuousOn_invFun := by
        intro y hy
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun z hz hzy => ?_⟩
        simp only [hz, hy, ↓reduceDIte]
        rw [hψ_isom (ψ.symm ⟨z, hz⟩) (ψ.symm ⟨y, hy⟩), ψ.apply_symm_apply, ψ.apply_symm_apply]
        exact hzy
      localIsom := fun a ha => by
        obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a ha
        refine ⟨ρ, hρ, hsub, fun b hb b' hb' => ?_⟩
        simp only [hsub hb, hsub hb', ↓reduceDIte]
        exact (hψ_isom ⟨b, hsub hb⟩ ⟨b', hsub hb'⟩).symm }
  -- Local affine transition between `φ` and any chart `c ∈ M.charts` at `p ∈ ball x R ∩ c.source`
  have hlocal : ∀ c ∈ M.charts, ∀ p ∈ Metric.ball x R ∩ c.source,
      ∃ (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
        0 < ρ ∧ ∃ (hsub : Metric.ball p ρ ⊆ Metric.ball x R ∩ c.source),
        ∀ z (hz : z ∈ Metric.ball p ρ),
          c.toFun z = orthApply Q (φ ⟨z, (hsub hz).1⟩).1 + t := by
    intro c _ p ⟨hpx, hpc⟩
    obtain ⟨ρ₁, hρ₁, hsub₁, hisom₁⟩ := c.localIsom p hpc
    have hRpx : 0 < R - dist p x := sub_pos.mpr hpx
    set ρ : ℝ := min ρ₁ (R - dist p x)
    have hρ : 0 < ρ := lt_min hρ₁ hRpx
    have hsub : Metric.ball p ρ ⊆ Metric.ball x R ∩ c.source := fun z hz => by
      have hzd : dist z p < ρ := hz
      have hz1 : z ∈ Metric.ball p ρ₁ := lt_of_lt_of_le hzd (min_le_left _ _)
      have hz2 : dist z p < R - dist p x := lt_of_lt_of_le hzd (min_le_right _ _)
      refine ⟨?_, hsub₁ hz1⟩
      rw [Metric.mem_ball]
      calc dist z x ≤ dist z p + dist p x := dist_triangle z p x
        _ < R := by linarith
    set y₀ : EuclideanVec d := (φ ⟨p, hpx⟩).1
    have hpy : ‖y₀‖ = dist p x := by
      have := hφ_isom ⟨p, hpx⟩ ⟨x, Metric.mem_ball_self hR⟩
      rw [hφ0, dist_zero_right] at this
      exact this.symm
    have hy₀_ball : ∀ u ∈ Metric.ball (0 : EuclideanVec d) ρ, y₀ + u ∈ Metric.ball (0 : EuclideanVec d) R := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      calc ‖y₀ + u‖ ≤ ‖y₀‖ + ‖u‖ := norm_add_le y₀ u
        _ < dist p x + ρ := by linarith
        _ ≤ R := by linarith [min_le_right ρ₁ (R - dist p x)]
    let f : Metric.ball (0 : EuclideanVec d) ρ → EuclideanVec d :=
      fun u => c.toFun (φ.symm ⟨y₀ + u.1, hy₀_ball u.1 u.2⟩).1
    have hf_in_ball : ∀ u : Metric.ball (0 : EuclideanVec d) ρ,
        (φ.symm ⟨y₀ + u.1, hy₀_ball u.1 u.2⟩).1 ∈ Metric.ball p ρ₁ := by
      intro u
      rw [Metric.mem_ball, hφ_isom (φ.symm ⟨y₀ + u.1, hy₀_ball u.1 u.2⟩) ⟨p, hpx⟩,
        φ.apply_symm_apply]
      change dist (y₀ + u.1) y₀ < ρ₁
      rw [dist_eq_norm, add_sub_cancel_left]
      have hu_lt : ‖u.1‖ < ρ := by
        have h := u.2
        rwa [Metric.mem_ball, dist_zero_right] at h
      exact lt_of_lt_of_le hu_lt (min_le_left _ _)
    have hf_isom : ∀ a b : Metric.ball (0 : EuclideanVec d) ρ, dist (f a) (f b) = dist a.1 b.1 := by
      intro a b
      dsimp only [f]
      rw [hisom₁ _ (hf_in_ball a) _ (hf_in_ball b)]
      rw [hφ_isom (φ.symm ⟨y₀ + a.1, hy₀_ball a.1 a.2⟩) (φ.symm ⟨y₀ + b.1, hy₀_ball b.1 b.2⟩),
        φ.apply_symm_apply, φ.apply_symm_apply]
      change dist (y₀ + a.1) (y₀ + b.1) = dist a.1 b.1
      exact dist_add_left y₀ a.1 b.1
    obtain ⟨Q, t₀, hQ⟩ := isometry_ball_affine (by omega : 1 ≤ d) hρ f hf_isom
    refine ⟨ρ, Q, t₀ - orthApply Q y₀, hρ, hsub, fun z hz => ?_⟩
    set u : EuclideanVec d := (φ ⟨z, (hsub hz).1⟩).1 - y₀
    have hu_ball : u ∈ Metric.ball (0 : EuclideanVec d) ρ := by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      change dist (φ ⟨z, (hsub hz).1⟩).1 (φ ⟨p, hpx⟩).1 < ρ
      rw [← hφ_isom ⟨z, (hsub hz).1⟩ ⟨p, hpx⟩]
      exact hz
    have hyu : y₀ + u = (φ ⟨z, (hsub hz).1⟩).1 := add_sub_cancel y₀ _
    have hfz : f ⟨u, hu_ball⟩ = c.toFun z := by
      dsimp only [f]
      have hsub_eq : (⟨y₀ + u, hy₀_ball u hu_ball⟩ : Metric.ball (0 : EuclideanVec d) R) =
          φ ⟨z, (hsub hz).1⟩ := Subtype.ext hyu
      rw [hsub_eq, φ.symm_apply_apply]
    have hQu := hQ ⟨u, hu_ball⟩
    rw [hfz] at hQu
    rw [hQu]
    simp only [u, orthApply_sub]
    abel
  -- Uniqueness of sign `orthDet Q` at every `p ∈ ball x R` across all charts `c ∈ M.charts`
  have hdet_eq : ∀ p (hp : p ∈ Metric.ball x R),
      ∀ c₁ ∈ M.charts, ∀ c₂ ∈ M.charts, ∀ (hp₁ : p ∈ c₁.source) (hp₂ : p ∈ c₂.source)
        (ρ₁ ρ₂ : ℝ) (Q₁ Q₂ : OrthGroup (EuclideanVec d)) (t₁ t₂ : EuclideanVec d)
        (_ : 0 < ρ₁) (_ : 0 < ρ₂)
        (hsub₁ : Metric.ball p ρ₁ ⊆ Metric.ball x R ∩ c₁.source)
        (hsub₂ : Metric.ball p ρ₂ ⊆ Metric.ball x R ∩ c₂.source),
        (∀ z (hz : z ∈ Metric.ball p ρ₁), c₁.toFun z = orthApply Q₁ (φ ⟨z, (hsub₁ hz).1⟩).1 + t₁) →
        (∀ z (hz : z ∈ Metric.ball p ρ₂), c₂.toFun z = orthApply Q₂ (φ ⟨z, (hsub₂ hz).1⟩).1 + t₂) →
        orthDet Q₁ = orthDet Q₂ := by
    intro p hp c₁ hc₁ c₂ hc₂ hp₁ hp₂ ρ₁ ρ₂ Q₁ Q₂ t₁ t₂ hρ₁ hρ₂ hsub₁ hsub₂ h1 h2
    obtain ⟨ρ₃, R₁₂, t₁₂, hρ₃, hR₁₂_SO, hsub₃, htr⟩ := M.oriented_atlas.2 c₁ hc₁ c₂ hc₂ p ⟨hp₁, hp₂⟩
    set ρ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ (R - dist p x))
    have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ (sub_pos.mpr hp))
    set y₀ : EuclideanVec d := (φ ⟨p, hp⟩).1
    have hpy : ‖y₀‖ = dist p x := by
      have := hφ_isom ⟨p, hp⟩ ⟨x, Metric.mem_ball_self hR⟩
      rw [hφ0, dist_zero_right] at this
      exact this.symm
    have haff : ∀ y ∈ Metric.ball y₀ ρ,
        orthApply Q₂ y + t₂ = orthApply (R₁₂ * Q₁) y + (orthApply R₁₂ t₁ + t₁₂) := by
      intro y hy
      have hy_R : y ∈ Metric.ball (0 : EuclideanVec d) R := by
        rw [Metric.mem_ball, dist_zero_right]
        have hdy : dist y y₀ < ρ := hy
        have h1' : ‖y - y₀‖ < R - dist p x := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le hdy ((min_le_right _ _).trans (min_le_right _ _))
        calc ‖y‖ = ‖(y - y₀) + y₀‖ := by abel_nf
          _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
          _ < R := by linarith
      set z : M.core.Carrier := (φ.symm ⟨y, hy_R⟩).1
      have hzp : dist z p < ρ := by
        rw [hφ_isom (φ.symm ⟨y, hy_R⟩) ⟨p, hp⟩, φ.apply_symm_apply]
        exact hy
      have hz1 : z ∈ Metric.ball p ρ₁ := lt_of_lt_of_le hzp ((min_le_left _ _).trans (min_le_left _ _))
      have hz2 : z ∈ Metric.ball p ρ₂ := lt_of_lt_of_le hzp ((min_le_left _ _).trans (min_le_right _ _))
      have hz3 : z ∈ Metric.ball p ρ₃ := lt_of_lt_of_le hzp ((min_le_right _ _).trans (min_le_left _ _))
      have hφz : (φ ⟨z, (hsub₁ hz1).1⟩).1 = y := by
        have heq : (⟨z, (hsub₁ hz1).1⟩ : Metric.ball x R) = φ.symm ⟨y, hy_R⟩ := Subtype.ext rfl
        rw [heq, φ.apply_symm_apply]
      have hφz2 : (φ ⟨z, (hsub₂ hz2).1⟩).1 = y := hφz
      have htr_z := htr z hz3
      rw [h1 z hz1, h2 z hz2, hφz] at htr_z
      simp only [orthApply_add, haar_orthApply_mul] at htr_z ⊢
      rw [htr_z]; abel
    have hQeq : Q₂ = R₁₂ * Q₁ := affine_transition_rot_unique hρ haff
    rw [hQeq, orthDet_mul]
    have hdet1 : orthDet R₁₂ = 1 := hR₁₂_SO
    rw [hdet1, one_mul]
  -- Define `sign : ball x R → ℝ` and show it is locally constant, hence constant by connectedness!
  have hex_at : ∀ p : Metric.ball x R, ∃ s : ℝ,
      ∀ c ∈ M.charts, ∀ (hpc : p.1 ∈ c.source) (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d)
        (_ : 0 < ρ) (hsub : Metric.ball p.1 ρ ⊆ Metric.ball x R ∩ c.source),
        (∀ z (hz : z ∈ Metric.ball p.1 ρ), c.toFun z = orthApply Q (φ ⟨z, (hsub hz).1⟩).1 + t) →
        orthDet Q = s := by
    intro p
    obtain ⟨c₀, hc₀, hpc₀⟩ := M.oriented_atlas.1 p.1 (hball_reg p.2)
    obtain ⟨ρ₀, Q₀, t₀, hρ₀, hsub₀, haff₀⟩ := hlocal c₀ hc₀ p.1 ⟨p.2, hpc₀⟩
    exact ⟨orthDet Q₀, fun c hc hpc ρ Q t hρ hsub haff =>
      hdet_eq p.1 p.2 c hc c₀ hc₀ hpc hpc₀ ρ ρ₀ Q Q₀ t t₀ hρ hρ₀ hsub hsub₀ haff haff₀⟩
  let signFn : Metric.ball x R → ℝ := fun p => Classical.choose (hex_at p)
  have hsignFn : ∀ p : Metric.ball x R, ∀ c ∈ M.charts, ∀ (hpc : p.1 ∈ c.source)
      (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d) (_ : 0 < ρ)
      (hsub : Metric.ball p.1 ρ ⊆ Metric.ball x R ∩ c.source),
      (∀ z (hz : z ∈ Metric.ball p.1 ρ), c.toFun z = orthApply Q (φ ⟨z, (hsub hz).1⟩).1 + t) →
      orthDet Q = signFn p := fun p => Classical.choose_spec (hex_at p)
  have hsign_const : ∀ p : Metric.ball x R, signFn p = signFn ⟨x, Metric.mem_ball_self hR⟩ := by
    -- Show `{p | signFn p = s₀}` is clopen in connected `ball x R`
    set p₀ : Metric.ball x R := ⟨x, Metric.mem_ball_self hR⟩
    set s₀ : ℝ := signFn p₀
    have hlocal_const : ∀ p : Metric.ball x R, ∃ ρ > 0, ∀ q : Metric.ball x R,
        dist q.1 p.1 < ρ → signFn q = signFn p := by
      intro p
      obtain ⟨c, hc, hpc⟩ := M.oriented_atlas.1 p.1 (hball_reg p.2)
      obtain ⟨ρ, Q, t, hρ, hsub, haff⟩ := hlocal c hc p.1 ⟨p.2, hpc⟩
      refine ⟨ρ, hρ, fun q hqp => ?_⟩
      have hq_mem : q.1 ∈ Metric.ball p.1 ρ := hqp
      have hqc : q.1 ∈ c.source := (hsub hq_mem).2
      have hρ' : 0 < ρ - dist q.1 p.1 := sub_pos.mpr hqp
      have hsub' : Metric.ball q.1 (ρ - dist q.1 p.1) ⊆ Metric.ball p.1 ρ := fun z hz => by
        rw [Metric.mem_ball] at hz ⊢
        calc dist z p.1 ≤ dist z q.1 + dist q.1 p.1 := dist_triangle z q.1 p.1
          _ < ρ := by linarith
      have hsub_q : Metric.ball q.1 (ρ - dist q.1 p.1) ⊆ Metric.ball x R ∩ c.source :=
        hsub'.trans hsub
      have h1 := hsignFn p c hc hpc ρ Q t hρ hsub haff
      have h2 := hsignFn q c hc hqc (ρ - dist q.1 p.1) Q t hρ' hsub_q
        (fun z hz => haff z (hsub' hz))
      rw [← h1, ← h2]
    have hopen_eq : ∀ s : ℝ, IsOpen { p : Metric.ball x R | signFn p = s } := by
      intro s
      rw [Metric.isOpen_iff]
      intro p hp
      obtain ⟨ρ, hρ, hconst⟩ := hlocal_const p
      refine ⟨ρ, hρ, fun q hq => ?_⟩
      change signFn q = s
      rw [hconst q hq, hp]
    have hclopen : IsClopen { p : Metric.ball x R | signFn p = s₀ } := by
      refine ⟨?_, hopen_eq s₀⟩
      rw [← isOpen_compl_iff]
      have hcompl : { p : Metric.ball x R | signFn p = s₀ }ᶜ =
          ⋃ s ∈ ({s₀}ᶜ : Set ℝ), { p : Metric.ball x R | signFn p = s } := by
        ext p; simp
      rw [hcompl]
      exact isOpen_biUnion fun s _ => hopen_eq s
    have hconn_ball : IsConnected (Metric.ball (0 : EuclideanVec d) R) :=
      (convex_ball 0 R).isConnected (Metric.nonempty_ball.mpr hR)
    have : ConnectedSpace (Metric.ball (0 : EuclideanVec d) R) :=
      Subtype.connectedSpace hconn_ball
    let φHomeo : Metric.ball x R ≃ₜ Metric.ball (0 : EuclideanVec d) R :=
      { toEquiv := φ
        continuous_toFun := by
          rw [Metric.continuous_iff]
          intro a ε hε
          refine ⟨ε, hε, fun b hab => ?_⟩
          change dist (φ b).1 (φ a).1 < ε
          rw [← hφ_isom b a]; exact hab
        continuous_invFun := by
          rw [Metric.continuous_iff]
          intro a ε hε
          refine ⟨ε, hε, fun b hab => ?_⟩
          change dist (φ.symm b).1 (φ.symm a).1 < ε
          rw [hφ_isom (φ.symm b) (φ.symm a), φ.apply_symm_apply, φ.apply_symm_apply]
          exact hab }
    have : ConnectedSpace (Metric.ball x R) :=
      φHomeo.symm.surjective.connectedSpace φHomeo.symm.continuous
    have huniv := hclopen.eq_univ ⟨p₀, rfl⟩
    intro p
    have : p ∈ ({ p : Metric.ball x R | signFn p = s₀ } : Set (Metric.ball x R)) := by
      rw [huniv]; trivial
    exact this
  -- Now choose either `φ` (if `signFn p₀ = 1`) or `reflOrth e0 ∘ φ` (if `signFn p₀ = -1`)
  have hs₀_pm : signFn ⟨x, Metric.mem_ball_self hR⟩ = 1 ∨
      signFn ⟨x, Metric.mem_ball_self hR⟩ = -1 := by
    obtain ⟨c₀, hc₀, hxc₀⟩ := M.oriented_atlas.1 x (hball_reg (Metric.mem_ball_self hR))
    obtain ⟨ρ₀, Q₀, t₀, hρ₀, hsub₀, haff₀⟩ := hlocal c₀ hc₀ x ⟨Metric.mem_ball_self hR, hxc₀⟩
    rw [← hsignFn ⟨x, Metric.mem_ball_self hR⟩ c₀ hc₀ hxc₀ ρ₀ Q₀ t₀ hρ₀ hsub₀ haff₀]
    exact orthDet_eq_one_or_neg_one Q₀
  rcases hs₀_pm with hs1 | hsm1
  · refine ⟨⟨mkChart φ hφ0 hφ_isom, rfl, rfl, ?_, ?_, ?_⟩⟩
    · simp [mkChart, Metric.mem_ball_self hR, hφ0]
    · intro a ha b hb
      simp only [mkChart, ha, hb, ↓reduceDIte]
      exact (hφ_isom ⟨a, ha⟩ ⟨b, hb⟩).symm
    · intro c hc p ⟨hpx, hpc⟩
      obtain ⟨ρ, Q, t, hρ, hsub, haff⟩ := hlocal c hc p ⟨hpx, hpc⟩
      have hdetQ : orthDet Q = 1 := by
        rw [hsignFn ⟨p, hpx⟩ c hc hpc ρ Q t hρ hsub haff, hsign_const ⟨p, hpx⟩, hs1]
      refine ⟨ρ, Q, t, hρ, hdetQ, hsub, fun z hz => ?_⟩
      simp only [mkChart, (hsub hz).1, ↓reduceDIte]
      exact haff z hz
  · -- Flip with `reflOrth e0`
    let e0 : EuclideanVec d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    let S : OrthGroup (EuclideanVec d) := reflOrth e0 he0
    have hdetS : orthDet S = -1 := orthDet_coordRefl (hd := hd) (by omega : 1 ≤ d)
    have hS_inv : S * S = 1 := by
      apply Subtype.ext; apply Units.ext; apply ContinuousLinearMap.ext; intro v
      change reflCLM e0 (reflCLM e0 v) = v
      simp only [reflCLM_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he0,
        one_pow, mul_one]
      module
    let φ' : Metric.ball x R ≃ Metric.ball (0 : EuclideanVec d) R :=
      { toFun := fun a => ⟨orthApply S (φ a).1, by
          rw [Metric.mem_ball, dist_zero_right, haar_orthApply_norm]
          have h := (φ a).2; rwa [Metric.mem_ball, dist_zero_right] at h⟩
        invFun := fun y => φ.symm ⟨orthApply S y.1, by
          rw [Metric.mem_ball, dist_zero_right, haar_orthApply_norm]
          have h := y.2; rwa [Metric.mem_ball, dist_zero_right] at h⟩
        left_inv := fun a => by
          dsimp only
          have h1 : orthApply S (orthApply S (φ a).1) = (φ a).1 := by
            change orthApply (S * S) (φ a).1 = (φ a).1
            rw [hS_inv, haar_orthApply_one]
          have hsub : (⟨orthApply S (orthApply S (φ a).1), by
            rw [Metric.mem_ball, dist_zero_right, haar_orthApply_norm, haar_orthApply_norm]
            have h := (φ a).2; rwa [Metric.mem_ball, dist_zero_right] at h⟩ :
              Metric.ball (0 : EuclideanVec d) R) = φ a := Subtype.ext h1
          rw [hsub, φ.symm_apply_apply]
        right_inv := fun y => by
          apply Subtype.ext
          simp only [φ.apply_symm_apply]
          change orthApply (S * S) y.1 = y.1
          rw [hS_inv, haar_orthApply_one] }
    have hφ'0 : φ' ⟨x, Metric.mem_ball_self hR⟩ = ⟨0, Metric.mem_ball_self hR⟩ := by
      apply Subtype.ext
      simp only [φ', Equiv.coe_fn_mk, hφ0, orthApply_zero]
    have hφ'_isom : ∀ a b : Metric.ball x R, dist a.1 b.1 = dist (φ' a).1 (φ' b).1 := by
      intro a b
      rw [hφ_isom a b]
      simp only [φ', Equiv.coe_fn_mk, dist_eq_norm, ← orthApply_sub, haar_orthApply_norm]
    refine ⟨⟨mkChart φ' hφ'0 hφ'_isom, rfl, rfl, ?_, ?_, ?_⟩⟩
    · simp [mkChart, Metric.mem_ball_self hR, hφ'0]
    · intro a ha b hb
      simp only [mkChart, ha, hb, ↓reduceDIte]
      exact (hφ'_isom ⟨a, ha⟩ ⟨b, hb⟩).symm
    · intro c hc p ⟨hpx, hpc⟩
      obtain ⟨ρ, Q, t, hρ, hsub, haff⟩ := hlocal c hc p ⟨hpx, hpc⟩
      have hdetQ : orthDet Q = -1 := by
        rw [hsignFn ⟨p, hpx⟩ c hc hpc ρ Q t hρ hsub haff, hsign_const ⟨p, hpx⟩, hsm1]
      have hdetQS : orthDet (Q * S) = 1 := by
        rw [orthDet_mul, hdetQ, hdetS]; norm_num
      refine ⟨ρ, Q * S, t, hρ, hdetQS, hsub, fun z hz => ?_⟩
      simp only [mkChart, (hsub hz).1, ↓reduceDIte, φ', Equiv.coe_fn_mk, haar_orthApply_mul]
      have hSS : orthApply S (orthApply S (φ ⟨z, (hsub hz).1⟩).1) = (φ ⟨z, (hsub hz).1⟩).1 := by
        change orthApply (S * S) (φ ⟨z, (hsub hz).1⟩).1 = (φ ⟨z, (hsub hz).1⟩).1
        rw [hS_inv, haar_orthApply_one]
      rw [hSS]
      exact haff z hz

/-- Canonical `SO(d)` rotation from `B.chart` to `c ∈ M.charts` at `p ∈ B.chart.source ∩ c.source`. -/
noncomputable def OrientedBallChart.rotTo {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) (c : FlatChart M.core.Carrier M.core.Sigma d)
    (p : M.core.Carrier) : OrthGroup (EuclideanVec d) :=
  if h : c ∈ M.charts ∧ p ∈ B.chart.source ∩ c.source then
    Classical.choose (Classical.choose_spec (B.oriented_compat c h.1 p h.2))
  else 1

lemma OrientedBallChart.rotTo_spec {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {p : M.core.Carrier} (hp : p ∈ B.chart.source ∩ c.source) :
    B.rotTo c p ∈ SpecialOrthGroup (EuclideanVec d) ∧
    ∃ (ρ : ℝ) (t : EuclideanVec d), 0 < ρ ∧
      Metric.ball p ρ ⊆ B.chart.source ∩ c.source ∧
      ∀ z ∈ Metric.ball p ρ, c.toFun z = orthApply (B.rotTo c p) (B.chart.toFun z) + t := by
  have h : c ∈ M.charts ∧ p ∈ B.chart.source ∩ c.source := ⟨hc, hp⟩
  have hspec := Classical.choose_spec (B.oriented_compat c hc p hp)
  have hspec2 := Classical.choose_spec hspec
  have hspec3 := Classical.choose_spec hspec2
  have hrot : B.rotTo c p = Classical.choose hspec := by simp [OrientedBallChart.rotTo, h]
  rw [hrot]
  exact ⟨hspec3.2.1, Classical.choose (B.oriented_compat c hc p hp), Classical.choose hspec2,
    hspec3.1, hspec3.2.2.1, hspec3.2.2.2⟩

lemma OrientedBallChart.rotTo_compat {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {p : M.core.Carrier} (hpB : p ∈ B.chart.source) (hp₁ : p ∈ c₁.source) (hp₂ : p ∈ c₂.source) :
    chartRot M c₁ c₂ p * B.rotTo c₁ p = B.rotTo c₂ p := by
  obtain ⟨_, ρ₁, t₁, hρ₁, hsub₁, haff₁⟩ := B.rotTo_spec hc₁ ⟨hpB, hp₁⟩
  obtain ⟨_, ρ₂, t₂, hρ₂, hsub₂, haff₂⟩ := B.rotTo_spec hc₂ ⟨hpB, hp₂⟩
  have htr_ex := (flatChart_transition_unique M hc₁ hc₂ ⟨hp₁, hp₂⟩).exists
  have hrot12_eq : chartRot M c₁ c₂ p = Classical.choose htr_ex := by
    simp [chartRot, hc₁, hc₂, hp₁, hp₂]
  obtain ⟨_, ρ₃, t₃, hρ₃, hsub₃, haff₃⟩ := Classical.choose_spec htr_ex
  rw [← hrot12_eq] at haff₃
  -- Use `B.globalIsom` on a small ball around `B.chart.toFun p`
  have hpB_mem : p ∈ Metric.ball x R := B.source_eq ▸ hpB
  set ρ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ (R - dist p x))
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ (sub_pos.mpr hpB_mem))
  have haff : ∀ y ∈ Metric.ball (B.chart.toFun p) ρ,
      orthApply (chartRot M c₁ c₂ p * B.rotTo c₁ p) y + (orthApply (chartRot M c₁ c₂ p) t₁ + t₃) =
      orthApply (B.rotTo c₂ p) y + t₂ := by
    intro y hy
    have hy_R : y ∈ B.chart.target := by
      rw [B.target_eq, Metric.mem_ball, dist_zero_right]
      have hdist_px : ‖B.chart.toFun p‖ = dist p x := by
        have hRpos : 0 < R := lt_of_le_of_lt dist_nonneg hpB_mem
        have := B.globalIsom p hpB_mem x (Metric.mem_ball_self hRpos)
        rw [B.toFun_center, dist_zero_right] at this
        exact this
      have hdy : ‖y - B.chart.toFun p‖ < R - dist p x := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖y‖ = ‖(y - B.chart.toFun p) + B.chart.toFun p‖ := by abel_nf
        _ ≤ ‖y - B.chart.toFun p‖ + ‖B.chart.toFun p‖ := norm_add_le _ _
        _ < R := by linarith
    set z : M.core.Carrier := B.chart.invFun y
    have hzB : z ∈ Metric.ball x R := B.source_eq ▸ B.chart.invMapsTo hy_R
    have hzp : dist z p < ρ := by
      rw [← B.globalIsom z hzB p hpB_mem, B.chart.right_inv y hy_R]
      exact hy
    have hz1 : z ∈ Metric.ball p ρ₁ := lt_of_lt_of_le hzp ((min_le_left _ _).trans (min_le_left _ _))
    have hz2 : z ∈ Metric.ball p ρ₂ := lt_of_lt_of_le hzp ((min_le_left _ _).trans (min_le_right _ _))
    have hz3 : z ∈ Metric.ball p ρ₃ := lt_of_lt_of_le hzp ((min_le_right _ _).trans (min_le_left _ _))
    have h1 := haff₁ z hz1
    have h2 := haff₂ z hz2
    have h3 := haff₃ z hz3
    rw [B.chart.right_inv y hy_R] at h1 h2
    rw [h1, h2] at h3
    simp only [haar_orthApply_mul, orthApply_add] at h3 ⊢
    rw [h3]; abel
  exact affine_transition_rot_unique hρ haff

/-- Canonical velocity coordinate in `B : OrientedBallChart M x R` for `z ∈ utChartDomain M B.chart`. -/
noncomputable def OrientedBallChart.vel {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) (z : UnitTangent M) : Metric.sphere (0 : EuclideanVec d) 1 :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  let hzc := mem_frameChart_source M (utProj M z)
  orthSphereMap (B.rotTo c (utProj M z).1)⁻¹ (utChartEquiv M c hc ⟨z, hzc⟩).2

lemma OrientedBallChart.vel_eq_of_chart {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {z : UnitTangent M} (hzB : (utProj M z).1 ∈ B.chart.source) (hzc : (utProj M z).1 ∈ c.source) :
    B.vel z = orthSphereMap (B.rotTo c (utProj M z).1)⁻¹ (utChartEquiv M c hc ⟨z, hzc⟩).2 := by
  unfold OrientedBallChart.vel
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hz₀ := mem_frameChart_source M (utProj M z)
  have htr := utChartEquiv_transition M c₀ c hc₀ hc z hz₀ hzc
  have hrot := B.rotTo_compat hc₀ hc hzB hz₀ hzc
  rw [htr, ← orthSphereMap_mul]
  rw [← hrot, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- Canonical inverse map `(y, v) ∈ B(0, R) × S^{d-1} ↦ z ∈ UnitTangent M` for an `OrientedBallChart`. -/
noncomputable def OrientedBallChart.inv {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) (y : EuclideanVec d) (hy : y ∈ B.chart.target)
    (v : Metric.sphere (0 : EuclideanVec d) 1) : UnitTangent M :=
  let pt : MReg M := ⟨B.chart.invFun y, Set.disjoint_left.mp B.chart.disjoint_sigma (B.chart.invMapsTo hy)⟩
  let c := frameChart M pt
  let hc := frameChart_mem M pt
  let hpt := mem_frameChart_source M pt
  utMk M c hc pt hpt (orthSphereMap (B.rotTo c pt.1) v)

lemma OrientedBallChart.inv_eq_of_chart {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y : EuclideanVec d} (hy : y ∈ B.chart.target) (hyc : B.chart.invFun y ∈ c.source)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    B.inv y hy v =
      utMk M c hc ⟨B.chart.invFun y, Set.disjoint_left.mp B.chart.disjoint_sigma (B.chart.invMapsTo hy)⟩
        hyc (orthSphereMap (B.rotTo c (B.chart.invFun y)) v) := by
  unfold OrientedBallChart.inv
  set pt : MReg M := ⟨B.chart.invFun y, Set.disjoint_left.mp B.chart.disjoint_sigma (B.chart.invMapsTo hy)⟩
  set c₀ := frameChart M pt
  have hc₀ := frameChart_mem M pt
  have hpt₀ := mem_frameChart_source M pt
  apply Quotient.sound
  refine ⟨rfl, ?_⟩
  rw [← orthSphereMap_mul, B.rotTo_compat hc₀ hc (B.chart.invMapsTo hy) hpt₀ hyc]

lemma OrientedBallChart.utProj_inv {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {y : EuclideanVec d} (hy : y ∈ B.chart.target)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    (utProj M (B.inv y hy v)).1 = B.chart.invFun y := rfl

lemma OrientedBallChart.vel_inv {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {y : EuclideanVec d} (hy : y ∈ B.chart.target)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    B.vel (B.inv y hy v) = v := by
  set pt : MReg M := ⟨B.chart.invFun y, Set.disjoint_left.mp B.chart.disjoint_sigma (B.chart.invMapsTo hy)⟩
  set c := frameChart M pt
  have hc := frameChart_mem M pt
  have hpt := mem_frameChart_source M pt
  have hzB : (utProj M (B.inv y hy v)).1 ∈ B.chart.source := B.chart.invMapsTo hy
  have hzc : (utProj M (B.inv y hy v)).1 ∈ c.source := hpt
  rw [B.vel_eq_of_chart hc hzB hzc]
  have hinv := B.inv_eq_of_chart hc hy hpt v
  have hsub : (⟨B.inv y hy v, hzc⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) =
      ⟨utMk M c hc pt hpt (orthSphereMap (B.rotTo c pt.1) v), hpt⟩ := Subtype.ext hinv
  rw [hsub, utChartEquiv_utMk_self]
  change orthSphereMap (B.rotTo c pt.1)⁻¹ (orthSphereMap (B.rotTo c pt.1) v) = v
  exact orthSphereMap_inv_apply _ _

lemma OrientedBallChart.inv_fwd {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {z : UnitTangent M} (hzB : (utProj M z).1 ∈ B.chart.source) :
    B.inv (B.chart.toFun (utProj M z).1) (B.chart.mapsTo hzB) (B.vel z) = z := by
  set c := frameChart M (utProj M z)
  have hc := frameChart_mem M (utProj M z)
  have hzc := mem_frameChart_source M (utProj M z)
  have hyc : B.chart.invFun (B.chart.toFun (utProj M z).1) ∈ c.source := by
    rw [B.chart.left_inv _ hzB]; exact hzc
  rw [B.inv_eq_of_chart hc (B.chart.mapsTo hzB) hyc (B.vel z),
    B.vel_eq_of_chart hc hzB hzc]
  have hrot_eq : B.rotTo c (B.chart.invFun (B.chart.toFun (utProj M z).1)) = B.rotTo c (utProj M z).1 :=
    congrArg (B.rotTo c) (B.chart.left_inv _ hzB)
  rw [hrot_eq, orthSphereMap_apply_inv]
  have hpt : (⟨B.chart.invFun (B.chart.toFun (utProj M z).1),
      Set.disjoint_left.mp B.chart.disjoint_sigma (B.chart.invMapsTo (B.chart.mapsTo hzB))⟩ : MReg M) =
      utProj M z := Subtype.ext (B.chart.left_inv _ hzB)
  have hleft := congrArg Subtype.val ((utChartEquiv M c hc).left_inv ⟨z, hzc⟩)
  exact (utMk_congr M c hc _ hzc _ hpt).trans hleft

/-- Exact Liouville measure formula on any `OrientedBallChart M x R`! -/
theorem OrientedBallChart.measure_ball {M : FlatConeMfd d hd} {x : M.core.Carrier} {R : ℝ}
    (B : OrientedBallChart M x R) {ν : Measure (UnitTangent M)}
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1))
    (hA : MeasurableSet A) (hA_sub : A ⊆ B.chart.target ×ˢ Set.univ) :
    ν { z | ∃ (_ : (utProj M z).1 ∈ B.chart.source),
          (B.chart.toFun (utProj M z).1, B.vel z) ∈ A } =
      (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A) := by
  have : NeZero d := neZero_of_two_le hd
  -- Cover `B.chart.source` by countably many open balls `U_k ⊆ B.chart.source ∩ c_k.source`
  -- on which `c_k.toFun = orthApply Q_k ∘ B.chart.toFun + t_k` (global affine rigid motion)!
  have hcov_pt : ∀ p ∈ B.chart.source,
      ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (_ : c ∈ M.charts)
        (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
        0 < ρ ∧ Metric.ball p ρ ⊆ B.chart.source ∩ c.source ∧
        ∀ z ∈ Metric.ball p ρ, c.toFun z = orthApply Q (B.chart.toFun z) + t := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := M.oriented_atlas.1 p (Set.disjoint_left.mp B.chart.disjoint_sigma hp)
    obtain ⟨ρ, Q, t, hρ, _, hsub, haff⟩ := B.oriented_compat c hc p ⟨hp, hpc⟩
    exact ⟨c, hc, ρ, Q, t, hρ, hsub, haff⟩
  let S : Set (Set M.core.Carrier) :=
    { U | ∃ (p : M.core.Carrier) (c : FlatChart M.core.Carrier M.core.Sigma d)
        (_ : c ∈ M.charts) (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
        0 < ρ ∧ U = Metric.ball p ρ ∧ U ⊆ B.chart.source ∩ c.source ∧
        ∀ z ∈ U, c.toFun z = orthApply Q (B.chart.toFun z) + t }
  obtain ⟨T, hTcount, hTS, hTeq⟩ := TopologicalSpace.isOpen_sUnion_countable S (by
    rintro _ ⟨p, _, _, ρ, _, _, _, rfl, _, _⟩; exact Metric.isOpen_ball)
  have hB_eq : B.chart.source = ⋃₀ T := by
    rw [hTeq]
    ext p
    constructor
    · intro hp
      obtain ⟨c, hc, ρ, Q, t, hρ, hsub, haff⟩ := hcov_pt p hp
      exact ⟨Metric.ball p ρ, ⟨p, c, hc, ρ, Q, t, hρ, rfl, hsub, haff⟩, Metric.mem_ball_self hρ⟩
    · rintro ⟨U, ⟨p, c, hc, ρ, Q, t, hρ, rfl, hsub, _⟩, hpU⟩
      exact (hsub hpU).1
  by_cases hTne : T.Nonempty
  · obtain ⟨U, hU_eq⟩ := hTcount.exists_eq_range hTne
    have hU_spec : ∀ n : ℕ, ∃ (p : M.core.Carrier) (c : FlatChart M.core.Carrier M.core.Sigma d)
        (_ : c ∈ M.charts) (ρ : ℝ) (Q : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
        0 < ρ ∧ U n = Metric.ball p ρ ∧ U n ⊆ B.chart.source ∩ c.source ∧
        ∀ z ∈ U n, c.toFun z = orthApply Q (B.chart.toFun z) + t := fun n =>
      hTS (hU_eq ▸ Set.mem_range_self n)
    -- Disjointify `U n` into `D n = U n \ ⋃_{k < n} U k`
    let D : ℕ → Set M.core.Carrier := fun n => U n \ ⋃ k < n, U k
    have hD_meas : ∀ n, MeasurableSet (D n) := fun n => by
      have hUo : ∀ k, IsOpen (U k) := fun k => by
        obtain ⟨p, _, _, ρ, _, _, _, heq, _, _⟩ := hU_spec k
        rw [heq]; exact Metric.isOpen_ball
      exact (hUo n).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => (hUo k).measurableSet)
    have hD_disj : Pairwise (Function.onFun Disjoint D) := by
      intro i j hij
      change Disjoint (D i) (D j)
      rw [Set.disjoint_left]
      intro p hpi hpj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hpi.1⟩)
      · exact hpi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hpj.1⟩)
    have hD_union : ⋃ n, D n = B.chart.source := by
      rw [hB_eq, hU_eq, Set.sUnion_range]
      ext p
      simp only [Set.mem_iUnion, D, Set.mem_sdiff, not_exists]
      constructor
      · rintro ⟨n, hpn, _⟩; exact ⟨n, hpn⟩
      · intro h
        exact ⟨Nat.find h, Nat.find_spec h, fun k hk => Nat.find_min h hk⟩
    -- On each `D n`, the measure matches via `hν_chart` and `SO(d) ⋉ ℝ^d` invariance of `vol × σ`
    let E_lhs : ℕ → Set (UnitTangent M) := fun n =>
      { z | (utProj M z).1 ∈ D n ∧ (B.chart.toFun (utProj M z).1, B.vel z) ∈ A }
    let E_rhs : ℕ → Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := fun n =>
      A ∩ ((B.chart.toFun '' D n) ×ˢ Set.univ)
    have hD_sub_B : ∀ n, D n ⊆ B.chart.source := fun n p hp => by
      rw [← hD_union]; exact Set.mem_iUnion.mpr ⟨n, hp⟩
    have hpiece : ∀ n, MeasurableSet (E_lhs n) ∧ MeasurableSet (E_rhs n) ∧
        ν (E_lhs n) = (M.core.vol Set.univ)⁻¹ * (volume.prod (sphereProbMeasure d)) (E_rhs n) := by
      intro n
      obtain ⟨p, c, hc, ρ, Q, t, hρ, hUn_eq, hUn_sub, haff⟩ := hU_spec n
      have hrot_eq : ∀ z ∈ U n, B.rotTo c z = Q := by
        intro z hz
        obtain ⟨_, ρ', t', hρ', hsub', haff'⟩ := B.rotTo_spec hc (hUn_sub hz)
        have hUn_open : IsOpen (U n) := hUn_eq ▸ Metric.isOpen_ball
        obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.isOpen_iff.mp hUn_open z hz
        have hzB_mem : z ∈ Metric.ball x R := B.source_eq ▸ (hUn_sub hz).1
        set ρ₀ : ℝ := min (min ρ' ρ₂) (R - dist z x)
        have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρ' hρ₂) (sub_pos.mpr hzB_mem)
        refine affine_transition_rot_unique (x := B.chart.toFun z) hρ₀ (t₁ := t') (t₂ := t) fun y hy => ?_
        have hy_R : y ∈ B.chart.target := by
          rw [B.target_eq, Metric.mem_ball, dist_zero_right]
          have hdist_zx : ‖B.chart.toFun z‖ = dist z x := by
            have hRpos : 0 < R := lt_of_le_of_lt dist_nonneg hzB_mem
            have := B.globalIsom z hzB_mem x (Metric.mem_ball_self hRpos)
            rw [B.toFun_center, dist_zero_right] at this; exact this
          have hdy : ‖y - B.chart.toFun z‖ < R - dist z x := by
            rw [← dist_eq_norm]; exact lt_of_lt_of_le hy (min_le_right _ _)
          calc ‖y‖ = ‖(y - B.chart.toFun z) + B.chart.toFun z‖ := by abel_nf
            _ ≤ ‖y - B.chart.toFun z‖ + ‖B.chart.toFun z‖ := norm_add_le _ _
            _ < R := by linarith
        set w : M.core.Carrier := B.chart.invFun y
        have hwB : w ∈ Metric.ball x R := B.source_eq ▸ B.chart.invMapsTo hy_R
        have hwz : dist w z < ρ₀ := by
          rw [← B.globalIsom w hwB z hzB_mem, B.chart.right_inv y hy_R]; exact hy
        have hw1 : w ∈ Metric.ball z ρ' := lt_of_lt_of_le hwz ((min_le_left _ _).trans (min_le_left _ _))
        have hw2 : w ∈ U n := hball₂ (lt_of_lt_of_le hwz ((min_le_left _ _).trans (min_le_right _ _)))
        have h1 := haff' w hw1
        have h2 := haff w hw2
        rw [B.chart.right_inv y hy_R] at h1 h2
        rw [← h1, h2]
      let Φ : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
          EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
        fun q => (orthApply Q q.1 + t, orthSphereMap Q q.2)
      let Φ_inv : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 →
          EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
        fun q => (orthApply Q⁻¹ (q.1 - t), orthSphereMap Q⁻¹ q.2)
      have hΦ_mp : MeasurePreserving Φ (volume.prod (sphereProbMeasure d)) (volume.prod (sphereProbMeasure d)) := by
        have h1 : MeasurePreserving (fun y : EuclideanVec d => orthApply Q y + t) volume volume :=
          (measurePreserving_add_right volume t).comp (orthToLinearIsometryEquiv Q).measurePreserving
        exact h1.prod (haar_measurePreserving_orthSphereMap Q)
      have hΦ_left : ∀ q, Φ_inv (Φ q) = q := fun q => by
        refine Prod.ext ?_ ?_
        · dsimp only [Φ, Φ_inv]; rw [add_sub_cancel_right, haar_orthApply_inv_apply]
        · dsimp only [Φ, Φ_inv]; exact orthSphereMap_inv_apply Q q.2
      have hΦ_right : ∀ q, Φ (Φ_inv q) = q := fun q => by
        refine Prod.ext ?_ ?_
        · dsimp only [Φ, Φ_inv]; rw [haar_orthApply_apply_inv, sub_add_cancel]
        · dsimp only [Φ, Φ_inv]; exact orthSphereMap_apply_inv Q q.2
      have hBD_meas : MeasurableSet (B.chart.toFun '' D n) := by
        have heq : B.chart.toFun '' D n = B.chart.target ∩ B.chart.invFun ⁻¹' D n := by
          ext y
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨B.chart.mapsTo (hD_sub_B n hw), by rw [Set.mem_preimage, B.chart.left_inv w (hD_sub_B n hw)]; exact hw⟩
          · rintro ⟨hyt, hwd⟩
            exact ⟨B.chart.invFun y, hwd, B.chart.right_inv y hyt⟩
        rw [heq]
        have hinv_meas : Measurable (fun y : { y : EuclideanVec d // y ∈ B.chart.target } => B.chart.invFun y.1) :=
          (B.chart.continuousOn_invFun.comp_continuous continuous_subtypeVal fun y => y.2).measurable
        have heq2 : B.chart.target ∩ B.chart.invFun ⁻¹' D n =
            Subtype.val '' ((fun y : { y : EuclideanVec d // y ∈ B.chart.target } => B.chart.invFun y.1) ⁻¹' D n) := by
          ext y; simp [and_comm]
        rw [heq2]
        exact (MeasurableEmbedding.subtypeVal B.chart.isOpen_target.measurableSet).measurableSet_image.mpr
          (hinv_meas (hD_meas n))
      have hErhs_meas : MeasurableSet (E_rhs n) :=
        hA.inter (hBD_meas.prod MeasurableSet.univ)
      have hΦinv_meas : Measurable Φ_inv :=
        ((orthToLinearIsometryEquiv Q⁻¹).continuous.comp (continuous_fst.sub continuous_const)).measurable.prodMk
          ((haar_continuous_orthSphereMap Q⁻¹).measurable.comp measurable_snd)
      have hImg_eq : Φ '' E_rhs n = Φ_inv ⁻¹' E_rhs n := by
        ext q
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨a, ha, rfl⟩; rwa [hΦ_left], fun h => ⟨Φ_inv q, h, hΦ_right q⟩⟩
      have hImg_meas : MeasurableSet (Φ '' E_rhs n) := by
        rw [hImg_eq]; exact hΦinv_meas hErhs_meas
      have hImg_sub : Φ '' E_rhs n ⊆ c.target ×ˢ Set.univ := by
        rintro _ ⟨⟨y, v⟩, ⟨_, ⟨w, hwD, rfl⟩, _⟩, rfl⟩
        refine ⟨?_, Set.mem_univ _⟩
        have hwU : w ∈ U n := hwD.1
        dsimp only [Φ]
        rw [← haff w hwU]
        exact c.mapsTo (hUn_sub hwU).2
      have hElhs_eq : E_lhs n =
          { z | ∃ (hz : (utProj M z).1 ∈ c.source),
              (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ Φ '' E_rhs n } := by
        ext z
        simp only [E_lhs, Set.mem_ofPred_eq, Set.mem_image, E_rhs, Set.mem_inter_iff,
          Set.mem_prod, Set.mem_univ, and_true]
        constructor
        · rintro ⟨hzD, hzA⟩
          have hzU : (utProj M z).1 ∈ U n := hzD.1
          have hzc : (utProj M z).1 ∈ c.source := (hUn_sub hzU).2
          have hzB : (utProj M z).1 ∈ B.chart.source := (hUn_sub hzU).1
          refine ⟨hzc, (B.chart.toFun (utProj M z).1, B.vel z),
            ⟨hzA, ⟨(utProj M z).1, hzD, rfl⟩⟩, ?_⟩
          refine Prod.ext (haff _ hzU).symm ?_
          dsimp only [Φ]
          rw [B.vel_eq_of_chart hc hzB hzc, hrot_eq _ hzU, orthSphereMap_apply_inv]
        · rintro ⟨hzc, ⟨y, v⟩, ⟨hyA, ⟨w, hwD, hwy⟩⟩, hΦeq⟩
          dsimp only at hwy
          have hwU : w ∈ U n := hwD.1
          have hwc : w ∈ c.source := (hUn_sub hwU).2
          have hto_eq : c.toFun (utProj M z).1 = c.toFun w := by
            have h1 := congrArg Prod.fst hΦeq
            dsimp only [Φ] at h1
            rw [← hwy, ← haff w hwU] at h1
            exact h1.symm
          have hzw : (utProj M z).1 = w := by
            rw [← c.left_inv _ hzc, ← c.left_inv w hwc, hto_eq]
          have hzD : (utProj M z).1 ∈ D n := hzw ▸ hwD
          have hzU : (utProj M z).1 ∈ U n := hzD.1
          have hzB : (utProj M z).1 ∈ B.chart.source := (hUn_sub hzU).1
          refine ⟨hzD, ?_⟩
          have hv_eq : B.vel z = v := by
            have h2 := congrArg Prod.snd hΦeq
            dsimp only [Φ] at h2
            rw [B.vel_eq_of_chart hc hzB hzc, hrot_eq _ hzU, ← h2, orthSphereMap_inv_apply]
          have hy_eq : B.chart.toFun (utProj M z).1 = y := by rw [hzw, hwy]
          rw [hy_eq, hv_eq]; exact hyA
      have hElhs_meas : MeasurableSet (E_lhs n) := by
        rw [hElhs_eq]
        let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
          fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
        have hfwd_cont : Continuous fwd :=
          (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd |>.comp
            (utChartHomeomorph M c hc).continuous
        have heq_img : { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ Φ '' E_rhs n } =
            Subtype.val '' (fwd ⁻¹' (Φ '' E_rhs n)) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
          constructor
          · rintro ⟨hz, hm⟩; exact ⟨z, hz, hm, rfl⟩
          · rintro ⟨w, hw, hm, rfl⟩; exact ⟨hw, hm⟩
        rw [heq_img]
        exact (MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M c).measurableSet).measurableSet_image.mpr
          (hfwd_cont.measurable hImg_meas)
      refine ⟨hElhs_meas, hErhs_meas, ?_⟩
      rw [hElhs_eq, hν_chart c hc _ hImg_meas hImg_sub]
      congr 1
      have hpre_eq : Φ ⁻¹' (Φ '' E_rhs n) = E_rhs n := by
        ext q; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨by rintro ⟨a, ha, h⟩; have := congrArg Φ_inv h; simp [hΦ_left] at this; rwa [← this],
          fun h => ⟨q, h, rfl⟩⟩
      rw [← hΦ_mp.measure_preimage hImg_meas.nullMeasurableSet, hpre_eq]
    -- Sum over `n : ℕ`
    have hlhs_union : { z | ∃ (_ : (utProj M z).1 ∈ B.chart.source),
        (B.chart.toFun (utProj M z).1, B.vel z) ∈ A } = ⋃ n, E_lhs n := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E_lhs]
      constructor
      · rintro ⟨hzB, hzA⟩
        rw [← hD_union, Set.mem_iUnion] at hzB
        rcases hzB with ⟨n, hzD⟩
        exact ⟨n, hzD, hzA⟩
      · rintro ⟨n, hzD, hzA⟩
        exact ⟨hD_sub_B n hzD, hzA⟩
    have hrhs_union : A = ⋃ n, E_rhs n := by
      ext ⟨y, v⟩
      simp only [Set.mem_iUnion, E_rhs, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · intro hyA
        have hyt : y ∈ B.chart.target := (hA_sub hyA).1
        have hinv : B.chart.invFun y ∈ B.chart.source := B.chart.invMapsTo hyt
        rw [← hD_union, Set.mem_iUnion] at hinv
        rcases hinv with ⟨n, hn⟩
        exact ⟨n, hyA, B.chart.invFun y, hn, B.chart.right_inv y hyt⟩
      · rintro ⟨_, hyA, _⟩; exact hyA
    have hlhs_disj : Pairwise (Function.onFun Disjoint E_lhs) := fun i j hij =>
      Set.disjoint_left.mpr fun z hi hj => Set.disjoint_left.mp (hD_disj hij) hi.1 hj.1
    have hrhs_disj : Pairwise (Function.onFun Disjoint E_rhs) := fun i j hij =>
      Set.disjoint_left.mpr fun ⟨y, v⟩ ⟨_, ⟨w₁, hw₁, h1⟩, _⟩ ⟨_, ⟨w₂, hw₂, h2⟩, _⟩ => by
        have hw_eq : w₁ = w₂ := by
          rw [← B.chart.left_inv w₁ (hD_sub_B i hw₁), ← B.chart.left_inv w₂ (hD_sub_B j hw₂), h1, h2]
        exact Set.disjoint_left.mp (hD_disj hij) hw₁ (hw_eq ▸ hw₂)
    rw [hlhs_union, measure_iUnion hlhs_disj (fun n => (hpiece n).1),
      hrhs_union, measure_iUnion hrhs_disj (fun n => (hpiece n).2.1),
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => (hpiece n).2.2
  · -- Empty `T` means `B.chart.source = ∅`, hence `A = ∅`
    have hBe : B.chart.source = ∅ := by
      rw [hB_eq]; simp [Set.not_nonempty_iff_eq_empty.mp hTne]
    have hAe : A = ∅ := by
      by_contra hAne
      obtain ⟨⟨y, v⟩, hyv⟩ := Set.ne_empty_iff_nonempty.mp hAne
      have hyt : y ∈ B.chart.target := (hA_sub hyv).1
      have hmem : B.chart.invFun y ∈ B.chart.source := B.chart.invMapsTo hyt
      rw [hBe] at hmem; exact hmem
    simp [hAe]

end GlobalBallCharts

end PolyhedralBilliards

end
