-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.PolytopeDouble
public import PolyhedralBilliards.BilliardFlow
public import PolyhedralBilliards.HeronDouble
public import PolyhedralBilliards.PathMetricCompletion
public import PolyhedralBilliards.ConeCompletion
public import PolyhedralBilliards.ArrangementCells
public import PolyhedralBilliards.SphericalLocalDecomp
public import PolyhedralBilliards.SphericalDoubling

/-!
# Oriented Flat Cone Manifold `D(Q)` of an Arbitrary Bounded Euclidean Polytope (Prop. 2.6(a))

For any `Q : BoundedPolytope (k + 2) hd`:
1. Constructs the intrinsic path-metric completion `PathCompletion (polytopeOpenDomain Q)`,
   proves its compactness, local Euclidean cone charts at every boundary point over
   `ProperSphericalDomain (k + 1)` links, nonemptiness and density of the intrinsic regular
   boundary `B_reg`, and nonemptiness of the singular locus `Sigma` (via
   `exists_nonHemisphere_frontier_euclid`).
2. Packages the Heron double `HeronDouble P_Q` as a `FlatConeMfd (k + 2) hd` with:
   - `+`-sheet flat chart `c₀` on `inl '' range ofPt ≃ interior Q.carrier`;
   - `-`-sheet flat chart `c_minus` on `inr '' range ofPt ≃ J '' interior Q.carrier`
     (where `J = reflOrth n₀` for an ambient facet normal `n₀` of `Q`);
   - seam flat charts `c_p` at every `p ∈ B_reg` via `heronDouble_euclideanHalfBall`, whose
     overlap transitions lie in `SO(k + 2)` with linear parts in `Γ^+(Q)`!
3. Exposes the exact chart-structure, facet-normal, transition-rotation, and codim-2 seam-locus
   properties used in `GeneralPolytopeDouble.lean` to prove Proposition 2.6(b)–(c)!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

section EuclideanDoubleConstruction

/-- The open domain `Ω = interior Q.carrier` in `ℝ^{k+2}`. -/
def polytopeOpenDomain {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega)) :
    OpenDomain (euclidAmbient (k + 2)) where
  U := interior Q.carrier
  isOpen_U := isOpen_interior
  isConnected_U := Q.isConnected_interior
  segSymm := euclidAmbient_segSymm (k + 2)
  segSubseg := euclidAmbient_segSubseg (k + 2)

/-- Helper: `frontier (interior Q.carrier) = frontier Q.carrier`. -/
lemma frontier_interior_polytope {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega)) :
    frontier (interior Q.carrier) = frontier Q.carrier := by
  have hcl : closure (interior Q.carrier) = Q.carrier := Q.closure_interior_eq
  have hcomp : IsCompact Q.carrier := by
    rw [Q.carrier_eq]
    exact Q.simplices.finite_toSet.isCompact_biUnion fun s _ =>
      (Set.finite_range s.points).isCompact_convexHull (𝕜 := ℝ)
  have hclQ : closure Q.carrier = Q.carrier := hcomp.isClosed.closure_eq
  simp only [frontier, hcl, hclQ, interior_interior]

/-- Helper: `Q.carrier` is compact. -/
lemma isCompact_polytope_carrier {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega)) :
    IsCompact Q.carrier := by
  rw [Q.carrier_eq]
  exact Q.simplices.finite_toSet.isCompact_biUnion fun s _ =>
    (Set.finite_range s.points).isCompact_convexHull (𝕜 := ℝ)

/-- Helper: an orthogonal reflection preserves Lebesgue `volume` on `ℝ^d`. -/
lemma measurePreserving_orthApply {d : ℕ} (g : OrthGroup (EuclideanVec d)) :
    MeasurePreserving (orthApply g) (volume : Measure (EuclideanVec d)) volume :=
  (orthToLinearIsometryEquiv g).measurePreserving

/-- Helper: `facetReflAffine n hn h` preserves Lebesgue `volume` on `ℝ^d`. -/
lemma measurePreserving_facetReflAffine {d : ℕ} (n : EuclideanVec d) (hn : ‖n‖ = 1) (h : ℝ) :
    MeasurePreserving (facetReflAffine n hn h) (volume : Measure (EuclideanVec d)) volume := by
  have heq : facetReflAffine n hn h = (fun y => y + (2 * h) • n) ∘ orthApply (reflOrth n hn) := by
    funext x; rfl
  rw [heq]
  exact (MeasureTheory.measurePreserving_add_right volume ((2 * h) • n)).comp
    (measurePreserving_orthApply (reflOrth n hn))

/-- Helper: affine hyperplane `{ y | ⟪n, y⟫ = h }` (`‖n‖ = 1`) has Lebesgue `volume = 0`. -/
lemma volume_hyperplane_zero {d : ℕ} (n : EuclideanVec d) (hn : ‖n‖ = 1) (h : ℝ) :
    (volume : Measure (EuclideanVec d)) { y | ⟪n, y⟫_ℝ = h } = 0 := by
  have hne_top : (ℝ ∙ n)ᗮ ≠ (⊤ : Submodule ℝ (EuclideanVec d)) := fun htop => by
    have hmem : n ∈ (ℝ ∙ n)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    have h0 : n = 0 := inner_self_eq_zero.mp hmem
    rw [h0, norm_zero] at hn; norm_num at hn
  have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have heq : { y : EuclideanVec d | ⟪n, y⟫_ℝ = h } =
      (fun y => (-(h • n)) + y) ⁻¹' ((ℝ ∙ n)ᗮ : Set (EuclideanVec d)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right,
      inner_smul_right, hn1, mul_one]
    constructor <;> (intro h'; linarith)
  rw [heq, MeasureTheory.measure_preimage_add]
  exact Measure.addHaar_submodule volume _ hne_top

/-- Uniqueness of the outward unit normal and offset on any local open half-ball in `ℝ^d`:
    if two open half-balls `{ y ∈ B(x, δ) | ⟪n₁, y - x⟫ < 0 }` and `{ y ∈ B(x, δ) | ⟪n₂, y - x⟫ < 0 }`
    coincide (with `‖n₁‖ = ‖n₂‖ = 1`, `δ > 0`), then `n₁ = n₂`! -/
lemma unit_normal_eq_of_open_halfBall_eq {d : ℕ} {x n₁ n₂ : EuclideanVec d}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ y ∈ Metric.ball x δ, ⟪n₁, y - x⟫_ℝ < 0 ↔ ⟪n₂, y - x⟫_ℝ < 0) :
    n₁ = n₂ := by
  have hlt_iff : ∀ u : EuclideanVec d, ⟪n₁, u⟫_ℝ < 0 ↔ ⟪n₂, u⟫_ℝ < 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set ε := δ / (2 * ‖u‖)
      have hε : 0 < ε := div_pos hδ (by positivity)
      have hy_ball : x + ε • u ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
        have : ε * ‖u‖ = δ / 2 := by dsimp only [ε]; field_simp [hunorm.ne']
        linarith
      have h1 := heq (x + ε • u) hy_ball
      rw [add_sub_cancel_left, inner_smul_right, inner_smul_right] at h1
      constructor <;> intro h'
      · have : ε * ⟪n₂, u⟫_ℝ < 0 := h1.mp (mul_neg_of_pos_of_neg hε h')
        nlinarith
      · have : ε * ⟪n₁, u⟫_ℝ < 0 := h1.mpr (mul_neg_of_pos_of_neg hε h')
        nlinarith
  have hn11 : ⟪n₁, n₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁]; norm_num
  have hn22 : ⟪n₂, n₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂]; norm_num
  let u : EuclideanVec d := n₂ - ⟪n₁, n₂⟫_ℝ • n₁
  have hu1 : ⟪n₁, u⟫_ℝ = 0 := by simp [u, inner_sub_right, inner_smul_right, hn₁]
  have hu2_np : ¬ ⟪n₂, u⟫_ℝ < 0 := by rw [← hlt_iff u, hu1]; exact lt_irrefl 0
  have hu2_nn : ¬ ⟪n₂, -u⟫_ℝ < 0 := by rw [← hlt_iff (-u), inner_neg_right, hu1, neg_zero]; exact lt_irrefl 0
  have hu2 : ⟪n₂, u⟫_ℝ = 0 := by rw [inner_neg_right] at hu2_nn; linarith
  have hsq : ⟪n₁, n₂⟫_ℝ ^ 2 = 1 := by
    have hcalc : ⟪n₂, u⟫_ℝ = 1 - ⟪n₁, n₂⟫_ℝ ^ 2 := by
      simp only [u, inner_sub_right, inner_smul_right, hn22, real_inner_comm n₂ n₁]; ring
    linarith
  have hpos : 0 < ⟪n₁, n₂⟫_ℝ := by
    have hneg : ⟪n₁, -n₁⟫_ℝ < 0 := by rw [inner_neg_right, hn11]; norm_num
    have hneg2 : ⟪n₂, -n₁⟫_ℝ < 0 := (hlt_iff (-n₁)).mp hneg
    rw [inner_neg_right, real_inner_comm] at hneg2; linarith
  have hin1 : ⟪n₁, n₂⟫_ℝ = 1 := by nlinarith
  have hnorm0 : ‖n₁ - n₂‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn₁, hn₂, hin1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Bundled data of a regular boundary seam chart on `HeronDouble P_Q` at `p ∈ B_reg`. -/
structure PolytopeSeamData {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    [CompactSpace (PathCompletion (polytopeOpenDomain Q))]
    (P : BoundaryPair (PathCompletion (polytopeOpenDomain Q)))
    (Sigma : Set (HeronDouble P)) where
  p : PathCompletion (polytopeOpenDomain Q)
  hpB : p ∈ PathCompletion.bdry (polytopeOpenDomain Q)
  r : ℝ
  hr : 0 < r
  n : EuclideanVec (k + 2)
  hn : ‖n‖ = 1
  hn_facet : IsAmbientFacetNormal Q n
  chart : FlatChart (HeronDouble P) Sigma (k + 2)
  hsource : chart.source = Metric.ball (HeronDouble.inl p : HeronDouble P) r
  htarget : chart.target = Metric.ball (PathCompletion.proj (polytopeOpenDomain Q) p) r
  htoFun_inl : ∀ (x : PathMetric (polytopeOpenDomain Q)),
    (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source →
      chart.toFun (HeronDouble.inl (PathCompletion.ofPt x)) = x.val
  htoFun_inr : ∀ (x : PathMetric (polytopeOpenDomain Q)),
    (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source →
      chart.toFun (HeronDouble.inr (PathCompletion.ofPt x)) =
        facetReflAffine n hn ⟪n, PathCompletion.proj (polytopeOpenDomain Q) p⟫_ℝ x.val
  htoFun_bdry : ∀ (q : PathCompletion (polytopeOpenDomain Q)),
    q ∈ PathCompletion.bdry (polytopeOpenDomain Q) →
    (HeronDouble.inl q : HeronDouble P) ∈ chart.source →
      chart.toFun (HeronDouble.inl q) = PathCompletion.proj (polytopeOpenDomain Q) q ∧
      ⟪n, PathCompletion.proj (polytopeOpenDomain Q) q - PathCompletion.proj (polytopeOpenDomain Q) p⟫_ℝ = 0
  hisom : ∀ a b : Metric.ball (HeronDouble.inl p : HeronDouble P) r,
    dist (chart.toFun a.1) (chart.toFun b.1) = dist a.1 b.1
  hin_half_inl : ∀ y ∈ Metric.ball (PathCompletion.proj (polytopeOpenDomain Q) p) r,
    ⟪n, y - PathCompletion.proj (polytopeOpenDomain Q) p⟫_ℝ < 0 →
      ∃ x : PathMetric (polytopeOpenDomain Q), x.val = y ∧
        (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source ∧
        chart.invFun y = HeronDouble.inl (PathCompletion.ofPt x)
  hin_half_inr : ∀ y ∈ Metric.ball (PathCompletion.proj (polytopeOpenDomain Q) p) r,
    0 < ⟪n, y - PathCompletion.proj (polytopeOpenDomain Q) p⟫_ℝ →
      ∃ x : PathMetric (polytopeOpenDomain Q),
        facetReflAffine n hn ⟪n, PathCompletion.proj (polytopeOpenDomain Q) p⟫_ℝ x.val = y ∧
        (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source ∧
        chart.invFun y = HeronDouble.inr (PathCompletion.ofPt x)
  hin_half_bdry : ∀ y ∈ Metric.ball (PathCompletion.proj (polytopeOpenDomain Q) p) r,
    ⟪n, y - PathCompletion.proj (polytopeOpenDomain Q) p⟫_ℝ = 0 →
      ∃ q : PathCompletion (polytopeOpenDomain Q), q ∈ PathCompletion.bdry (polytopeOpenDomain Q) ∧
        PathCompletion.proj (polytopeOpenDomain Q) q = y ∧
        (HeronDouble.inl q : HeronDouble P) ∈ chart.source ∧
        chart.invFun y = HeronDouble.inl q

/-- Canonical boundary pair `P_Q = (bdry D, isClosed, nonempty)` for `D = polytopeOpenDomain Q`. -/
noncomputable abbrev euclidBoundaryPair {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    [CompactSpace (PathCompletion (polytopeOpenDomain Q))]
    (hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty) :
    BoundaryPair (PathCompletion (polytopeOpenDomain Q)) where
  B := PathCompletion.bdry (polytopeOpenDomain Q)
  isClosed_B := PathCompletion.isClosed_bdry (polytopeOpenDomain Q)
  nonempty_B := hBne

/-- Canonical `ConeSpaceCore` for the Heron double of `Q : BoundedPolytope (k + 2) hd`. -/
noncomputable def euclideanDoubleCore {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    (hComp : CompactSpace (PathCompletion (polytopeOpenDomain Q)))
    (hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty)
    (hBreg_dense : PathCompletion.bdry (polytopeOpenDomain Q) ⊆
      closure { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })
    (hBreg_ne : { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }.Nonempty)
    (hX_len : IsRegularLengthSpace (PathCompletion (polytopeOpenDomain Q))
      (PathCompletion.bdry (polytopeOpenDomain Q) \
        { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }))
    (hClosed_sing : IsClosed (PathCompletion.bdry (polytopeOpenDomain Q) \
      { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })) : ConeSpaceCore :=
  let D := polytopeOpenDomain Q
  letI : CompactSpace (PathCompletion D) := hComp
  let P : BoundaryPair (PathCompletion D) := euclidBoundaryPair Q hBne
  letI : ConnectedSpace (PathCompletion D) := by
    rw [connectedSpace_iff_univ]
    exact (PathCompletion.isConnected_compl_bdry D).subset_closure (Set.subset_univ _)
      (by rw [(PathCompletion.dense_compl_bdry D).closure_eq])
  letI : ConnectedSpace (HeronDouble P) := HeronDouble.connectedSpace_of_connected P
  have hBreg_sub : { p | IsEuclidRegBdryPt D p } ⊆ P.B := fun _ hp => hp.1
  have hConnDense := HeronDouble.isConnected_and_dense_reg P hBreg_sub hBreg_ne
    (PathCompletion.isConnected_compl_bdry D) (PathCompletion.dense_compl_bdry D)
  { Carrier := HeronDouble P
    instMetric := inferInstance
    instCompact := inferInstance
    instConnected := inferInstance
    instMeas := inferInstance
    instBorel := inferInstance
    Sigma := HeronDouble.inl '' (P.B \ { p | IsEuclidRegBdryPt D p })
    isClosed_Sigma := HeronDouble.isClosed_inl_image P hClosed_sing
    isConnected_reg := hConnDense.1
    dense_reg := hConnDense.2
    isLengthSpace := HeronDouble.isRegularLengthSpace_heronDouble P hBreg_sub hBreg_dense hX_len
    vol := euclideanDoubleVol D P
    vol_sigma_zero := measure_mono_null (Set.image_mono Set.sdiff_subset)
      (euclideanDoubleVol_inl_bdry_zero D P rfl) }

/-- Complete bundled data for the oriented flat cone manifold double `D(Q)` (Proposition 2.6(a)),
    with `M.core.Carrier = HeronDouble (euclidBoundaryPair Q hBne)` definitionally (zero casts!). -/
structure PolytopeDoubleData {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega)) where
  hComp : CompactSpace (PathCompletion (polytopeOpenDomain Q))
  hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty
  hBreg_dense : PathCompletion.bdry (polytopeOpenDomain Q) ⊆
    closure { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }
  hBreg_ne : { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }.Nonempty
  hX_len : IsRegularLengthSpace (PathCompletion (polytopeOpenDomain Q))
    (PathCompletion.bdry (polytopeOpenDomain Q) \
      { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })
  hClosed_sing : IsClosed (PathCompletion.bdry (polytopeOpenDomain Q) \
    { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })
  n₀ : EuclideanVec (k + 2)
  hn₀ : ‖n₀‖ = 1
  hn₀_facet : IsAmbientFacetNormal Q n₀
  charts : Set (FlatChart (HeronDouble (@euclidBoundaryPair k Q hComp hBne))
    (HeronDouble.inl '' ((@euclidBoundaryPair k Q hComp hBne).B \
      { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })) (k + 2))
  oriented_atlas : FlatAtlasOriented charts
  vol_chart : ∀ c ∈ charts, ∀ A : Set (HeronDouble (@euclidBoundaryPair k Q hComp hBne)),
    MeasurableSet A → A ⊆ c.source →
      euclideanDoubleVol (polytopeOpenDomain Q) (@euclidBoundaryPair k Q hComp hBne) A =
        volume (c.toFun '' A)
  coneAt : ∀ p ∈ (euclideanDoubleCore Q hComp hBne hBreg_dense hBreg_ne hX_len hClosed_sing).Sigma,
    ∃ (link : ConeSpaceCore), IsSphericalConeMfd (k + 1) link ∧
      Nonempty (EuclideanConeChart (euclideanDoubleCore Q hComp hBne hBreg_dense hBreg_ne hX_len hClosed_sing) (k + 2) p link)
  hSigma_ne : (HeronDouble.inl '' ((@euclidBoundaryPair k Q hComp hBne).B \
    { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }) : Set (HeronDouble (@euclidBoundaryPair k Q hComp hBne))).Nonempty
  c₀ : FlatChart (HeronDouble (@euclidBoundaryPair k Q hComp hBne))
    (HeronDouble.inl '' ((@euclidBoundaryPair k Q hComp hBne).B \
      { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })) (k + 2)
  c_minus : FlatChart (HeronDouble (@euclidBoundaryPair k Q hComp hBne))
    (HeronDouble.inl '' ((@euclidBoundaryPair k Q hComp hBne).B \
      { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })) (k + 2)
  hc₀ : c₀ ∈ charts
  hc_minus : c_minus ∈ charts
  hvol_univ : euclideanDoubleVol (polytopeOpenDomain Q) (@euclidBoundaryPair k Q hComp hBne) Set.univ =
    2 * volume (interior Q.carrier)
  hc₀_src : c₀.source = HeronDouble.inl '' (@euclidBoundaryPair k Q hComp hBne).Bᶜ
  hc₀_tgt : c₀.target = interior Q.carrier
  hc₀_to : ∀ x : PathMetric (polytopeOpenDomain Q),
    c₀.toFun (HeronDouble.inl (PathCompletion.ofPt x)) = x.val
  hc_m_src : c_minus.source = HeronDouble.inr '' (@euclidBoundaryPair k Q hComp hBne).Bᶜ
  hc_m_tgt : c_minus.target = orthApply (reflOrth n₀ hn₀) '' interior Q.carrier
  hc_m_to : ∀ x : PathMetric (polytopeOpenDomain Q),
    c_minus.toFun (HeronDouble.inr (PathCompletion.ofPt x)) = orthApply (reflOrth n₀ hn₀) x.val
  hchart_class : ∀ c ∈ charts, c = c₀ ∨ c = c_minus ∨
    ∃ (S : @PolytopeSeamData k Q hComp (@euclidBoundaryPair k Q hComp hBne)
      (HeronDouble.inl '' ((@euclidBoundaryPair k Q hComp hBne).B \ { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }))),
      c = S.chart
  hfacet_lift : ∀ (z n_z : EuclideanVec (k + 2)) (h_z : ℝ),
    IsAmbientFacetPoint Q z n_z h_z →
    ∃ (S : @PolytopeSeamData k Q hComp (@euclidBoundaryPair k Q hComp hBne)
      (HeronDouble.inl '' ((@euclidBoundaryPair k Q hComp hBne).B \ { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }))),
      S.chart ∈ charts ∧ PathCompletion.proj (polytopeOpenDomain Q) S.p = z ∧ S.n = n_z
  htrans_all : ∀ c₁ ∈ charts, ∀ c₂ ∈ charts, ∀ x ∈ c₁.source ∩ c₂.source,
    ∃ (r : ℝ) (R : OrthGroup (EuclideanVec (k + 2))) (t : EuclideanVec (k + 2)),
      0 < r ∧ R ∈ orientPreservingSubgroup (facetReflectionGroup Q) ∧
      Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
      ∀ z ∈ Metric.ball x r, c₂.toFun z = orthApply R (c₁.toFun z) + t

/-- Extract the `FlatConeMfd (k + 2)` from `B : PolytopeDoubleData Q`. -/
noncomputable def PolytopeDoubleData.toFlatConeMfd {k : ℕ} {Q : BoundedPolytope (k + 2) (by omega)}
    (B : PolytopeDoubleData Q) : FlatConeMfd (k + 2) (by omega) where
  core := euclideanDoubleCore Q B.hComp B.hBne B.hBreg_dense B.hBreg_ne B.hX_len B.hClosed_sing
  charts := B.charts
  oriented_atlas := B.oriented_atlas
  vol_chart := B.vol_chart
  coneAt := B.coneAt

set_option maxHeartbeats 2000000 in
/-- Steps 1–4 of Proposition 2.6(a): local Euclidean cone charts at every frontier/boundary point,
    compactness of `PathCompletion D`, nonemptiness of `bdry D`, density of `B_reg`, and
    nonemptiness of `bdry D \ B_reg`. -/
private theorem polytope_bdry_cones_and_compact {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega)) :
    let D := polytopeOpenDomain Q
    ∃ (hComp : CompactSpace (PathCompletion D))
      (hBne : (PathCompletion.bdry D).Nonempty),
      (∀ x ∈ frontier D.U,
        ∃ (ρ : ℝ) (hρ : 0 < ρ) (s : ℕ) (_ : 0 < s) (Λ : Fin s → ProperSphericalDomain (k + 1)),
          (∀ a b : Fin s, a ≠ b → Disjoint (Λ a).U (Λ b).U) ∧
          ∃ (hiff : ∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
            x + r • ω.toSphere.1 ∈ D.U ↔ ∃ a : Fin s, ω ∈ (Λ a).U),
          ∀ a : Fin s,
            ∃ (hComp_a : CompactSpace (PathCompletion (Λ a).toOpenDomain))
              (p_a : PathCompletion D)
              (e_a : Metric.ball p_a (ρ / 2) ≃ ConePt (PathCompletion (Λ a).toOpenDomain) (ρ / 2)),
              p_a ∈ PathCompletion.bdry D ∧
              PathCompletion.proj D p_a = x ∧
              e_a ⟨p_a, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
              (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric (Λ a).toOpenDomain),
                ∃ hx : PathCompletion.ofPt (⟨x + r.1 • ω.val.toSphere.1,
                    (hiff r.1 r.2.1 (by linarith [r.2.2]) ω.val).mpr ⟨a, ω.mem⟩⟩ :
                    PathMetric D) ∈ Metric.ball p_a (ρ / 2),
                  e_a ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
              (∀ y₁ y₂ : Metric.ball p_a (ρ / 2), dist y₁.1 y₂.1 = euclideanConeDist (e_a y₁) (e_a y₂)) ∧
              (∀ y : Metric.ball p_a (ρ / 2),
                y.1 ∈ PathCompletion.bdry D ↔
                  e_a y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion (Λ a).toOpenDomain),
                    e_a y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry (Λ a).toOpenDomain)) ∧
      (∀ q ∈ PathCompletion.bdry D,
        ∃ (ρ : ℝ) (hρ : 0 < ρ) (Λ : ProperSphericalDomain (k + 1))
          (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
            PathCompletion.proj D q + r • ω.toSphere.1 ∈ D.U)
          (e : Metric.ball q (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2)),
          e ⟨q, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
          (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
            ∃ hx : PathCompletion.ofPt (⟨PathCompletion.proj D q + r.1 • ω.val.toSphere.1,
                hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
                PathMetric D) ∈ Metric.ball q (ρ / 2),
              e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
          (∀ y₁ y₂ : Metric.ball q (ρ / 2), dist y₁.1 y₂.1 = euclideanConeDist (e y₁) (e y₂)) ∧
          (∀ y : Metric.ball q (ρ / 2),
            y.1 ∈ PathCompletion.bdry D ↔
              e y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain),
                e y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry Λ.toOpenDomain)) ∧
      (PathCompletion.bdry D ⊆ closure { p | IsEuclidRegBdryPt D p }) ∧
      ({ p | IsEuclidRegBdryPt D p }.Nonempty) ∧
      ((PathCompletion.bdry D \ { p | IsEuclidRegBdryPt D p }).Nonempty) := by
  let D := polytopeOpenDomain Q
  obtain ⟨m, hyp_n, hyp_h, hhyp_unit, _, hhyp_compat⟩ := boundedPolytope_hyperplane_arrangement Q
  obtain ⟨x_f0, _, _, hf0⟩ := exists_ambientFacetPoint_of_boundedPolytope Q
  -- Step 1: Local Euclidean cone charts at every `x ∈ frontier D.U = frontier Q.carrier`!
  have hfront_cones : ∀ x ∈ frontier D.U,
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (s : ℕ) (_ : 0 < s) (Λ : Fin s → ProperSphericalDomain (k + 1)),
        (∀ a b : Fin s, a ≠ b → Disjoint (Λ a).U (Λ b).U) ∧
        ∃ (hiff : ∀ (r : ℝ), 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1),
          x + r • ω.toSphere.1 ∈ D.U ↔ ∃ a : Fin s, ω ∈ (Λ a).U),
        ∀ a : Fin s,
          ∃ (hComp_a : CompactSpace (PathCompletion (Λ a).toOpenDomain))
            (p_a : PathCompletion D)
            (e_a : Metric.ball p_a (ρ / 2) ≃ ConePt (PathCompletion (Λ a).toOpenDomain) (ρ / 2)),
            p_a ∈ PathCompletion.bdry D ∧
            PathCompletion.proj D p_a = x ∧
            e_a ⟨p_a, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
            (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric (Λ a).toOpenDomain),
              ∃ hx : PathCompletion.ofPt (⟨x + r.1 • ω.val.toSphere.1,
                  (hiff r.1 r.2.1 (by linarith [r.2.2]) ω.val).mpr ⟨a, ω.mem⟩⟩ :
                  PathMetric D) ∈ Metric.ball p_a (ρ / 2),
                e_a ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
            (∀ y₁ y₂ : Metric.ball p_a (ρ / 2), dist y₁.1 y₂.1 = euclideanConeDist (e_a y₁) (e_a y₂)) ∧
            (∀ y : Metric.ball p_a (ρ / 2),
              y.1 ∈ PathCompletion.bdry D ↔
                e_a y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion (Λ a).toOpenDomain),
                  e_a y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry (Λ a).toOpenDomain) := by
    intro x hx
    have hxQ : x ∈ frontier Q.carrier := (frontier_interior_polytope Q) ▸ hx
    obtain ⟨ρ, hρ, hρ_le, s, hs, Λ, _, hdisj, hiff⟩ :=
      euclid_local_conical_decomp Q hyp_n hyp_h hhyp_unit hhyp_compat hxQ
    refine ⟨ρ, hρ, s, hs, Λ, hdisj, hiff, fun a => ?_⟩
    obtain ⟨hComp_a, _, _, _, _, _, _⟩ := spherical_domain_double_data k (Λ a)
    letI : CompactSpace (PathCompletion (Λ a).toOpenDomain) := hComp_a
    have hx_notU : x ∉ D.U := fun hxU => hx.2 (by rw [D.isOpen_U.interior_eq]; exact hxU)
    have hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ (Λ a).U → x + r • ω.toSphere.1 ∈ D.U :=
      fun r hr0 hr ω hω => (hiff r hr0 hr ω).mpr ⟨a, hω⟩
    have hclopen_a : ∀ (u v : EuclideanVec (k + 2)),
        (∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • u + (t : ℝ) • v ∈ Metric.ball x (2 * ρ) ∩ D.U) →
        (∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧ ω ∈ (Λ a).U ∧ u = x + r • ω.toSphere.1) →
        ∀ t : Set.Icc (0 : ℝ) 1, ∃ (r : ℝ) (ω : ArcSphere (k + 1)), 0 < r ∧ r < 2 * ρ ∧
          ω ∈ (Λ a).U ∧ (1 - (t : ℝ)) • u + (t : ℝ) • v = x + r • ω.toSphere.1 := by
      intro u v hseg ⟨ru, ωu, hru0, hru, hωu, hu_eq⟩ t
      let seg : Set.Icc (0 : ℝ) 1 → EuclideanVec (k + 2) := fun s => (1 - (s : ℝ)) • u + (s : ℝ) • v
      have hseg_ne : ∀ s : Set.Icc (0 : ℝ) 1, seg s - x ≠ 0 := fun s h0 =>
        hx_notU ((sub_eq_zero.mp h0) ▸ (hseg s).2)
      let dir : Set.Icc (0 : ℝ) 1 → ArcSphere (k + 1) := fun s =>
        ⟨⟨‖seg s - x‖⁻¹ • (seg s - x), by
          have hp : 0 < ‖seg s - x‖ := norm_pos_iff.mpr (hseg_ne s)
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
            inv_mul_cancel₀ hp.ne']⟩⟩
      have hdir_cont : Continuous dir := by
        have hseg_cont : Continuous (fun s : Set.Icc (0 : ℝ) 1 => seg s - x) :=
          (((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
            (continuous_subtypeVal.smul continuous_const)).sub continuous_const
        exact (ArcSphere.toSphereHomeo (k + 1)).symm.continuous.comp
          ((((continuous_norm.comp hseg_cont).inv₀ fun s => norm_ne_zero_iff.mpr (hseg_ne s)).smul
            hseg_cont).subtype_mk _)
      have hdir_in : ∀ τ : Set.Icc (0 : ℝ) 1, ∃ b : Fin s, dir τ ∈ (Λ b).U := fun τ => by
        have hpos : 0 < ‖seg τ - x‖ := norm_pos_iff.mpr (hseg_ne τ)
        have hlt : ‖seg τ - x‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using (hseg τ).1
        have heq : x + ‖seg τ - x‖ • (dir τ).toSphere.1 = seg τ := by
          simp only [dir, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
        exact (hiff _ hpos hlt (dir τ)).mp (heq.symm ▸ (hseg τ).2)
      let S : Set (Set.Icc (0 : ℝ) 1) := dir ⁻¹' (Λ a).U
      have hS_open : IsOpen S := (Λ a).isOpen_U.preimage hdir_cont
      have hSc_open : IsOpen Sᶜ := by
        have hceq : Sᶜ = ⋃ (b : Fin s) (_ : b ≠ a), dir ⁻¹' (Λ b).U := by
          ext τ; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, S]
          constructor
          · intro hna; obtain ⟨b, hb⟩ := hdir_in τ
            exact ⟨b, fun h => hna (h ▸ hb), hb⟩
          · rintro ⟨b, hne, hb⟩ ha'; exact Set.disjoint_left.mp (hdisj b a hne) hb ha'
        rw [hceq]
        exact isOpen_iUnion fun b => isOpen_iUnion fun _ => (Λ b).isOpen_U.preimage hdir_cont
      have h0_mem : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
        have hdir0 : dir ⟨0, le_rfl, zero_le_one⟩ = ωu := by
          apply ArcSphere.ext; apply Subtype.ext
          have hs0 : seg ⟨0, le_rfl, zero_le_one⟩ - x = ru • ωu.toSphere.1 := by
            simp only [seg, hu_eq, sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel_left]
          have hnorm : ‖seg ⟨0, le_rfl, zero_le_one⟩ - x‖ = ru := by
            rw [hs0, norm_smul, Real.norm_of_nonneg hru0.le, ωu.norm_vec, mul_one]
          change ‖seg ⟨0, le_rfl, zero_le_one⟩ - x‖⁻¹ • (seg ⟨0, le_rfl, zero_le_one⟩ - x) = ωu.toSphere.1
          rw [hnorm, hs0, smul_smul, inv_mul_cancel₀ hru0.ne', one_smul]
        change dir ⟨0, le_rfl, zero_le_one⟩ ∈ (Λ a).U; rwa [hdir0]
      haveI : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
      have hS_univ : S = Set.univ := by
        rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ with hemp | huniv
        · exfalso; rw [hemp] at h0_mem; exact h0_mem
        · exact huniv
      have ht_mem : dir t ∈ (Λ a).U := by
        have : t ∈ S := by rw [hS_univ]; trivial
        exact this
      have hpos : 0 < ‖seg t - x‖ := norm_pos_iff.mpr (hseg_ne t)
      have hlt : ‖seg t - x‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using (hseg t).1
      refine ⟨‖seg t - x‖, dir t, hpos, hlt, ht_mem, ?_⟩
      change seg t = x + ‖seg t - x‖ • (dir t).toSphere.1
      simp only [dir, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
    obtain ⟨p_a, e_a, hp_B, hp_proj, he_apex, he_ofPt, he_isom, he_bdry⟩ :=
      euclid_completion_cone_chart D x hx_notU hρ hρ_le (Λ a).toOpenDomain (Λ a).nonempty_U hC_sub
        (fun u v _ => hclopen_a u v)
    exact ⟨hComp_a, p_a, e_a, hp_B, hp_proj, he_apex, he_ofPt, he_isom, he_bdry⟩
  -- Step 2: Every `q ∈ bdry D` is the apex of a Euclidean cone chart over some `ProperSphericalDomain (k + 1)`!
  have hbdry_cone : ∀ q ∈ PathCompletion.bdry D,
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (Λ : ProperSphericalDomain (k + 1))
        (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
          PathCompletion.proj D q + r • ω.toSphere.1 ∈ D.U)
        (e : Metric.ball q (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2)),
        e ⟨q, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
        (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
          ∃ hx : PathCompletion.ofPt (⟨PathCompletion.proj D q + r.1 • ω.val.toSphere.1,
              hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
              PathMetric D) ∈ Metric.ball q (ρ / 2),
            e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
        (∀ y₁ y₂ : Metric.ball q (ρ / 2), dist y₁.1 y₂.1 = euclideanConeDist (e y₁) (e y₂)) ∧
        (∀ y : Metric.ball q (ρ / 2),
          y.1 ∈ PathCompletion.bdry D ↔
            e y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain),
              e y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry Λ.toOpenDomain) := by
    intro q hqB
    set x := PathCompletion.proj D q
    have hx : x ∈ frontier D.U := PathCompletion.proj_mem_frontier_of_mem_bdry D hqB
    obtain ⟨ρ, hρ, s, hs, Λ, _, hiff, hcones⟩ := hfront_cones x hx
    choose hComp_a p_a e_a hp_B hp_proj he_apex he_ofPt he_isom he_bdry using hcones
    have hex_seq : ∀ n : ℕ, ∃ (z : PathMetric D) (a : Fin s),
        dist (PathCompletion.ofPt z) q < min (ρ / 4) (1 / ((n : ℝ) + 1)) ∧
        dist (PathCompletion.ofPt z) (p_a a) = dist z.val x := by
      intro n
      set ε := min (ρ / 4) (1 / ((n : ℝ) + 1))
      have hε : 0 < ε := lt_min (by positivity) (by positivity)
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D) q) ε hε
      rw [dist_comm] at hz
      have hz_x : dist z.val x < ρ / 4 := by
        calc dist z.val x = dist (PathCompletion.proj D (PathCompletion.ofPt z)) x := by rw [PathCompletion.proj_ofPt]
          _ ≤ dist (PathCompletion.ofPt z) q := PathCompletion.dist_proj_le _ _
          _ < ε := hz
          _ ≤ ρ / 4 := min_le_left _ _
      have hz_ne : z.val ≠ x := fun h => hx.2 (by rw [D.isOpen_U.interior_eq, ← h]; exact z.mem)
      set r := ‖z.val - x‖
      have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
      have hr_eq : r = dist z.val x := (dist_eq_norm z.val x).symm
      let ω : ArcSphere (k + 1) := ⟨⟨r⁻¹ • (z.val - x), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']⟩⟩
      have hz_eq : z.val = x + r • ω.toSphere.1 := by simp only [ω, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
      have hr_lt : r < ρ / 2 := by linarith
      obtain ⟨a, hωa⟩ := (hiff r hr0 (by linarith) ω).mp (hz_eq ▸ z.mem)
      obtain ⟨hx_ball, he_eq⟩ := he_ofPt a ⟨r, hr0, hr_lt⟩ ⟨ω, hωa⟩
      have hz_pt : (⟨x + r • ω.toSphere.1, (hiff r hr0 (by linarith) ω).mpr ⟨a, hωa⟩⟩ : PathMetric D) = z := PathMetric.ext hz_eq.symm
      have hd_pa : dist (PathCompletion.ofPt z) (p_a a) = r := by
        have h := he_isom a ⟨PathCompletion.ofPt _, hx_ball⟩ ⟨p_a a, Metric.mem_ball_self (half_pos hρ)⟩
        simp only [he_eq, he_apex a, euclideanConeDist] at h
        rw [hz_pt] at h; exact h
      exact ⟨z, a, hz, hd_pa.trans hr_eq⟩
    choose zseq aseq hz_dist hz_pa using hex_seq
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
    exact ⟨ρ, hρ, Λ a, fun r hr0 hr ω hω => (hiff r hr0 hr ω).mpr ⟨a, hω⟩,
      e_a a, he_apex a, he_ofPt a, he_isom a, he_bdry a⟩
  -- Step 3: Compactness of `PathCompletion D`!
  have hComp : CompactSpace (PathCompletion D) := by
    rw [← isCompact_univ_iff]
    have hloc_comp : ∀ x ∈ closure D.U, ∃ (δ : ℝ) (_ : 0 < δ) (K : Set (PathCompletion D)),
        IsCompact K ∧ PathCompletion.proj D ⁻¹' Metric.ball x δ ⊆ K := by
      intro x hx_cl
      by_cases hxU : x ∈ D.U
      · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp D.isOpen_U x hxU
        set δ := r₀ / 2
        have hδ : 0 < δ := half_pos hr₀
        have h2δ_sub : Metric.ball x (2 * δ) ⊆ D.U := by rw [show 2 * δ = r₀ by dsimp only [δ]; ring]; exact hball
        have hcl_sub : Metric.closedBall x δ ⊆ D.U :=
          (Metric.closedBall_subset_ball (by linarith)).trans h2δ_sub
        let ι : Metric.closedBall x δ → PathCompletion D :=
          fun y => PathCompletion.ofPt ⟨y.1, hcl_sub y.2⟩
        have hι_cont : Continuous ι :=
          (PathCompletion.isometry_ofPt D).continuous.comp
            ((PathMetric.toSubtypeHomeo D).symm.continuous.comp
              (continuous_subtypeVal.subtype_mk fun y => hcl_sub y.2))
        have hK_comp : IsCompact (ι '' Set.univ) := by
          have : CompactSpace (Metric.closedBall x δ) :=
            isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall x δ)
          exact isCompact_univ.image hι_cont
        refine ⟨δ, hδ, ι '' Set.univ, hK_comp, fun q hq => ?_⟩
        have hqU : PathCompletion.proj D q ∈ D.U := h2δ_sub (Metric.ball_subset_ball (by linarith) hq)
        obtain ⟨z, hz⟩ : q ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) :=
          (PathCompletion.range_ofPt_eq_preimage D).symm ▸ hqU
        have hz_ball : z.val ∈ Metric.ball x δ := by
          simpa [Set.mem_preimage, ← hz, PathCompletion.proj_ofPt] using hq
        have hz_cl : z.val ∈ Metric.closedBall x δ := Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz_ball).le
        refine ⟨⟨z.val, hz_cl⟩, Set.mem_univ _, ?_⟩
        change PathCompletion.ofPt ⟨z.val, hcl_sub hz_cl⟩ = q
        rw [← hz]
      · have hx_fr : x ∈ frontier D.U := ⟨hx_cl, by rwa [D.isOpen_U.interior_eq]⟩
        obtain ⟨ρ, hρ, s, hs, Λ, _, hiff, hcones⟩ := hfront_cones x hx_fr
        choose hComp_a p_a e_a hp_B hp_proj he_apex he_ofPt he_isom he_bdry using hcones
        let K : Set (PathCompletion D) := ⋃ a : Fin s, Metric.closedBall (p_a a) (ρ / 4)
        have hK_comp : IsCompact K := isCompact_iUnion fun a => by
          letI : CompactSpace (PathCompletion (Λ a).toOpenDomain) := hComp_a a
          haveI : Nonempty (PathCompletion (Λ a).toOpenDomain) :=
            let ⟨ω, hω⟩ := (Λ a).nonempty_U; ⟨PathCompletion.ofPt ⟨ω, hω⟩⟩
          have h := isCompact_closedBall_of_euclideanCone (half_pos hρ) (e_a a) (he_apex a) (he_isom a)
          simpa [show ρ / 2 / 2 = ρ / 4 by ring] using h
        refine ⟨ρ / 4, by positivity, K, hK_comp, fun q hq => ?_⟩
        have hq_dist : dist (PathCompletion.proj D q) x < ρ / 4 := Metric.mem_ball.mp hq
        set gap := ρ / 4 - dist (PathCompletion.proj D q) x
        have hgap : 0 < gap := sub_pos.mpr hq_dist
        have hex_seq : ∀ n : ℕ, ∃ (z : PathMetric D) (a : Fin s),
            dist (PathCompletion.ofPt z) q < min gap (1 / ((n : ℝ) + 1)) ∧
            dist (PathCompletion.ofPt z) (p_a a) < ρ / 4 := by
          intro n
          set ε := min gap (1 / ((n : ℝ) + 1))
          have hε : 0 < ε := lt_min hgap (by positivity)
          obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp ((PathCompletion.denseRange_ofPt D) q) ε hε
          rw [dist_comm] at hz
          have hz_x : dist z.val x < ρ / 4 := by
            have h1 : dist z.val (PathCompletion.proj D q) < ρ / 4 - dist (PathCompletion.proj D q) x :=
              lt_of_le_of_lt (by simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt z) q)
                (lt_of_lt_of_le hz (min_le_left _ _))
            linarith [dist_triangle z.val (PathCompletion.proj D q) x]
          have hz_ne : z.val ≠ x := fun h => hxU (h ▸ z.mem)
          set r := ‖z.val - x‖
          have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
          have hr_eq : r = dist z.val x := (dist_eq_norm z.val x).symm
          let ω : ArcSphere (k + 1) := ⟨⟨r⁻¹ • (z.val - x), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']⟩⟩
          have hz_eq : z.val = x + r • ω.toSphere.1 := by simp only [ω, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
          obtain ⟨a, hωa⟩ := (hiff r hr0 (by linarith) ω).mp (hz_eq ▸ z.mem)
          obtain ⟨hx_ball, he_eq⟩ := he_ofPt a ⟨r, hr0, by linarith⟩ ⟨ω, hωa⟩
          have hz_pt : (⟨x + r • ω.toSphere.1, (hiff r hr0 (by linarith) ω).mpr ⟨a, hωa⟩⟩ : PathMetric D) = z := PathMetric.ext hz_eq.symm
          have hd_pa : dist (PathCompletion.ofPt z) (p_a a) = r := by
            have h := he_isom a ⟨PathCompletion.ofPt _, hx_ball⟩ ⟨p_a a, Metric.mem_ball_self (half_pos hρ)⟩
            simp only [he_eq, he_apex a, euclideanConeDist] at h; rw [hz_pt] at h; exact h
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
    have hcl_comp : IsCompact (closure D.U) := by
      change IsCompact (closure (interior Q.carrier)); rw [Q.closure_interior_eq]; exact isCompact_polytope_carrier Q
    have hcov : closure D.U ⊆ ⋃ x : closure D.U, Metric.ball x.1 (δ x) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
    obtain ⟨F, hF⟩ := hcl_comp.elim_finite_subcover (fun x : closure D.U => Metric.ball x.1 (δ x))
      (fun x => Metric.isOpen_ball) hcov
    have huniv_sub : (Set.univ : Set (PathCompletion D)) ⊆ ⋃ x ∈ F, K x := fun q _ => by
      obtain ⟨x, hxF, hqx⟩ := Set.mem_iUnion₂.mp (hF (PathCompletion.proj_mem_closure D q))
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, hK_sub x hqx⟩
    exact (F.isCompact_biUnion fun x _ => hK_comp x).of_isClosed_subset isClosed_univ huniv_sub
  letI : CompactSpace (PathCompletion D) := hComp
  -- Step 4: Nonemptiness of `bdry D`, density of `B_reg`, and nonemptiness of `Sigma`!
  have hBne : (PathCompletion.bdry D).Nonempty := by
    have hx_fr : x_f0 ∈ frontier D.U := (frontier_interior_polytope Q).symm ▸ hf0.2.1
    obtain ⟨_, _, _, hs, _, _, _, hcones⟩ := hfront_cones x_f0 hx_fr
    obtain ⟨_, p₀, _, hp₀B, _, _, _, _, _⟩ := hcones ⟨0, hs⟩
    exact ⟨p₀, hp₀B⟩
  have hBreg_dense : PathCompletion.bdry D ⊆ closure { p | IsEuclidRegBdryPt D p } := by
    intro q hqB
    obtain ⟨ρ, hρ, Λ, hC_sub, e, he_apex, he_ofPt, he_isom, he_bdry⟩ := hbdry_cone q hqB
    obtain ⟨_, _, _, ⟨ζ, hζReg⟩, _, _, _⟩ := spherical_domain_double_data k Λ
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
    · exact (isEuclidRegBdryPt_iff_cone D Λ hρ hC_sub e he_apex he_ofPt he_isom he_bdry r_sub hζB).mpr hζReg
    · rw [dist_comm]
      have h := he_isom (e.symm (some (r_sub, ζ))) ⟨q, Metric.mem_ball_self (half_pos hρ)⟩
      simp only [e.apply_symm_apply, he_apex, euclideanConeDist] at h
      rw [h]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hBreg_ne : { p | IsEuclidRegBdryPt D p }.Nonempty := by
    obtain ⟨q, hqB⟩ := hBne
    obtain ⟨q', hq'reg, _⟩ := Metric.mem_closure_iff.mp (hBreg_dense hqB) 1 one_pos
    exact ⟨q', hq'reg⟩
  have hSing_ne : (PathCompletion.bdry D \ { p | IsEuclidRegBdryPt D p }).Nonempty := by
    obtain ⟨x_sing, hx_sing_fr, hnot_half⟩ := exists_nonHemisphere_frontier_euclid Q
    have hx_fr : x_sing ∈ frontier D.U := (frontier_interior_polytope Q).symm ▸ hx_sing_fr
    obtain ⟨_, _, _, hs, _, _, _, hcones⟩ := hfront_cones x_sing hx_fr
    obtain ⟨_, p_sing, _, hpB, hp_proj, _, _, _, _⟩ := hcones ⟨0, hs⟩
    refine ⟨p_sing, hpB, fun hreg => ?_⟩
    rcases hreg with ⟨_, ρ, hρ, n, hn, e, _, he_isom, he_B, he_ofPt⟩
    have hhyp := (isEuclidRegBdryPt_halfSpace_hyp hρ e he_isom he_B he_ofPt).1
    rw [hp_proj] at hhyp
    exact hnot_half n hn ρ hρ fun y ⟨hy_ball, hy_neg⟩ => interior_subset (hhyp y hy_ball hy_neg)
  exact ⟨hComp, hBne, hfront_cones, hbdry_cone, hBreg_dense, hBreg_ne, hSing_ne⟩

set_option maxHeartbeats 2000000 in
/-- Step 7 of Proposition 2.6(a): construct a `PolytopeSeamData` flat chart at any regular
    boundary point `p ∈ B_reg D`. -/
private theorem polytope_seam_of_reg {k m : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    [hComp : CompactSpace (PathCompletion (polytopeOpenDomain Q))]
    (hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty)
    (hyp_n : Fin m → EuclideanVec (k + 2)) (hyp_h : Fin m → ℝ)
    (hhyp_unit : ∀ i, ‖hyp_n i‖ = 1)
    (hhyp_dist : ∀ i j : Fin m, i ≠ j →
      { y : EuclideanVec (k + 2) | ⟪hyp_n i, y⟫_ℝ = hyp_h i } ≠
      { y : EuclideanVec (k + 2) | ⟪hyp_n j, y⟫_ℝ = hyp_h j })
    (hhyp_compat : ∀ σ : Fin m → Bool,
      let C : Set (EuclideanVec (k + 2)) :=
        { y | ∀ i, if σ i then ⟪hyp_n i, y⟫_ℝ < hyp_h i else hyp_h i < ⟪hyp_n i, y⟫_ℝ }
      C ⊆ interior Q.carrier ∨ Disjoint C Q.carrier) :
    let D := polytopeOpenDomain Q
    let P := euclidBoundaryPair Q hBne
    let Sigma : Set (HeronDouble P) := HeronDouble.inl '' (P.B \ { p | IsEuclidRegBdryPt D p })
    ∀ p : PathCompletion D, IsEuclidRegBdryPt D p →
      ∃ S : PolytopeSeamData Q P Sigma, S.p = p ∧
        (∀ (n_cand : EuclideanVec (k + 2)) (r_cand : ℝ), ‖n_cand‖ = 1 → 0 < r_cand →
          (∀ y ∈ Metric.ball (PathCompletion.proj D p) r_cand,
            y ∈ interior Q.carrier ↔ ⟪n_cand, y - PathCompletion.proj D p⟫_ℝ < 0) →
          S.n = n_cand) := by
  intro D P Sigma p hpReg
  rcases hpReg with ⟨hpB, ρ, hρ, n, hn, e, he_center, he_isom, he_B, he_ofPt⟩
  let x_p := PathCompletion.proj D p
  let h_p := ⟪n, x_p⟫_ℝ
  have hhyp := isEuclidRegBdryPt_halfSpace_hyp hρ e he_isom he_B he_ofPt
  have hn_facet : IsAmbientFacetNormal Q n := by
    have hloc := local_hemisphere_hyperplane_and_facet Q hyp_n hyp_h hhyp_unit hhyp_dist hhyp_compat
      hn (half_pos hρ) (fun y hy hlt => hhyp.1 y (by rw [show 2 * (ρ / 2) = ρ by ring] at hy; exact hy) hlt)
      (fun y hy h0 => by rw [← frontier_interior_polytope Q]; exact hhyp.2 y (by rw [show 2 * (ρ / 2) = ρ by ring] at hy; exact hy) h0)
    exact hloc.2.1
  let e_h : Metric.ball p ρ ≃ { y : EuclideanVec (k + 2) // y ∈ Metric.ball x_p ρ ∧ ⟪n, y⟫_ℝ ≤ h_p } :=
    e.trans
      { toFun := fun y => ⟨y.1, Metric.mem_ball.mpr y.2.1, by
          have := y.2.2; rw [inner_sub_right] at this; linarith⟩
        invFun := fun y => ⟨y.1, Metric.mem_ball.mp y.2.1, by
          rw [inner_sub_right]; linarith [y.2.2]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have heh_B : ∀ a : Metric.ball p ρ, a.1 ∈ P.B ↔ ⟪n, (e_h a).1⟫_ℝ = h_p := fun a => by
    change a.1 ∈ PathCompletion.bdry D ↔ ⟪n, (e a).1⟫_ℝ = h_p
    rw [he_B a, inner_sub_right, sub_eq_zero]
  obtain ⟨φ, hφ_inl, hφ_inr, hφ_isom⟩ := HeronDouble.heronDouble_euclideanHalfBall P hpB hρ hn
    (rfl : ⟪n, x_p⟫_ℝ = h_p) e_h he_center he_isom heh_B
  have hnot_sig : (HeronDouble.inl p : HeronDouble P) ∉ Sigma := by
    rintro ⟨q, ⟨_, hnr⟩, heq⟩
    have hqp : q = p := (HeronDouble.mk_eq_iff.mp heq).1
    exact hnr (hqp ▸ ⟨hpB, ρ, hρ, n, hn, e, he_center, he_isom, he_B, he_ofPt⟩)
  have hSig_closed : IsClosed Sigma := HeronDouble.isClosed_inl_image P (isClosed_euclidSing D)
  obtain ⟨r_open, hr_open, hball_open⟩ := Metric.isOpen_iff.mp hSig_closed.isOpen_compl
    (HeronDouble.inl p) hnot_sig
  set r := min (ρ / 2) r_open
  have hr : 0 < r := lt_min (half_pos hρ) hr_open
  have hr_le : r ≤ ρ / 2 := min_le_left _ _
  have hφ_center : (φ ⟨HeronDouble.inl p, Metric.mem_ball_self (half_pos hρ)⟩).1 = x_p := by
    simpa [e_h, he_center] using hφ_inl ⟨p, Metric.mem_ball_self (half_pos hρ)⟩
  let ch_toFun : HeronDouble P → EuclideanVec (k + 2) := fun z =>
    if hz : z ∈ Metric.ball (HeronDouble.inl p : HeronDouble P) (ρ / 2) then (φ ⟨z, hz⟩).1 else x_p
  let ch_invFun : EuclideanVec (k + 2) → HeronDouble P := fun y =>
    if hy : y ∈ Metric.ball x_p (ρ / 2) then (φ.symm ⟨y, hy⟩).1 else HeronDouble.inl p
  have hisom_r : ∀ a b : Metric.ball (HeronDouble.inl p : HeronDouble P) r,
      dist (ch_toFun a.1) (ch_toFun b.1) = dist a.1 b.1 := fun a b => by
    have ha : a.1 ∈ Metric.ball (HeronDouble.inl p : HeronDouble P) (ρ / 2) := Metric.ball_subset_ball hr_le a.2
    have hb : b.1 ∈ Metric.ball (HeronDouble.inl p : HeronDouble P) (ρ / 2) := Metric.ball_subset_ball hr_le b.2
    simp only [ch_toFun, ha, hb, ↓reduceDIte]
    exact (hφ_isom ⟨a.1, ha⟩ ⟨b.1, hb⟩).symm
  let chart : FlatChart (HeronDouble P) Sigma (k + 2) :=
    { source := Metric.ball (HeronDouble.inl p : HeronDouble P) r
      target := Metric.ball x_p r
      isOpen_source := Metric.isOpen_ball
      isOpen_target := Metric.isOpen_ball
      disjoint_sigma := Set.disjoint_left.mpr fun z hz => hball_open (Metric.ball_subset_ball (min_le_right _ _) hz)
      toFun := ch_toFun
      invFun := ch_invFun
      mapsTo := fun z hz => by
        rw [Metric.mem_ball]
        have h := hisom_r ⟨z, hz⟩ ⟨HeronDouble.inl p, Metric.mem_ball_self hr⟩
        have hp0 : ch_toFun (HeronDouble.inl p) = x_p := by simp [ch_toFun, half_pos hρ, hφ_center]
        rw [hp0] at h; rw [h]; exact Metric.mem_ball.mp hz
      invMapsTo := fun y hy => by
        have hy' : y ∈ Metric.ball x_p (ρ / 2) := Metric.ball_subset_ball hr_le hy
        rw [Metric.mem_ball]
        change dist (if hy'' : y ∈ Metric.ball x_p (ρ / 2) then (φ.symm ⟨y, hy''⟩).1 else HeronDouble.inl p) (HeronDouble.inl p) < r
        rw [dif_pos hy']
        have h := hφ_isom (φ.symm ⟨y, hy'⟩) ⟨HeronDouble.inl p, Metric.mem_ball_self (half_pos hρ)⟩
        have heq : (φ (φ.symm ⟨y, hy'⟩)).1 = y := congrArg Subtype.val (φ.apply_symm_apply _)
        rw [h, heq, hφ_center]; exact Metric.mem_ball.mp hy
      left_inv := fun z hz => by
        have hz' : z ∈ Metric.ball (HeronDouble.inl p : HeronDouble P) (ρ / 2) := Metric.ball_subset_ball hr_le hz
        have hy' : (φ ⟨z, hz'⟩).1 ∈ Metric.ball x_p (ρ / 2) := (φ ⟨z, hz'⟩).2
        simp only [ch_toFun, hz', ↓reduceDIte, ch_invFun, hy']
        have hsub : (⟨(φ ⟨z, hz'⟩).1, hy'⟩ : Metric.ball x_p (ρ / 2)) = φ ⟨z, hz'⟩ := Subtype.ext rfl
        rw [hsub, φ.symm_apply_apply]
      right_inv := fun y hy => by
        have hy' : y ∈ Metric.ball x_p (ρ / 2) := Metric.ball_subset_ball hr_le hy
        have hz' : (φ.symm ⟨y, hy'⟩).1 ∈ Metric.ball (HeronDouble.inl p : HeronDouble P) (ρ / 2) := (φ.symm ⟨y, hy'⟩).2
        simp only [ch_invFun, hy', ↓reduceDIte, ch_toFun, hz']
        have hsub : (⟨(φ.symm ⟨y, hy'⟩).1, hz'⟩ : Metric.ball (HeronDouble.inl p : HeronDouble P) (ρ / 2)) =
            φ.symm ⟨y, hy'⟩ := Subtype.ext rfl
        rw [hsub, φ.apply_symm_apply]
      continuousOn_invFun := by
        intro y hy
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)),
          self_mem_nhdsWithin] with w hw_ε hw_r
        have hy' : y ∈ Metric.ball x_p (ρ / 2) := Metric.ball_subset_ball hr_le hy
        have hw' : w ∈ Metric.ball x_p (ρ / 2) := Metric.ball_subset_ball hr_le hw_r
        simp only [ch_invFun, hy', hw', ↓reduceDIte]
        rw [hφ_isom (φ.symm ⟨w, hw'⟩) (φ.symm ⟨y, hy'⟩)]
        have h1 : (φ (φ.symm ⟨w, hw'⟩)).1 = w := congrArg Subtype.val (φ.apply_symm_apply _)
        have h2 : (φ (φ.symm ⟨y, hy'⟩)).1 = y := congrArg Subtype.val (φ.apply_symm_apply _)
        rw [h1, h2]; exact Metric.mem_ball.mp hw_ε
      localIsom := fun z hz => by
        obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
        exact ⟨δ, hδ, hsub, fun a ha b hb => hisom_r ⟨a, hsub ha⟩ ⟨b, hsub hb⟩⟩ }
  have hto_inl : ∀ (x : PathMetric D), (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source →
      chart.toFun (HeronDouble.inl (PathCompletion.ofPt x)) = x.val := fun x hx => by
    have hx' : (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ Metric.ball (HeronDouble.inl p) (ρ / 2) :=
      Metric.ball_subset_ball hr_le hx
    have hxp : PathCompletion.ofPt x ∈ Metric.ball p (ρ / 2) := by
      rw [Metric.mem_ball] at hx' ⊢; rwa [HeronDouble.dist_inl_inl] at hx'
    change ch_toFun _ = _; simp only [ch_toFun, hx', ↓reduceDIte]
    have h1 := hφ_inl ⟨PathCompletion.ofPt x, hxp⟩
    simpa [e_h, he_ofPt x (Metric.ball_subset_ball (half_le_self hρ.le) hxp)] using h1
  have hto_inr : ∀ (x : PathMetric D), (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source →
      chart.toFun (HeronDouble.inr (PathCompletion.ofPt x)) = facetReflAffine n hn h_p x.val := fun x hx => by
    have hx' : (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P) ∈ Metric.ball (HeronDouble.inl p) (ρ / 2) :=
      Metric.ball_subset_ball hr_le hx
    have hxp : PathCompletion.ofPt x ∈ Metric.ball p (ρ / 2) := by
      rw [Metric.mem_ball] at hx' ⊢
      rwa [HeronDouble.dist_inr_inl, HeronDouble.crossDist_eq_dist_of_mem_right P _ hpB] at hx'
    change ch_toFun _ = _; simp only [ch_toFun, hx', ↓reduceDIte]
    have h1 := hφ_inr ⟨PathCompletion.ofPt x, hxp⟩
    simpa [e_h, he_ofPt x (Metric.ball_subset_ball (half_le_self hρ.le) hxp)] using h1
  have hto_bdry : ∀ (q : PathCompletion D), q ∈ PathCompletion.bdry D →
      (HeronDouble.inl q : HeronDouble P) ∈ chart.source →
        chart.toFun (HeronDouble.inl q) = PathCompletion.proj D q ∧ ⟪n, PathCompletion.proj D q - x_p⟫_ℝ = 0 := fun q hqB hq => by
    have hq' : (HeronDouble.inl q : HeronDouble P) ∈ Metric.ball (HeronDouble.inl p) (ρ / 2) :=
      Metric.ball_subset_ball hr_le hq
    have hqp : q ∈ Metric.ball p (ρ / 2) := by
      rw [Metric.mem_ball] at hq' ⊢; rwa [HeronDouble.dist_inl_inl] at hq'
    have hqp_ρ : q ∈ Metric.ball p ρ := Metric.ball_subset_ball (half_le_self hρ.le) hqp
    have hproj_q := euclidHalfBall_eq_proj e he_isom he_ofPt ⟨q, hqp_ρ⟩
    have h1 : ch_toFun (HeronDouble.inl q) = PathCompletion.proj D q := by
      simp only [ch_toFun, hq', ↓reduceDIte]
      simpa [e_h, hproj_q] using hφ_inl ⟨q, hqp⟩
    exact ⟨h1, hproj_q ▸ (he_B ⟨q, hqp_ρ⟩).mp hqB⟩
  have hin_inl : ∀ y ∈ Metric.ball x_p r, ⟪n, y - x_p⟫_ℝ < 0 →
      ∃ x : PathMetric D, x.val = y ∧ (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source ∧
        chart.invFun y = HeronDouble.inl (PathCompletion.ofPt x) := fun y hy hy_neg => by
    have hy_ρ : y ∈ Metric.ball x_p ρ := Metric.ball_subset_ball (hr_le.trans (half_le_self hρ.le)) hy
    let a := e.symm ⟨y, Metric.mem_ball.mp hy_ρ, hy_neg.le⟩
    have ha_notB : a.1 ∉ PathCompletion.bdry D := fun hB => by
      have h0 := (he_B a).mp hB; rw [e.apply_symm_apply] at h0; linarith
    obtain ⟨x, hx⟩ : a.1 ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [PathCompletion.bdry] using ha_notB
    have hx_val : x.val = y := by
      have h1 : (e a).1 = y := congrArg Subtype.val (e.apply_symm_apply _)
      have h2 : (e a).1 = x.val := by
        have hsub : a = ⟨PathCompletion.ofPt x, hx ▸ a.2⟩ := Subtype.ext hx.symm
        rw [hsub]; exact he_ofPt x _
      exact h2.symm.trans h1
    have hx_src : (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source := by
      change HeronDouble.inl (PathCompletion.ofPt x) ∈ Metric.ball (HeronDouble.inl p) r
      rw [Metric.mem_ball, HeronDouble.dist_inl_inl]
      have h1 := he_isom a ⟨p, Metric.mem_ball_self hρ⟩
      have h2 : (e a).1 = y := congrArg Subtype.val (e.apply_symm_apply _)
      rw [hx, h1, h2, he_center]; exact Metric.mem_ball.mp hy
    have hinv : chart.invFun y = HeronDouble.inl (PathCompletion.ofPt x) := by
      rw [← hx_val, ← hto_inl x hx_src]; exact chart.left_inv _ hx_src
    exact ⟨x, hx_val, hx_src, hinv⟩
  have hin_inr : ∀ y ∈ Metric.ball x_p r, 0 < ⟪n, y - x_p⟫_ℝ →
      ∃ x : PathMetric D, facetReflAffine n hn h_p x.val = y ∧
        (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source ∧
        chart.invFun y = HeronDouble.inr (PathCompletion.ofPt x) := fun y hy hy_pos => by
    have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
    have hrefl_invol : ∀ w : EuclideanVec (k + 2), facetReflAffine n hn h_p (facetReflAffine n hn h_p w) = w := fun w => by
      simp only [facetReflAffine, reflOrth_apply, inner_add_right, inner_sub_right, inner_smul_right, hn1]; module
    have hrefl_x_p : facetReflAffine n hn h_p x_p = x_p := by simp [facetReflAffine, reflOrth_apply, h_p]
    set y' := facetReflAffine n hn h_p y
    have hy'_ball : y' ∈ Metric.ball x_p r := by
      rw [Metric.mem_ball]; rw [← hrefl_x_p]
      have his : Isometry (facetReflAffine n hn h_p) :=
        (isometry_add_right ((2 * h_p) • n)).comp (isometry_orthApply (reflOrth n hn))
      rw [his.dist_eq]; exact Metric.mem_ball.mp hy
    have hy'_neg : ⟪n, y' - x_p⟫_ℝ < 0 := by
      have h1 : ⟪n, y'⟫_ℝ = 2 * h_p - ⟪n, y⟫_ℝ := by
        simp only [y', facetReflAffine, reflOrth_apply, inner_add_right, inner_sub_right, inner_smul_right, hn1]; ring
      rw [inner_sub_right] at hy_pos ⊢; linarith
    obtain ⟨x, hx_val, hx_src_inl, _⟩ := hin_inl y' hy'_ball hy'_neg
    have hx_src_inr : (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P) ∈ chart.source := by
      change HeronDouble.inr (PathCompletion.ofPt x) ∈ Metric.ball (HeronDouble.inl p) r
      rw [Metric.mem_ball, HeronDouble.dist_inr_inl, HeronDouble.crossDist_eq_dist_of_mem_right P _ hpB]
      have := Metric.mem_ball.mp hx_src_inl; rwa [HeronDouble.dist_inl_inl] at this
    have hrefl_x : facetReflAffine n hn h_p x.val = y := by rw [hx_val]; exact hrefl_invol y
    have hinv : chart.invFun y = HeronDouble.inr (PathCompletion.ofPt x) := by
      rw [← hrefl_x, ← hto_inr x hx_src_inr]; exact chart.left_inv _ hx_src_inr
    exact ⟨x, hrefl_x, hx_src_inr, hinv⟩
  have hin_bdry : ∀ y ∈ Metric.ball x_p r, ⟪n, y - x_p⟫_ℝ = 0 →
      ∃ q : PathCompletion D, q ∈ PathCompletion.bdry D ∧ PathCompletion.proj D q = y ∧
        (HeronDouble.inl q : HeronDouble P) ∈ chart.source ∧ chart.invFun y = HeronDouble.inl q := fun y hy hy0 => by
    have hy_ρ : y ∈ Metric.ball x_p ρ := Metric.ball_subset_ball (hr_le.trans (half_le_self hρ.le)) hy
    let a := e.symm ⟨y, Metric.mem_ball.mp hy_ρ, hy0.le⟩
    have haB : a.1 ∈ PathCompletion.bdry D := (he_B a).mpr (by rw [e.apply_symm_apply]; exact hy0)
    have ha_proj : PathCompletion.proj D a.1 = y := by
      rw [← euclidHalfBall_eq_proj e he_isom he_ofPt a]; exact congrArg Subtype.val (e.apply_symm_apply _)
    have ha_src : (HeronDouble.inl a.1 : HeronDouble P) ∈ chart.source := by
      change HeronDouble.inl a.1 ∈ Metric.ball (HeronDouble.inl p) r
      rw [Metric.mem_ball, HeronDouble.dist_inl_inl]
      have h1 := he_isom a ⟨p, Metric.mem_ball_self hρ⟩
      have h2 : (e a).1 = y := congrArg Subtype.val (e.apply_symm_apply _)
      rw [h1, h2, he_center]; exact Metric.mem_ball.mp hy
    have hinv : chart.invFun y = HeronDouble.inl a.1 := by
      rw [← ha_proj, ← (hto_bdry a.1 haB ha_src).1]; exact chart.left_inv _ ha_src
    exact ⟨a.1, haB, ha_proj, ha_src, hinv⟩
  refine ⟨{ p := p, hpB := hpB, r := r, hr := hr, n := n, hn := hn, hn_facet := hn_facet,
            chart := chart, hsource := rfl, htarget := rfl, htoFun_inl := hto_inl, htoFun_inr := hto_inr,
            htoFun_bdry := hto_bdry, hisom := hisom_r, hin_half_inl := hin_inl, hin_half_inr := hin_inr,
            hin_half_bdry := hin_bdry }, rfl, fun n_cand r_cand hn_c hr_c hiff_c => ?_⟩
  dsimp only
  refine unit_normal_eq_of_open_halfBall_eq (x := x_p) hn hn_c (lt_min hr hr_c) fun y hy => ?_
  have hy1 : y ∈ Metric.ball x_p r := Metric.ball_subset_ball (min_le_left _ _) hy
  have hy2 : y ∈ Metric.ball x_p r_cand := Metric.ball_subset_ball (min_le_right _ _) hy
  rw [← hiff_c y hy2]
  constructor
  · intro hlt; obtain ⟨x, rfl, _, _⟩ := hin_inl y hy1 hlt; exact x.mem
  · intro hy_int
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hgt
    · exact (hhyp.2 y (Metric.ball_subset_ball (hr_le.trans (half_le_self hρ.le)) hy1) h0.symm).2
        (by change y ∈ interior (interior Q.carrier); rw [interior_interior]; exact hy_int)
    · exfalso
      have hsub_half : ∀ u : EuclideanVec (k + 2), ⟪n, u⟫_ℝ < 0 → ⟪n_cand, u⟫_ℝ < 0 := by
        intro u hu
        have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu
        have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        set ε := min r r_cand / (2 * ‖u‖)
        have hε : 0 < ε := div_pos (lt_min hr hr_c) (by positivity)
        have hz_ball : x_p + ε • u ∈ Metric.ball x_p (min r r_cand) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
          have : ε * ‖u‖ = min r r_cand / 2 := by dsimp only [ε]; field_simp [hun.ne']
          linarith [lt_min hr hr_c]
        have hz_int : x_p + ε • u ∈ interior Q.carrier := by
          obtain ⟨x, hx_eq, _, _⟩ := hin_inl _ (Metric.ball_subset_ball (min_le_left _ _) hz_ball)
            (by rw [add_sub_cancel_left, inner_smul_right]; exact mul_neg_of_pos_of_neg hε hu)
          exact hx_eq ▸ x.mem
        have hz_c := (hiff_c _ (Metric.ball_subset_ball (min_le_right _ _) hz_ball)).mp hz_int
        rw [add_sub_cancel_left, inner_smul_right] at hz_c; nlinarith
      have hn_eq : n = n_cand := by
        have hn11 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
        have hnc11 : ⟪n_cand, n_cand⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_c]; norm_num
        let v := n_cand - ⟪n, n_cand⟫_ℝ • n
        have hv_n : ⟪n, v⟫_ℝ = 0 := by simp [v, inner_sub_right, inner_smul_right, hn]
        have hv_nc : ⟪n_cand, v⟫_ℝ = 0 := by
          by_contra hne
          let t : ℝ := (|⟪n_cand, n⟫_ℝ| + 1) / ⟪n_cand, v⟫_ℝ
          have h1 : ⟪n, -n + t • v⟫_ℝ < 0 := by rw [inner_add_right, inner_neg_right, inner_smul_right, hn11, hv_n]; norm_num
          have h2 := hsub_half (-n + t • v) h1
          rw [inner_add_right, inner_neg_right, inner_smul_right] at h2
          have ht_mul : t * ⟪n_cand, v⟫_ℝ = |⟪n_cand, n⟫_ℝ| + 1 := div_mul_cancel₀ _ hne
          linarith [le_abs_self ⟪n_cand, n⟫_ℝ]
        have hsq : ⟪n, n_cand⟫_ℝ ^ 2 = 1 := by
          have : ⟪n_cand, v⟫_ℝ = 1 - ⟪n, n_cand⟫_ℝ ^ 2 := by
            simp only [v, inner_sub_right, inner_smul_right, hnc11, real_inner_comm n_cand n]; ring
          linarith
        have hpos : 0 < ⟪n, n_cand⟫_ℝ := by
          have := hsub_half (-n) (by rw [inner_neg_right, hn11]; norm_num)
          rw [inner_neg_right, real_inner_comm] at this; linarith
        have hin1 : ⟪n, n_cand⟫_ℝ = 1 := by nlinarith
        have h0 : ‖n - n_cand‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn, hn_c, hin1]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      rw [← hn_eq] at hiff_c
      have := (hiff_c y hy2).mp hy_int; linarith

set_option maxHeartbeats 2000000 in
/-- Step 9c of Proposition 2.6(a): Euclidean cone chart at every singular point `q ∈ core.Sigma`. -/
private theorem polytope_cone_at_sigma {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    (hComp : CompactSpace (PathCompletion (polytopeOpenDomain Q)))
    (hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty)
    (hBreg_dense : PathCompletion.bdry (polytopeOpenDomain Q) ⊆
      closure { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })
    (hBreg_ne : { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p }.Nonempty)
    (hbdry_cone : ∀ q ∈ PathCompletion.bdry (polytopeOpenDomain Q),
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (Λ : ProperSphericalDomain (k + 1))
        (hC_sub : ∀ r : ℝ, 0 < r → r < 2 * ρ → ∀ ω : ArcSphere (k + 1), ω ∈ Λ.U →
          PathCompletion.proj (polytopeOpenDomain Q) q + r • ω.toSphere.1 ∈ (polytopeOpenDomain Q).U)
        (e : Metric.ball q (ρ / 2) ≃ ConePt (PathCompletion Λ.toOpenDomain) (ρ / 2)),
        e ⟨q, Metric.mem_ball_self (half_pos hρ)⟩ = none ∧
        (∀ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ω : PathMetric Λ.toOpenDomain),
          ∃ hx : PathCompletion.ofPt (⟨PathCompletion.proj (polytopeOpenDomain Q) q + r.1 • ω.val.toSphere.1,
              hC_sub r.1 r.2.1 (by linarith [r.2.2]) ω.val ω.mem⟩ :
              PathMetric (polytopeOpenDomain Q)) ∈ Metric.ball q (ρ / 2),
            e ⟨_, hx⟩ = some (r, PathCompletion.ofPt ω)) ∧
        (∀ y₁ y₂ : Metric.ball q (ρ / 2), dist y₁.1 y₂.1 = euclideanConeDist (e y₁) (e y₂)) ∧
        (∀ y : Metric.ball q (ρ / 2),
          y.1 ∈ PathCompletion.bdry (polytopeOpenDomain Q) ↔
            e y = none ∨ ∃ (r : Set.Ioo (0 : ℝ) (ρ / 2)) (ζ : PathCompletion Λ.toOpenDomain),
              e y = some (r, ζ) ∧ ζ ∈ PathCompletion.bdry Λ.toOpenDomain)) :
    let D := polytopeOpenDomain Q
    let core := euclideanDoubleCore Q hComp hBne hBreg_dense hBreg_ne
      (isRegularLengthSpace_diff_euclidReg D) (isClosed_euclidSing D)
    ∀ q ∈ core.Sigma,
      ∃ (link : ConeSpaceCore), IsSphericalConeMfd ((k + 2) - 1) link ∧
        Nonempty (EuclideanConeChart core (k + 2) q link) := by
  intro D core
  letI : CompactSpace (PathCompletion D) := hComp
  let P : BoundaryPair (PathCompletion D) := euclidBoundaryPair Q hBne
  let Sigma : Set (HeronDouble P) := HeronDouble.inl '' (P.B \ { p | IsEuclidRegBdryPt D p })
  rintro q ⟨p, ⟨hpB, hp_notReg⟩, rfl⟩
  obtain ⟨ρ, hρ, Λ, hC_sub, e, he_apex, he_ofPt, he_isom, he_bdry⟩ := hbdry_cone p hpB
  obtain ⟨hComp_Λ, hBne_Λ, hBreg_dense_Λ, hBreg_ne_Λ, hX_len_Λ, hClosed_sing_Λ, hMfd_Λ⟩ :=
    spherical_domain_double_data k Λ
  letI : CompactSpace (PathCompletion Λ.toOpenDomain) := hComp_Λ
  let P_Λ : BoundaryPair (PathCompletion Λ.toOpenDomain) := sphBoundaryPair Λ hBne_Λ
  let link : ConeSpaceCore :=
    sphericalDoubleCore Λ hComp_Λ hBne_Λ hBreg_dense_Λ hBreg_ne_Λ hX_len_Λ hClosed_sing_Λ
  have he_rad : ∀ a : Metric.ball p (ρ / 2),
      (e a = none → dist a.1 p = 0) ∧ ∀ r ω, e a = some (r, ω) → dist a.1 p = r.1 := fun a => by
    have h := he_isom a ⟨p, Metric.mem_ball_self (half_pos hρ)⟩; rw [he_apex] at h
    exact ⟨fun h' => by simpa [h', euclideanConeDist] using h,
           fun r ω h' => by simpa [h', euclideanConeDist] using h⟩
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
      dist a.1 b.1 = euclideanConeDist (E4 a) (E4 b) :=
    (coneEquiv_radius_cast hsub4 E).2.2.2
      (HeronDouble.liftConeEquiv_isom_euclidean P P_Λ hpB (half_pos hρ) e he_apex he_isom he_bdry)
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
          hw_notReg ((isEuclidRegBdryPt_iff_cone D Λ hρ hC_sub e he_apex he_ofPt he_isom he_bdry r' hωB).mpr hreg)
        exact ⟨ω, ⟨hωB, hω_notReg⟩, by cases b; rfl; exact HeronDouble.inl_eq_inr_of_mem hωB⟩
      · rintro ⟨ω', ⟨hω'B, hω'_notReg⟩, heq⟩
        have hωeq : ω' = ω := (HeronDouble.mk_eq_iff.mp heq).1
        subst hωeq
        have hqB : q_sub.1 ∈ PathCompletion.bdry D :=
          (he_bdry q_sub).mpr (Or.inr ⟨r', ω', e.apply_symm_apply _, hω'B⟩)
        have hq_notReg : ¬ IsEuclidRegBdryPt D q_sub.1 := fun hreg =>
          hω'_notReg ((isEuclidRegBdryPt_iff_cone D Λ hρ hC_sub e he_apex he_ofPt he_isom he_bdry r' hω'B).mp hreg)
        exact ⟨q_sub.1, ⟨hqB, hq_notReg⟩, by cases b; rfl; exact HeronDouble.inl_eq_inr_of_mem hqB⟩
  have hE4_vol : ∀ A : Set (Set.Ioo (0 : ℝ) r₄ × HeronDouble P_Λ), MeasurableSet A →
      euclideanDoubleVol D P (Subtype.val '' (E4.symm '' (Option.some '' A))) =
        ((euclideanConeRadialMeasure (k + 2) r₄).prod (sphericalDoubleVol Λ P_Λ)) A := fun A hA =>
    euclideanDoubleVol_cone_at_radius D Λ P P_Λ rfl rfl hρ hC_sub hpB e he_apex he_ofPt he_rad he_bdry r₄ hsub4 A hA
  exact ⟨link, hMfd_Λ, ⟨{
    ρ := r₄
    hρ_pos := hr₄
    toCone := E4
    map_apex := hE4_apex
    isom := hE4_isom
    sigma_iff := hE4_sig
    vol_cone := hE4_vol }⟩⟩

/-- Top-level `+`-sheet flat chart `c₀` on `HeronDouble (euclidBoundaryPair Q hBne)`. -/
private noncomputable def polytopePlusChart {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    [CompactSpace (PathCompletion (polytopeOpenDomain Q))]
    (hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty) :
    FlatChart (HeronDouble (euclidBoundaryPair Q hBne))
      (HeronDouble.inl '' ((euclidBoundaryPair Q hBne).B \
        { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })) (k + 2) :=
  let D := polytopeOpenDomain Q
  let P := euclidBoundaryPair Q hBne
  let Sigma : Set (HeronDouble P) := HeronDouble.inl '' (P.B \ { p | IsEuclidRegBdryPt D p })
  let c₀_toFun : HeronDouble P → EuclideanVec (k + 2) := fun z => PathCompletion.proj D (HeronDouble.fold z)
  let c₀_invFun : EuclideanVec (k + 2) → HeronDouble P := fun y =>
    if hy : y ∈ interior Q.carrier then HeronDouble.inl (PathCompletion.ofPt ⟨y, hy⟩)
    else HeronDouble.inl (Classical.choose hBne)
  { source := HeronDouble.inl '' P.Bᶜ
    target := interior Q.carrier
    isOpen_source := HeronDouble.isOpen_inl_compl_B P
    isOpen_target := isOpen_interior
    disjoint_sigma := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      exact hp ((HeronDouble.mk_eq_iff.mp heq).1 ▸ hq.1)
    toFun := c₀_toFun
    invFun := c₀_invFun
    mapsTo := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hp
      simp only [c₀_toFun, HeronDouble.fold_inl, PathCompletion.proj_ofPt]; exact x.mem
    invMapsTo := fun y hy => by
      simp only [c₀_invFun, hy, ↓reduceDIte]
      exact ⟨PathCompletion.ofPt ⟨y, hy⟩, fun h => h ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    left_inv := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hp
      simp only [c₀_toFun, c₀_invFun, HeronDouble.fold_inl, PathCompletion.proj_ofPt, show x.val ∈ interior Q.carrier from x.mem, ↓reduceDIte]
      rfl
    right_inv := fun y hy => by
      change PathCompletion.proj D (HeronDouble.fold (if hy' : y ∈ interior Q.carrier then
        HeronDouble.inl (PathCompletion.ofPt ⟨y, hy'⟩) else HeronDouble.inl (Classical.choose hBne))) = y
      rw [dif_pos hy, HeronDouble.fold_inl, PathCompletion.proj_ofPt]
    continuousOn_invFun := by
      let f : { y : EuclideanVec (k + 2) // y ∈ D.U } → HeronDouble P :=
        fun y => HeronDouble.inl (PathCompletion.ofPt ((PathMetric.toSubtypeHomeo D).symm y))
      have hf_cont : Continuous f :=
        (HeronDouble.isometry_inl P).continuous.comp
          ((PathCompletion.isometry_ofPt D).continuous.comp (PathMetric.toSubtypeHomeo D).symm.continuous)
      rw [continuousOn_iff_continuous_restrict]
      have hrestrict : (interior Q.carrier).domRestrict c₀_invFun = f := by
        funext ⟨y, hy⟩; simp only [Set.domRestrict_apply, c₀_invFun, hy, ↓reduceDIte, f]; rfl
      rw [hrestrict]; exact hf_cont
    localIsom := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, PathCompletion.bdry] using hp
      obtain ⟨r₀, hr₀, hball_U⟩ := Metric.isOpen_iff.mp D.isOpen_U x.val x.mem
      set r := min (r₀ / 2) 1
      have hr : 0 < r := lt_min (half_pos hr₀) one_pos
      have h2r : Metric.ball x.val (2 * r) ⊆ D.U :=
        (Metric.ball_subset_ball (by linarith [min_le_left (r₀ / 2) 1])).trans hball_U
      have hdist_B : ∀ w ∈ PathCompletion.bdry D, 2 * r ≤ dist (PathCompletion.ofPt x) w := fun w hw => by
        have hw_notU : PathCompletion.proj D w ∉ D.U :=
          fun hU => (PathCompletion.proj_mem_frontier_of_mem_bdry D hw).2 (by rw [D.isOpen_U.interior_eq]; exact hU)
        have hge : 2 * r ≤ dist x.val (PathCompletion.proj D w) := by
          by_contra hlt; push Not at hlt; rw [dist_comm] at hlt; exact hw_notU (h2r (Metric.mem_ball.mpr hlt))
        exact hge.trans (by simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le (PathCompletion.ofPt x) w)
      have hsame : ∀ z ∈ Metric.ball (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) r,
          ∃ w : PathMetric D, z = HeronDouble.inl (PathCompletion.ofPt w) ∧ dist w.val x.val < r := by
        intro z hz
        refine Quotient.inductionOn z (fun ⟨q, b'⟩ hz => ?_) hz
        change (HeronDouble.mk q b' : HeronDouble P) ∈ Metric.ball (HeronDouble.inl (PathCompletion.ofPt x)) r at hz
        have hqx : dist (PathCompletion.proj D q) x.val < r :=
          lt_of_le_of_lt (by simpa [PathCompletion.proj_ofPt] using PathCompletion.dist_proj_le q (PathCompletion.ofPt x))
            (lt_of_le_of_lt (HeronDouble.dist_fold_le (HeronDouble.mk q b') (HeronDouble.inl (PathCompletion.ofPt x))) (Metric.mem_ball.mp hz))
        have hqU : PathCompletion.proj D q ∈ D.U := h2r (Metric.mem_ball.mpr (by linarith))
        obtain ⟨w, rfl⟩ : q ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) :=
          (PathCompletion.range_ofPt_eq_preimage D).symm ▸ hqU
        cases b'
        · exact ⟨w, rfl, by rwa [PathCompletion.proj_ofPt] at hqx⟩
        · exfalso
          have hcross : HeronDouble.crossDist P (PathCompletion.ofPt w) (PathCompletion.ofPt x) < r := by
            have := Metric.mem_ball.mp hz
            rwa [show dist (HeronDouble.mk _ true : HeronDouble P) (HeronDouble.inl _) = _ from HeronDouble.dist_inr_inl _ _] at this
          obtain ⟨u, huB, hueq⟩ := HeronDouble.crossDist_attained P (PathCompletion.ofPt w) (PathCompletion.ofPt x)
          have hge := hdist_B u huB; rw [dist_comm] at hge
          linarith [dist_nonneg (x := PathCompletion.ofPt w) (y := u)]
      refine ⟨r, hr, fun z hz => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨w, rfl, _⟩ := hsame z hz; exact ⟨PathCompletion.ofPt w, fun h => h ⟨w, rfl⟩, rfl⟩
      · obtain ⟨w₁, rfl, hw₁⟩ := hsame a ha
        obtain ⟨w₂, rfl, hw₂⟩ := hsame b hb
        simp only [c₀_toFun, HeronDouble.fold_inl, PathCompletion.proj_ofPt, HeronDouble.dist_inl_inl,
          (PathCompletion.isometry_ofPt D).dist_eq]
        exact (PathMetric.dist_eq_on_ball (D := D) (x₀ := x.val) (r := r) hr
          (show r ≤ (euclidAmbient (k + 2)).R_max / 2 by change r ≤ 2 / 2; linarith [min_le_right (r₀ / 2) 1])
          ((Metric.ball_subset_ball (by linarith)).trans h2r) (Metric.mem_ball.mpr hw₁) (Metric.mem_ball.mpr hw₂)).symm }

/-- Top-level `-`-sheet flat chart `c_minus` on `HeronDouble (euclidBoundaryPair Q hBne)`. -/
private noncomputable def polytopeMinusChart {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    [CompactSpace (PathCompletion (polytopeOpenDomain Q))]
    (hBne : (PathCompletion.bdry (polytopeOpenDomain Q)).Nonempty)
    (n₀ : EuclideanVec (k + 2)) (hn₀ : ‖n₀‖ = 1) :
    FlatChart (HeronDouble (euclidBoundaryPair Q hBne))
      (HeronDouble.inl '' ((euclidBoundaryPair Q hBne).B \
        { p | IsEuclidRegBdryPt (polytopeOpenDomain Q) p })) (k + 2) :=
  let D := polytopeOpenDomain Q
  let P := euclidBoundaryPair Q hBne
  let J := reflOrth n₀ hn₀
  let c₀ := polytopePlusChart Q hBne
  have hJ_invol : ∀ y : EuclideanVec (k + 2), orthApply J (orthApply J y) = y := fun y => by
    change orthApply (J * J) y = y; rw [double_reflOrth_mul_self, orthApply_one]
  let c_minus_toFun : HeronDouble P → EuclideanVec (k + 2) := fun z => orthApply J (PathCompletion.proj D (HeronDouble.fold z))
  let c_minus_invFun : EuclideanVec (k + 2) → HeronDouble P := fun y =>
    if hy : orthApply J y ∈ interior Q.carrier then HeronDouble.inr (PathCompletion.ofPt ⟨orthApply J y, hy⟩)
    else HeronDouble.inl (Classical.choose hBne)
  { source := HeronDouble.inr '' P.Bᶜ
    target := orthApply J '' interior Q.carrier
    isOpen_source := HeronDouble.isOpen_inr_compl_B P
    isOpen_target := (orthToLinearIsometryEquiv J).toHomeomorph.isOpenMap _ isOpen_interior
    disjoint_sigma := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      exact hp ((HeronDouble.mk_eq_iff.mp heq).1 ▸ hq.1)
    toFun := c_minus_toFun
    invFun := c_minus_invFun
    mapsTo := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hp
      exact ⟨x.val, x.mem, by simp [c_minus_toFun, HeronDouble.fold_inr, PathCompletion.proj_ofPt]⟩
    invMapsTo := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [c_minus_invFun, hJ_invol, hy, ↓reduceDIte]
      exact ⟨PathCompletion.ofPt ⟨y, hy⟩, fun h => h ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    left_inv := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hp
      simp only [c_minus_toFun, c_minus_invFun, hJ_invol, HeronDouble.fold_inr, PathCompletion.proj_ofPt, show x.val ∈ interior Q.carrier from x.mem, ↓reduceDIte]
      rfl
    right_inv := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [c_minus_toFun, c_minus_invFun, hJ_invol, hy, ↓reduceDIte, HeronDouble.fold_inr, PathCompletion.proj_ofPt]
    continuousOn_invFun := by
      have hcomp_eq : Set.EqOn c_minus_invFun (HeronDouble.swap ∘ c₀.invFun ∘ orthApply J)
          (orthApply J '' interior Q.carrier) := by
        rintro _ ⟨y, hy, rfl⟩
        simp [c_minus_invFun, c₀, polytopePlusChart, hJ_invol, hy, HeronDouble.swap_inl]
      refine ContinuousOn.congr ?_ hcomp_eq
      refine (HeronDouble.isometry_swap P).continuous.comp_continuousOn ?_
      refine c₀.continuousOn_invFun.comp (isometry_orthApply J).continuous.continuousOn ?_
      rintro _ ⟨y, hy, rfl⟩; rwa [hJ_invol]
    localIsom := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨r, hr, hsub, his⟩ := c₀.localIsom (HeronDouble.inl p) ⟨p, hp, rfl⟩
      refine ⟨r, hr, fun z hz => ?_, fun a ha b hb => ?_⟩
      · have hswap : HeronDouble.swap z ∈ Metric.ball (HeronDouble.inl p) r := by
          rw [Metric.mem_ball] at hz ⊢
          simpa [HeronDouble.swap_inr] using ((HeronDouble.isometry_swap P).dist_eq z (HeronDouble.inr p)).trans_lt hz
        obtain ⟨q, hq, heq⟩ := hsub hswap
        have hzeq : HeronDouble.inr q = z := by
          have := congrArg HeronDouble.swap heq; simpa [HeronDouble.swap_swap, HeronDouble.swap_inl] using this
        exact ⟨q, hq, hzeq⟩
      · have ha' : HeronDouble.swap a ∈ Metric.ball (HeronDouble.inl p) r := by
          rw [Metric.mem_ball] at ha ⊢
          simpa [HeronDouble.swap_inr] using ((HeronDouble.isometry_swap P).dist_eq a (HeronDouble.inr p)).trans_lt ha
        have hb' : HeronDouble.swap b ∈ Metric.ball (HeronDouble.inl p) r := by
          rw [Metric.mem_ball] at hb ⊢
          simpa [HeronDouble.swap_inr] using ((HeronDouble.isometry_swap P).dist_eq b (HeronDouble.inr p)).trans_lt hb
        have h1 := his (HeronDouble.swap a) ha' (HeronDouble.swap b) hb'
        rw [(HeronDouble.isometry_swap P).dist_eq] at h1
        simp only [c_minus_toFun, (isometry_orthApply J).dist_eq]
        have hfa : HeronDouble.fold (HeronDouble.swap a) = HeronDouble.fold a := by
          refine Quotient.inductionOn a fun ⟨_, b⟩ => by cases b <;> rfl
        have hfb : HeronDouble.fold (HeronDouble.swap b) = HeronDouble.fold b := by
          refine Quotient.inductionOn b fun ⟨_, b⟩ => by cases b <;> rfl
        simpa [c₀, polytopePlusChart, hfa, hfb] using h1 }

set_option maxHeartbeats 4000000 in
/-- **Main Euclidean Double Package (Proposition 2.6(a)):**
    Constructs `PolytopeDoubleData Q` for any `Q : BoundedPolytope (k + 2) hd`! -/
theorem exists_polytope_double_data {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega)) :
    Nonempty (PolytopeDoubleData Q) := by
  let D := polytopeOpenDomain Q
  obtain ⟨m, hyp_n, hyp_h, hhyp_unit, hhyp_dist, hhyp_compat⟩ := boundedPolytope_hyperplane_arrangement Q
  obtain ⟨x_f0, n₀, h₀, hf0⟩ := exists_ambientFacetPoint_of_boundedPolytope Q
  have hn₀ : ‖n₀‖ = 1 := hf0.1
  have hn₀_facet : IsAmbientFacetNormal Q n₀ :=
    ⟨hn₀, h₀, x_f0, (hf0.2.2.2).choose, (hf0.2.2.2).choose_spec.1, hf0.2.1, hf0.2.2.1,
      (hf0.2.2.2).choose_spec.2⟩
  let J : OrthGroup (EuclideanVec (k + 2)) := reflOrth n₀ hn₀
  have hJ_mem : J ∈ facetReflectionGroup Q := Subgroup.subset_closure ⟨n₀, hn₀_facet, rfl⟩
  have hJ_invol : ∀ y : EuclideanVec (k + 2), orthApply J (orthApply J y) = y := fun y => by
    change orthApply (J * J) y = y; rw [double_reflOrth_mul_self, orthApply_one]
  obtain ⟨hComp, hBne, hfront_cones, hbdry_cone, hBreg_dense, hBreg_ne, hSing_ne⟩ :=
    polytope_bdry_cones_and_compact Q
  letI : CompactSpace (PathCompletion D) := hComp
  let P : BoundaryPair (PathCompletion D) := euclidBoundaryPair Q hBne
  let Sigma : Set (HeronDouble P) := HeronDouble.inl '' (P.B \ { p | IsEuclidRegBdryPt D p })
  have hSigma_ne : Sigma.Nonempty := hSing_ne.image HeronDouble.inl
  let c₀ := polytopePlusChart Q hBne
  let c_minus := polytopeMinusChart Q hBne n₀ hn₀
  have hc₀_to_inl : ∀ x : PathMetric D, c₀.toFun (HeronDouble.inl (PathCompletion.ofPt x)) = x.val := fun x => by
    simp [c₀, polytopePlusChart, HeronDouble.fold_inl, PathCompletion.proj_ofPt]
  have hcm_to_inr : ∀ x : PathMetric D, c_minus.toFun (HeronDouble.inr (PathCompletion.ofPt x)) = orthApply J x.val := fun x => by
    simp only [c_minus, polytopeMinusChart, HeronDouble.fold_inr, PathCompletion.proj_ofPt]; rfl
  -- Step 7: Build a `PolytopeSeamData` for EVERY `p ∈ B_reg D`!
  have hseam_of_reg := polytope_seam_of_reg Q hBne hyp_n hyp_h hhyp_unit hhyp_dist hhyp_compat
  -- Choose one `PolytopeSeamData` for each `p ∈ B_reg D`!
  let seamOf : ∀ p : { p : PathCompletion D // IsEuclidRegBdryPt D p }, PolytopeSeamData Q P Sigma :=
    fun p => Classical.choose (hseam_of_reg p.1 p.2)
  have hseam_p : ∀ p : { p : PathCompletion D // IsEuclidRegBdryPt D p }, (seamOf p).p = p.1 :=
    fun p => (Classical.choose_spec (hseam_of_reg p.1 p.2)).1
  have hseam_uniq : ∀ (p : { p : PathCompletion D // IsEuclidRegBdryPt D p }) (n_c : EuclideanVec (k + 2)) (r_c : ℝ),
      ‖n_c‖ = 1 → 0 < r_c →
      (∀ y ∈ Metric.ball (PathCompletion.proj D p.1) r_c, y ∈ interior Q.carrier ↔ ⟪n_c, y - PathCompletion.proj D p.1⟫_ℝ < 0) →
      (seamOf p).n = n_c :=
    fun p => (Classical.choose_spec (hseam_of_reg p.1 p.2)).2
  let charts : Set (FlatChart (HeronDouble P) Sigma (k + 2)) :=
    {c₀, c_minus} ∪ Set.range (fun p : { p : PathCompletion D // IsEuclidRegBdryPt D p } => (seamOf p).chart)
  have hc₀_mem : c₀ ∈ charts := Or.inl (Or.inl rfl)
  have hc_minus_mem : c_minus ∈ charts := Or.inl (Or.inr rfl)
  -- Step 8: Verify transitions between ANY two charts in `charts` have linear part in `Γ^+(Q)`!
  have htrans_all : ∀ c₁ ∈ charts, ∀ c₂ ∈ charts, ∀ z ∈ c₁.source ∩ c₂.source,
      ∃ (r : ℝ) (R : OrthGroup (EuclideanVec (k + 2))) (t : EuclideanVec (k + 2)),
        0 < r ∧ R ∈ orientPreservingSubgroup (facetReflectionGroup Q) ∧
        Metric.ball z r ⊆ c₁.source ∩ c₂.source ∧
        ∀ w ∈ Metric.ball z r, c₂.toFun w = orthApply R (c₁.toFun w) + t := by
    -- Helper: at any `z ∈ c.source`, characterize `c.toFun` on a ball around `z`!
    -- Wait: we check ALL 9 pairs of `(c₁, c₂)` via a clean 3-way case split on `z`:
    -- Case A: `z ∈ c₀.source` (`inl '' P.Bᶜ`), Case B: `z ∈ c_minus.source` (`inr '' P.Bᶜ`),
    -- Case C: `z = inl q` with `q ∈ B_reg D` (so neither `c₁` nor `c₂` can be `c₀` or `c_minus`!).
    have hlocal_on_inl : ∀ c ∈ charts, ∀ z ∈ c.source ∩ c₀.source,
        ∃ r > 0, Metric.ball z r ⊆ c.source ∩ c₀.source ∧ ∀ w ∈ Metric.ball z r, c.toFun w = c₀.toFun w := by
      intro c hc z ⟨hz1, hz0⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (c.isOpen_source.inter c₀.isOpen_source) z ⟨hz1, hz0⟩
      refine ⟨r, hr, hsub, fun w hw => ?_⟩
      obtain ⟨p, hp, rfl⟩ := (hsub hw).2
      obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, PathCompletion.bdry] using hp
      rcases hc with (rfl | rfl) | ⟨q, rfl⟩
      · rfl
      · exfalso; exact Set.disjoint_left.mp (HeronDouble.disjoint_inl_inr_compl_B P) (hsub hw).2 (hsub hw).1
      · rw [(seamOf q).htoFun_inl x (hsub hw).1, hc₀_to_inl x]
    have hlocal_on_inr : ∀ c ∈ charts, ∀ z ∈ c.source ∩ c_minus.source,
        ∃ (r : ℝ) (R : OrthGroup (EuclideanVec (k + 2))) (t : EuclideanVec (k + 2)),
          0 < r ∧ R ∈ orientPreservingSubgroup (facetReflectionGroup Q) ∧
          Metric.ball z r ⊆ c.source ∩ c_minus.source ∧
          ∀ w ∈ Metric.ball z r, c.toFun w = orthApply R (c_minus.toFun w) + t := by
      intro c hc z ⟨hz1, hzm⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (c.isOpen_source.inter c_minus.isOpen_source) z ⟨hz1, hzm⟩
      rcases hc with (rfl | rfl) | ⟨q, rfl⟩
      · exfalso; exact Set.disjoint_left.mp (HeronDouble.disjoint_inl_inr_compl_B P) hz1 hzm
      · exact ⟨r, 1, 0, hr, Subgroup.one_mem _, hsub, fun w _ => by simp⟩
      · let S := seamOf q
        let R_S : OrthGroup (EuclideanVec (k + 2)) := reflOrth S.n S.hn * J
        have hRS_mem : R_S ∈ orientPreservingSubgroup (facetReflectionGroup Q) := by
          refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure ⟨S.n, S.hn_facet, rfl⟩) hJ_mem, ?_⟩
          change orthDet (reflOrth S.n S.hn * reflOrth n₀ hn₀) = 1
          rw [orthDet_mul, reflOrth_det_neg_one S.hn, reflOrth_det_neg_one hn₀]; norm_num
        refine ⟨r, R_S, (2 * ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) • S.n, hr, hRS_mem, hsub, fun w hw => ?_⟩
        obtain ⟨p, hp, rfl⟩ := (hsub hw).2
        obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, PathCompletion.bdry] using hp
        rw [S.htoFun_inr x (hsub hw).1, hcm_to_inr x]
        simp only [facetReflAffine, R_S, orthApply_mul, hJ_invol]; rfl
    intro c₁ hc₁ c₂ hc₂ z ⟨hz1, hz2⟩
    by_cases hz_inl : z ∈ c₀.source
    · obtain ⟨r₁, hr₁, hsub₁, heq₁⟩ := hlocal_on_inl c₁ hc₁ z ⟨hz1, hz_inl⟩
      obtain ⟨r₂, hr₂, hsub₂, heq₂⟩ := hlocal_on_inl c₂ hc₂ z ⟨hz2, hz_inl⟩
      refine ⟨min r₁ r₂, 1, 0, lt_min hr₁ hr₂, Subgroup.one_mem _,
        fun w hw => ⟨(hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hw)).1,
                     (hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hw)).1⟩,
        fun w hw => by simp [heq₁ w (Metric.ball_subset_ball (min_le_left _ _) hw),
          heq₂ w (Metric.ball_subset_ball (min_le_right _ _) hw)]⟩
    · by_cases hz_inr : z ∈ c_minus.source
      · obtain ⟨r₁, R₁, t₁, hr₁, hR₁, hsub₁, heq₁⟩ := hlocal_on_inr c₁ hc₁ z ⟨hz1, hz_inr⟩
        obtain ⟨r₂, R₂, t₂, hr₂, hR₂, hsub₂, heq₂⟩ := hlocal_on_inr c₂ hc₂ z ⟨hz2, hz_inr⟩
        refine ⟨min r₁ r₂, R₂ * R₁⁻¹, t₂ - orthApply (R₂ * R₁⁻¹) t₁, lt_min hr₁ hr₂,
          Subgroup.mul_mem _ hR₂ (Subgroup.inv_mem _ hR₁),
          fun w hw => ⟨(hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hw)).1,
                       (hsub₂ (Metric.ball_subset_ball (min_le_right _ _) hw)).1⟩,
          fun w hw => ?_⟩
        rw [heq₁ w (Metric.ball_subset_ball (min_le_left _ _) hw),
          heq₂ w (Metric.ball_subset_ball (min_le_right _ _) hw), orthApply_map_add]
        have hcancel : orthApply (R₂ * R₁⁻¹) (orthApply R₁ (c_minus.toFun w)) = orthApply R₂ (c_minus.toFun w) := by
          rw [← orthApply_mul, mul_assoc, inv_mul_cancel, mul_one]
        rw [hcancel]; abel
      · -- `z` is a regular boundary point `inl w₀`! So `c₁ = (seamOf q₁).chart` and `c₂ = (seamOf q₂).chart`!
        have hz_bdry : ∃ w₀ ∈ P.B, z = HeronDouble.inl w₀ := by
          refine Quotient.inductionOn z (fun ⟨w₀, b⟩ hz_inl hz_inr => ?_) hz_inl hz_inr
          change (HeronDouble.mk w₀ b : HeronDouble P) ∉ c₀.source at hz_inl
          change (HeronDouble.mk w₀ b : HeronDouble P) ∉ c_minus.source at hz_inr
          change ∃ w₁ ∈ P.B, (HeronDouble.mk w₀ b : HeronDouble P) = HeronDouble.inl w₁
          by_cases hwB : w₀ ∈ P.B
          · exact ⟨w₀, hwB, by cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem hwB).symm⟩
          · cases b
            · exact absurd ⟨w₀, hwB, rfl⟩ hz_inl
            · exact absurd ⟨w₀, hwB, rfl⟩ hz_inr
        obtain ⟨w₀, hw₀B, rfl⟩ := hz_bdry
        have hc₁_seam : ∃ q₁, c₁ = (seamOf q₁).chart := by
          rcases hc₁ with (rfl | rfl) | ⟨q₁, rfl⟩
          · exact absurd hz1 hz_inl
          · exact absurd hz1 hz_inr
          · exact ⟨q₁, rfl⟩
        have hc₂_seam : ∃ q₂, c₂ = (seamOf q₂).chart := by
          rcases hc₂ with (rfl | rfl) | ⟨q₂, rfl⟩
          · exact absurd hz2 hz_inl
          · exact absurd hz2 hz_inr
          · exact ⟨q₂, rfl⟩
        obtain ⟨q₁, rfl⟩ := hc₁_seam
        obtain ⟨q₂, rfl⟩ := hc₂_seam
        let S₁ := seamOf q₁; let S₂ := seamOf q₂
        obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp (S₁.chart.isOpen_source.inter S₂.chart.isOpen_source)
          (HeronDouble.inl w₀) ⟨hz1, hz2⟩
        have hw1 := S₁.htoFun_bdry w₀ hw₀B hz1
        have hw2 := S₂.htoFun_bdry w₀ hw₀B hz2
        have hw_tgt1 : PathCompletion.proj D w₀ ∈ S₁.chart.target := hw1.1 ▸ S₁.chart.mapsTo hz1
        have hw_tgt2 : PathCompletion.proj D w₀ ∈ S₂.chart.target := hw2.1 ▸ S₂.chart.mapsTo hz2
        obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp (S₁.chart.isOpen_target.inter S₂.chart.isOpen_target)
          (PathCompletion.proj D w₀) ⟨hw_tgt1, hw_tgt2⟩
        set δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        have hsub : Metric.ball (HeronDouble.inl w₀ : HeronDouble P) δ ⊆ S₁.chart.source ∩ S₂.chart.source :=
          (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
        have hsub_tgt : Metric.ball (PathCompletion.proj D w₀) δ ⊆ S₁.chart.target ∩ S₂.chart.target :=
          (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂
        have hshift1 : ∀ y : EuclideanVec (k + 2),
            ⟪S₁.n, y - PathCompletion.proj D S₁.p⟫_ℝ = ⟪S₁.n, y - PathCompletion.proj D w₀⟫_ℝ := fun y => by
          have : y - PathCompletion.proj D S₁.p = (y - PathCompletion.proj D w₀) + (PathCompletion.proj D w₀ - PathCompletion.proj D S₁.p) := by abel
          rw [this, inner_add_right, hw1.2, add_zero]
        have hshift2 : ∀ y : EuclideanVec (k + 2),
            ⟪S₂.n, y - PathCompletion.proj D S₂.p⟫_ℝ = ⟪S₂.n, y - PathCompletion.proj D w₀⟫_ℝ := fun y => by
          have : y - PathCompletion.proj D S₂.p = (y - PathCompletion.proj D w₀) + (PathCompletion.proj D w₀ - PathCompletion.proj D S₂.p) := by abel
          rw [this, inner_add_right, hw2.2, add_zero]
        have hhalf_iff : ∀ y ∈ Metric.ball (PathCompletion.proj D w₀) δ,
            ⟪S₁.n, y - PathCompletion.proj D w₀⟫_ℝ < 0 ↔ ⟪S₂.n, y - PathCompletion.proj D w₀⟫_ℝ < 0 := by
          intro y hy
          have hy1 : y ∈ Metric.ball (PathCompletion.proj D S₁.p) S₁.r := S₁.htarget ▸ (hsub_tgt hy).1
          have hy2 : y ∈ Metric.ball (PathCompletion.proj D S₂.p) S₂.r := S₂.htarget ▸ (hsub_tgt hy).2
          constructor
          · intro hlt1
            obtain ⟨x, hx_val, hx_src1, _⟩ := S₁.hin_half_inl y hy1 (by rw [hshift1]; exact hlt1)
            have hx_ball : (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ Metric.ball (HeronDouble.inl w₀) δ := by
              rw [Metric.mem_ball, ← S₁.hisom ⟨_, S₁.hsource ▸ hx_src1⟩ ⟨_, S₁.hsource ▸ hz1⟩,
                S₁.htoFun_inl x hx_src1, hw1.1, hx_val]
              exact Metric.mem_ball.mp hy
            have hx_src2 : (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ S₂.chart.source := (hsub hx_ball).2
            have hinv2 : S₂.chart.invFun y = HeronDouble.inl (PathCompletion.ofPt x) := by
              rw [← hx_val, ← S₂.htoFun_inl x hx_src2]; exact S₂.chart.left_inv _ hx_src2
            by_contra hge2; push Not at hge2
            rcases eq_or_lt_of_le hge2 with h0 | hgt2
            · obtain ⟨q, hqB, _, _, hinv2'⟩ := S₂.hin_half_bdry y hy2 (by rw [hshift2]; exact h0.symm)
              have heq := hinv2.symm.trans hinv2'
              have hqx : PathCompletion.ofPt x = q := (HeronDouble.mk_eq_iff.mp heq).1
              exact (hqx ▸ hqB) ⟨x, rfl⟩
            · obtain ⟨x', _, _, hinv2'⟩ := S₂.hin_half_inr y hy2 (by rw [hshift2]; exact hgt2)
              have heq := hinv2.symm.trans hinv2'
              exact (HeronDouble.inl_eq_inr_iff.mp heq).2 ⟨x, rfl⟩
          · intro hlt2
            obtain ⟨x, hx_val, hx_src2, _⟩ := S₂.hin_half_inl y hy2 (by rw [hshift2]; exact hlt2)
            have hx_ball : (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ Metric.ball (HeronDouble.inl w₀) δ := by
              rw [Metric.mem_ball, ← S₂.hisom ⟨_, S₂.hsource ▸ hx_src2⟩ ⟨_, S₂.hsource ▸ hz2⟩,
                S₂.htoFun_inl x hx_src2, hw2.1, hx_val]
              exact Metric.mem_ball.mp hy
            have hx_src1 : (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P) ∈ S₁.chart.source := (hsub hx_ball).1
            have hinv1 : S₁.chart.invFun y = HeronDouble.inl (PathCompletion.ofPt x) := by
              rw [← hx_val, ← S₁.htoFun_inl x hx_src1]; exact S₁.chart.left_inv _ hx_src1
            by_contra hge1; push Not at hge1
            rcases eq_or_lt_of_le hge1 with h0 | hgt1
            · obtain ⟨q, hqB, _, _, hinv1'⟩ := S₁.hin_half_bdry y hy1 (by rw [hshift1]; exact h0.symm)
              have heq := hinv1.symm.trans hinv1'
              have hqx : PathCompletion.ofPt x = q := (HeronDouble.mk_eq_iff.mp heq).1
              exact (hqx ▸ hqB) ⟨x, rfl⟩
            · obtain ⟨x', _, _, hinv1'⟩ := S₁.hin_half_inr y hy1 (by rw [hshift1]; exact hgt1)
              have heq := hinv1.symm.trans hinv1'
              exact (HeronDouble.inl_eq_inr_iff.mp heq).2 ⟨x, rfl⟩
        have hn_eq : S₁.n = S₂.n := unit_normal_eq_of_open_halfBall_eq S₁.hn S₂.hn hδ hhalf_iff
        have hh_eq : ⟪S₁.n, PathCompletion.proj D S₁.p⟫_ℝ = ⟪S₂.n, PathCompletion.proj D S₂.p⟫_ℝ := by
          have h1 := hw1.2; have h2 := hw2.2
          rw [inner_sub_right] at h1 h2; rw [hn_eq] at h1 ⊢; linarith
        refine ⟨δ, 1, 0, hδ, Subgroup.one_mem _, hsub, fun w hw => ?_⟩
        simp only [orthApply_one, add_zero]
        refine Quotient.inductionOn w (fun ⟨u, b⟩ hw => ?_) hw
        change (HeronDouble.mk u b : HeronDouble P) ∈ Metric.ball (HeronDouble.inl w₀) δ at hw
        change S₂.chart.toFun (HeronDouble.mk u b : HeronDouble P) = S₁.chart.toFun (HeronDouble.mk u b : HeronDouble P)
        by_cases huB : u ∈ PathCompletion.bdry D
        · have hmk : (HeronDouble.mk u b : HeronDouble P) = HeronDouble.inl u := by
            cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem huB).symm
          rw [hmk] at hw ⊢
          rw [(S₁.htoFun_bdry u huB (hsub hw).1).1, (S₂.htoFun_bdry u huB (hsub hw).2).1]
        · obtain ⟨x, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [PathCompletion.bdry] using huB
          cases b
          · change S₂.chart.toFun (HeronDouble.inl (PathCompletion.ofPt x)) = S₁.chart.toFun (HeronDouble.inl (PathCompletion.ofPt x))
            rw [S₁.htoFun_inl x (hsub hw).1, S₂.htoFun_inl x (hsub hw).2]
          · change S₂.chart.toFun (HeronDouble.inr (PathCompletion.ofPt x)) = S₁.chart.toFun (HeronDouble.inr (PathCompletion.ofPt x))
            rw [S₁.htoFun_inr x (hsub hw).1, S₂.htoFun_inr x (hsub hw).2]
            simp only [facetReflAffine, reflOrth_apply]
            rw [hh_eq, hn_eq]
  -- Step 9: Assemble `FlatAtlasOriented charts`, `vol_chart`, and `coneAt`!
  have horiented_atlas : FlatAtlasOriented charts := by
    refine ⟨fun z hz => ?_, fun c₁ hc₁ c₂ hc₂ z hz => ?_⟩
    · refine Quotient.inductionOn z (fun ⟨p, b⟩ hz => ?_) hz
      change (HeronDouble.mk p b : HeronDouble P) ∉ Sigma at hz
      change ∃ c ∈ charts, (HeronDouble.mk p b : HeronDouble P) ∈ c.source
      by_cases hpB : p ∈ PathCompletion.bdry D
      · have hpReg : IsEuclidRegBdryPt D p := by
          by_contra hnr; apply hz
          exact ⟨p, ⟨hpB, hnr⟩, by cases b; rfl; exact HeronDouble.inl_eq_inr_of_mem hpB⟩
        have hmk : (HeronDouble.mk p b : HeronDouble P) = HeronDouble.inl p := by
          cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem hpB).symm
        rw [hmk]
        refine ⟨(seamOf ⟨p, hpReg⟩).chart, Or.inr ⟨⟨p, hpReg⟩, rfl⟩, ?_⟩
        rw [(seamOf ⟨p, hpReg⟩).hsource, hseam_p]; exact Metric.mem_ball_self (seamOf ⟨p, hpReg⟩).hr
      · cases b
        · exact ⟨c₀, hc₀_mem, ⟨p, hpB, rfl⟩⟩
        · exact ⟨c_minus, hc_minus_mem, ⟨p, hpB, rfl⟩⟩
    · obtain ⟨r, R, t, hr, hR, hsub, heq⟩ := htrans_all c₁ hc₁ c₂ hc₂ z hz
      exact ⟨r, R, t, hr, hR.2, hsub, heq⟩
  have hvol_chart : ∀ c ∈ charts, ∀ A : Set (HeronDouble P), MeasurableSet A → A ⊆ c.source →
      euclideanDoubleVol D P A = volume (c.toFun '' A) := by
    intro c hc A hA hAsub
    rw [euclideanDoubleVol_apply D P hA]
    rcases hc with (rfl | rfl) | ⟨q, rfl⟩
    · have hemp_r : ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A) = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hxA
        exact Set.disjoint_left.mp (HeronDouble.disjoint_inl_inr_compl_B P) (hAsub hxA)
          ⟨PathCompletion.ofPt x, fun h => h ⟨x, rfl⟩, rfl⟩
      have him : c₀.toFun '' A = (fun x : PathMetric D => x.val) ''
          ((fun x : PathMetric D => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A) := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hzA, rfl⟩
          obtain ⟨p, hp, rfl⟩ := hAsub hzA
          obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hp
          exact ⟨x, hzA, (hc₀_to_inl x).symm⟩
        · rintro ⟨x, hxA, rfl⟩
          exact ⟨HeronDouble.inl (PathCompletion.ofPt x), hxA, hc₀_to_inl x⟩
      rw [hemp_r, him]; simp
    · have hemp_l : ((fun x : PathMetric D => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A) = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hxA
        exact Set.disjoint_left.mp (HeronDouble.disjoint_inl_inr_compl_B P)
          ⟨PathCompletion.ofPt x, fun h => h ⟨x, rfl⟩, rfl⟩ (hAsub hxA)
      have him : c_minus.toFun '' A = orthApply J '' ((fun x : PathMetric D => x.val) ''
          ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A)) := by
        ext y; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hzA, rfl⟩
          obtain ⟨p, hp, rfl⟩ := hAsub hzA
          obtain ⟨x, rfl⟩ : p ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, PathCompletion.bdry] using hp
          exact ⟨x.val, ⟨x, hzA, rfl⟩, (hcm_to_inr x).symm⟩
        · rintro ⟨v, ⟨x, hxA, rfl⟩, rfl⟩
          exact ⟨HeronDouble.inr (PathCompletion.ofPt x), hxA, hcm_to_inr x⟩
      rw [hemp_l, him, Set.image_empty, measure_empty, zero_add]
      have hmeas_v : MeasurableSet ((fun x : PathMetric D => x.val) ''
          ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A)) :=
        (isOpenEmbedding_pathMetric_euclid D).measurableEmbedding.measurableSet_image.mpr
          ((measurableEmbedding_inr_ofPt D P).measurable hA)
      have hpre_J : orthApply J ⁻¹' (orthApply J '' ((fun x : PathMetric D => x.val) ''
          ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A))) =
          (fun x : PathMetric D => x.val) ''
            ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A) :=
        Set.preimage_image_eq _ (isometry_orthApply J).injective
      have hmeas_img : MeasurableSet (orthApply J '' ((fun x : PathMetric D => x.val) ''
          ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A))) :=
        (orthToLinearIsometryEquiv J).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hmeas_v
      rw [← (measurePreserving_orthApply J).measure_preimage hmeas_img.nullMeasurableSet, hpre_J]
    · let S := seamOf q
      set x_p := PathCompletion.proj D S.p
      set h_p := ⟪S.n, x_p⟫_ℝ
      let A_l := (fun x : PathMetric D => x.val) ''
        ((fun x : PathMetric D => (HeronDouble.inl (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A)
      let A_r := (fun x : PathMetric D => x.val) ''
        ((fun x : PathMetric D => (HeronDouble.inr (PathCompletion.ofPt x) : HeronDouble P)) ⁻¹' A)
      let A_b := S.chart.toFun '' (A ∩ HeronDouble.inl '' P.B)
      have hAl_meas : MeasurableSet A_l :=
        (isOpenEmbedding_pathMetric_euclid D).measurableEmbedding.measurableSet_image.mpr
          ((measurableEmbedding_inl_ofPt D P).measurable hA)
      have hAr_meas : MeasurableSet A_r :=
        (isOpenEmbedding_pathMetric_euclid D).measurableEmbedding.measurableSet_image.mpr
          ((measurableEmbedding_inr_ofPt D P).measurable hA)
      have hAb_sub_H : A_b ⊆ { y : EuclideanVec (k + 2) | ⟪S.n, y⟫_ℝ = h_p } := by
        rintro _ ⟨z, ⟨hzA, ⟨u, huB, rfl⟩⟩, rfl⟩
        have h := S.htoFun_bdry u huB (hAsub hzA)
        rw [h.1]; have h0 : ⟪S.n, PathCompletion.proj D u - x_p⟫_ℝ = 0 := h.2
        rw [inner_sub_right] at h0; exact sub_eq_zero.mp h0
      have hAb_null : volume A_b = 0 := measure_mono_null hAb_sub_H (volume_hyperplane_zero S.n S.hn h_p)
      have hAl_lt : ∀ y ∈ A_l, ⟪S.n, y⟫_ℝ < h_p := by
        rintro _ ⟨x, hxA, rfl⟩
        have hsrc := hAsub hxA
        have hinv : S.chart.invFun x.val = HeronDouble.inl (PathCompletion.ofPt x) := by
          rw [← S.htoFun_inl x hsrc]; exact S.chart.left_inv _ hsrc
        have hball : x.val ∈ Metric.ball x_p S.r := S.htarget ▸ (S.htoFun_inl x hsrc ▸ S.chart.mapsTo hsrc)
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with h0 | hgt
        · obtain ⟨u, huB, _, _, hinv'⟩ := S.hin_half_bdry x.val hball (by rw [inner_sub_right]; linarith)
          have hux : PathCompletion.ofPt x = u := (HeronDouble.mk_eq_iff.mp (hinv.symm.trans hinv')).1
          exact (hux ▸ huB) ⟨x, rfl⟩
        · obtain ⟨x', _, _, hinv'⟩ := S.hin_half_inr x.val hball (by rw [inner_sub_right]; linarith)
          exact (HeronDouble.inl_eq_inr_iff.mp (hinv.symm.trans hinv')).2 ⟨x, rfl⟩
      have hAr_gt : ∀ y ∈ facetReflAffine S.n S.hn h_p '' A_r, h_p < ⟪S.n, y⟫_ℝ := by
        rintro _ ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
        have hsrc := hAsub hxA
        have hinv : S.chart.invFun (facetReflAffine S.n S.hn h_p x.val) = HeronDouble.inr (PathCompletion.ofPt x) := by
          rw [← S.htoFun_inr x hsrc]; exact S.chart.left_inv _ hsrc
        have hball : facetReflAffine S.n S.hn h_p x.val ∈ Metric.ball x_p S.r :=
          S.htarget ▸ (S.htoFun_inr x hsrc ▸ S.chart.mapsTo hsrc)
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hlt
        · obtain ⟨u, huB, _, _, hinv'⟩ := S.hin_half_bdry _ hball (by rw [inner_sub_right]; linarith)
          have hux : PathCompletion.ofPt x = u := (HeronDouble.mk_eq_iff.mp (hinv.symm.trans hinv')).1
          exact (hux ▸ huB) ⟨x, rfl⟩
        · obtain ⟨x', _, _, hinv'⟩ := S.hin_half_inl _ hball (by rw [inner_sub_right]; linarith)
          exact (HeronDouble.inl_eq_inr_iff.mp (hinv'.symm.trans hinv)).2 ⟨x', rfl⟩
      have him_eq : S.chart.toFun '' A = A_l ∪ (facetReflAffine S.n S.hn h_p '' A_r) ∪ A_b := by
        ext y; simp only [Set.mem_union]
        constructor
        · rintro ⟨z, hzA, rfl⟩
          refine Quotient.inductionOn z (fun ⟨u, b⟩ hzA => ?_) hzA
          change (HeronDouble.mk u b : HeronDouble P) ∈ A at hzA
          change (S.chart.toFun (HeronDouble.mk u b : HeronDouble P) ∈ A_l ∨
            S.chart.toFun (HeronDouble.mk u b : HeronDouble P) ∈ facetReflAffine S.n S.hn h_p '' A_r) ∨
            S.chart.toFun (HeronDouble.mk u b : HeronDouble P) ∈ A_b
          by_cases huB : u ∈ PathCompletion.bdry D
          · have hmk : (HeronDouble.mk u b : HeronDouble P) = HeronDouble.inl u := by
              cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem huB).symm
            rw [hmk] at hzA ⊢; exact Or.inr ⟨HeronDouble.inl u, ⟨hzA, ⟨u, huB, rfl⟩⟩, rfl⟩
          · obtain ⟨x, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [PathCompletion.bdry] using huB
            cases b
            · left; left
              change S.chart.toFun (HeronDouble.inl (PathCompletion.ofPt x)) ∈ A_l
              rw [S.htoFun_inl x (hAsub hzA)]; exact ⟨x, hzA, rfl⟩
            · left; right
              change S.chart.toFun (HeronDouble.inr (PathCompletion.ofPt x)) ∈ facetReflAffine S.n S.hn h_p '' A_r
              rw [S.htoFun_inr x (hAsub hzA)]; exact ⟨x.val, ⟨x, hzA, rfl⟩, rfl⟩
        · rintro ((⟨x, hxA, rfl⟩ | ⟨_, ⟨x, hxA, rfl⟩, rfl⟩) | ⟨z, ⟨hzA, _⟩, rfl⟩)
          · exact ⟨HeronDouble.inl (PathCompletion.ofPt x), hxA, S.htoFun_inl x (hAsub hxA)⟩
          · exact ⟨HeronDouble.inr (PathCompletion.ofPt x), hxA, S.htoFun_inr x (hAsub hxA)⟩
          · exact ⟨z, hzA, rfl⟩
      let hrefl_homeo : EuclideanVec (k + 2) ≃ₜ EuclideanVec (k + 2) :=
        ((orthToLinearIsometryEquiv (reflOrth S.n S.hn)).toHomeomorph).trans (Homeomorph.addRight ((2 * h_p) • S.n))
      have hrefl_fun : (hrefl_homeo : EuclideanVec (k + 2) → EuclideanVec (k + 2)) = facetReflAffine S.n S.hn h_p :=
        funext fun _ => rfl
      have hAr_img_meas : MeasurableSet (facetReflAffine S.n S.hn h_p '' A_r) := by
        rw [← hrefl_fun]; exact hrefl_homeo.measurableEmbedding.measurableSet_image.mpr hAr_meas
      have hdisj_lr : Disjoint A_l (facetReflAffine S.n S.hn h_p '' A_r) :=
        Set.disjoint_left.mpr fun y h1 h2 => by linarith [hAl_lt y h1, hAr_gt y h2]
      have hvol_Ar : volume (facetReflAffine S.n S.hn h_p '' A_r) = volume A_r := by
        rw [← (measurePreserving_facetReflAffine S.n S.hn h_p).measure_preimage hAr_img_meas.nullMeasurableSet,
          ← hrefl_fun, Set.preimage_image_eq _ hrefl_homeo.injective]
      rw [him_eq]
      have h1 : volume (A_l ∪ facetReflAffine S.n S.hn h_p '' A_r ∪ A_b) =
          volume (A_l ∪ facetReflAffine S.n S.hn h_p '' A_r) :=
        le_antisymm ((measure_union_le _ _).trans (by rw [hAb_null, add_zero])) (measure_mono Set.subset_union_left)
      rw [h1, measure_union hdisj_lr hAr_img_meas, hvol_Ar]
  have hconeAt := polytope_cone_at_sigma Q hComp hBne hBreg_dense hBreg_ne hbdry_cone
  -- Step 10: Lift any ambient facet point `(z, n_z, h_z)` to a seam chart in `charts` with normal `n_z`!
  have hfacet_lift : ∀ (z n_z : EuclideanVec (k + 2)) (h_z : ℝ),
      IsAmbientFacetPoint Q z n_z h_z →
      ∃ (S : PolytopeSeamData Q P Sigma), S.chart ∈ charts ∧ PathCompletion.proj D S.p = z ∧ S.n = n_z := by
    intro z n_z h_z ⟨hnz, hz_fr, hnz_eq, r_z, hr_z, hball_z⟩
    have hz_frD : z ∈ frontier D.U := (frontier_interior_polytope Q).symm ▸ hz_fr
    obtain ⟨ρ, hρ, s, hs, Λ, hdisj, hiff, hcones⟩ := hfront_cones z hz_frD
    obtain ⟨_, p_z, e_z, hpzB, hpz_proj, hez_apex, hez_ofPt, hez_isom, _⟩ := hcones ⟨0, hs⟩
    -- Prove `IsEuclidRegBdryPt D p_z` directly via `isEuclidRegBdryPt_of_local_halfBall` on radius `r_0 := min (min (r_z / 2) (ρ / 2)) (1 / 2)`!
    set r₀ := min (min (r_z / 2) (ρ / 2)) (1 / 2)
    have hr₀ : 0 < r₀ := lt_min (lt_min (half_pos hr_z) (half_pos hρ)) (by positivity)
    have hr₀_le_rz : r₀ ≤ r_z / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hr₀_le_ρ : r₀ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_right _ _
    have hiff_z : ∀ y ∈ Metric.ball z r_z, y ∈ interior Q.carrier ↔ ⟪n_z, y - z⟫_ℝ < 0 := fun y hy => by
      rw [hball_z y hy, inner_sub_right, hnz_eq, sub_neg]
    have hconv_half : ∀ y₁ y₂ : EuclideanVec (k + 2),
        y₁ ∈ Metric.ball z r₀ → ⟪n_z, y₁ - z⟫_ℝ < 0 →
        y₂ ∈ Metric.ball z r₀ → ⟪n_z, y₂ - z⟫_ℝ < 0 →
        ∀ t : Set.Icc (0 : ℝ) 1, (1 - (t : ℝ)) • y₁ + (t : ℝ) • y₂ ∈ D.U := by
      intro y₁ y₂ hy₁ hlt₁ hy₂ hlt₂ t
      have ht_ball : (1 - (t : ℝ)) • y₁ + (t : ℝ) • y₂ ∈ Metric.ball z r_z := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : ((1 - (t : ℝ)) • y₁ + (t : ℝ) • y₂) - z = (1 - (t : ℝ)) • (y₁ - z) + (t : ℝ) • (y₂ - z) := by module
        rw [hsub]
        have h1 : ‖y₁ - z‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy₁
        have h2 : ‖y₂ - z‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy₂
        calc ‖(1 - (t : ℝ)) • (y₁ - z) + (t : ℝ) • (y₂ - z)‖
            ≤ ‖(1 - (t : ℝ)) • (y₁ - z)‖ + ‖(t : ℝ) • (y₂ - z)‖ := norm_add_le _ _
          _ = (1 - (t : ℝ)) * ‖y₁ - z‖ + (t : ℝ) * ‖y₂ - z‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1]
          _ < r₀ := by
              rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
              · rw [← ht0]; linarith
              · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
                · rw [ht1]; linarith
                · nlinarith
          _ < r_z := lt_of_le_of_lt hr₀_le_rz (half_lt_self hr_z)
      have ht_neg : ⟪n_z, ((1 - (t : ℝ)) • y₁ + (t : ℝ) • y₂) - z⟫_ℝ < 0 := by
        have hsub : ((1 - (t : ℝ)) • y₁ + (t : ℝ) • y₂) - z = (1 - (t : ℝ)) • (y₁ - z) + (t : ℝ) • (y₂ - z) := by module
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · rw [← ht0]; linarith
        · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
          · rw [ht1]; linarith
          · nlinarith
      exact (hiff_z _ ht_ball).mpr ht_neg
    -- Check that `(Λ ⟨0, hs⟩).U` is the ENTIRE open hemisphere `{ ω | ⟪n_z, ω⟫ < 0 }` (since `B(z, r_z) ∩ int(Q)` is connected)!
    have hΛ0_eq : (Λ ⟨0, hs⟩).U = { ω : ArcSphere (k + 1) | ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } := by
      have hopen_hemi : ∀ ω : ArcSphere (k + 1), ⟪n_z, ω.toSphere.1⟫_ℝ < 0 ↔ z + r₀ • ω.toSphere.1 ∈ D.U := fun ω => by
        have hball : z + r₀ • ω.toSphere.1 ∈ Metric.ball z r_z := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le,
            ω.norm_vec, mul_one]
          exact lt_of_le_of_lt hr₀_le_rz (half_lt_self hr_z)
        rw [show D.U = interior Q.carrier from rfl, hiff_z _ hball, add_sub_cancel_left, inner_smul_right]
        exact ⟨fun h => mul_neg_of_pos_of_neg hr₀ h, fun h => by nlinarith⟩
      have hsub_all : ∀ a : Fin s, (Λ a).U ⊆ { ω : ArcSphere (k + 1) | ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } := fun a ω hω =>
        (hopen_hemi ω).mpr ((hiff r₀ hr₀ (by linarith [hr₀_le_ρ]) ω).mpr ⟨a, hω⟩)
      -- `{ ω | ⟪n_z, ω⟫ < 0 }` is connected (open hemisphere on `S^{k+1}`, `k + 1 ≥ 1`) and covered by disjoint open `(Λ a).U`!
      have hhemi_conn : IsConnected { ω : ArcSphere (k + 1) | ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } := by
        -- `isPreconnected_sphere_sign_cell` for 1 hyperplane `fun _ : Fin 1 => n_z` and `σ = fun _ => true`!
        have hpc := isPreconnected_sphere_sign_cell (k := k + 1) (by omega) (fun _ : Fin 1 => n_z) (fun _ => true)
        have heq : { u : ArcSphere (k + 1) | ∀ i : Fin 1, if (fun _ : Fin 1 => true) i then ⟪n_z, u.toSphere.1⟫_ℝ < 0 else 0 < ⟪n_z, u.toSphere.1⟫_ℝ } =
            { ω : ArcSphere (k + 1) | ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } := by ext ω; simp
        rw [heq] at hpc
        refine ⟨⟨⟨⟨-n_z, by rw [mem_sphere_zero_iff_norm, norm_neg, hnz]⟩⟩, ?_⟩, hpc⟩
        simp only [Set.mem_ofPred_eq, inner_neg_right, real_inner_self_eq_norm_sq, hnz]; norm_num
      have hsub_union : { ω : ArcSphere (k + 1) | ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } ⊆ ⋃ a : Fin s, (Λ a).U := fun ω hω =>
        Set.mem_iUnion.mpr ((hiff r₀ hr₀ (by linarith [hr₀_le_ρ]) ω).mp ((hopen_hemi ω).mp hω))
      apply Set.Subset.antisymm (hsub_all ⟨0, hs⟩)
      intro ω hω
      obtain ⟨ω₀, hω₀⟩ := (Λ ⟨0, hs⟩).nonempty_U
      have hU_eq : (⋃ a : Fin s, (Λ a).U) = { ω : ArcSphere (k + 1) | ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } :=
        Set.Subset.antisymm (Set.iUnion_subset hsub_all) hsub_union
      have hclopen_0 : IsClopen ((Subtype.val : { ω : ArcSphere (k + 1) // ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } → ArcSphere (k + 1)) ⁻¹'
          (Λ ⟨0, hs⟩).U) := by
        refine ⟨?_, (Λ ⟨0, hs⟩).isOpen_U.preimage continuous_subtypeVal⟩
        rw [← isOpen_compl_iff]
        have hceq : (Subtype.val ⁻¹' (Λ ⟨0, hs⟩).U : Set { ω : ArcSphere (k + 1) // ⟪n_z, ω.toSphere.1⟫_ℝ < 0 })ᶜ =
            ⋃ (a : Fin s) (_ : a ≠ ⟨0, hs⟩), Subtype.val ⁻¹' (Λ a).U := by
          ext ⟨u, hu⟩; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
          constructor
          · intro hnot
            obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hsub_union hu)
            exact ⟨a, fun heq => hnot (heq ▸ ha), ha⟩
          · rintro ⟨a, hne, ha⟩ h0
            exact Set.disjoint_left.mp (hdisj a ⟨0, hs⟩ hne) ha h0
        rw [hceq]
        exact isOpen_iUnion fun a => isOpen_iUnion fun _ => (Λ a).isOpen_U.preimage continuous_subtypeVal
      haveI : ConnectedSpace { ω : ArcSphere (k + 1) // ⟪n_z, ω.toSphere.1⟫_ℝ < 0 } :=
        Subtype.connectedSpace hhemi_conn
      rcases isClopen_iff.mp hclopen_0 with hemp | huniv
      · exfalso
        have hmem : (⟨ω₀, hsub_all ⟨0, hs⟩ hω₀⟩ : { ω : ArcSphere (k + 1) // ⟪n_z, ω.toSphere.1⟫_ℝ < 0 }) ∈
            Subtype.val ⁻¹' (Λ ⟨0, hs⟩).U := hω₀
        rw [hemp] at hmem; exact hmem
      · have : (⟨ω, hω⟩ : { ω : ArcSphere (k + 1) // ⟪n_z, ω.toSphere.1⟫_ℝ < 0 }) ∈ Subtype.val ⁻¹' (Λ ⟨0, hs⟩).U := by
          rw [huniv]; trivial
        exact this
    have hpz_reg : IsEuclidRegBdryPt D p_z := by
      refine isEuclidRegBdryPt_of_local_halfBall D hpzB hr₀ hnz ?_ ?_ ?_
      · intro y hy_dist hy_neg
        rw [hpz_proj] at hy_dist hy_neg
        have hy_ne : y ≠ z := fun h => by rw [h, sub_self, inner_zero_right] at hy_neg; linarith
        set ry := ‖y - z‖
        have hry0 : 0 < ry := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
        have hry_lt : ry < r₀ := by simpa [ry, dist_eq_norm] using hy_dist
        let uy : ArcSphere (k + 1) := ⟨⟨ry⁻¹ • (y - z), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hry0.le), inv_mul_cancel₀ hry0.ne']⟩⟩
        have huy_mem : uy ∈ (Λ ⟨0, hs⟩).U := by
          rw [hΛ0_eq]; simp only [Set.mem_ofPred_eq, uy, inner_smul_right]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr hry0) hy_neg
        have hy_eq : z + ry • uy.toSphere.1 = y := by simp only [uy, smul_smul, mul_inv_cancel₀ hry0.ne', one_smul]; abel
        obtain ⟨hx_ball, he_eq⟩ := hez_ofPt ⟨ry, hry0, lt_of_lt_of_le hry_lt hr₀_le_ρ⟩ ⟨uy, huy_mem⟩
        refine ⟨⟨z + ry • uy.toSphere.1, (hiff ry hry0 (by linarith [hry_lt, hr₀_le_ρ]) uy).mpr ⟨⟨0, hs⟩, huy_mem⟩⟩, hy_eq, ?_⟩
        rw [Metric.mem_ball]
        have h := hez_isom ⟨_, hx_ball⟩ ⟨p_z, Metric.mem_ball_self (half_pos hρ)⟩
        simp only [he_eq, hez_apex, euclideanConeDist] at h; rw [h]; exact hry_lt
      · intro x hx_ball
        have hx_z : x.val ∈ Metric.ball z r_z := by
          rw [Metric.mem_ball]
          calc dist x.val z = dist (PathCompletion.proj D (PathCompletion.ofPt x)) (PathCompletion.proj D p_z) := by
                rw [PathCompletion.proj_ofPt, hpz_proj]
            _ ≤ dist (PathCompletion.ofPt x) p_z := PathCompletion.dist_proj_le _ _
            _ < r₀ := Metric.mem_ball.mp hx_ball
            _ < r_z := lt_of_le_of_lt hr₀_le_rz (half_lt_self hr_z)
        rw [hpz_proj]; exact (hiff_z x.val hx_z).mp x.mem
      · intro x₁ x₂ hx₁ hx₂
        have hx₁_ball : x₁.val ∈ Metric.ball z r₀ := by
          rw [Metric.mem_ball]
          calc dist x₁.val z = dist (PathCompletion.proj D (PathCompletion.ofPt x₁)) (PathCompletion.proj D p_z) := by
                rw [PathCompletion.proj_ofPt, hpz_proj]
            _ ≤ dist (PathCompletion.ofPt x₁) p_z := PathCompletion.dist_proj_le _ _
            _ < r₀ := Metric.mem_ball.mp hx₁
        have hx₂_ball : x₂.val ∈ Metric.ball z r₀ := by
          rw [Metric.mem_ball]
          calc dist x₂.val z = dist (PathCompletion.proj D (PathCompletion.ofPt x₂)) (PathCompletion.proj D p_z) := by
                rw [PathCompletion.proj_ofPt, hpz_proj]
            _ ≤ dist (PathCompletion.ofPt x₂) p_z := PathCompletion.dist_proj_le _ _
            _ < r₀ := Metric.mem_ball.mp hx₂
        have hneg₁ : ⟪n_z, x₁.val - z⟫_ℝ < 0 :=
          (hiff_z x₁.val (Metric.ball_subset_ball (hr₀_le_rz.trans (half_le_self hr_z.le)) hx₁_ball)).mp x₁.mem
        have hneg₂ : ⟪n_z, x₂.val - z⟫_ℝ < 0 :=
          (hiff_z x₂.val (Metric.ball_subset_ball (hr₀_le_rz.trans (half_le_self hr_z.le)) hx₂_ball)).mp x₂.mem
        apply le_antisymm _ (PathMetric.dist_val_le x₁ x₂)
        have hseg := hconv_half x₁.val x₂.val hx₁_ball hneg₁ hx₂_ball hneg₂
        have hd_lt : dist x₁.val x₂.val < (euclidAmbient (k + 2)).R_max := by
          change dist x₁.val x₂.val < 2
          calc dist x₁.val x₂.val ≤ dist x₁.val z + dist z x₂.val := dist_triangle _ _ _
            _ = dist x₁.val z + dist x₂.val z := by rw [dist_comm z x₂.val]
            _ < r₀ + r₀ := add_lt_add (Metric.mem_ball.mp hx₁_ball) (Metric.mem_ball.mp hx₂_ball)
            _ < 2 := by linarith
        let c := GeoChain.single (G := euclidAmbient (k + 2)) (U := D.U) (x := x₁.val) (y := x₂.val) hd_lt hseg
        have hle : dist x₁ x₂ ≤ c.len := by change PathMetric.pdist x₁ x₂ ≤ c.len; exact PathMetric.pdist_le_len c
        have hls := geoChain_len_single (G := euclidAmbient (k + 2)) (U := D.U) (x := x₁.val) (y := x₂.val) hd_lt hseg
        rwa [hls] at hle
    refine ⟨seamOf ⟨p_z, hpz_reg⟩, Or.inr ⟨⟨p_z, hpz_reg⟩, rfl⟩,
      by rw [hseam_p]; exact hpz_proj,
      hseam_uniq ⟨p_z, hpz_reg⟩ n_z r_z hnz hr_z (hpz_proj.symm ▸ hiff_z)⟩
  refine ⟨{
    hComp := hComp
    hBne := hBne
    hBreg_dense := hBreg_dense
    hBreg_ne := hBreg_ne
    hX_len := isRegularLengthSpace_diff_euclidReg D
    hClosed_sing := isClosed_euclidSing D
    n₀ := n₀
    hn₀ := hn₀
    hn₀_facet := hn₀_facet
    charts := charts
    oriented_atlas := horiented_atlas
    vol_chart := hvol_chart
    coneAt := hconeAt
    hSigma_ne := hSigma_ne
    c₀ := c₀
    c_minus := c_minus
    hc₀ := hc₀_mem
    hc_minus := hc_minus_mem
    hvol_univ := euclideanDoubleVol_univ D P
    hc₀_src := rfl
    hc₀_tgt := rfl
    hc₀_to := hc₀_to_inl
    hc_m_src := rfl
    hc_m_tgt := rfl
    hc_m_to := hcm_to_inr
    hchart_class := fun c hc => by
      rcases hc with (rfl | rfl) | ⟨q, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨seamOf q, rfl⟩)
    hfacet_lift := hfacet_lift
    htrans_all := htrans_all }⟩

end EuclideanDoubleConstruction

end PolyhedralBilliards

end
