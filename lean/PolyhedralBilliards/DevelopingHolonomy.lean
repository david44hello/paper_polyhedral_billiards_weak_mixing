-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.HaarCocycle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Universal Cover, Affine Holonomy, and Developing Map for Oriented Flat Manifolds (§5.1)

For any connected oriented flat `d`-manifold `Mreg = Sigmaᶜ` equipped with an oriented flat atlas
`charts : Set (FlatChart M Sigma d)` (`FlatAtlasOriented charts`) and basepoint `x₀ : Mreg`:
1. Constructs the universal cover `FlatUniversalCover Mreg x₀ := Σ x : Mreg, Path.Homotopic.Quotient x₀ x`,
   covering projection `ucProj`, and deck action `deckAct` of `FundamentalGroup Mreg x₀`.
2. Constructs local chart transition cocycles in `AffOrth d` (`SO(d) ⋉ ℝ^d`) and path transport
   along continuous paths (invariant under homotopy rel endpoints).
3. Constructs an affine holonomy homomorphism `hol : FundamentalGroup Mreg x₀ →* AffOrth d`
   (with linear part in `SpecialOrthGroup (EuclideanVec d)`) and the oriented flat developing map
   `dev : FlatUniversalCover Mreg x₀ → EuclideanVec d` in `exists_flat_developing_and_holonomy`.
4. Proves deck equivariance `dev (deckAct γ z) = affApply (hol γ) (dev z)`,
   local chart agreement (local isometry), path-length bound via `eVariationOn`, and straight-line
   development of locally unit-speed geodesic curves `γ : ℝ → Mreg`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace Topology unitInterval
open Set Metric Filter

section DevelopingHolonomy

variable {M : Type*} [MetricSpace M] {Sigma : Set M} {d : ℕ}

/-- Action of `g = (R, t) ∈ AffOrth d` on `ℝ^d`: `g · y = R y + t`. -/
noncomputable def affApply (g : AffOrth d) (y : EuclideanVec d) : EuclideanVec d :=
  orthApply g.rot y + g.trans

theorem affApply_one (y : EuclideanVec d) : affApply (1 : AffOrth d) y = y := by
  change orthApply 1 y + 0 = y
  simp

theorem affApply_mul (g₁ g₂ : AffOrth d) (y : EuclideanVec d) :
    affApply (g₁ * g₂) y = affApply g₁ (affApply g₂ y) := by
  change orthApply (g₁.rot * g₂.rot) y + (orthApply g₁.rot g₂.trans + g₁.trans) =
    orthApply g₁.rot (orthApply g₂.rot y + g₂.trans) + g₁.trans
  have hmul : orthApply (g₁.rot * g₂.rot) y = orthApply g₁.rot (orthApply g₂.rot y) := rfl
  have hadd : orthApply g₁.rot (orthApply g₂.rot y + g₂.trans) =
      orthApply g₁.rot (orthApply g₂.rot y) + orthApply g₁.rot g₂.trans :=
    g₁.rot.1.val.map_add _ _
  rw [hmul, hadd]; abel

theorem affApply_isometry (g : AffOrth d) : Isometry (affApply g) := by
  rw [isometry_iff_dist_eq]
  intro x y
  simp only [affApply, dist_eq_norm, add_sub_add_right_eq_sub]
  have hsub : orthApply g.rot x - orthApply g.rot y = orthApply g.rot (x - y) :=
    (g.rot.1.val.map_sub x y).symm
  rw [hsub]
  exact g.rot.2 (x - y)

/-- Uniqueness of rigid motion agreeing on a nonempty open ball in `ℝ^d` (`d ≥ 1` or any `d`). -/
theorem affApply_eq_of_eqOn_ball {g₁ g₂ : AffOrth d} {y₀ : EuclideanVec d} {r : ℝ} (hr : 0 < r)
    (heq : ∀ y ∈ Metric.ball y₀ r, affApply g₁ y = affApply g₂ y) :
    g₁ = g₂ := by
  have hy0 : affApply g₁ y₀ = affApply g₂ y₀ := heq y₀ (Metric.mem_ball_self hr)
  have hrot : ∀ v : EuclideanVec d, orthApply g₁.rot v = orthApply g₂.rot v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set s : ℝ := (r / 2) / ‖v‖
      have hs_pos : 0 < s := div_pos (half_pos hr) hnv
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hmem : y₀ + s • v ∈ Metric.ball y₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs_pos.le]
        have : s * ‖v‖ = r / 2 := div_mul_cancel₀ (r / 2) hnv.ne'
        rw [this]
        linarith
      have h1 := heq (y₀ + s • v) hmem
      have hdiff : affApply g₁ (y₀ + s • v) - affApply g₁ y₀ =
          affApply g₂ (y₀ + s • v) - affApply g₂ y₀ := by
        rw [h1, hy0]
      simp only [affApply, orthApply_add, orthApply_smul] at hdiff
      have hdiff' : s • orthApply g₁.rot v = s • orthApply g₂.rot v := by
        calc s • orthApply g₁.rot v
            = (orthApply g₁.rot y₀ + s • orthApply g₁.rot v + g₁.trans) -
                (orthApply g₁.rot y₀ + g₁.trans) := by abel
          _ = (orthApply g₂.rot y₀ + s • orthApply g₂.rot v + g₂.trans) -
                (orthApply g₂.rot y₀ + g₂.trans) := hdiff
          _ = s • orthApply g₂.rot v := by abel
      have hinv := congrArg (fun w => s⁻¹ • w) hdiff'
      simpa [smul_smul, inv_mul_cancel₀ hs_ne] using hinv
  have hrot_eq : g₁.rot = g₂.rot := by
    apply Subtype.ext
    apply Units.ext
    exact ContinuousLinearMap.ext hrot
  have htrans_eq : g₁.trans = g₂.trans := by
    simp only [affApply, hrot_eq] at hy0
    exact add_left_cancel hy0
  exact AffOrth.ext hrot_eq htrans_eq

/-! ### Local chart balls and transition cocycle -/

private lemma flatChart_ball_subset_image (c : FlatChart M Sigma d)
    {x : M} (hx : x ∈ c.source) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, Metric.ball (c.toFun x) δ ⊆ c.toFun '' Metric.ball x r := by
  have hy : c.toFun x ∈ c.target := c.mapsTo hx
  have hnhds : c.target ∈ 𝓝 (c.toFun x) := c.isOpen_target.mem_nhds hy
  have hcontAt : ContinuousAt c.invFun (c.toFun x) :=
    (c.continuousOn_invFun (c.toFun x) hy).continuousAt hnhds
  have hpre : c.invFun ⁻¹' Metric.ball x r ∈ 𝓝 (c.toFun x) := by
    have hmem : c.invFun (c.toFun x) ∈ Metric.ball x r := by
      rw [c.left_inv x hx]; exact Metric.mem_ball_self hr
    exact hcontAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem)
  have hinter : c.target ∩ c.invFun ⁻¹' Metric.ball x r ∈ 𝓝 (c.toFun x) :=
    Filter.inter_mem hnhds hpre
  rcases Metric.mem_nhds_iff.mp hinter with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun y hy_ball => ?_⟩
  have ⟨hy_t, hy_m⟩ := hsub hy_ball
  exact ⟨c.invFun y, hy_m, c.right_inv y hy_t⟩

private def HasChartTrans (c₁ c₂ : FlatChart M Sigma d) (x : M) (g : AffOrth d) : Prop :=
  g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
  ∃ r > 0, Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
    ∀ z ∈ Metric.ball x r, c₂.toFun z = affApply g (c₁.toFun z)

private lemma hasChartTrans_exists {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {c₁ c₂ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts) {x : M} (hx : x ∈ c₁.source ∩ c₂.source) :
    ∃ g : AffOrth d, HasChartTrans c₁ c₂ x g := by
  rcases hatlas.2 c₁ hc₁ c₂ hc₂ x hx with ⟨r, R, t, hr, hR, hsub, heq⟩
  exact ⟨⟨R, t⟩, hR, r, hr, hsub, heq⟩

private lemma hasChartTrans_unique {c₁ c₂ : FlatChart M Sigma d} {x : M} {g₁ g₂ : AffOrth d}
    (h₁ : HasChartTrans c₁ c₂ x g₁) (h₂ : HasChartTrans c₁ c₂ x g₂) : g₁ = g₂ := by
  rcases h₁ with ⟨_, r₁, hr₁, hsub₁, heq₁⟩
  rcases h₂ with ⟨_, r₂, hr₂, _, heq₂⟩
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hx₁ : x ∈ c₁.source := (hsub₁ (Metric.mem_ball_self hr₁)).1
  rcases flatChart_ball_subset_image c₁ hx₁ hr with ⟨δ, hδ, hball⟩
  refine affApply_eq_of_eqOn_ball (y₀ := c₁.toFun x) hδ (fun y hy => ?_)
  rcases hball hy with ⟨z, hz, rfl⟩
  have hz₁ : z ∈ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz₂ : z ∈ Metric.ball x r₂ := Metric.ball_subset_ball (min_le_right _ _) hz
  rw [← heq₁ z hz₁, ← heq₂ z hz₂]

private noncomputable def chartTrans (c₁ c₂ : FlatChart M Sigma d) (x : M) : AffOrth d := by
  classical
  exact if h : ∃ g : AffOrth d, HasChartTrans c₁ c₂ x g then Classical.choose h else 1

private lemma chartTrans_eq_of_hasChartTrans {c₁ c₂ : FlatChart M Sigma d} {x : M} {g : AffOrth d}
    (hg : HasChartTrans c₁ c₂ x g) : chartTrans c₁ c₂ x = g := by
  have hex : ∃ g' : AffOrth d, HasChartTrans c₁ c₂ x g' := ⟨g, hg⟩
  unfold chartTrans
  simp only [hex, ↓reduceDIte]
  exact hasChartTrans_unique (Classical.choose_spec hex) hg

private lemma chartTrans_spec {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {c₁ c₂ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts) {x : M} (hx : x ∈ c₁.source ∩ c₂.source) :
    HasChartTrans c₁ c₂ x (chartTrans c₁ c₂ x) := by
  have hex := hasChartTrans_exists hatlas hc₁ hc₂ hx
  unfold chartTrans
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma chartTrans_rot_mem {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {c₁ c₂ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts) {x : M} (hx : x ∈ c₁.source ∩ c₂.source) :
    (chartTrans c₁ c₂ x).rot ∈ SpecialOrthGroup (EuclideanVec d) :=
  (chartTrans_spec hatlas hc₁ hc₂ hx).1

private lemma chartTrans_apply {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {c₁ c₂ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts) {x : M} (hx : x ∈ c₁.source ∩ c₂.source) :
    affApply (chartTrans c₁ c₂ x) (c₁.toFun x) = c₂.toFun x := by
  rcases chartTrans_spec hatlas hc₁ hc₂ hx with ⟨_, r, hr, _, heq⟩
  exact (heq x (Metric.mem_ball_self hr)).symm

private lemma chartTrans_self {c : FlatChart M Sigma d} {x : M} (hx : x ∈ c.source) :
    chartTrans c c x = 1 := by
  rcases Metric.isOpen_iff.mp c.isOpen_source x hx with ⟨r, hr, hsub⟩
  refine chartTrans_eq_of_hasChartTrans ⟨(SpecialOrthGroup (EuclideanVec d)).one_mem, r, hr,
    fun z hz => ⟨hsub hz, hsub hz⟩, fun z _ => (affApply_one _).symm⟩

private lemma chartTrans_mul {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {c₁ c₂ c₃ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts) (hc₃ : c₃ ∈ charts)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) (hx₃ : x ∈ c₃.source) :
    chartTrans c₂ c₃ x * chartTrans c₁ c₂ x = chartTrans c₁ c₃ x := by
  rcases chartTrans_spec hatlas hc₁ hc₂ ⟨hx₁, hx₂⟩ with ⟨hR₁₂, r₁₂, hr₁₂, hsub₁₂, heq₁₂⟩
  rcases chartTrans_spec hatlas hc₂ hc₃ ⟨hx₂, hx₃⟩ with ⟨hR₂₃, r₂₃, hr₂₃, hsub₂₃, heq₂₃⟩
  have hmul : HasChartTrans c₁ c₃ x (chartTrans c₂ c₃ x * chartTrans c₁ c₂ x) := by
    refine ⟨(SpecialOrthGroup (EuclideanVec d)).mul_mem hR₂₃ hR₁₂,
      min r₁₂ r₂₃, lt_min hr₁₂ hr₂₃, ?_, ?_⟩
    · intro z hz
      exact ⟨(hsub₁₂ (Metric.ball_subset_ball (min_le_left _ _) hz)).1,
        (hsub₂₃ (Metric.ball_subset_ball (min_le_right _ _) hz)).2⟩
    · intro z hz
      rw [affApply_mul, ← heq₁₂ z (Metric.ball_subset_ball (min_le_left _ _) hz),
        ← heq₂₃ z (Metric.ball_subset_ball (min_le_right _ _) hz)]
  exact (chartTrans_eq_of_hasChartTrans hmul).symm

private lemma chartTrans_eq_on_ball {c₁ c₂ : FlatChart M Sigma d} {x w : M} {g : AffOrth d}
    {r : ℝ} (hR : g.rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hsub : Metric.ball x r ⊆ c₁.source ∩ c₂.source)
    (heq : ∀ z ∈ Metric.ball x r, c₂.toFun z = affApply g (c₁.toFun z))
    (hw : w ∈ Metric.ball x r) :
    chartTrans c₁ c₂ w = g := by
  have hr' : 0 < r - dist w x := sub_pos.mpr (Metric.mem_ball.mp hw)
  have hball_sub : Metric.ball w (r - dist w x) ⊆ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z w x]
  exact chartTrans_eq_of_hasChartTrans ⟨hR, r - dist w x, hr',
    hball_sub.trans hsub, fun z hz => heq z (hball_sub hz)⟩

private lemma chartTrans_const_on_Icc {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {c₁ c₂ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts)
    {u v : ℝ} (huv : u ≤ v) {γ : ℝ → M} (hγ : ContinuousOn γ (Icc u v))
    (hmem : ∀ t ∈ Icc u v, γ t ∈ c₁.source ∩ c₂.source) :
    chartTrans c₁ c₂ (γ u) = chartTrans c₁ c₂ (γ v) := by
  have : ConnectedSpace ↥(Icc u v) := isConnected_iff_connectedSpace.mp (isConnected_Icc huv)
  let f : ↥(Icc u v) → AffOrth d := fun t => chartTrans c₁ c₂ (γ t.1)
  have hcont : Continuous (fun t : ↥(Icc u v) => γ t.1) := hγ.domRestrict
  have hloc : ∀ t : ↥(Icc u v), ∃ U : Set ↥(Icc u v), IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, f s = f t := by
    intro t
    rcases chartTrans_spec hatlas hc₁ hc₂ (hmem t.1 t.2) with ⟨hR, r, hr, hsub, heq⟩
    refine ⟨(fun s : ↥(Icc u v) => γ s.1) ⁻¹' Metric.ball (γ t.1) r,
      Metric.isOpen_ball.preimage hcont, Metric.mem_ball_self hr, fun s hs => ?_⟩
    exact chartTrans_eq_on_ball hR hsub heq hs
  let u₀ : ↥(Icc u v) := ⟨u, left_mem_Icc.mpr huv⟩
  let v₀ : ↥(Icc u v) := ⟨v, right_mem_Icc.mpr huv⟩
  let S : Set ↥(Icc u v) := { t | f t = f u₀ }
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    rcases hloc t with ⟨U, hU, htU, hconst⟩
    exact ⟨U, fun s hs => (hconst s hs).trans ht, hU, htU⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    rcases hloc t with ⟨U, hU, htU, hconst⟩
    exact ⟨U, fun s hs hfs => ht ((hconst s hs).symm.trans hfs), hU, htU⟩
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp hclopen with hbot | htop
    · exfalso
      have : u₀ ∈ S := rfl
      rw [hbot] at this
      exact this
    · exact htop
  have hv_mem : v₀ ∈ S := by rw [hS_univ]; trivial
  exact hv_mem.symm

/-! ### Uniform grids, path transport, and homotopy invariance -/

private noncomputable def gridPt (N k : ℕ) : I :=
  ⟨min ((k : ℝ) / (N : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma gridPt_zero (N : ℕ) : gridPt N 0 = 0 := by
  ext
  simp [gridPt]

private lemma gridPt_self {N : ℕ} (hN : 0 < N) : gridPt N N = 1 := by
  ext
  change min ((N : ℝ) / (N : ℝ)) 1 = 1
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [div_self hN', min_self]

private lemma gridPt_val_of_le {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (gridPt N k : ℝ) = (k : ℝ) / (N : ℝ) := by
  change min ((k : ℝ) / (N : ℝ)) 1 = (k : ℝ) / (N : ℝ)
  refine min_eq_left ?_
  rw [div_le_one (Nat.cast_pos.mpr hN)]
  exact_mod_cast hk

private lemma gridPt_mono (N : ℕ) : Monotone (fun k => (gridPt N k : ℝ)) := by
  intro a b hab
  change min ((a : ℝ) / (N : ℝ)) 1 ≤ min ((b : ℝ) / (N : ℝ)) 1
  refine min_le_min_right 1 ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg N)

private lemma gridPt_mul {N m q : ℕ} (hN : 0 < N) (hm : 0 < m) (hq : q ≤ N) :
    gridPt (N * m) (q * m) = gridPt N q := by
  ext
  rw [gridPt_val_of_le (Nat.mul_pos hN hm) (Nat.mul_le_mul_right m hq),
    gridPt_val_of_le hN hq]
  push_cast
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact mul_div_mul_right (q : ℝ) (N : ℝ) hm'

private def AdaptedGrid (charts : Set (FlatChart M Sigma d))
    {a b : {x : M // x ∉ Sigma}} (α : Path a b) (N : ℕ) (c : ℕ → FlatChart M Sigma d) : Prop :=
  0 < N ∧
  ∀ k < N, c k ∈ charts ∧
    ∀ t : I, (gridPt N k : ℝ) ≤ t → (t : ℝ) ≤ gridPt N (k + 1) →
      (α t).1 ∈ (c k).source

private lemma adaptedGrid_mem_left {charts : Set (FlatChart M Sigma d)}
    {a b : {x : M // x ∉ Sigma}} {α : Path a b} {N : ℕ} {c : ℕ → FlatChart M Sigma d}
    (had : AdaptedGrid charts α N c) {k : ℕ} (hk : k < N) :
    (α (gridPt N k)).1 ∈ (c k).source :=
  (had.2 k hk).2 (gridPt N k) le_rfl (gridPt_mono N (Nat.le_succ k))

private lemma adaptedGrid_mem_right {charts : Set (FlatChart M Sigma d)}
    {a b : {x : M // x ∉ Sigma}} {α : Path a b} {N : ℕ} {c : ℕ → FlatChart M Sigma d}
    (had : AdaptedGrid charts α N c) {k : ℕ} (hk : k < N) :
    (α (gridPt N (k + 1))).1 ∈ (c k).source :=
  (had.2 k hk).2 (gridPt N (k + 1)) (gridPt_mono N (Nat.le_succ k)) le_rfl

private lemma exists_adaptedGrid (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts) {a b : {x : M // x ∉ Sigma}} (α : Path a b) :
    ∃ (N : ℕ) (c : ℕ → FlatChart M Sigma d), AdaptedGrid charts α N c := by
  have hcont : Continuous (fun t : I => (α t).1) := continuous_subtypeVal.comp α.continuous
  have hcover : (Set.univ : Set I) ⊆ ⋃ c : { c // c ∈ charts }, (fun t : I => (α t).1) ⁻¹' c.1.source := by
    intro t _
    rcases hatlas.1 (α t).1 (α t).2 with ⟨c, hc, hmem⟩
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hmem⟩
  have hopen : ∀ c : { c // c ∈ charts }, IsOpen ((fun t : I => (α t).1) ⁻¹' c.1.source) :=
    fun c => c.1.isOpen_source.preimage hcont
  rcases lebesgue_number_lemma_of_metric isCompact_univ hopen hcover with ⟨δ, hδ, hleb⟩
  rcases exists_nat_one_div_lt hδ with ⟨n, hn⟩
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have h1N : (1 : ℝ) / (N : ℝ) < δ := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hn
  have hex_k : ∀ k : ℕ, ∃ c ∈ charts, Metric.ball (gridPt N k) δ ⊆ (fun t : I => (α t).1) ⁻¹' c.source := by
    intro k
    rcases hleb (gridPt N k) (Set.mem_univ _) with ⟨⟨c, hc⟩, hsub⟩
    exact ⟨c, hc, hsub⟩
  choose c hc_mem hc_sub using hex_k
  refine ⟨N, c, hN, fun k hk => ⟨hc_mem k, fun t ht₁ ht₂ => ?_⟩⟩
  apply hc_sub k
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁)]
  have hval₁ : (gridPt N k : ℝ) = (k : ℝ) / (N : ℝ) := gridPt_val_of_le hN (le_of_lt hk)
  have hval₂ : (gridPt N (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := gridPt_val_of_le hN hk
  calc (t : ℝ) - (gridPt N k : ℝ)
      ≤ (gridPt N (k + 1) : ℝ) - (gridPt N k : ℝ) := sub_le_sub_right ht₂ _
    _ = ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) := by rw [hval₁, hval₂]
    _ = 1 / (N : ℝ) := by push_cast; ring
    _ < δ := h1N

private noncomputable def innerProd (f : ℕ → M) (c : ℕ → FlatChart M Sigma d) : ℕ → AffOrth d
  | 0 => 1
  | m + 1 => innerProd f c m * chartTrans (c (m + 1)) (c m) (f (m + 1))

private noncomputable def chainProd (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    {a b : {x : M // x ∉ Sigma}} (α : Path a b) (N : ℕ) (c : ℕ → FlatChart M Sigma d) :
    AffOrth d :=
  chartTrans (c 0) (ch a) a.1 *
    innerProd (fun k => (α (gridPt N k)).1) c (N - 1) *
    chartTrans (ch b) (c (N - 1)) b.1

private lemma innerProd_rot_mem {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N : ℕ} {c : ℕ → FlatChart M Sigma d} (had : AdaptedGrid charts α N c) :
    ∀ m < N, (innerProd (fun k => (α (gridPt N k)).1) c m).rot ∈
      SpecialOrthGroup (EuclideanVec d) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact (SpecialOrthGroup (EuclideanVec d)).one_mem
  | succ m ih =>
    intro hm
    have hm' : m < N := Nat.lt_of_succ_lt hm
    have h1 := ih hm'
    have h2 : (chartTrans (c (m + 1)) (c m) (α (gridPt N (m + 1))).1).rot ∈
        SpecialOrthGroup (EuclideanVec d) :=
      chartTrans_rot_mem hatlas (had.2 (m + 1) hm).1 (had.2 m hm').1
        ⟨adaptedGrid_mem_left had hm, adaptedGrid_mem_right had hm'⟩
    exact (SpecialOrthGroup (EuclideanVec d)).mul_mem h1 h2

private lemma chainProd_rot_mem {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N : ℕ} {c : ℕ → FlatChart M Sigma d} (had : AdaptedGrid charts α N c) :
    (chainProd ch α N c).rot ∈ SpecialOrthGroup (EuclideanVec d) := by
  have hN : 0 < N := had.1
  have hNm1 : N - 1 < N := Nat.sub_lt hN Nat.one_pos
  have ha0 : a.1 ∈ (c 0).source := by
    have := adaptedGrid_mem_left had hN
    rwa [gridPt_zero, α.source] at this
  have hbN : b.1 ∈ (c (N - 1)).source := by
    have := adaptedGrid_mem_right had hNm1
    rw [Nat.sub_add_cancel hN, gridPt_self hN, α.target] at this
    exact this
  have h1 := chartTrans_rot_mem hatlas (had.2 0 hN).1 (hch a).1 ⟨ha0, (hch a).2⟩
  have h2 := innerProd_rot_mem hatlas had (N - 1) hNm1
  have h3 := chartTrans_rot_mem hatlas (hch b).1 (had.2 (N - 1) hNm1).1 ⟨(hch b).2, hbN⟩
  exact (SpecialOrthGroup (EuclideanVec d)).mul_mem
    ((SpecialOrthGroup (EuclideanVec d)).mul_mem h1 h2) h3

private lemma chartTrans_const_on_gridStep {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts) {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N k : ℕ} {c₁ c₂ : FlatChart M Sigma d}
    (hc₁ : c₁ ∈ charts) (hc₂ : c₂ ∈ charts)
    (hmem : ∀ t : I, (gridPt N k : ℝ) ≤ t → (t : ℝ) ≤ gridPt N (k + 1) →
      (α t).1 ∈ c₁.source ∩ c₂.source) :
    chartTrans c₁ c₂ (α (gridPt N k)).1 = chartTrans c₁ c₂ (α (gridPt N (k + 1))).1 := by
  have huv : (gridPt N k : ℝ) ≤ (gridPt N (k + 1) : ℝ) := gridPt_mono N (Nat.le_succ k)
  let γ : ℝ → M := fun s => (α (Set.projIcc (0 : ℝ) 1 zero_le_one s)).1
  have hγ : ContinuousOn γ (Icc (gridPt N k : ℝ) (gridPt N (k + 1) : ℝ)) :=
    ((continuous_subtypeVal.comp α.continuous).comp continuous_projIcc).continuousOn
  have hγ_mem : ∀ s ∈ Icc (gridPt N k : ℝ) (gridPt N (k + 1) : ℝ), γ s ∈ c₁.source ∩ c₂.source := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 :=
      ⟨(gridPt N k).2.1.trans hs.1, hs.2.trans (gridPt N (k + 1)).2.2⟩
    have hval : γ s = (α ⟨s, hsI⟩).1 := by
      simp only [γ, Set.projIcc_of_mem zero_le_one hsI]
    rw [hval]
    exact hmem ⟨s, hsI⟩ hs.1 hs.2
  have hconst := chartTrans_const_on_Icc hatlas hc₁ hc₂ huv hγ hγ_mem
  have hu_eq : γ (gridPt N k : ℝ) = (α (gridPt N k)).1 := by
    simp only [γ, Set.projIcc_of_mem zero_le_one (gridPt N k).2]
  have hv_eq : γ (gridPt N (k + 1) : ℝ) = (α (gridPt N (k + 1))).1 := by
    simp only [γ, Set.projIcc_of_mem zero_le_one (gridPt N (k + 1)).2]
  rwa [hu_eq, hv_eq] at hconst

private lemma chainProd_congr_charts {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N : ℕ} {c₁ c₂ : ℕ → FlatChart M Sigma d}
    (had₁ : AdaptedGrid charts α N c₁) (had₂ : AdaptedGrid charts α N c₂) :
    chainProd ch α N c₁ = chainProd ch α N c₂ := by
  have hN : 0 < N := had₁.1
  let f : ℕ → M := fun k => (α (gridPt N k)).1
  have hstep : ∀ m < N,
      chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ m *
        chartTrans (c₂ m) (c₁ m) (f (m + 1)) =
      chartTrans (c₂ 0) (ch a) a.1 * innerProd f c₂ m := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : chartTrans (c₂ 0) (c₁ 0) (f 0) = chartTrans (c₂ 0) (c₁ 0) (f 1) :=
        chartTrans_const_on_gridStep hatlas (had₂.2 0 hN).1 (had₁.2 0 hN).1
          (fun t ht₁ ht₂ => ⟨(had₂.2 0 hN).2 t ht₁ ht₂, (had₁.2 0 hN).2 t ht₁ ht₂⟩)
      have hf0 : f 0 = a.1 := by simp [f, gridPt_zero]
      rw [innerProd, mul_one, innerProd, mul_one, ← h0, hf0]
      have ha₁ : a.1 ∈ (c₁ 0).source := by
        have := adaptedGrid_mem_left had₁ hN; rwa [gridPt_zero, α.source] at this
      have ha₂ : a.1 ∈ (c₂ 0).source := by
        have := adaptedGrid_mem_left had₂ hN; rwa [gridPt_zero, α.source] at this
      exact chartTrans_mul hatlas (had₂.2 0 hN).1 (had₁.2 0 hN).1 (hch a).1 ha₂ ha₁ (hch a).2
    | succ m ih =>
      intro hm
      have hm' : m < N := Nat.lt_of_succ_lt hm
      have hconst : chartTrans (c₂ (m + 1)) (c₁ (m + 1)) (f (m + 1)) =
          chartTrans (c₂ (m + 1)) (c₁ (m + 1)) (f (m + 2)) :=
        chartTrans_const_on_gridStep hatlas (had₂.2 (m + 1) hm).1 (had₁.2 (m + 1) hm).1
          (fun t ht₁ ht₂ => ⟨(had₂.2 (m + 1) hm).2 t ht₁ ht₂, (had₁.2 (m + 1) hm).2 t ht₁ ht₂⟩)
      rw [← hconst, innerProd]
      have hfm₁_c₁m : f (m + 1) ∈ (c₁ m).source := adaptedGrid_mem_right had₁ hm'
      have hfm₁_c₁s : f (m + 1) ∈ (c₁ (m + 1)).source := adaptedGrid_mem_left had₁ hm
      have hfm₁_c₂m : f (m + 1) ∈ (c₂ m).source := adaptedGrid_mem_right had₂ hm'
      have hfm₁_c₂s : f (m + 1) ∈ (c₂ (m + 1)).source := adaptedGrid_mem_left had₂ hm
      have hmid :
          chartTrans (c₁ (m + 1)) (c₁ m) (f (m + 1)) *
            chartTrans (c₂ (m + 1)) (c₁ (m + 1)) (f (m + 1)) =
          chartTrans (c₂ m) (c₁ m) (f (m + 1)) *
            chartTrans (c₂ (m + 1)) (c₂ m) (f (m + 1)) := by
        rw [chartTrans_mul hatlas (had₂.2 (m + 1) hm).1 (had₁.2 (m + 1) hm).1 (had₁.2 m hm').1
              hfm₁_c₂s hfm₁_c₁s hfm₁_c₁m,
            chartTrans_mul hatlas (had₂.2 (m + 1) hm).1 (had₂.2 m hm').1 (had₁.2 m hm').1
              hfm₁_c₂s hfm₁_c₂m hfm₁_c₁m]
      calc chartTrans (c₁ 0) (ch a) a.1 *
              (innerProd f c₁ m * chartTrans (c₁ (m + 1)) (c₁ m) (f (m + 1))) *
              chartTrans (c₂ (m + 1)) (c₁ (m + 1)) (f (m + 1))
          = chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ m *
              (chartTrans (c₁ (m + 1)) (c₁ m) (f (m + 1)) *
                chartTrans (c₂ (m + 1)) (c₁ (m + 1)) (f (m + 1))) := by simp only [mul_assoc]
        _ = chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ m *
              (chartTrans (c₂ m) (c₁ m) (f (m + 1)) *
                chartTrans (c₂ (m + 1)) (c₂ m) (f (m + 1))) := by rw [hmid]
        _ = (chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ m *
              chartTrans (c₂ m) (c₁ m) (f (m + 1))) *
              chartTrans (c₂ (m + 1)) (c₂ m) (f (m + 1)) := by simp only [mul_assoc]
        _ = (chartTrans (c₂ 0) (ch a) a.1 * innerProd f c₂ m) *
              chartTrans (c₂ (m + 1)) (c₂ m) (f (m + 1)) := by rw [ih hm']
        _ = chartTrans (c₂ 0) (ch a) a.1 *
              (innerProd f c₂ m * chartTrans (c₂ (m + 1)) (c₂ m) (f (m + 1))) := by
            simp only [mul_assoc]
  have hNm1 : N - 1 < N := Nat.sub_lt hN Nat.one_pos
  have hfN : f (N - 1 + 1) = b.1 := by
    simp only [f, Nat.sub_add_cancel hN, gridPt_self hN, α.target]
  have hb₁ : b.1 ∈ (c₁ (N - 1)).source := by
    have := adaptedGrid_mem_right had₁ hNm1
    rwa [Nat.sub_add_cancel hN, gridPt_self hN, α.target] at this
  have hb₂ : b.1 ∈ (c₂ (N - 1)).source := by
    have := adaptedGrid_mem_right had₂ hNm1
    rwa [Nat.sub_add_cancel hN, gridPt_self hN, α.target] at this
  have hlast := hstep (N - 1) hNm1
  rw [hfN] at hlast
  calc chainProd ch α N c₁
      = chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ (N - 1) *
          chartTrans (ch b) (c₁ (N - 1)) b.1 := rfl
    _ = chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ (N - 1) *
          (chartTrans (c₂ (N - 1)) (c₁ (N - 1)) b.1 *
            chartTrans (ch b) (c₂ (N - 1)) b.1) := by
        rw [chartTrans_mul hatlas (hch b).1 (had₂.2 (N - 1) hNm1).1 (had₁.2 (N - 1) hNm1).1
          (hch b).2 hb₂ hb₁]
    _ = (chartTrans (c₁ 0) (ch a) a.1 * innerProd f c₁ (N - 1) *
          chartTrans (c₂ (N - 1)) (c₁ (N - 1)) b.1) *
          chartTrans (ch b) (c₂ (N - 1)) b.1 := by simp only [mul_assoc]
    _ = chartTrans (c₂ 0) (ch a) a.1 * innerProd f c₂ (N - 1) *
          chartTrans (ch b) (c₂ (N - 1)) b.1 := by rw [hlast]
    _ = chainProd ch α N c₂ := rfl

private lemma adaptedGrid_refine {charts : Set (FlatChart M Sigma d)}
    {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N m : ℕ} {c : ℕ → FlatChart M Sigma d}
    (had : AdaptedGrid charts α N c) (hm : 0 < m) :
    AdaptedGrid charts α (N * m) (fun k => c (k / m)) := by
  have hN : 0 < N := had.1
  have hNm : 0 < N * m := Nat.mul_pos hN hm
  refine ⟨hNm, fun k hk => ?_⟩
  have hq : k / m < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  refine ⟨(had.2 (k / m) hq).1, fun t ht₁ ht₂ => (had.2 (k / m) hq).2 t ?_ ?_⟩
  · have hle : (k / m) * m ≤ k := Nat.div_mul_le_self k m
    have h1 : (gridPt N (k / m) : ℝ) = (gridPt (N * m) ((k / m) * m) : ℝ) := by
      rw [gridPt_mul hN hm (le_of_lt hq)]
    rw [h1]
    exact (gridPt_mono (N * m) hle).trans ht₁
  · have hle : k + 1 ≤ (k / m + 1) * m := by
      have := Nat.lt_mul_div_succ k hm
      rw [mul_comm] at this
      omega
    have h2 : (gridPt N (k / m + 1) : ℝ) = (gridPt (N * m) ((k / m + 1) * m) : ℝ) := by
      rw [gridPt_mul hN hm hq]
    rw [h2]
    exact ht₂.trans (gridPt_mono (N * m) hle)

private lemma chainProd_refine {charts : Set (FlatChart M Sigma d)}
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N m : ℕ} {c : ℕ → FlatChart M Sigma d}
    (had : AdaptedGrid charts α N c) (hm : 0 < m) :
    chainProd ch α (N * m) (fun k => c (k / m)) = chainProd ch α N c := by
  have hN : 0 < N := had.1
  have hNm : 0 < N * m := Nat.mul_pos hN hm
  have had' := adaptedGrid_refine had hm
  let f : ℕ → M := fun k => (α (gridPt N k)).1
  let f' : ℕ → M := fun k => (α (gridPt (N * m) k)).1
  let c' : ℕ → FlatChart M Sigma d := fun k => c (k / m)
  have hinner : ∀ k < N * m, innerProd f' c' k = innerProd f c (k / m) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [innerProd]
    | succ k ih =>
      intro hk
      have hk' : k < N * m := Nat.lt_of_succ_lt hk
      rw [innerProd, ih hk']
      have hdiv_cases : (k + 1) / m = k / m ∨ (k + 1) / m = k / m + 1 := by
        have hmod := Nat.div_add_mod k m
        have hlt := Nat.mod_lt k hm
        by_cases hlast : k % m + 1 = m
        · right
          have hk1 : k + 1 = (k / m + 1) * m := by nlinarith
          rw [hk1, Nat.mul_div_cancel _ hm]
        · left
          have hlt' : k % m + 1 < m := by omega
          have hk1 : k + 1 = m * (k / m) + (k % m + 1) := by omega
          rw [hk1, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt', add_zero]
      rcases hdiv_cases with hsame | hnext
      · have hc_eq : c' (k + 1) = c' k := by simp [c', hsame]
        have hmem : f' (k + 1) ∈ (c' k).source := by
          rw [← hc_eq]; exact adaptedGrid_mem_left had' hk
        rw [hc_eq, chartTrans_self hmem, mul_one, hsame]
      · have hq_lt : k / m + 1 < N := by
          rw [← hnext]
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hk1_eq : k + 1 = (k / m + 1) * m := by
          have h1 : (k + 1) / m * m ≤ k + 1 := Nat.div_mul_le_self (k + 1) m
          have h2 : k < (k / m + 1) * m := by
            have := Nat.lt_mul_div_succ k hm; rwa [mul_comm] at this
          rw [hnext] at h1
          omega
        have hf'_eq : f' (k + 1) = f (k / m + 1) := by
          simp only [f', f, hk1_eq, gridPt_mul hN hm (le_of_lt hq_lt)]
        simp only [c', hnext, hf'_eq]
        rfl
  have hNm1 : N * m - 1 < N * m := Nat.sub_lt hNm Nat.one_pos
  have hdiv_last : (N * m - 1) / m = N - 1 := by
    have h1 : (N - 1) * m + (m - 1) = N * m - 1 := by
      cases N with
      | zero => omega
      | succ N' =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
        omega
    rw [← h1, mul_comm (N - 1) m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt (Nat.sub_lt hm Nat.one_pos), add_zero]
  simp only [chainProd, Nat.zero_div, hdiv_last]
  rw [hinner (N * m - 1) hNm1, hdiv_last]

private lemma chainProd_eq_of_adapted {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N₁ N₂ : ℕ} {c₁ c₂ : ℕ → FlatChart M Sigma d}
    (had₁ : AdaptedGrid charts α N₁ c₁) (had₂ : AdaptedGrid charts α N₂ c₂) :
    chainProd ch α N₁ c₁ = chainProd ch α N₂ c₂ := by
  rw [← chainProd_refine had₁ had₂.1, ← chainProd_refine had₂ had₁.1]
  have had₁' := adaptedGrid_refine had₁ had₂.1
  have had₂' := adaptedGrid_refine had₂ had₁.1
  have hcomm : N₂ * N₁ = N₁ * N₂ := Nat.mul_comm N₂ N₁
  rw [hcomm] at had₂'
  calc chainProd ch α (N₁ * N₂) (fun k => c₁ (k / N₂))
      = chainProd ch α (N₁ * N₂) (fun k => c₂ (k / N₁)) :=
        chainProd_congr_charts hatlas hch had₁' had₂'
    _ = chainProd ch α (N₂ * N₁) (fun k => c₂ (k / N₁)) := by rw [hcomm]

private noncomputable def pathTrans (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    {a b : {x : M // x ∉ Sigma}} (α : Path a b) : AffOrth d :=
  let h := exists_adaptedGrid charts hatlas α
  chainProd ch α h.choose h.choose_spec.choose

private lemma pathTrans_eq_chainProd {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} {α : Path a b}
    {N : ℕ} {c : ℕ → FlatChart M Sigma d} (had : AdaptedGrid charts α N c) :
    pathTrans charts hatlas ch α = chainProd ch α N c := by
  unfold pathTrans
  exact chainProd_eq_of_adapted hatlas hch
    (exists_adaptedGrid charts hatlas α).choose_spec.choose_spec had

private lemma pathTrans_rot_mem {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} (α : Path a b) :
    (pathTrans charts hatlas ch α).rot ∈ SpecialOrthGroup (EuclideanVec d) := by
  unfold pathTrans
  exact chainProd_rot_mem hatlas hch (exists_adaptedGrid charts hatlas α).choose_spec.choose_spec

private lemma pathTrans_single_chart {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} (α : Path a b)
    {c₀ : FlatChart M Sigma d} (hc₀ : c₀ ∈ charts) (hα : ∀ t, (α t).1 ∈ c₀.source) :
    pathTrans charts hatlas ch α =
      chartTrans c₀ (ch a) a.1 * chartTrans (ch b) c₀ b.1 := by
  have had : AdaptedGrid charts α 1 (fun _ => c₀) :=
    ⟨Nat.one_pos, fun _ _ => ⟨hc₀, fun t _ _ => hα t⟩⟩
  rw [pathTrans_eq_chainProd hatlas hch had]
  simp [chainProd, innerProd]

private lemma pathTrans_refl {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    (a : {x : M // x ∉ Sigma}) :
    pathTrans charts hatlas ch (Path.refl a) = 1 := by
  rw [pathTrans_single_chart hatlas hch (Path.refl a) (hch a).1 (fun _ => (hch a).2)]
  rw [chartTrans_self (hch a).2, mul_one]

private lemma pathTrans_trans {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b e : {x : M // x ∉ Sigma}} (α : Path a b) (β : Path b e) :
    pathTrans charts hatlas ch (α.trans β) =
      pathTrans charts hatlas ch α * pathTrans charts hatlas ch β := by
  rcases exists_adaptedGrid charts hatlas α with ⟨N₁, c₁, had₁⟩
  rcases exists_adaptedGrid charts hatlas β with ⟨N₂, c₂, had₂⟩
  let K := N₁ * N₂
  have hK : 0 < K := Nat.mul_pos had₁.1 had₂.1
  let d₁ : ℕ → FlatChart M Sigma d := fun k => c₁ (k / N₂)
  let d₂ : ℕ → FlatChart M Sigma d := fun k => c₂ (k / N₁)
  have hd₁ : AdaptedGrid charts α K d₁ := adaptedGrid_refine had₁ had₂.1
  have hd₂ : AdaptedGrid charts β K d₂ := by
    have := adaptedGrid_refine had₂ had₁.1
    rwa [Nat.mul_comm N₂ N₁] at this
  let c : ℕ → FlatChart M Sigma d := fun k => if k < K then d₁ k else d₂ (k - K)
  have h2K : 0 < 2 * K := Nat.mul_pos (by omega) hK
  have hval_left : ∀ {k : ℕ}, k ≤ K → (gridPt (2 * K) k : ℝ) = (gridPt K k : ℝ) / 2 := by
    intro k hk
    rw [gridPt_val_of_le h2K (by omega), gridPt_val_of_le hK hk]
    push_cast; ring
  have hval_right : ∀ {j : ℕ}, j ≤ K →
      (gridPt (2 * K) (K + j) : ℝ) = (1 + (gridPt K j : ℝ)) / 2 := by
    intro j hj
    rw [gridPt_val_of_le h2K (by omega), gridPt_val_of_le hK hj]
    have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    push_cast
    field_simp [hK']
  have htrans_left : ∀ {k : ℕ}, k ≤ K →
      (α.trans β) (gridPt (2 * K) k) = α (gridPt K k) := by
    intro k hk
    have hle : (gridPt (2 * K) k : ℝ) ≤ 1 / 2 := by
      rw [hval_left hk]
      have : (gridPt K k : ℝ) ≤ 1 := (gridPt K k).2.2
      linarith
    rw [Path.trans_apply]
    simp only [hle, ↓reduceDIte]
    congr 1; ext
    change 2 * (gridPt (2 * K) k : ℝ) = (gridPt K k : ℝ)
    rw [hval_left hk]; ring
  have htrans_right : ∀ {j : ℕ}, j ≤ K →
      (α.trans β) (gridPt (2 * K) (K + j)) = β (gridPt K j) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have := htrans_left (le_refl K)
      simpa [add_zero, gridPt_self hK, gridPt_zero] using this
    · have hgt : ¬ ((gridPt (2 * K) (K + j) : ℝ) ≤ 1 / 2) := by
        rw [hval_right hj, gridPt_val_of_le hK hj]
        have hjpos : (0 : ℝ) < (j : ℝ) / (K : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) (Nat.cast_pos.mpr hK)
        linarith
      rw [Path.trans_apply]
      simp only [hgt, ↓reduceDIte]
      congr 1; ext
      change 2 * (gridPt (2 * K) (K + j) : ℝ) - 1 = (gridPt K j : ℝ)
      rw [hval_right hj]; ring
  have had_trans : AdaptedGrid charts (α.trans β) (2 * K) c := by
    refine ⟨h2K, fun k hk => ?_⟩
    by_cases hkK : k < K
    · simp only [c, hkK, ↓reduceIte]
      refine ⟨(hd₁.2 k hkK).1, fun t ht₁ ht₂ => ?_⟩
      have ht_half : (t : ℝ) ≤ 1 / 2 := by
        have h1 : (gridPt (2 * K) (k + 1) : ℝ) ≤ 1 / 2 := by
          rw [hval_left hkK]
          have : (gridPt K (k + 1) : ℝ) ≤ 1 := (gridPt K (k + 1)).2.2
          linarith
        exact ht₂.trans h1
      rw [Path.trans_apply]
      simp only [ht_half, ↓reduceDIte]
      refine (hd₁.2 k hkK).2 _ ?_ ?_
      · change (gridPt K k : ℝ) ≤ 2 * (t : ℝ)
        rw [hval_left (le_of_lt hkK)] at ht₁; linarith
      · change 2 * (t : ℝ) ≤ (gridPt K (k + 1) : ℝ)
        rw [hval_left hkK] at ht₂; linarith
    · simp only [c, hkK, ↓reduceIte]
      set j := k - K
      have hjK : j < K := by omega
      have hk_eq : k = K + j := by omega
      refine ⟨(hd₂.2 j hjK).1, fun t ht₁ ht₂ => ?_⟩
      by_cases ht_half : (t : ℝ) ≤ 1 / 2
      · have ht_eq : (t : ℝ) = 1 / 2 := by
          have h1 : 1 / 2 ≤ (gridPt (2 * K) (K + j) : ℝ) := by
            rw [hval_right (le_of_lt hjK)]
            have : (0 : ℝ) ≤ (gridPt K j : ℝ) := (gridPt K j).2.1
            linarith
          rw [hk_eq] at ht₁
          linarith
        rw [Path.trans_apply]
        simp only [ht_half, ↓reduceDIte]
        have harg : (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht_half⟩⟩ : I) = 1 := by
          ext; change 2 * (t : ℝ) = 1; linarith
        rw [harg, α.target]
        have hj0 : j = 0 := by
          by_contra hne
          have h1 : 1 / 2 < (gridPt (2 * K) (K + j) : ℝ) := by
            rw [hval_right (le_of_lt hjK), gridPt_val_of_le hK (le_of_lt hjK)]
            have : (0 : ℝ) < (j : ℝ) / (K : ℝ) :=
              div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_pos.mpr hK)
            linarith
          rw [hk_eq] at ht₁; linarith
        rw [hj0]
        have := adaptedGrid_mem_left hd₂ hK
        rwa [gridPt_zero, β.source] at this
      · rw [Path.trans_apply]
        simp only [ht_half, ↓reduceDIte]
        refine (hd₂.2 j hjK).2 _ ?_ ?_
        · change (gridPt K j : ℝ) ≤ 2 * (t : ℝ) - 1
          rw [hk_eq, hval_right (le_of_lt hjK)] at ht₁; linarith
        · change 2 * (t : ℝ) - 1 ≤ (gridPt K (j + 1) : ℝ)
          have hk1 : k + 1 = K + (j + 1) := by omega
          rw [hk1, hval_right hjK] at ht₂; linarith
  let f_ab := fun k => ((α.trans β) (gridPt (2 * K) k)).1
  let f_a := fun k => (α (gridPt K k)).1
  let f_b := fun k => (β (gridPt K k)).1
  have hinner_left : ∀ k < K, innerProd f_ab c k = innerProd f_a d₁ k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < K := Nat.lt_of_succ_lt hk
      rw [innerProd, innerProd, ih hk']
      simp only [c, hk, hk', ↓reduceIte, f_ab, f_a, htrans_left (le_of_lt hk)]
  have hinner_K : innerProd f_ab c K =
      innerProd f_a d₁ (K - 1) * chartTrans (d₂ 0) (d₁ (K - 1)) b.1 := by
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    conv_lhs => rw [hK_eq, innerProd]
    rw [← hK_eq, hinner_left (K - 1) (Nat.sub_lt hK Nat.one_pos)]
    have hcK : c K = d₂ 0 := by simp [c]
    have hcKm1 : c (K - 1) = d₁ (K - 1) := by simp [c, Nat.sub_lt hK Nat.one_pos]
    have hfK : f_ab K = b.1 := by
      simp only [f_ab, htrans_left (le_refl K), gridPt_self hK, α.target]
    rw [hcK, hcKm1, hfK]
  have hinner_right : ∀ j < K,
      innerProd f_ab c (K + j) =
        innerProd f_a d₁ (K - 1) * chartTrans (d₂ 0) (d₁ (K - 1)) b.1 *
          innerProd f_b d₂ j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [add_zero, innerProd, mul_one, hinner_K]
    | succ j ih =>
      intro hj
      have hj' : j < K := Nat.lt_of_succ_lt hj
      rw [show K + (j + 1) = (K + j) + 1 by omega, innerProd, ih hj', innerProd]
      have hc1 : c (K + j + 1) = d₂ (j + 1) := by
        simp only [c, show ¬ (K + j + 1 < K) by omega, ↓reduceIte, show K + j + 1 - K = j + 1 by omega]
      have hc0 : c (K + j) = d₂ j := by
        simp only [c, show ¬ (K + j < K) by omega, ↓reduceIte, show K + j - K = j by omega]
      have hf1 : f_ab (K + j + 1) = f_b (j + 1) := by
        simp only [f_ab, f_b, show K + j + 1 = K + (j + 1) by omega, htrans_right (le_of_lt hj)]
      rw [hc1, hc0, hf1, mul_assoc]
  rw [pathTrans_eq_chainProd hatlas hch had_trans,
    pathTrans_eq_chainProd hatlas hch hd₁,
    pathTrans_eq_chainProd hatlas hch hd₂]
  have h2Km1 : 2 * K - 1 = K + (K - 1) := by omega
  have hc0 : c 0 = d₁ 0 := by simp [c, hK]
  have hclast : c (2 * K - 1) = d₂ (K - 1) := by
    simp only [c, h2Km1, show ¬ (K + (K - 1) < K) by omega, ↓reduceIte,
      show K + (K - 1) - K = K - 1 by omega]
  have hb_d1 : b.1 ∈ (d₁ (K - 1)).source := by
    have := adaptedGrid_mem_right hd₁ (Nat.sub_lt hK Nat.one_pos)
    rwa [Nat.sub_add_cancel hK, gridPt_self hK, α.target] at this
  have hb_d2 : b.1 ∈ (d₂ 0).source := by
    have := adaptedGrid_mem_left hd₂ hK
    rwa [gridPt_zero, β.source] at this
  have hmid : chartTrans (d₂ 0) (d₁ (K - 1)) b.1 =
      chartTrans (ch b) (d₁ (K - 1)) b.1 * chartTrans (d₂ 0) (ch b) b.1 :=
    (chartTrans_mul hatlas (hd₂.2 0 hK).1 (hch b).1 (hd₁.2 (K - 1) (Nat.sub_lt hK Nat.one_pos)).1
      hb_d2 (hch b).2 hb_d1).symm
  simp only [chainProd, hc0, hclast]
  rw [h2Km1]
  change chartTrans (d₁ 0) (ch a) a.1 * innerProd f_ab c (K + (K - 1)) *
      chartTrans (ch e) (d₂ (K - 1)) e.1 =
    (chartTrans (d₁ 0) (ch a) a.1 * innerProd f_a d₁ (K - 1) *
      chartTrans (ch b) (d₁ (K - 1)) b.1) *
    (chartTrans (d₂ 0) (ch b) b.1 * innerProd f_b d₂ (K - 1) *
      chartTrans (ch e) (d₂ (K - 1)) e.1)
  rw [hinner_right (K - 1) (Nat.sub_lt hK Nat.one_pos), hmid]
  simp only [mul_assoc]

private lemma pathTrans_homotopic {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} {α β : Path a b}
    (h : α.Homotopic β) :
    pathTrans charts hatlas ch α = pathTrans charts hatlas ch β := by
  rcases h with ⟨H⟩
  have hcont : Continuous (fun p : I × I => (H p).1) := continuous_subtypeVal.comp H.continuous
  have hcover : (Set.univ : Set (I × I)) ⊆
      ⋃ c : { c // c ∈ charts }, (fun p : I × I => (H p).1) ⁻¹' c.1.source := by
    intro p _
    rcases hatlas.1 (H p).1 (H p).2 with ⟨c, hc, hmem⟩
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hmem⟩
  have hopen : ∀ c : { c // c ∈ charts }, IsOpen ((fun p : I × I => (H p).1) ⁻¹' c.1.source) :=
    fun c => c.1.isOpen_source.preimage hcont
  rcases lebesgue_number_lemma_of_metric isCompact_univ hopen hcover with ⟨δ, hδ, hleb⟩
  rcases exists_nat_one_div_lt hδ with ⟨n, hn⟩
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have h1N : (1 : ℝ) / (N : ℝ) < δ := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hn
  have hex_ij : ∀ i j : ℕ, ∃ c ∈ charts,
      Metric.ball (gridPt N i, gridPt N j) δ ⊆ (fun p : I × I => (H p).1) ⁻¹' c.source := by
    intro i j
    rcases hleb (gridPt N i, gridPt N j) (Set.mem_univ _) with ⟨⟨c, hc⟩, hsub⟩
    exact ⟨c, hc, hsub⟩
  choose c hc_mem hc_sub using hex_ij
  have hsq_mem : ∀ i < N, ∀ j < N, ∀ s t : I,
      (gridPt N i : ℝ) ≤ s → (s : ℝ) ≤ gridPt N (i + 1) →
      (gridPt N j : ℝ) ≤ t → (t : ℝ) ≤ gridPt N (j + 1) →
      (H (s, t)).1 ∈ (c i j).source := by
    intro i hi j hj s t hs₁ hs₂ ht₁ ht₂
    apply hc_sub i j
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₁)]
      have h1 : (gridPt N i : ℝ) = (i : ℝ) / (N : ℝ) := gridPt_val_of_le hN (le_of_lt hi)
      have h2 : (gridPt N (i + 1) : ℝ) = ((i + 1 : ℕ) : ℝ) / (N : ℝ) := gridPt_val_of_le hN hi
      calc (s : ℝ) - (gridPt N i : ℝ)
          ≤ (gridPt N (i + 1) : ℝ) - (gridPt N i : ℝ) := sub_le_sub_right hs₂ _
        _ = 1 / (N : ℝ) := by rw [h1, h2]; push_cast; ring
        _ < δ := h1N
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁)]
      have h1 : (gridPt N j : ℝ) = (j : ℝ) / (N : ℝ) := gridPt_val_of_le hN (le_of_lt hj)
      have h2 : (gridPt N (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) / (N : ℝ) := gridPt_val_of_le hN hj
      calc (t : ℝ) - (gridPt N j : ℝ)
          ≤ (gridPt N (j + 1) : ℝ) - (gridPt N j : ℝ) := sub_le_sub_right ht₂ _
        _ = 1 / (N : ℝ) := by rw [h1, h2]; push_cast; ring
        _ < δ := h1N
  let row : ℕ → Path a b := fun i =>
    { toFun := fun t => H (gridPt N i, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := H.prop' (gridPt N i) 0 (by simp) |>.trans α.source
      target' := H.prop' (gridPt N i) 1 (by simp) |>.trans α.target }
  have hrow_step : ∀ i < N, pathTrans charts hatlas ch (row i) = pathTrans charts hatlas ch (row (i + 1)) := by
    intro i hi
    have had_i : AdaptedGrid charts (row i) N (c i) :=
      ⟨hN, fun j hj => ⟨hc_mem i j, fun t ht₁ ht₂ =>
        hsq_mem i hi j hj (gridPt N i) t le_rfl (gridPt_mono N (Nat.le_succ i)) ht₁ ht₂⟩⟩
    have had_i1 : AdaptedGrid charts (row (i + 1)) N (c i) :=
      ⟨hN, fun j hj => ⟨hc_mem i j, fun t ht₁ ht₂ =>
        hsq_mem i hi j hj (gridPt N (i + 1)) t (gridPt_mono N (Nat.le_succ i)) le_rfl ht₁ ht₂⟩⟩
    rw [pathTrans_eq_chainProd hatlas hch had_i, pathTrans_eq_chainProd hatlas hch had_i1]
    simp only [chainProd]
    congr 2
    have hinner_eq : ∀ m < N,
        innerProd (fun k => (row i (gridPt N k)).1) (c i) m =
        innerProd (fun k => (row (i + 1) (gridPt N k)).1) (c i) m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < N := Nat.lt_of_succ_lt hm
        rw [innerProd, innerProd, ih hm']
        congr 1
        have huv : (gridPt N i : ℝ) ≤ (gridPt N (i + 1) : ℝ) := gridPt_mono N (Nat.le_succ i)
        let γ : ℝ → M := fun s => (H (Set.projIcc (0 : ℝ) 1 zero_le_one s, gridPt N (m + 1))).1
        have hγ_cont : ContinuousOn γ (Icc (gridPt N i : ℝ) (gridPt N (i + 1) : ℝ)) :=
          (hcont.comp ((continuous_projIcc).prodMk continuous_const)).continuousOn
        have hγ_mem : ∀ s ∈ Icc (gridPt N i : ℝ) (gridPt N (i + 1) : ℝ),
            γ s ∈ (c i (m + 1)).source ∩ (c i m).source := by
          intro s hs
          have hsI : s ∈ Icc (0 : ℝ) 1 :=
            ⟨(gridPt N i).2.1.trans hs.1, hs.2.trans (gridPt N (i + 1)).2.2⟩
          have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hsI⟩ :=
            Set.projIcc_of_mem zero_le_one hsI
          simp only [γ, hproj]
          exact ⟨hsq_mem i hi (m + 1) hm ⟨s, hsI⟩ (gridPt N (m + 1)) hs.1 hs.2 le_rfl
              (gridPt_mono N (Nat.le_succ (m + 1))),
            hsq_mem i hi m hm' ⟨s, hsI⟩ (gridPt N (m + 1)) hs.1 hs.2
              (gridPt_mono N (Nat.le_succ m)) le_rfl⟩
        have hconst := chartTrans_const_on_Icc hatlas (hc_mem i (m + 1)) (hc_mem i m)
          huv hγ_cont hγ_mem
        have hu : γ (gridPt N i : ℝ) = (row i (gridPt N (m + 1))).1 := by
          simp [γ, row, Set.projIcc_of_mem zero_le_one (gridPt N i).2]
        have hv : γ (gridPt N (i + 1) : ℝ) = (row (i + 1) (gridPt N (m + 1))).1 := by
          simp [γ, row, Set.projIcc_of_mem zero_le_one (gridPt N (i + 1)).2]
        rwa [hu, hv] at hconst
    exact hinner_eq (N - 1) (Nat.sub_lt hN Nat.one_pos)
  have hall : ∀ i ≤ N, pathTrans charts hatlas ch (row 0) = pathTrans charts hatlas ch (row i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (ih (Nat.le_of_succ_le hi)).trans (hrow_step i hi)
  have hrow0 : row 0 = α := by
    ext t; simp [row, gridPt_zero]
  have hrowN : row N = β := by
    ext t; simp [row, gridPt_self hN]
  have hres := hall N le_rfl
  rwa [hrow0, hrowN] at hres

private noncomputable def quotTrans (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} :
    Path.Homotopic.Quotient a b → AffOrth d :=
  Quotient.lift (pathTrans charts hatlas ch) (fun _ _ h => pathTrans_homotopic hatlas hch h)

private lemma quotTrans_refl {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    (a : {x : M // x ∉ Sigma}) :
    quotTrans charts hatlas ch hch (Path.Homotopic.Quotient.refl a) = 1 :=
  pathTrans_refl hatlas hch a

private lemma quotTrans_trans {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b e : {x : M // x ∉ Sigma}}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b e) :
    quotTrans charts hatlas ch hch (p.trans q) =
      quotTrans charts hatlas ch hch p * quotTrans charts hatlas ch hch q := by
  induction p using Quotient.ind with
  | _ α =>
    induction q using Quotient.ind with
    | _ β =>
      exact pathTrans_trans hatlas hch α β

private lemma quotTrans_rot_mem {charts : Set (FlatChart M Sigma d)}
    (hatlas : FlatAtlasOriented charts)
    {ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d}
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    {a b : {x : M // x ∉ Sigma}} (p : Path.Homotopic.Quotient a b) :
    (quotTrans charts hatlas ch hch p).rot ∈ SpecialOrthGroup (EuclideanVec d) := by
  induction p using Quotient.ind with
  | _ α => exact pathTrans_rot_mem hatlas hch α

/-! ### Path reparametrization homotopies for variation bound and geodesics -/

private noncomputable def pathTrunc {X : Type*} [TopologicalSpace X] {a b : X}
    (α : Path a b) (u : I) : Path a (α u) where
  toFun s := α ⟨(s : ℝ) * (u : ℝ), mul_nonneg s.2.1 u.2.1,
    by nlinarith [s.2.1, s.2.2, u.2.1, u.2.2]⟩
  continuous_toFun :=
    α.continuous.comp (Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _)
  source' := by simp
  target' := by
    have : (⟨(1 : ℝ) * (u : ℝ), by simp [u.2.1], by simp [u.2.2]⟩ : I) = u := by ext; simp
    simp

private noncomputable def pathSubseg {X : Type*} [TopologicalSpace X] {a b : X}
    (α : Path a b) (u v : I) : Path (α u) (α v) where
  toFun s := α ⟨(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) u.2.1) (mul_nonneg s.2.1 v.2.1),
    by nlinarith [s.2.1, s.2.2, u.2.2, v.2.2]⟩
  continuous_toFun :=
    α.continuous.comp (Continuous.subtype_mk
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)) _)
  source' := by congr 1; ext; simp
  target' := by congr 1; ext; simp

private lemma pathTrunc_trans_subseg_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (α : Path a b) (u v : I) :
    ((pathTrunc α u).trans (pathSubseg α u v)).Homotopic (pathTrunc α v) := by
  let p₁ : I → ℝ := fun s =>
    if (s : ℝ) ≤ 1 / 2 then (2 * (s : ℝ)) * (u : ℝ)
    else (1 - (2 * (s : ℝ) - 1)) * (u : ℝ) + (2 * (s : ℝ) - 1) * (v : ℝ)
  let p₂ : I → ℝ := fun s => (s : ℝ) * (v : ℝ)
  have hp₁_mem : ∀ s : I, p₁ s ∈ Icc (0 : ℝ) 1 := by
    intro s
    simp only [p₁]
    split_ifs with h
    · exact ⟨mul_nonneg (by linarith [s.2.1]) u.2.1, by nlinarith [s.2.1, u.2.1, u.2.2]⟩
    · exact ⟨by nlinarith [s.2.2, u.2.1, v.2.1], by nlinarith [s.2.2, u.2.2, v.2.2]⟩
  have hp₂_mem : ∀ s : I, p₂ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg s.2.1 v.2.1, by nlinarith [s.2.1, s.2.2, v.2.1, v.2.2]⟩
  have hp₁_cont : Continuous p₁ := by
    refine Continuous.if_le
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
      ((((continuous_const.sub ((continuous_const.mul continuous_subtypeVal).sub continuous_const)).mul
        continuous_const).add (((continuous_const.mul continuous_subtypeVal).sub continuous_const).mul
        continuous_const)))
      continuous_subtypeVal continuous_const ?_
    intro s hs
    rw [hs]; ring
  have hp₂_cont : Continuous p₂ := continuous_subtypeVal.mul continuous_const
  refine ⟨{
    toFun := fun q => α ⟨(1 - (q.1 : ℝ)) * p₁ q.2 + (q.1 : ℝ) * p₂ q.2,
      add_nonneg (mul_nonneg (sub_nonneg.mpr q.1.2.2) (hp₁_mem q.2).1)
        (mul_nonneg q.1.2.1 (hp₂_mem q.2).1),
      by nlinarith [q.1.2.1, q.1.2.2, (hp₁_mem q.2).2, (hp₂_mem q.2).2]⟩
    continuous_toFun :=
      α.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (hp₁_cont.comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).mul (hp₂_cont.comp continuous_snd))) _)
    map_zero_left := fun s => by
      change α _ = ((pathTrunc α u).trans (pathSubseg α u v)) s
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [Path.trans_apply]
      split_ifs with h
      · simp only [p₁, h, ↓reduceIte, pathTrunc]; rfl
      · simp only [p₁, h, ↓reduceIte, pathSubseg]; rfl
    map_one_left := fun s => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, p₂, pathTrunc]; rfl
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · have hp10 : p₁ 0 = 0 := by simp [p₁]
        have hp20 : p₂ 0 = 0 := by simp [p₂]
        have harg : (⟨(1 - (τ : ℝ)) * p₁ 0 + (τ : ℝ) * p₂ 0, by simp [hp10, hp20],
            by simp [hp10, hp20]⟩ : I) = 0 := by ext; simp [hp10, hp20]
        change α _ = ((pathTrunc α u).trans (pathSubseg α u v)) 0
        rw [Path.source, show (⟨(1 - (τ : ℝ)) * p₁ 0 + (τ : ℝ) * p₂ 0, _⟩ : I) = 0 from harg,
          α.source]
      · have hp11 : p₁ 1 = (v : ℝ) := by
          simp only [p₁, Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]; ring
        have hp21 : p₂ 1 = (v : ℝ) := by simp [p₂]
        have harg : (⟨(1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1,
            by rw [hp11, hp21]; linarith [v.2.1],
            by rw [hp11, hp21]; linarith [v.2.2]⟩ : I) = v := by
          ext; change (1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1 = (v : ℝ)
          rw [hp11, hp21]; ring
        change α _ = ((pathTrunc α u).trans (pathSubseg α u v)) 1
        rw [Path.target, show (⟨(1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1, _⟩ : I) = v from harg]
  }⟩

private noncomputable def curveSeg {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} (hγ : Continuous γ) (a b : ℝ) : Path (γ a) (γ b) where
  toFun s := γ (a + (s : ℝ) * (b - a))
  continuous_toFun :=
    hγ.comp (continuous_const.add (continuous_subtypeVal.mul continuous_const))
  source' := by simp
  target' := by simp

private lemma curveSeg_trans_homotopic {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} (hγ : Continuous γ) (a b c : ℝ) :
    ((curveSeg hγ a b).trans (curveSeg hγ b c)).Homotopic (curveSeg hγ a c) := by
  let p₁ : I → ℝ := fun s =>
    if (s : ℝ) ≤ 1 / 2 then a + (2 * (s : ℝ)) * (b - a)
    else b + (2 * (s : ℝ) - 1) * (c - b)
  let p₂ : I → ℝ := fun s => a + (s : ℝ) * (c - a)
  have hp₁_cont : Continuous p₁ := by
    refine Continuous.if_le
      (continuous_const.add ((continuous_const.mul continuous_subtypeVal).mul continuous_const))
      (continuous_const.add (((continuous_const.mul continuous_subtypeVal).sub continuous_const).mul
        continuous_const))
      continuous_subtypeVal continuous_const ?_
    intro s hs; rw [hs]; ring
  have hp₂_cont : Continuous p₂ :=
    continuous_const.add (continuous_subtypeVal.mul continuous_const)
  refine ⟨{
    toFun := fun q => γ ((1 - (q.1 : ℝ)) * p₁ q.2 + (q.1 : ℝ) * p₂ q.2)
    continuous_toFun :=
      hγ.comp (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        (hp₁_cont.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).mul (hp₂_cont.comp continuous_snd)))
    map_zero_left := fun s => by
      change γ _ = ((curveSeg hγ a b).trans (curveSeg hγ b c)) s
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [Path.trans_apply]
      split_ifs with h
      · simp only [p₁, h, ↓reduceIte, curveSeg]; rfl
      · simp only [p₁, h, ↓reduceIte, curveSeg]; rfl
    map_one_left := fun s => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, p₂, curveSeg]; rfl
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · have hp10 : p₁ 0 = a := by simp [p₁]
        have hp20 : p₂ 0 = a := by simp [p₂]
        change γ ((1 - (τ : ℝ)) * p₁ 0 + (τ : ℝ) * p₂ 0) =
          ((curveSeg hγ a b).trans (curveSeg hγ b c)) 0
        rw [hp10, hp20, Path.source]
        congr 1; ring
      · have hp11 : p₁ 1 = c := by
          simp only [p₁, Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]; ring
        have hp21 : p₂ 1 = c := by simp [p₂]
        change γ ((1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1) =
          ((curveSeg hγ a b).trans (curveSeg hγ b c)) 1
        rw [hp11, hp21, Path.target]
        congr 1; ring
  }⟩

/-! ### Universal cover, deck action, flat geodesics, and main existence theorem -/

/-- Universal cover of `Mreg` based at `x₀`: pairs `(x, [α])` of a point `x : Mreg` and a
    homotopy class of paths from `x₀` to `x`. -/
abbrev FlatUniversalCover (Mreg : Type*) [TopologicalSpace Mreg] (x₀ : Mreg) :=
  Σ x : Mreg, Path.Homotopic.Quotient x₀ x

/-- Covering projection `p : FlatUniversalCover Mreg x₀ → Mreg`. -/
def ucProj {Mreg : Type*} [TopologicalSpace Mreg] {x₀ : Mreg}
    (z : FlatUniversalCover Mreg x₀) : Mreg := z.1

/-- Basepoint lift `z₀ = (x₀, [refl x₀])`. -/
def ucBase {Mreg : Type*} [TopologicalSpace Mreg] (x₀ : Mreg) : FlatUniversalCover Mreg x₀ :=
  ⟨x₀, Path.Homotopic.Quotient.refl x₀⟩

/-- Left deck action of `FundamentalGroup Mreg x₀` on `FlatUniversalCover Mreg x₀`. -/
noncomputable def deckAct {Mreg : Type*} [TopologicalSpace Mreg] {x₀ : Mreg}
    (γ : FundamentalGroup Mreg x₀) (z : FlatUniversalCover Mreg x₀) :
    FlatUniversalCover Mreg x₀ :=
  ⟨z.1, (FundamentalGroup.toPath (x := x₀) γ⁻¹).trans z.2⟩

/-- A continuous curve `γ : ℝ → {x : M // x ∉ Sigma}` is a unit-speed flat geodesic for `charts`
    if near every `t₀ : ℝ`, in some chart `c ∈ charts`, it is a unit-speed straight line. -/
def IsFlatGeodesic (charts : Set (FlatChart M Sigma d))
    (γ : ℝ → {x : M // x ∉ Sigma}) : Prop :=
  Continuous γ ∧
  ∀ t₀ : ℝ, ∃ c ∈ charts, ∃ (δ : ℝ) (v₀ : EuclideanVec d),
    0 < δ ∧ ‖v₀‖ = 1 ∧
    ∀ t : ℝ, |t - t₀| < δ →
      (γ t).1 ∈ c.source ∧
      c.toFun (γ t).1 = c.toFun (γ t₀).1 + (t - t₀) • v₀

private noncomputable def flatDev (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (x₀ : {x : M // x ∉ Sigma})
    (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    (z : FlatUniversalCover {x : M // x ∉ Sigma} x₀) : EuclideanVec d :=
  affApply (quotTrans charts hatlas ch hch z.2) ((ch z.1).toFun z.1.1)

private lemma flatDev_local_chart (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (x₀ : {x : M // x ∉ Sigma})
    (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    (z : FlatUniversalCover {x : M // x ∉ Sigma} x₀) (c : FlatChart M Sigma d)
    (hc : c ∈ charts) (hzc : (ucProj z).1 ∈ c.source) :
    ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
      g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
      Metric.ball (ucProj z).1 r ⊆ c.source ∧
      (∀ (y : {x : M // x ∉ Sigma}) (α : Path (ucProj z) y),
        (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
        flatDev charts hatlas x₀ ch hch ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)) := by
  rcases z with ⟨x, q⟩
  dsimp only [ucProj] at hzc ⊢
  rcases Metric.isOpen_iff.mp c.isOpen_source x.1 hzc with ⟨r, hr, hsub⟩
  let g : AffOrth d := quotTrans charts hatlas ch hch q * chartTrans c (ch x) x.1
  refine ⟨r, g, hr,
    (SpecialOrthGroup (EuclideanVec d)).mul_mem (quotTrans_rot_mem hatlas hch q)
      (chartTrans_rot_mem hatlas hc (hch x).1 ⟨hzc, (hch x).2⟩),
    hsub, fun y α hα => ?_⟩
  have hα_src : ∀ t, (α t).1 ∈ c.source := fun t => hsub (hα t)
  have hy_src : y.1 ∈ c.source := by
    have := hα_src 1; rwa [α.target] at this
  change affApply (quotTrans charts hatlas ch hch (q.trans ⟦α⟧)) ((ch y).toFun y.1) =
    affApply g (c.toFun y.1)
  rw [quotTrans_trans hatlas hch q ⟦α⟧]
  rw [show quotTrans charts hatlas ch hch ⟦α⟧ =
      chartTrans c (ch x) x.1 * chartTrans (ch y) c y.1 from
    pathTrans_single_chart hatlas hch α hc hα_src]
  rw [← mul_assoc, affApply_mul, chartTrans_apply hatlas (hch y).1 hc ⟨(hch y).2, hy_src⟩]

private lemma flatDev_variation_bound (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (x₀ : {x : M // x ∉ Sigma})
    (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    (y : {x : M // x ∉ Sigma}) (α : Path x₀ y)
    (hfin : eVariationOn (fun t => (α.extend t).1) (Icc 0 1) ≠ ⊤) :
    ‖flatDev charts hatlas x₀ ch hch ⟨y, ⟦α⟧⟩ -
        flatDev charts hatlas x₀ ch hch (ucBase x₀)‖ ≤
      (eVariationOn (fun t => (α.extend t).1) (Icc 0 1)).toReal := by
  have hcont : Continuous (fun t : I => (α t).1) := continuous_subtypeVal.comp α.continuous
  have hex_isom : ∀ t : I, ∃ c ∈ charts, ∃ r > 0,
      Metric.ball (α t).1 r ⊆ c.source ∧
      ∀ u ∈ Metric.ball (α t).1 r, ∀ v ∈ Metric.ball (α t).1 r,
        dist (c.toFun u) (c.toFun v) = dist u v := by
    intro t
    rcases hatlas.1 (α t).1 (α t).2 with ⟨c, hc, ht_mem⟩
    rcases c.localIsom (α t).1 ht_mem with ⟨r, hr, hsub, hisom⟩
    exact ⟨c, hc, r, hr, hsub, hisom⟩
  choose c_loc hc_loc r_loc hr_loc hsub_loc hisom_loc using hex_isom
  have hcover : (Set.univ : Set I) ⊆
      ⋃ t₀ : I, (fun t : I => (α t).1) ⁻¹' Metric.ball (α t₀).1 (r_loc t₀) := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr_loc t)⟩
  have hopen : ∀ t₀ : I, IsOpen ((fun t : I => (α t).1) ⁻¹' Metric.ball (α t₀).1 (r_loc t₀)) :=
    fun t₀ => Metric.isOpen_ball.preimage hcont
  rcases lebesgue_number_lemma_of_metric isCompact_univ hopen hcover with ⟨δ, hδ, hleb⟩
  rcases exists_nat_one_div_lt hδ with ⟨n, hn⟩
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have h1N : (1 : ℝ) / (N : ℝ) < δ := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hn
  let w : ℕ → EuclideanVec d :=
    fun k => flatDev charts hatlas x₀ ch hch ⟨α (gridPt N k), ⟦pathTrunc α (gridPt N k)⟧⟩
  have hdev_cast : ∀ {a b : {x : M // x ∉ Sigma}} (h : a = b) (p : Path x₀ a) (q : Path x₀ b),
      (∀ s, p s = q s) →
      flatDev charts hatlas x₀ ch hch ⟨a, ⟦p⟧⟩ = flatDev charts hatlas x₀ ch hch ⟨b, ⟦q⟧⟩ := by
    intro a b h p q hpq
    subst h
    have : p = q := by ext s; exact congrArg Subtype.val (hpq s)
    subst this
    rfl
  have hw0 : w 0 = flatDev charts hatlas x₀ ch hch (ucBase x₀) := by
    refine hdev_cast (by rw [gridPt_zero, α.source]) (pathTrunc α (gridPt N 0)) (Path.refl x₀)
      (fun s => ?_)
    have harg : (⟨(s : ℝ) * (gridPt N 0 : ℝ),
        mul_nonneg s.2.1 (gridPt N 0).2.1,
        by nlinarith [s.2.1, s.2.2, (gridPt N 0).2.1, (gridPt N 0).2.2]⟩ : I) = 0 := by
      ext; simp [gridPt_zero]
    change α _ = x₀
    rw [harg, α.source]
  have hwN : w N = flatDev charts hatlas x₀ ch hch ⟨y, ⟦α⟧⟩ := by
    refine hdev_cast (by rw [gridPt_self hN, α.target]) (pathTrunc α (gridPt N N)) α (fun s => ?_)
    have harg : (⟨(s : ℝ) * (gridPt N N : ℝ),
        mul_nonneg s.2.1 (gridPt N N).2.1,
        by nlinarith [s.2.1, s.2.2, (gridPt N N).2.1, (gridPt N N).2.2]⟩ : I) = s := by
      ext; simp [gridPt_self hN]
    change α _ = α s
    rw [harg]
  have hstep_dist : ∀ k < N,
      ‖w (k + 1) - w k‖ = dist (α (gridPt N (k + 1))).1 (α (gridPt N k)).1 := by
    intro k hk
    rcases hleb (gridPt N k) (Set.mem_univ _) with ⟨t₀, ht₀⟩
    have hball_seg : ∀ s : I,
        (pathSubseg α (gridPt N k) (gridPt N (k + 1)) s).1 ∈
          Metric.ball (α t₀).1 (r_loc t₀) := by
      intro s
      apply ht₀
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      set u := (gridPt N k : ℝ)
      set v := (gridPt N (k + 1) : ℝ)
      have huv : u ≤ v := gridPt_mono N (Nat.le_succ k)
      have hval : (1 - (s : ℝ)) * u + (s : ℝ) * v - u = (s : ℝ) * (v - u) := by ring
      change |((1 - (s : ℝ)) * u + (s : ℝ) * v) - u| < δ
      rw [hval, abs_of_nonneg (mul_nonneg s.2.1 (sub_nonneg.mpr huv))]
      have hdiff : v - u = 1 / (N : ℝ) := by
        simp only [u, v, gridPt_val_of_le hN (le_of_lt hk), gridPt_val_of_le hN hk]
        push_cast; ring
      calc (s : ℝ) * (v - u) ≤ 1 * (v - u) := mul_le_mul_of_nonneg_right s.2.2 (sub_nonneg.mpr huv)
        _ = 1 / (N : ℝ) := by rw [one_mul, hdiff]
        _ < δ := h1N
    have hsrc_seg : ∀ s : I,
        (pathSubseg α (gridPt N k) (gridPt N (k + 1)) s).1 ∈ (c_loc t₀).source :=
      fun s => hsub_loc t₀ (hball_seg s)
    have hmem_k : (α (gridPt N k)).1 ∈ Metric.ball (α t₀).1 (r_loc t₀) := by
      have := hball_seg 0; rwa [Path.source] at this
    have hmem_k1 : (α (gridPt N (k + 1))).1 ∈ Metric.ball (α t₀).1 (r_loc t₀) := by
      have := hball_seg 1; rwa [Path.target] at this
    have hsrc_k : (α (gridPt N k)).1 ∈ (c_loc t₀).source := hsub_loc t₀ hmem_k
    have hsrc_k1 : (α (gridPt N (k + 1))).1 ∈ (c_loc t₀).source := hsub_loc t₀ hmem_k1
    let g_k : AffOrth d :=
      quotTrans charts hatlas ch hch ⟦pathTrunc α (gridPt N k)⟧ *
        chartTrans (c_loc t₀) (ch (α (gridPt N k))) (α (gridPt N k)).1
    have hwk : w k = affApply g_k ((c_loc t₀).toFun (α (gridPt N k)).1) := by
      simp only [w, flatDev, g_k, affApply_mul]
      rw [chartTrans_apply hatlas (hc_loc t₀) (hch _).1 ⟨hsrc_k, (hch _).2⟩]
    have hwk1 : w (k + 1) = affApply g_k ((c_loc t₀).toFun (α (gridPt N (k + 1))).1) := by
      have hhom : Path.Homotopic.Quotient.mk (pathTrunc α (gridPt N (k + 1))) =
          (Path.Homotopic.Quotient.mk (pathTrunc α (gridPt N k))).trans
            (Path.Homotopic.Quotient.mk (pathSubseg α (gridPt N k) (gridPt N (k + 1)))) :=
        (Quotient.sound (pathTrunc_trans_subseg_homotopic α (gridPt N k) (gridPt N (k + 1)))).symm
      change affApply (quotTrans charts hatlas ch hch
            (Path.Homotopic.Quotient.mk (pathTrunc α (gridPt N (k + 1)))))
          ((ch (α (gridPt N (k + 1)))).toFun (α (gridPt N (k + 1))).1) =
        affApply g_k ((c_loc t₀).toFun (α (gridPt N (k + 1))).1)
      rw [hhom, quotTrans_trans hatlas hch]
      rw [show quotTrans charts hatlas ch hch
            (Path.Homotopic.Quotient.mk (pathSubseg α (gridPt N k) (gridPt N (k + 1)))) =
          chartTrans (c_loc t₀) (ch (α (gridPt N k))) (α (gridPt N k)).1 *
            chartTrans (ch (α (gridPt N (k + 1)))) (c_loc t₀) (α (gridPt N (k + 1))).1 from
        pathTrans_single_chart hatlas hch _ (hc_loc t₀) hsrc_seg]
      rw [← mul_assoc, affApply_mul,
        chartTrans_apply hatlas (hch _).1 (hc_loc t₀) ⟨(hch _).2, hsrc_k1⟩]
      rfl
    rw [hwk1, hwk, ← dist_eq_norm, (affApply_isometry g_k).dist_eq,
      hisom_loc t₀ _ hmem_k1 _ hmem_k]
  have htri : ∀ m ≤ N, ‖w m - w 0‖ ≤ ∑ k ∈ Finset.range m, ‖w (k + 1) - w k‖ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1 : ‖w (m + 1) - w 0‖ ≤ ‖w (m + 1) - w m‖ + ‖w m - w 0‖ := by
        rw [← sub_add_sub_cancel (w (m + 1)) (w m) (w 0)]
        exact norm_add_le _ _
      linarith [ih (Nat.le_of_succ_le hm)]
  have hsum_eq : ∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖ =
      ∑ k ∈ Finset.range N,
        dist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hstep_dist k (Finset.mem_range.mp hk), α.extend_extends', α.extend_extends']
  have henn : ENNReal.ofReal (∑ k ∈ Finset.range N,
        dist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1)) ≤
      eVariationOn (fun t => (α.extend t).1) (Icc 0 1) := by
    have hsum_edist : ENNReal.ofReal (∑ k ∈ Finset.range N,
          dist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1)) =
        ∑ k ∈ Finset.range N,
          edist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
      refine Finset.sum_congr rfl fun k _ => (edist_dist _ _).symm
    rw [hsum_edist]
    exact eVariationOn.sum_le (f := fun t => (α.extend t).1) (s := Icc 0 1)
      (n := N) (u := fun i => (gridPt N i : ℝ)) (gridPt_mono N) (fun i => (gridPt N i).2)
  have hreal : ∑ k ∈ Finset.range N,
        dist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1) ≤
      (eVariationOn (fun t => (α.extend t).1) (Icc 0 1)).toReal := by
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range N,
        dist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1) :=
      Finset.sum_nonneg (fun _ _ => dist_nonneg)
    rw [← ENNReal.toReal_ofReal hnonneg]
    exact ENNReal.toReal_mono hfin henn
  calc ‖flatDev charts hatlas x₀ ch hch ⟨y, ⟦α⟧⟩ -
          flatDev charts hatlas x₀ ch hch (ucBase x₀)‖
      = ‖w N - w 0‖ := by rw [hwN, hw0]
    _ ≤ ∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖ := htri N le_rfl
    _ = ∑ k ∈ Finset.range N,
          dist ((α.extend (gridPt N (k + 1) : ℝ)).1) ((α.extend (gridPt N k : ℝ)).1) := hsum_eq
    _ ≤ (eVariationOn (fun t => (α.extend t).1) (Icc 0 1)).toReal := hreal

private lemma flatDev_geodesic_lift (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (x₀ : {x : M // x ∉ Sigma})
    (ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d)
    (hch : ∀ x, ch x ∈ charts ∧ x.1 ∈ (ch x).source)
    (γ : ℝ → {x : M // x ∉ Sigma})
    (hγ : IsFlatGeodesic charts γ)
    (z₀ : FlatUniversalCover {x : M // x ∉ Sigma} x₀)
    (hz₀ : ucProj z₀ = γ 0) :
    ∃ (γtilde : ℝ → FlatUniversalCover {x : M // x ∉ Sigma} x₀)
      (y₀ v : EuclideanVec d),
      ‖v‖ = 1 ∧
      (∀ t, ucProj (γtilde t) = γ t) ∧
      γtilde 0 = z₀ ∧
      (∀ t, flatDev charts hatlas x₀ ch hch (γtilde t) = y₀ + t • v) := by
  rcases hγ with ⟨hγ_cont, hγ_geo⟩
  rcases z₀ with ⟨p₀, q₀⟩
  dsimp only [ucProj] at hz₀
  subst hz₀
  let γtilde : ℝ → FlatUniversalCover {x : M // x ∉ Sigma} x₀ :=
    fun t => ⟨γ t, q₀.trans ⟦curveSeg hγ_cont 0 t⟧⟩
  let F : ℝ → EuclideanVec d := fun t => flatDev charts hatlas x₀ ch hch (γtilde t)
  have hlocal_lin : ∀ t₀ : ℝ, ∃ (δ : ℝ) (w₀ : EuclideanVec d),
      0 < δ ∧ ‖w₀‖ = 1 ∧ ∀ t : ℝ, |t - t₀| < δ → F t = F t₀ + (t - t₀) • w₀ := by
    intro t₀
    rcases hγ_geo t₀ with ⟨c, hc, δ₁, v₀, hδ₁, hv₀, hgeo⟩
    have ht₀_src : (ucProj (γtilde t₀)).1 ∈ c.source := (hgeo t₀ (by simp [hδ₁])).1
    rcases flatDev_local_chart charts hatlas x₀ ch hch (γtilde t₀) c hc ht₀_src with
      ⟨r, g, hr, _, _, hdev_loc⟩
    have hcont_at : ContinuousAt (fun t : ℝ => (γ t).1) t₀ :=
      (continuous_subtypeVal.comp hγ_cont).continuousAt
    rcases Metric.continuousAt_iff.mp hcont_at r hr with ⟨δ₂, hδ₂, hball_t⟩
    refine ⟨min δ₁ δ₂, orthApply g.rot v₀, lt_min hδ₁ hδ₂, by simp [hv₀], fun t ht => ?_⟩
    have ht₁ : |t - t₀| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht₂ : |t - t₀| < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
    have hseg_ball : ∀ s : I, (curveSeg hγ_cont t₀ t s).1 ∈ Metric.ball (γ t₀).1 r := by
      intro s
      apply hball_t
      rw [Real.dist_eq]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg s.2.1]
      calc (s : ℝ) * |t - t₀| ≤ 1 * |t - t₀| := mul_le_mul_of_nonneg_right s.2.2 (abs_nonneg _)
        _ = |t - t₀| := one_mul _
        _ < δ₂ := ht₂
    have hγt_eq : γtilde t = ⟨γ t, (γtilde t₀).2.trans ⟦curveSeg hγ_cont t₀ t⟧⟩ := by
      simp only [γtilde]
      congr 1
      have hcomb : (Path.Homotopic.Quotient.mk (curveSeg hγ_cont 0 t₀)).trans
          (Path.Homotopic.Quotient.mk (curveSeg hγ_cont t₀ t)) =
          Path.Homotopic.Quotient.mk (curveSeg hγ_cont 0 t) :=
        Quotient.sound (curveSeg_trans_homotopic hγ_cont 0 t₀ t)
      calc q₀.trans (Path.Homotopic.Quotient.mk (curveSeg hγ_cont 0 t))
          = q₀.trans ((Path.Homotopic.Quotient.mk (curveSeg hγ_cont 0 t₀)).trans
              (Path.Homotopic.Quotient.mk (curveSeg hγ_cont t₀ t))) := by rw [← hcomb]
        _ = (q₀.trans (Path.Homotopic.Quotient.mk (curveSeg hγ_cont 0 t₀))).trans
              (Path.Homotopic.Quotient.mk (curveSeg hγ_cont t₀ t)) :=
            (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    have hFt : F t = affApply g (c.toFun (γ t).1) := by
      simp only [F, hγt_eq]
      exact hdev_loc (γ t) (curveSeg hγ_cont t₀ t) hseg_ball
    have hFt₀ : F t₀ = affApply g (c.toFun (γ t₀).1) := by
      have hself : ∀ s : I, (Path.refl (γ t₀) s).1 ∈ Metric.ball (γ t₀).1 r :=
        fun _ => Metric.mem_ball_self hr
      have h0 := hdev_loc (γ t₀) (Path.refl (γ t₀)) hself
      simpa [F, γtilde, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] using h0
    rw [hFt, hFt₀, (hgeo t ht₁).2]
    simp only [affApply, orthApply_add, orthApply_smul]
    abel
  have hderiv_loc : ∀ t₀ : ℝ, ∃ (δ : ℝ) (w₀ : EuclideanVec d),
      0 < δ ∧ ‖w₀‖ = 1 ∧ ∀ t ∈ Metric.ball t₀ δ, HasDerivAt F w₀ t := by
    intro t₀
    rcases hlocal_lin t₀ with ⟨δ, w₀, hδ, hw₀, hlin⟩
    refine ⟨δ, w₀, hδ, hw₀, fun t ht => ?_⟩
    have hlin_ev : F =ᶠ[𝓝 t] fun s => F t₀ + (s - t₀) • w₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact hlin s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hhd : HasDerivAt (fun s : ℝ => F t₀ + (s - t₀) • w₀) w₀ t := by
      have h1 : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      simpa using (h1.smul_const w₀).const_add (F t₀)
    exact hhd.congr_of_eventuallyEq hlin_ev
  have hderiv_const : ∀ t : ℝ, deriv F t = deriv F 0 := by
    let S : Set ℝ := { t | deriv F t = deriv F 0 }
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro t₀ ht₀
      rcases hderiv_loc t₀ with ⟨δ, w₀, hδ, _, hhd⟩
      refine ⟨Metric.ball t₀ δ, fun t ht => ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
      change deriv F t = deriv F 0
      rw [(hhd t ht).deriv, ← (hhd t₀ (Metric.mem_ball_self hδ)).deriv]
      exact ht₀
    have hSc_open : IsOpen Sᶜ := by
      rw [isOpen_iff_forall_mem_open]
      intro t₀ ht₀
      rcases hderiv_loc t₀ with ⟨δ, w₀, hδ, _, hhd⟩
      refine ⟨Metric.ball t₀ δ, fun t ht hft => ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
      apply ht₀
      change deriv F t₀ = deriv F 0
      rw [(hhd t₀ (Metric.mem_ball_self hδ)).deriv, ← (hhd t ht).deriv]
      exact hft
    have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
    have hS_univ : S = Set.univ := by
      rcases isClopen_iff.mp hclopen with hbot | htop
      · exfalso
        have : (0 : ℝ) ∈ S := rfl
        rw [hbot] at this
        exact this
      · exact htop
    intro t
    have : t ∈ S := by rw [hS_univ]; trivial
    exact this
  let v : EuclideanVec d := deriv F 0
  have hv_norm : ‖v‖ = 1 := by
    rcases hderiv_loc 0 with ⟨δ, w₀, hδ, hw₀, hhd⟩
    have : v = w₀ := (hhd 0 (Metric.mem_ball_self hδ)).deriv
    rwa [this]
  have hF_eq : ∀ t : ℝ, F t = F 0 + t • v := by
    let G : ℝ → EuclideanVec d := F - fun s => F 0 + s • v
    have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
      intro t
      rcases hderiv_loc t with ⟨δ, w₀, hδ, _, hhd⟩
      have hFt : HasDerivAt F v t := by
        have hw : w₀ = v := by
          rw [← (hhd t (Metric.mem_ball_self hδ)).deriv, hderiv_const t]
        rw [← hw]
        exact hhd t (Metric.mem_ball_self hδ)
      have hlin : HasDerivAt (fun s : ℝ => F 0 + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add (F 0)
      simpa [G] using hFt.sub hlin
    have hG_const : ∀ t : ℝ, G t = G 0 :=
      fun t => is_const_of_deriv_eq_zero (fun s => (hG_deriv s).differentiableAt)
        (fun s => (hG_deriv s).deriv) t 0
    intro t
    have h0 := hG_const t
    simp only [G, Pi.sub_apply, zero_smul, add_zero, sub_self, sub_eq_zero] at h0
    exact h0
  have hγtilde0 : γtilde 0 = ⟨γ 0, q₀⟩ := by
    simp only [γtilde]
    congr 1
    have hseg0 : curveSeg hγ_cont 0 0 = Path.refl (γ 0) := by
      ext s; simp [curveSeg]
    change q₀.trans (Path.Homotopic.Quotient.mk (curveSeg hγ_cont 0 0)) = q₀
    rw [hseg0, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
  refine ⟨γtilde, F 0, v, hv_norm, fun _ => rfl, hγtilde0, hF_eq⟩

/-- Existence of the Ehresmann–Thurston developing map and affine holonomy homomorphism for any
    connected oriented flat `d`-manifold (`FlatAtlasOriented charts`). -/
theorem exists_flat_developing_and_holonomy
    (charts : Set (FlatChart M Sigma d))
    (hatlas : FlatAtlasOriented charts)
    (x₀ : {x : M // x ∉ Sigma})
    (c₀ : FlatChart M Sigma d) (hc₀ : c₀ ∈ charts) (hx₀ : x₀.1 ∈ c₀.source) :
    ∃ (hol : FundamentalGroup {x : M // x ∉ Sigma} x₀ →* AffOrth d)
      (dev : FlatUniversalCover {x : M // x ∉ Sigma} x₀ → EuclideanVec d),
      -- (1) Linear holonomy lies in `SO(d)`
      (∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d)) ∧
      -- (2) Normalization at basepoint
      dev (ucBase x₀) = c₀.toFun x₀.1 ∧
      -- (3) Deck equivariance: `dev (γ · z) = hol(γ) · dev(z)`
      (∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z)) ∧
      -- (4) Local chart agreement: near any `z` in any chart `c ∈ charts`, `dev` agrees with
      --     `g · c.toFun` for a constant `g ∈ SO(d) ⋉ ℝ^d` on short radial paths inside `ball`
      (∀ (z : FlatUniversalCover {x : M // x ∉ Sigma} x₀) (c : FlatChart M Sigma d),
        c ∈ charts → (ucProj z).1 ∈ c.source →
        ∃ (r : ℝ) (g : AffOrth d), 0 < r ∧
          g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
          Metric.ball (ucProj z).1 r ⊆ c.source ∧
          (∀ (y : {x : M // x ∉ Sigma}) (α : Path (ucProj z) y),
            (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
            dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1))) ∧
      -- (5) Path-length Lipschitz bound via `eVariationOn`
      (∀ (y : {x : M // x ∉ Sigma}) (α : Path x₀ y),
        eVariationOn (fun t => (α.extend t).1) (Icc 0 1) ≠ ⊤ →
        ‖dev ⟨y, ⟦α⟧⟩ - dev (ucBase x₀)‖ ≤
          (eVariationOn (fun t => (α.extend t).1) (Icc 0 1)).toReal) ∧
      -- (6) Straight-line development of any complete unit-speed flat geodesic
      (∀ (γ : ℝ → {x : M // x ∉ Sigma}),
        IsFlatGeodesic charts γ →
        ∀ (z₀ : FlatUniversalCover {x : M // x ∉ Sigma} x₀),
          ucProj z₀ = γ 0 →
          ∃ (γtilde : ℝ → FlatUniversalCover {x : M // x ∉ Sigma} x₀)
            (y₀ v : EuclideanVec d),
            ‖v‖ = 1 ∧
            (∀ t, ucProj (γtilde t) = γ t) ∧
            γtilde 0 = z₀ ∧
            (∀ t, dev (γtilde t) = y₀ + t • v)) := by
  classical
  let ch : {x : M // x ∉ Sigma} → FlatChart M Sigma d := fun x =>
    if x = x₀ then c₀ else Classical.choose (hatlas.1 x.1 x.2)
  have hch : ∀ x : {x : M // x ∉ Sigma}, ch x ∈ charts ∧ x.1 ∈ (ch x).source := by
    intro x
    by_cases hx : x = x₀
    · subst hx; simpa [ch] using ⟨hc₀, hx₀⟩
    · simpa [ch, hx] using Classical.choose_spec (hatlas.1 x.1 x.2)
  have hch_x₀ : ch x₀ = c₀ := by simp [ch]
  let hol : FundamentalGroup {x : M // x ∉ Sigma} x₀ →* AffOrth d :=
    { toFun := fun γ => quotTrans charts hatlas ch hch (FundamentalGroup.toPath (x := x₀) γ⁻¹)
      map_one' := by
        change quotTrans charts hatlas ch hch
          (FundamentalGroup.toPath (x := x₀) (1 : FundamentalGroup {x : M // x ∉ Sigma} x₀)⁻¹) = 1
        rw [inv_one]
        exact quotTrans_refl hatlas hch x₀
      map_mul' := fun γ₁ γ₂ => by
        change quotTrans charts hatlas ch hch (FundamentalGroup.toPath (x := x₀) (γ₁ * γ₂)⁻¹) =
          quotTrans charts hatlas ch hch (FundamentalGroup.toPath (x := x₀) γ₁⁻¹) *
            quotTrans charts hatlas ch hch (FundamentalGroup.toPath (x := x₀) γ₂⁻¹)
        rw [mul_inv_rev]
        exact quotTrans_trans hatlas hch
          (FundamentalGroup.toPath (x := x₀) γ₁⁻¹) (FundamentalGroup.toPath (x := x₀) γ₂⁻¹) }
  refine ⟨hol, flatDev charts hatlas x₀ ch hch, ?_, ?_, ?_,
    flatDev_local_chart charts hatlas x₀ ch hch,
    flatDev_variation_bound charts hatlas x₀ ch hch,
    flatDev_geodesic_lift charts hatlas x₀ ch hch⟩
  · intro γ
    exact quotTrans_rot_mem hatlas hch (FundamentalGroup.toPath (x := x₀) γ⁻¹)
  · simp only [flatDev, ucBase, hch_x₀]
    rw [quotTrans_refl hatlas hch x₀, affApply_one]
  · intro γ z
    simp only [flatDev, deckAct, hol, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [quotTrans_trans hatlas hch _ z.2, affApply_mul]

end DevelopingHolonomy

end PolyhedralBilliards

end
