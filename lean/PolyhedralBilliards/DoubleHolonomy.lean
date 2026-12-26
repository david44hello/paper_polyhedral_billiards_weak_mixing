-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.DevelopingHolonomy
public import PolyhedralBilliards.UnitTangentFlow
public import PolyhedralBilliards.PolytopeDouble
public import PolyhedralBilliards.BilliardFlow
public import PolyhedralBilliards.EuclideanDouble

/-!
# Affine Holonomy Identification `Hol(M°) = Γ^+(Q)` for the Oriented Polytope Double (Prop. 2.6(c))

Given the oriented flat cone manifold `M = D(Q)` constructed in `EuclideanDouble.lean` with basepoint
`x₀ ∈ c₀.source` (`int(Q^+)`):
1. Normalizes the Ehresmann–Thurston developing map `(hol, dev)` from `DevelopingHolonomy.lean`
   so that its local chart rigid motion at `(ucBase x₀, c₀)` is the identity `1 ∈ AffOrth d`.
2. Proves uniqueness, chart-change cocycle, constancy along paths in a single chart, and
   the deck-action formula for the local chart rigid motion.
3. Proves `Subgroup.map ((AffOrth.linearProj (k + 2)).comp hol) ⊤ = orientPreservingSubgroup (facetReflectionGroup Q)`:
   - `(⊆)` by clopenness along any loop `α : Path x₀ x₀` using `htrans_all` (every chart transition
     rotation lies in `Γ^+(Q)`);
   - `(⊇)` by `orientPreserving_eq_closure_pairs`, lifting any two ambient facet normals `n₁, n₂`
     to seam charts `S₁, S₂` and constructing an explicit 5-segment loop `c₀ → S₁ → c_minus → S₂ → c₀`
     whose linear holonomy is `R₁ * R₂`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace Topology unitInterval Classical
open Set Metric Filter

section DoubleHolonomy

variable {d : ℕ} {hd : 2 ≤ d}

/-- Local chart rigid-motion relation between `dev` and a flat chart `c` near `z`. -/
def HasDevChartAff {M : FlatConeMfd d hd} {x₀ : MReg M}
    (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d)
    (z : FlatUniversalCover (MReg M) x₀)
    (c : FlatChart M.core.Carrier M.core.Sigma d)
    (g : AffOrth d) : Prop :=
  g.rot ∈ SpecialOrthGroup (EuclideanVec d) ∧
  ∃ r > 0, Metric.ball (ucProj z).1 r ⊆ c.source ∧
    ∀ (y : MReg M) (α : Path (ucProj z) y),
      (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
      dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1)

/-- Straight-line path in a flat chart `c` from `a ∈ c.source` to any `y` in a Euclidean ball
    `ball (c.toFun a.1) δ ⊆ c.toFun '' ball a.1 r`, staying inside `ball a.1 r`. -/
lemma exists_chart_ball_path {M : FlatConeMfd d hd}
    (c : FlatChart M.core.Carrier M.core.Sigma d)
    {a : MReg M} (ha : a.1 ∈ c.source) {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball a.1 r ⊆ c.source) :
    ∃ δ > 0, Metric.ball (c.toFun a.1) δ ⊆ c.target ∧
      ∀ v ∈ Metric.ball (c.toFun a.1) δ,
        ∃ (y : MReg M) (α : Path a y),
          y.1 = c.invFun v ∧ c.toFun y.1 = v ∧
          ∀ t, (α t).1 ∈ Metric.ball a.1 r := by
  obtain ⟨r₁, hr₁, hsub₁, hisom₁⟩ := c.localIsom a.1 ha
  have htarget_mem : c.toFun a.1 ∈ c.target := c.mapsTo ha
  have hcontAt : ContinuousAt c.invFun (c.toFun a.1) :=
    (c.continuousOn_invFun (c.toFun a.1) htarget_mem).continuousAt
      (c.isOpen_target.mem_nhds htarget_mem)
  have hpre : c.invFun ⁻¹' Metric.ball a.1 (min r r₁) ∈ 𝓝 (c.toFun a.1) := by
    have hmem : c.invFun (c.toFun a.1) ∈ Metric.ball a.1 (min r r₁) := by
      rw [c.left_inv a.1 ha]; exact Metric.mem_ball_self (lt_min hr hr₁)
    exact hcontAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (c.isOpen_target.mem_nhds htarget_mem) hpre)
  refine ⟨δ, hδ, fun v hv => (hδ_sub hv).1, fun v hv => ?_⟩
  have hseg_ball : ∀ t : I, (1 - (t : ℝ)) • c.toFun a.1 + (t : ℝ) • v ∈ Metric.ball (c.toFun a.1) δ := by
    intro t
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (1 - (t : ℝ)) • c.toFun a.1 + (t : ℝ) • v - c.toFun a.1 =
        (t : ℝ) • (v - c.toFun a.1) := by module
    rw [hdiff, norm_smul, Real.norm_of_nonneg t.2.1]
    have hv_lt : ‖v - c.toFun a.1‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hv
    calc (t : ℝ) * ‖v - c.toFun a.1‖ ≤ 1 * ‖v - c.toFun a.1‖ :=
          mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
      _ = ‖v - c.toFun a.1‖ := one_mul _
      _ < δ := hv_lt
  have hseg_src : ∀ t : I, c.invFun ((1 - (t : ℝ)) • c.toFun a.1 + (t : ℝ) • v) ∈ Metric.ball a.1 r :=
    fun t => Metric.ball_subset_ball (min_le_left _ _) (hδ_sub (hseg_ball t)).2
  have hseg_reg : ∀ t : I, c.invFun ((1 - (t : ℝ)) • c.toFun a.1 + (t : ℝ) • v) ∉ M.core.Sigma :=
    fun t => Set.disjoint_left.mp c.disjoint_sigma (hr_sub (hseg_src t))
  let y : MReg M := ⟨c.invFun v, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hδ_sub hv).1)⟩
  let γ : I → MReg M := fun t => ⟨c.invFun ((1 - (t : ℝ)) • c.toFun a.1 + (t : ℝ) • v), hseg_reg t⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine c.continuousOn_invFun.comp_continuous ?_ (fun t => (hδ_sub (hseg_ball t)).1)
    exact ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
      (continuous_subtypeVal.smul continuous_const)
  let α : Path a y :=
    { toFun := γ
      continuous_toFun := hγ_cont
      source' := Subtype.ext (by simp [γ, c.left_inv a.1 ha])
      target' := Subtype.ext (by simp [γ, y]) }
  exact ⟨y, α, rfl, c.right_inv v (hδ_sub hv).1, hseg_src⟩

/-- Uniqueness of `HasDevChartAff`. -/
lemma hasDevChartAff_unique {M : FlatConeMfd d hd} {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    {z : FlatUniversalCover (MReg M) x₀} {c : FlatChart M.core.Carrier M.core.Sigma d}
    {g₁ g₂ : AffOrth d}
    (h₁ : HasDevChartAff dev z c g₁) (h₂ : HasDevChartAff dev z c g₂) : g₁ = g₂ := by
  rcases h₁ with ⟨_, r₁, hr₁, hsub₁, heq₁⟩
  rcases h₂ with ⟨_, r₂, hr₂, hsub₂, heq₂⟩
  have hza : (ucProj z).1 ∈ c.source := hsub₁ (Metric.mem_ball_self hr₁)
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  obtain ⟨δ, hδ, _, hpath⟩ := exists_chart_ball_path c hza hr
    ((Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁)
  refine affApply_eq_of_eqOn_ball (y₀ := c.toFun (ucProj z).1) hδ fun v hv => ?_
  obtain ⟨y, α, _, hy_to, hα⟩ := hpath v hv
  have h1 := heq₁ y α (fun t => Metric.ball_subset_ball (min_le_left _ _) (hα t))
  have h2 := heq₂ y α (fun t => Metric.ball_subset_ball (min_le_right _ _) (hα t))
  rw [← hy_to, ← h1, h2]

/-- Chart-change cocycle for `HasDevChartAff`: if `c₂.toFun = affApply T ∘ c₁.toFun` locally,
    then `g₁ = g₂ * T`. -/
lemma hasDevChartAff_chart_change {M : FlatConeMfd d hd} {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    {z : FlatUniversalCover (MReg M) x₀} {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    {g₁ g₂ T : AffOrth d}
    (h₁ : HasDevChartAff dev z c₁ g₁) (h₂ : HasDevChartAff dev z c₂ g₂)
    (hT_SO : T.rot ∈ SpecialOrthGroup (EuclideanVec d))
    {rT : ℝ} (hrT : 0 < rT) (hsubT : Metric.ball (ucProj z).1 rT ⊆ c₁.source ∩ c₂.source)
    (heqT : ∀ w ∈ Metric.ball (ucProj z).1 rT, c₂.toFun w = affApply T (c₁.toFun w)) :
    g₁ = g₂ * T := by
  refine hasDevChartAff_unique h₁ ?_
  rcases h₂ with ⟨hg₂_SO, r₂, hr₂, hsub₂, heq₂⟩
  refine ⟨(SpecialOrthGroup (EuclideanVec d)).mul_mem hg₂_SO hT_SO,
    min r₂ rT, lt_min hr₂ hrT,
    fun w hw => (hsubT (Metric.ball_subset_ball (min_le_right _ _) hw)).1,
    fun y α hα => ?_⟩
  have hα₂ : ∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r₂ :=
    fun t => Metric.ball_subset_ball (min_le_left _ _) (hα t)
  have hyT : y.1 ∈ Metric.ball (ucProj z).1 rT := by
    have := Metric.ball_subset_ball (min_le_right _ _) (hα 1); rwa [α.target] at this
  rw [heq₂ y α hα₂, heqT y.1 hyT, affApply_mul]

/-- Truncated prefix of a path `α : Path a b` at parameter `u : I`. -/
private noncomputable def dhPathTrunc {X : Type*} [TopologicalSpace X] {a b : X}
    (α : Path a b) (u : I) : Path a (α u) where
  toFun s := α ⟨(s : ℝ) * (u : ℝ), mul_nonneg s.2.1 u.2.1,
    by nlinarith [s.2.1, s.2.2, u.2.1, u.2.2]⟩
  continuous_toFun :=
    α.continuous.comp (Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _)
  source' := by simp
  target' := by
    have : (⟨(1 : ℝ) * (u : ℝ), by simp [u.2.1], by simp [u.2.2]⟩ : I) = u := by ext; simp
    simp

/-- Subsegment of a path `α : Path a b` from `u : I` to `v : I`. -/
private noncomputable def dhPathSubseg {X : Type*} [TopologicalSpace X] {a b : X}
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

private lemma dhPathTrunc_trans_subseg_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (α : Path a b) (u v : I) :
    ((dhPathTrunc α u).trans (dhPathSubseg α u v)).Homotopic (dhPathTrunc α v) := by
  let p₁ : I → ℝ := fun s =>
    if (s : ℝ) ≤ 1 / 2 then (2 * (s : ℝ)) * (u : ℝ)
    else (1 - (2 * (s : ℝ) - 1)) * (u : ℝ) + (2 * (s : ℝ) - 1) * (v : ℝ)
  let p₂ : I → ℝ := fun s => (s : ℝ) * (v : ℝ)
  have hp₁_mem : ∀ s : I, p₁ s ∈ Icc (0 : ℝ) 1 := by
    intro s; simp only [p₁]; split_ifs with h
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
      continuous_subtypeVal continuous_const (fun s hs => by rw [hs]; ring)
  refine ⟨{
    toFun := fun q => α ⟨(1 - (q.1 : ℝ)) * p₁ q.2 + (q.1 : ℝ) * p₂ q.2,
      add_nonneg (mul_nonneg (sub_nonneg.mpr q.1.2.2) (hp₁_mem q.2).1)
        (mul_nonneg q.1.2.1 (hp₂_mem q.2).1),
      by nlinarith [q.1.2.1, q.1.2.2, (hp₁_mem q.2).2, (hp₂_mem q.2).2]⟩
    continuous_toFun :=
      α.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (hp₁_cont.comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).mul
            ((continuous_subtypeVal.mul continuous_const).comp continuous_snd))) _)
    map_zero_left := fun s => by
      change α _ = ((dhPathTrunc α u).trans (dhPathSubseg α u v)) s
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [Path.trans_apply]; split_ifs with h
      · simp only [p₁, h, ↓reduceIte, dhPathTrunc]; rfl
      · simp only [p₁, h, ↓reduceIte, dhPathSubseg]; rfl
    map_one_left := fun s => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, p₂, dhPathTrunc]; rfl
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · have hp10 : p₁ 0 = 0 := by simp [p₁]
        have hp20 : p₂ 0 = 0 := by simp [p₂]
        have harg : (⟨(1 - (τ : ℝ)) * p₁ 0 + (τ : ℝ) * p₂ 0, by simp [hp10, hp20],
            by simp [hp10, hp20]⟩ : I) = 0 := by ext; simp [hp10, hp20]
        change α _ = ((dhPathTrunc α u).trans (dhPathSubseg α u v)) 0
        rw [Path.source, show (⟨(1 - (τ : ℝ)) * p₁ 0 + (τ : ℝ) * p₂ 0, _⟩ : I) = 0 from harg,
          α.source]
      · have hp11 : p₁ 1 = (v : ℝ) := by
          simp only [p₁, Set.Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]; ring
        have hp21 : p₂ 1 = (v : ℝ) := by simp [p₂]
        have harg : (⟨(1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1,
            by rw [hp11, hp21]; linarith [v.2.1],
            by rw [hp11, hp21]; linarith [v.2.2]⟩ : I) = v := by
          ext; change (1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1 = (v : ℝ); rw [hp11, hp21]; ring
        change α _ = ((dhPathTrunc α u).trans (dhPathSubseg α u v)) 1
        rw [Path.target, show (⟨(1 - (τ : ℝ)) * p₁ 1 + (τ : ℝ) * p₂ 1, _⟩ : I) = v from harg]
  }⟩

private lemma quot_trans_assoc {X : Type*} [TopologicalSpace X] {a b c e : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) (r : Path.Homotopic.Quotient c e) :
    (p.trans q).trans r = p.trans (q.trans r) :=
  Quotient.inductionOn₃ p q r fun α β γ => Quotient.sound (Path.Homotopic.trans_assoc α β γ)

private lemma dhPathTrunc_zero_eq {X : Type*} [TopologicalSpace X] {x₀ a b : X}
    (q : Path.Homotopic.Quotient x₀ a) (α : Path a b) :
    (⟨α 0, q.trans (Path.Homotopic.Quotient.mk (dhPathTrunc α 0))⟩ : FlatUniversalCover X x₀) = ⟨a, q⟩ := by
  rcases α with ⟨f, h0, h1⟩
  subst h0; subst h1
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h : dhPathTrunc ⟨f, rfl, rfl⟩ 0 = Path.refl (f.toFun 0) := by ext s; simp [dhPathTrunc]
  change q.trans (Path.Homotopic.Quotient.mk (dhPathTrunc ⟨f, rfl, rfl⟩ 0)) = q
  rw [h]; exact Path.Homotopic.Quotient.trans_refl q

private lemma dhPathTrunc_one_eq {X : Type*} [TopologicalSpace X] {x₀ a b : X}
    (q : Path.Homotopic.Quotient x₀ a) (α : Path a b) :
    (⟨α 1, q.trans (Path.Homotopic.Quotient.mk (dhPathTrunc α 1))⟩ : FlatUniversalCover X x₀) =
      ⟨b, q.trans (Path.Homotopic.Quotient.mk α)⟩ := by
  rcases α with ⟨f, h0, h1⟩
  subst h0; subst h1
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h : dhPathTrunc ⟨f, rfl, rfl⟩ 1 = ⟨f, rfl, rfl⟩ := by ext s; simp [dhPathTrunc]
  change q.trans (Path.Homotopic.Quotient.mk (dhPathTrunc ⟨f, rfl, rfl⟩ 1)) =
    q.trans (Path.Homotopic.Quotient.mk ⟨f, rfl, rfl⟩)
  rw [h]

/-- If `HasDevChartAff dev z c g` holds at `z` on `ball (ucProj z).1 r`, then for ANY short path
    `α` from `ucProj z` to `y` staying inside `ball (ucProj z).1 r`, `HasDevChartAff` holds at
    `⟨y, z.2.trans ⟦α⟧⟩` with the EXACT SAME `g`! -/
lemma hasDevChartAff_transport_in_ball {M : FlatConeMfd d hd} {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    {z : FlatUniversalCover (MReg M) x₀} {c : FlatChart M.core.Carrier M.core.Sigma d}
    {g : AffOrth d} {r : ℝ} (hg_SO : g.rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hr : 0 < r) (hsub : Metric.ball (ucProj z).1 r ⊆ c.source)
    (heq : ∀ (y : MReg M) (α : Path (ucProj z) y),
      (∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) →
      dev ⟨y, z.2.trans ⟦α⟧⟩ = affApply g (c.toFun y.1))
    {y : MReg M} (α : Path (ucProj z) y) (hα : ∀ t, (α t).1 ∈ Metric.ball (ucProj z).1 r) :
    HasDevChartAff dev ⟨y, z.2.trans ⟦α⟧⟩ c g := by
  have hy_ball : y.1 ∈ Metric.ball (ucProj z).1 r := by simpa using hα 1
  set r' := r - dist y.1 (ucProj z).1
  have hr' : 0 < r' := sub_pos.mpr (Metric.mem_ball.mp hy_ball)
  have hsub' : Metric.ball y.1 r' ⊆ Metric.ball (ucProj z).1 r := fun w hw => by
    rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w y.1 (ucProj z).1]
  refine ⟨hg_SO, r', hr', hsub'.trans hsub, fun w (β : Path y w) hβ => ?_⟩
  have htrans : (z.2.trans ⟦α⟧).trans ⟦β⟧ = z.2.trans ⟦α.trans β⟧ :=
    quot_trans_assoc z.2 ⟦α⟧ ⟦β⟧
  rw [show (⟨w, (z.2.trans ⟦α⟧).trans ⟦β⟧⟩ : FlatUniversalCover (MReg M) x₀) = ⟨w, z.2.trans ⟦α.trans β⟧⟩ from
    Sigma.ext rfl (heq_of_eq htrans)]
  refine heq w (α.trans β) fun t => ?_
  rw [Path.trans_apply]; split_ifs with ht
  · exact hα _
  · exact hsub' (hβ _)

/-- **Constancy along a path inside a single chart `c`:**
    If `α : Path a b` stays inside `c.source` and `dev` satisfies local chart agreement,
    then `HasDevChartAff` at `⟨a, q⟩` and `⟨b, q.trans ⟦α⟧⟩` share the EXACT same rigid motion `g`! -/
lemma hasDevChartAff_const_in_chart {M : FlatConeMfd d hd} {x₀ : MReg M}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    (hdev_loc : ∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
      c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ g, HasDevChartAff dev z c g)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {a b : MReg M} (q : Path.Homotopic.Quotient x₀ a) (α : Path a b)
    (hα : ∀ t : I, (α t).1 ∈ c.source) {g : AffOrth d}
    (hg : HasDevChartAff dev ⟨a, q⟩ c g) :
    HasDevChartAff dev ⟨b, q.trans ⟦α⟧⟩ c g := by
  let lift : I → FlatUniversalCover (MReg M) x₀ := fun u => ⟨α u, q.trans ⟦dhPathTrunc α u⟧⟩
  have hloc_eq : ∀ u : I, ∃ U : Set I, IsOpen U ∧ u ∈ U ∧
      ∀ v ∈ U, ∀ g_u, HasDevChartAff dev (lift u) c g_u → HasDevChartAff dev (lift v) c g_u := by
    intro u
    obtain ⟨g_u, hg_u⟩ := hdev_loc (lift u) c hc (hα u)
    rcases hg_u with ⟨hg_SO, r, hr, hsub, heq⟩
    have hcont : Continuous (fun s : I => (α s).1) := continuous_subtypeVal.comp α.continuous
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hcont) u
      (Metric.mem_ball_self hr)
    refine ⟨Metric.ball u δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun v hv g_u' hg_u' => ?_⟩
    have hge : g_u' = g_u := hasDevChartAff_unique hg_u' ⟨hg_SO, r, hr, hsub, heq⟩
    subst hge
    have hseg_ball : ∀ s : I, (dhPathSubseg α u v s).1 ∈ Metric.ball (α u).1 r := fun s => by
      apply hδ_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hvu : |(v : ℝ) - (u : ℝ)| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hv
      have hcalc : (1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) - (u : ℝ) = (s : ℝ) * ((v : ℝ) - (u : ℝ)) := by ring
      change |(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) - (u : ℝ)| < δ
      rw [hcalc, abs_mul, abs_of_nonneg s.2.1]
      calc (s : ℝ) * |(v : ℝ) - (u : ℝ)| ≤ 1 * |(v : ℝ) - (u : ℝ)| := mul_le_mul_of_nonneg_right s.2.2 (abs_nonneg _)
        _ < δ := by linarith
    have htr := hasDevChartAff_transport_in_ball hg_SO hr hsub heq (dhPathSubseg α u v) hseg_ball
    have hquot : (lift u).2.trans (Path.Homotopic.Quotient.mk (dhPathSubseg α u v)) = (lift v).2 := by
      have h1 := quot_trans_assoc q (Path.Homotopic.Quotient.mk (dhPathTrunc α u))
        (Path.Homotopic.Quotient.mk (dhPathSubseg α u v))
      have h2 : (Path.Homotopic.Quotient.mk (dhPathTrunc α u)).trans
          (Path.Homotopic.Quotient.mk (dhPathSubseg α u v)) =
          Path.Homotopic.Quotient.mk (dhPathTrunc α v) :=
        Quotient.sound (dhPathTrunc_trans_subseg_homotopic α u v)
      exact h1.trans (congrArg q.trans h2)
    have hpair : (⟨α v, (lift u).2.trans ⟦dhPathSubseg α u v⟧⟩ : FlatUniversalCover (MReg M) x₀) = lift v :=
      Sigma.ext rfl (heq_of_eq hquot)
    rwa [← hpair]
  let S : Set I := { u : I | HasDevChartAff dev (lift u) c g }
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    obtain ⟨U, hU, huU, hprop⟩ := hloc_eq u
    exact ⟨U, fun v hv => hprop v hv g hu, hU, huU⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    obtain ⟨U, hU, huU, hprop⟩ := hloc_eq u
    obtain ⟨g_u, hg_u⟩ := hdev_loc (lift u) c hc (hα u)
    refine ⟨U, fun v hv hvg => hu ?_, hU, huU⟩
    have hvg_u := hprop v hv g_u hg_u
    have heq : g = g_u := hasDevChartAff_unique hvg hvg_u
    change HasDevChartAff dev (lift u) c g; rw [heq]; exact hg_u
  have h0_mem : (0 : I) ∈ S := by
    have hlift0 : lift 0 = ⟨a, q⟩ := dhPathTrunc_zero_eq q α
    change HasDevChartAff dev (lift 0) c g
    rw [hlift0]; exact hg
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ with hemp | huniv
    · exfalso; rw [hemp] at h0_mem; exact h0_mem
    · exact huniv
  have h1_mem : (1 : I) ∈ S := by rw [hS_univ]; trivial
  have hlift1 : lift 1 = ⟨b, q.trans ⟦α⟧⟩ := dhPathTrunc_one_eq q α
  change HasDevChartAff dev (lift 1) c g at h1_mem
  rwa [hlift1] at h1_mem

/-- Normalize `(hol₀, dev₀)` from `exists_flat_developing_and_holonomy` so that
    `HasDevChartAff dev (ucBase x₀) c₀ 1` holds! -/
theorem exists_normalized_developing_and_holonomy (M : FlatConeMfd d hd)
    (x₀ : MReg M) (c₀ : FlatChart M.core.Carrier M.core.Sigma d)
    (hc₀ : c₀ ∈ M.charts) (hx₀ : x₀.1 ∈ c₀.source) :
    ∃ (hol : FundamentalGroup (MReg M) x₀ →* AffOrth d)
      (dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d),
      (∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d)) ∧
      dev (ucBase x₀) = c₀.toFun x₀.1 ∧
      (∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z)) ∧
      (∀ (z : FlatUniversalCover (MReg M) x₀) (c : FlatChart M.core.Carrier M.core.Sigma d),
        c ∈ M.charts → (ucProj z).1 ∈ c.source → ∃ g, HasDevChartAff dev z c g) ∧
      HasDevChartAff dev (ucBase x₀) c₀ 1 := by
  obtain ⟨hol₀, dev₀, hSO₀, hbase₀, hdeck₀, hloc₀, _, _⟩ :=
    exists_flat_developing_and_holonomy M.charts M.oriented_atlas x₀ c₀ hc₀ hx₀
  obtain ⟨r₀, g₀, hr₀, hg₀_SO, hsub₀, heq₀⟩ := hloc₀ (ucBase x₀) c₀ hc₀ hx₀
  have hg₀_fix : affApply g₀ (c₀.toFun x₀.1) = c₀.toFun x₀.1 := by
    have h := heq₀ x₀ (Path.refl x₀) (fun _ => Metric.mem_ball_self hr₀)
    have hbase_eq : (⟨x₀, (ucBase x₀).2.trans ⟦Path.refl x₀⟧⟩ : FlatUniversalCover (MReg M) x₀) =
        ucBase x₀ := by simp [ucBase]
    rw [hbase_eq, hbase₀] at h; exact h.symm
  let hol : FundamentalGroup (MReg M) x₀ →* AffOrth d :=
    { toFun := fun γ => g₀⁻¹ * hol₀ γ * g₀
      map_one' := by simp
      map_mul' := fun γ₁ γ₂ => by simp [map_mul, mul_assoc] }
  let dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d := fun z => affApply g₀⁻¹ (dev₀ z)
  have hg₀_inv_SO : g₀⁻¹.rot ∈ SpecialOrthGroup (EuclideanVec d) :=
    (SpecialOrthGroup (EuclideanVec d)).inv_mem hg₀_SO
  refine ⟨hol, dev, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ
    change (g₀⁻¹ * hol₀ γ * g₀).rot ∈ SpecialOrthGroup (EuclideanVec d)
    exact (SpecialOrthGroup (EuclideanVec d)).mul_mem
      ((SpecialOrthGroup (EuclideanVec d)).mul_mem hg₀_inv_SO (hSO₀ γ)) hg₀_SO
  · simp only [dev, hbase₀]
    conv_lhs => rw [← hg₀_fix]
    rw [← affApply_mul, inv_mul_cancel, affApply_one]
  · intro γ z
    simp only [dev, hol, MonoidHom.coe_mk, OneHom.coe_mk, hdeck₀]
    rw [← affApply_mul, ← affApply_mul, mul_assoc, mul_inv_cancel, mul_one]
  · intro z c hc hzc
    obtain ⟨r, g, hr, hg_SO, hsub, heq⟩ := hloc₀ z c hc hzc
    refine ⟨g₀⁻¹ * g, (SpecialOrthGroup (EuclideanVec d)).mul_mem hg₀_inv_SO hg_SO,
      r, hr, hsub, fun y α hα => ?_⟩
    simp only [dev, heq y α hα, affApply_mul]
  · refine ⟨(SpecialOrthGroup (EuclideanVec d)).one_mem, r₀, hr₀, hsub₀, fun y α hα => ?_⟩
    simp only [dev, heq₀ y α hα, ← affApply_mul, inv_mul_cancel]

/-- Deck action formula: if `HasDevChartAff dev (ucBase x₀) c₀ 1`, then
    `HasDevChartAff dev (deckAct γ (ucBase x₀)) c₀ (hol γ)`! -/
lemma hasDevChartAff_deckAct {M : FlatConeMfd d hd} {x₀ : MReg M}
    {hol : FundamentalGroup (MReg M) x₀ →* AffOrth d}
    {dev : FlatUniversalCover (MReg M) x₀ → EuclideanVec d}
    {c₀ : FlatChart M.core.Carrier M.core.Sigma d}
    (hSO : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec d))
    (hdeck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hbase1 : HasDevChartAff dev (ucBase x₀) c₀ 1)
    (γ : FundamentalGroup (MReg M) x₀) :
    HasDevChartAff dev (deckAct γ (ucBase x₀)) c₀ (hol γ) := by
  rcases hbase1 with ⟨_, r, hr, hsub, heq⟩
  refine ⟨hSO γ, r, hr, hsub, fun y α hα => ?_⟩
  have heq_z : (⟨y, (deckAct γ (ucBase x₀)).2.trans ⟦α⟧⟩ : FlatUniversalCover (MReg M) x₀) =
      deckAct γ ⟨y, (ucBase x₀).2.trans ⟦α⟧⟩ :=
    Sigma.ext rfl (heq_of_eq (quot_trans_assoc (FundamentalGroup.toPath (x := x₀) γ⁻¹) (ucBase x₀).2 ⟦α⟧))
  rw [heq_z, hdeck γ, heq y α hα, affApply_one]

/-- Helper: an open connected subset of `EuclideanVec d` is path-connected. -/
lemma isPathConnected_of_isOpen_isConnected_euclid {U : Set (EuclideanVec d)}
    (hopen : IsOpen U) (hconn : IsConnected U) : IsPathConnected U :=
  hopen.isConnected_iff_isPathConnected.mp hconn

/-- **Main Holonomy Identification Theorem (Prop. 2.6(c)):**
    For the oriented metric double `M = D(Q)` with normalized `(hol, dev)` based at `x₀ ∈ c₀.source`,
    the linear holonomy group `Hol(M°)` equals `orientPreservingSubgroup (facetReflectionGroup Q)`! -/
theorem double_holonomy_eq_orientPreserving {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    (B : PolytopeDoubleData Q)
    (x₀ : MReg B.toFlatConeMfd) (hx₀ : x₀.1 ∈ B.c₀.source)
    (hol : FundamentalGroup (MReg B.toFlatConeMfd) x₀ →* AffOrth (k + 2))
    (dev : FlatUniversalCover (MReg B.toFlatConeMfd) x₀ → EuclideanVec (k + 2))
    (hSO : ∀ γ, (hol γ).rot ∈ SpecialOrthGroup (EuclideanVec (k + 2)))
    (hdeck : ∀ γ z, dev (deckAct γ z) = affApply (hol γ) (dev z))
    (hdev_loc : ∀ (z : FlatUniversalCover (MReg B.toFlatConeMfd) x₀)
      (c : FlatChart B.toFlatConeMfd.core.Carrier B.toFlatConeMfd.core.Sigma (k + 2)),
      c ∈ B.toFlatConeMfd.charts → (ucProj z).1 ∈ c.source → ∃ g, HasDevChartAff dev z c g)
    (hbase1 : HasDevChartAff dev (ucBase x₀) B.c₀ 1) :
    Subgroup.map ((AffOrth.linearProj (k + 2)).comp hol) ⊤ =
      orientPreservingSubgroup (facetReflectionGroup Q) := by
  letI : CompactSpace (PathCompletion (polytopeOpenDomain Q)) := B.hComp
  let M := B.toFlatConeMfd
  let c₀ := B.c₀
  let c_minus := B.c_minus
  let hc₀ : c₀ ∈ M.charts := B.hc₀
  let hc_minus : c_minus ∈ M.charts := B.hc_minus
  let hc₀_src := B.hc₀_src
  let hc₀_tgt := B.hc₀_tgt
  let hc₀_to := B.hc₀_to
  let hc_m_src := B.hc_m_src
  let hc_m_tgt := B.hc_m_tgt
  let hc_m_to := B.hc_m_to
  let hfacet_lift := B.hfacet_lift
  let htrans_all := B.htrans_all
  let n₀ := B.n₀
  let hn₀ := B.hn₀
  let D := polytopeOpenDomain Q
  let P : BoundaryPair (PathCompletion D) := euclidBoundaryPair Q B.hBne
  let Γp := orientPreservingSubgroup (facetReflectionGroup Q)
  let J := reflOrth n₀ hn₀
  have hJ_invol : ∀ y : EuclideanVec (k + 2), orthApply J (orthApply J y) = y := fun y => by
    change orthApply (J * J) y = y; rw [double_reflOrth_mul_self, orthApply_one]
  apply le_antisymm
  · -- **(⊆): Every `(hol γ).rot ∈ Γp`!**
    rintro _ ⟨γ, _, rfl⟩
    change (hol γ).rot ∈ Γp
    obtain ⟨α, hα⟩ := Quotient.exists_rep (FundamentalGroup.toPath (x := x₀) γ⁻¹)
    let lift : I → FlatUniversalCover (MReg M) x₀ := fun u => ⟨α u, ⟦dhPathTrunc α u⟧⟩
    let S : Set I := { u : I | ∃ c ∈ M.charts, (α u).1 ∈ c.source ∧
      ∃ g, HasDevChartAff dev (lift u) c g ∧ g.rot ∈ Γp }
    have hchart_equiv : ∀ (u : I) (c : FlatChart M.core.Carrier M.core.Sigma (k + 2)),
        c ∈ M.charts → (α u).1 ∈ c.source →
        (u ∈ S ↔ ∃ g, HasDevChartAff dev (lift u) c g ∧ g.rot ∈ Γp) := by
      intro u c hc hcu
      constructor
      · rintro ⟨c', hc', hc'u, g', hg', hg'Γ⟩
        obtain ⟨g, hg⟩ := hdev_loc (lift u) c hc hcu
        obtain ⟨r, R, t, hr, hRΓ, hsub, heq⟩ := htrans_all c hc c' hc' (α u).1 ⟨hcu, hc'u⟩
        have hch := hasDevChartAff_chart_change (T := ⟨R, t⟩) hg hg' hRΓ.2 hr hsub heq
        refine ⟨g, hg, ?_⟩
        rw [hch]
        exact Γp.mul_mem hg'Γ hRΓ
      · rintro ⟨g, hg, hgΓ⟩; exact ⟨c, hc, hcu, g, hg, hgΓ⟩
    have hloc_clopen : ∀ u : I, ∃ U : Set I, IsOpen U ∧ u ∈ U ∧ (∀ v ∈ U, v ∈ S ↔ u ∈ S) := by
      intro u
      obtain ⟨c, hc, hcu⟩ := M.oriented_atlas.1 (α u).1 (α u).2
      have hcont : Continuous (fun s : I => (α s).1) := continuous_subtypeVal.comp α.continuous
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (c.isOpen_source.preimage hcont) u hcu
      refine ⟨Metric.ball u δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun v hv => ?_⟩
      have hcv : (α v).1 ∈ c.source := hδ_sub hv
      have hseg_src : ∀ s : I, (dhPathSubseg α u v s).1 ∈ c.source := fun s => by
        apply hδ_sub
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hvu : |(v : ℝ) - (u : ℝ)| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hv
        have hcalc : (1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) - (u : ℝ) = (s : ℝ) * ((v : ℝ) - (u : ℝ)) := by ring
        change |(1 - (s : ℝ)) * (u : ℝ) + (s : ℝ) * (v : ℝ) - (u : ℝ)| < δ
        rw [hcalc, abs_mul, abs_of_nonneg s.2.1]
        calc (s : ℝ) * |(v : ℝ) - (u : ℝ)| ≤ 1 * |(v : ℝ) - (u : ℝ)| := mul_le_mul_of_nonneg_right s.2.2 (abs_nonneg _)
          _ < δ := by linarith
      rw [hchart_equiv v c hc hcv, hchart_equiv u c hc hcu]
      obtain ⟨g_u, hg_u⟩ := hdev_loc (lift u) c hc hcu
      have htr := hasDevChartAff_const_in_chart hdev_loc hc (lift u).2 (dhPathSubseg α u v) hseg_src hg_u
      have hquot : (lift u).2.trans ⟦dhPathSubseg α u v⟧ = (lift v).2 :=
        Quotient.sound (dhPathTrunc_trans_subseg_homotopic α u v)
      have hpair : (⟨α v, (lift u).2.trans ⟦dhPathSubseg α u v⟧⟩ : FlatUniversalCover (MReg M) x₀) = lift v :=
        Sigma.ext rfl (heq_of_eq hquot)
      have hg_v : HasDevChartAff dev (lift v) c g_u := hpair ▸ htr
      constructor
      · rintro ⟨g, hg, hgΓ⟩; exact ⟨g_u, hg_u, (hasDevChartAff_unique hg hg_v) ▸ hgΓ⟩
      · rintro ⟨g, hg, hgΓ⟩; exact ⟨g_u, hg_v, (hasDevChartAff_unique hg hg_u) ▸ hgΓ⟩
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]; intro u hu
      obtain ⟨U, hU, huU, hiff⟩ := hloc_clopen u
      exact ⟨U, fun v hv => (hiff v hv).mpr hu, hU, huU⟩
    have hSc_open : IsOpen Sᶜ := by
      rw [isOpen_iff_forall_mem_open]; intro u hu
      obtain ⟨U, hU, huU, hiff⟩ := hloc_clopen u
      exact ⟨U, fun v hv hvS => hu ((hiff v hv).mp hvS), hU, huU⟩
    have h0_mem : (0 : I) ∈ S := by
      have hlift0 : lift 0 = ucBase x₀ := by
        have h := dhPathTrunc_zero_eq (Path.Homotopic.Quotient.refl x₀) α
        simpa [lift, ucBase, Path.Homotopic.Quotient.refl_trans] using h
      refine ⟨c₀, hc₀, by rw [α.source]; exact hx₀, 1, ?_, Γp.one_mem⟩
      rw [hlift0]; exact hbase1
    have hS_univ : S = Set.univ := by
      rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ with hemp | huniv
      · exfalso; rw [hemp] at h0_mem; exact h0_mem
      · exact huniv
    have h1_mem : (1 : I) ∈ S := by rw [hS_univ]; trivial
    have hlift1 : lift 1 = deckAct γ (ucBase x₀) := by
      have h := dhPathTrunc_one_eq (Path.Homotopic.Quotient.refl x₀) α
      have hα' : Path.Homotopic.Quotient.mk α = FundamentalGroup.toPath (x := x₀) γ⁻¹ := hα
      rw [Path.Homotopic.Quotient.refl_trans, hα'] at h
      simpa [lift, deckAct, ucBase, Path.Homotopic.Quotient.trans_refl] using h
    obtain ⟨g, hg, hgΓ⟩ := (hchart_equiv 1 c₀ hc₀ (by rw [α.target]; exact hx₀)).mp h1_mem
    have hdeck_g := hasDevChartAff_deckAct hSO hdeck hbase1 γ
    rw [hlift1] at hg
    have heq : hol γ = g := hasDevChartAff_unique hdeck_g hg
    rw [heq]; exact hgΓ
  · -- **(⊇): Every pairwise product `reflOrth n₁ * reflOrth n₂` lies in `Hol(M°)`!**
    rw [facetReflectionGroup, orientPreserving_eq_closure_pairs, Subgroup.closure_le]
    rintro _ ⟨n₁, hn₁, n₂, hn₂, rfl⟩
    -- Extract ambient facet points for `n₁` and `n₂` and lift to seam charts `S₁, S₂`!
    rcases hn₁ with ⟨hn₁_unit, h₁, z₁, r₁, hr₁, hfr₁, hnz₁, hball₁⟩
    rcases hn₂ with ⟨hn₂_unit, h₂, z₂, r₂, hr₂, hfr₂, hnz₂, hball₂⟩
    obtain ⟨S₁, hS₁_mem, hS₁_proj, hS₁_n⟩ := hfacet_lift z₁ n₁ h₁ ⟨hn₁_unit, hfr₁, hnz₁, r₁, hr₁, hball₁⟩
    obtain ⟨S₂, hS₂_mem, hS₂_proj, hS₂_n⟩ := hfacet_lift z₂ n₂ h₂ ⟨hn₂_unit, hfr₂, hnz₂, r₂, hr₂, hball₂⟩
    -- Helper: build a straight-line path inside `S.chart` from `p⁺ ∈ c₀.source` to `p⁻ ∈ c_minus.source` (or reverse)!
    have hseam_cross : ∀ (S : PolytopeSeamData Q P M.core.Sigma),
        S.chart ∈ M.charts →
        ∃ (p_plus p_minus : MReg M) (β : Path p_plus p_minus),
          p_plus.1 ∈ c₀.source ∧ p_minus.1 ∈ c_minus.source ∧
          (∀ t : I, (β t).1 ∈ S.chart.source) ∧
          (∃ r > 0, Metric.ball p_plus.1 r ⊆ c₀.source ∩ S.chart.source ∧
            ∀ w ∈ Metric.ball p_plus.1 r, S.chart.toFun w = c₀.toFun w) ∧
          (∃ r > 0, Metric.ball p_minus.1 r ⊆ c_minus.source ∩ S.chart.source ∧
            ∀ w ∈ Metric.ball p_minus.1 r,
              S.chart.toFun w =
                orthApply (reflOrth S.n S.hn * J) (c_minus.toFun w) +
                  (2 * ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) • S.n) := by
      intro S hS_mem
      set x_S := PathCompletion.proj D S.p
      have hSn1 : ⟪S.n, S.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, S.hn]; norm_num
      let y_plus : EuclideanVec (k + 2) := x_S - (S.r / 2) • S.n
      let y_minus : EuclideanVec (k + 2) := x_S + (S.r / 2) • S.n
      have hyp_ball : y_plus ∈ Metric.ball x_S S.r := by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [y_plus, sub_sub_cancel_left, norm_neg,
          norm_smul, Real.norm_of_nonneg (half_pos S.hr).le, S.hn, mul_one]; linarith [S.hr]
      have hym_ball : y_minus ∈ Metric.ball x_S S.r := by
        rw [Metric.mem_ball, dist_eq_norm]; simp only [y_minus, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (half_pos S.hr).le, S.hn, mul_one]; linarith [S.hr]
      have hyp_neg : ⟪S.n, y_plus - x_S⟫_ℝ < 0 := by
        simp only [y_plus, sub_sub_cancel_left, inner_neg_right, inner_smul_right, hSn1]; linarith [S.hr]
      have hym_pos : 0 < ⟪S.n, y_minus - x_S⟫_ℝ := by
        simp only [y_minus, add_sub_cancel_left, inner_smul_right, hSn1]; linarith [S.hr]
      obtain ⟨xp, hxp_val, hxp_src, hxp_inv⟩ := S.hin_half_inl y_plus hyp_ball hyp_neg
      obtain ⟨xm, hxm_val, hxm_src, hxm_inv⟩ := S.hin_half_inr y_minus hym_ball hym_pos
      let cS : FlatChart M.core.Carrier M.core.Sigma (k + 2) := S.chart
      let p_plus : MReg M := ⟨HeronDouble.inl (PathCompletion.ofPt xp),
        Set.disjoint_left.mp cS.disjoint_sigma hxp_src⟩
      let p_minus : MReg M := ⟨HeronDouble.inr (PathCompletion.ofPt xm),
        Set.disjoint_left.mp cS.disjoint_sigma hxm_src⟩
      have hpp_c0 : p_plus.1 ∈ c₀.source := by
        rw [hc₀_src]; exact ⟨PathCompletion.ofPt xp, fun h => h ⟨xp, rfl⟩, rfl⟩
      have hpm_cm : p_minus.1 ∈ c_minus.source := by
        rw [hc_m_src]; exact ⟨PathCompletion.ofPt xm, fun h => h ⟨xm, rfl⟩, rfl⟩
      have hseg_tgt : ∀ t : I, (1 - (t : ℝ)) • y_plus + (t : ℝ) • y_minus ∈ cS.target := fun t => by
        rw [show cS.target = Metric.ball x_S S.r from S.htarget, Metric.mem_ball, dist_eq_norm]
        have hdiff : (1 - (t : ℝ)) • y_plus + (t : ℝ) • y_minus - x_S =
            ((2 * (t : ℝ) - 1) * (S.r / 2)) • S.n := by
          simp only [y_plus, y_minus]; module
        rw [hdiff, norm_smul, S.hn, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos S.hr)]
        have habs : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        nlinarith [S.hr]
      let β : Path p_plus p_minus :=
        { toFun := fun t => ⟨cS.invFun ((1 - (t : ℝ)) • y_plus + (t : ℝ) • y_minus),
            Set.disjoint_left.mp cS.disjoint_sigma (cS.invMapsTo (hseg_tgt t))⟩
          continuous_toFun := Continuous.subtype_mk
            (cS.continuousOn_invFun.comp_continuous
              (((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
                (continuous_subtypeVal.smul continuous_const)) hseg_tgt) _
          source' := Subtype.ext (by
            change S.chart.invFun ((1 - (0 : ℝ)) • y_plus + (0 : ℝ) • y_minus) = p_plus.1
            simp only [sub_zero, one_smul, zero_smul, add_zero, hxp_inv]; rfl)
          target' := Subtype.ext (by
            change S.chart.invFun ((1 - (1 : ℝ)) • y_plus + (1 : ℝ) • y_minus) = p_minus.1
            simp only [sub_self, zero_smul, one_smul, zero_add, hxm_inv]; rfl) }
      refine ⟨p_plus, p_minus, β, hpp_c0, hpm_cm, fun t => cS.invMapsTo (hseg_tgt t), ?_, ?_⟩
      · obtain ⟨rp, hrp, hsubp⟩ := Metric.isOpen_iff.mp (c₀.isOpen_source.inter cS.isOpen_source) p_plus.1 ⟨hpp_c0, hxp_src⟩
        refine ⟨rp, hrp, hsubp, fun w hw => ?_⟩
        obtain ⟨u, hu, rfl⟩ := hc₀_src ▸ (hsubp hw).1
        obtain ⟨x, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hu
        rw [S.htoFun_inl x (hsubp hw).2, hc₀_to x]
      · obtain ⟨rm, hrm, hsubm⟩ := Metric.isOpen_iff.mp (c_minus.isOpen_source.inter cS.isOpen_source) p_minus.1 ⟨hpm_cm, hxm_src⟩
        refine ⟨rm, hrm, hsubm, fun w hw => ?_⟩
        obtain ⟨u, hu, rfl⟩ := hc_m_src ▸ (hsubm hw).1
        obtain ⟨x, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hu
        rw [S.htoFun_inr x (hsubm hw).2, hc_m_to x]
        change facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ x.val =
          orthApply (reflOrth S.n S.hn * J) (orthApply J x.val) + (2 * ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) • S.n
        simp only [facetReflAffine, orthApply_mul, hJ_invol]
    -- Helper: connect any two points in `c₀.source` (or `c_minus.source`) by a path inside `c₀.source` (or `c_minus.source`)!
    have hpc_c0 : ∀ a b : MReg M, a.1 ∈ c₀.source → b.1 ∈ c₀.source →
        ∃ α : Path a b, ∀ t : I, (α t).1 ∈ c₀.source := by
      intro a b ha hb
      have hpc : IsPathConnected (interior Q.carrier) :=
        isPathConnected_of_isOpen_isConnected_euclid isOpen_interior Q.isConnected_interior
      obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn (c₀.toFun a.1) (hc₀_tgt ▸ c₀.mapsTo ha)
        (c₀.toFun b.1) (hc₀_tgt ▸ c₀.mapsTo hb)
      refine ⟨{ toFun := fun t => ⟨c₀.invFun (γ t), Set.disjoint_left.mp c₀.disjoint_sigma
                  (c₀.invMapsTo (hc₀_tgt.symm ▸ hγ_mem t))⟩
                continuous_toFun := Continuous.subtype_mk
                  (c₀.continuousOn_invFun.comp_continuous γ.continuous (fun t => hc₀_tgt.symm ▸ hγ_mem t)) _
                source' := Subtype.ext (by simp [c₀.left_inv a.1 ha])
                target' := Subtype.ext (by simp [c₀.left_inv b.1 hb]) },
              fun t => c₀.invMapsTo (hc₀_tgt.symm ▸ hγ_mem t)⟩
    have hpc_cm : ∀ a b : MReg M, a.1 ∈ c_minus.source → b.1 ∈ c_minus.source →
        ∃ α : Path a b, ∀ t : I, (α t).1 ∈ c_minus.source := by
      intro a b ha hb
      have hconn_J : IsConnected (orthApply J '' interior Q.carrier) :=
        Q.isConnected_interior.image _ (isometry_orthApply J).continuous.continuousOn
      have hopen_J : IsOpen (orthApply J '' interior Q.carrier) :=
        (orthToLinearIsometryEquiv J).toHomeomorph.isOpenMap _ isOpen_interior
      have hpc : IsPathConnected (orthApply J '' interior Q.carrier) :=
        isPathConnected_of_isOpen_isConnected_euclid hopen_J hconn_J
      obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn (c_minus.toFun a.1) (hc_m_tgt ▸ c_minus.mapsTo ha)
        (c_minus.toFun b.1) (hc_m_tgt ▸ c_minus.mapsTo hb)
      refine ⟨{ toFun := fun t => ⟨c_minus.invFun (γ t), Set.disjoint_left.mp c_minus.disjoint_sigma
                  (c_minus.invMapsTo (hc_m_tgt.symm ▸ hγ_mem t))⟩
                continuous_toFun := Continuous.subtype_mk
                  (c_minus.continuousOn_invFun.comp_continuous γ.continuous (fun t => hc_m_tgt.symm ▸ hγ_mem t)) _
                source' := Subtype.ext (by simp [c_minus.left_inv a.1 ha])
                target' := Subtype.ext (by simp [c_minus.left_inv b.1 hb]) },
              fun t => c_minus.invMapsTo (hc_m_tgt.symm ▸ hγ_mem t)⟩
    -- Build the 5-segment loop `x₀ → p₁⁺ → p₁⁻ → p₂⁻ → p₂⁺ → x₀`!
    obtain ⟨p₁p, p₁m, β₁, hp₁p, hp₁m, hβ₁, htr₁p, htr₁m⟩ := hseam_cross S₁ hS₁_mem
    obtain ⟨p₂p, p₂m, β₂, hp₂p, hp₂m, hβ₂, htr₂p, htr₂m⟩ := hseam_cross S₂ hS₂_mem
    obtain ⟨α₁, hα₁⟩ := hpc_c0 x₀ p₁p hx₀ hp₁p
    obtain ⟨α₂, hα₂⟩ := hpc_cm p₁m p₂m hp₁m hp₂m
    obtain ⟨α₃, hα₃⟩ := hpc_c0 p₂p x₀ hp₂p hx₀
    let α_loop : Path x₀ x₀ := (((α₁.trans β₁).trans α₂).trans β₂.symm).trans α₃
    let γ₀ : FundamentalGroup (MReg M) x₀ := (FundamentalGroup.fromPath (x := x₀) (Path.Homotopic.Quotient.mk α_loop))⁻¹
    have hγ₀_path : FundamentalGroup.toPath (x := x₀) γ₀⁻¹ = Path.Homotopic.Quotient.mk α_loop := by
      simp [γ₀]
    -- Track `HasDevChartAff` step by step across the 5 segments!
    let cS₁ := S₁.chart
    let cS₂ := S₂.chart
    -- Step 1: along `α₁` in `c₀` (`g = 1`)
    have hg1_c0 : HasDevChartAff dev ⟨p₁p, (ucBase x₀).2.trans ⟦α₁⟧⟩ c₀ 1 :=
      hasDevChartAff_const_in_chart hdev_loc hc₀ (ucBase x₀).2 α₁ hα₁ hbase1
    -- Chart change `c₀ → cS₁` at `p₁p`: transition is `1`, so `g = 1`!
    have hp₁p_S1 : p₁p.1 ∈ cS₁.source := by have h := hβ₁ 0; rw [β₁.source] at h; exact h
    have hg1_S1 : HasDevChartAff dev ⟨p₁p, (ucBase x₀).2.trans ⟦α₁⟧⟩ cS₁ 1 := by
      obtain ⟨gS1, hgS1⟩ := hdev_loc ⟨p₁p, (ucBase x₀).2.trans ⟦α₁⟧⟩ cS₁ hS₁_mem hp₁p_S1
      rcases htr₁p with ⟨r, hr, hsub, heq⟩
      have hch := hasDevChartAff_chart_change (T := 1) hg1_c0 hgS1
        (SpecialOrthGroup (EuclideanVec (k + 2))).one_mem hr hsub
        (fun w hw => by rw [affApply_one]; exact heq w hw)
      have heq1 : gS1 = 1 := by simpa using hch.symm
      exact heq1 ▸ hgS1
    -- Step 2: along `β₁` in `cS₁` (`g = 1`)
    have hg2_S1 : HasDevChartAff dev ⟨p₁m, ((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧⟩ cS₁ 1 :=
      hasDevChartAff_const_in_chart hdev_loc hS₁_mem _ β₁ hβ₁ hg1_S1
    -- Chart change `cS₁ → c_minus` at `p₁m`: `cS₁.toFun = affApply T₁ ∘ c_minus.toFun` with `T₁.rot = R₁ * J`!
    let T₁ : AffOrth (k + 2) := ⟨reflOrth S₁.n S₁.hn * J, (2 * ⟪S₁.n, PathCompletion.proj D S₁.p⟫_ℝ) • S₁.n⟩
    have hT₁_SO : T₁.rot ∈ SpecialOrthGroup (EuclideanVec (k + 2)) := by
      change orthDet (reflOrth S₁.n S₁.hn * reflOrth n₀ hn₀) = 1
      rw [orthDet_mul, reflOrth_det_neg_one S₁.hn, reflOrth_det_neg_one hn₀]; norm_num
    have hg2_cm : HasDevChartAff dev ⟨p₁m, ((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧⟩ c_minus T₁ := by
      obtain ⟨gcm, hgcm⟩ := hdev_loc ⟨p₁m, ((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧⟩ c_minus hc_minus hp₁m
      rcases htr₁m with ⟨r, hr, hsub, heq⟩
      have hch := hasDevChartAff_chart_change (T := T₁) hgcm hg2_S1 hT₁_SO hr hsub heq
      rw [one_mul] at hch
      exact hch ▸ hgcm
    -- Step 3: along `α₂` in `c_minus` (`g = T₁`)
    have hg3_cm : HasDevChartAff dev ⟨p₂m, (((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧⟩ c_minus T₁ :=
      hasDevChartAff_const_in_chart hdev_loc hc_minus _ α₂ hα₂ hg2_cm
    -- Chart change `c_minus → cS₂` at `p₂m`: `cS₂.toFun = affApply T₂ ∘ c_minus.toFun` with `T₂.rot = R₂ * J`!
    let T₂ : AffOrth (k + 2) := ⟨reflOrth S₂.n S₂.hn * J, (2 * ⟪S₂.n, PathCompletion.proj D S₂.p⟫_ℝ) • S₂.n⟩
    have hT₂_SO : T₂.rot ∈ SpecialOrthGroup (EuclideanVec (k + 2)) := by
      change orthDet (reflOrth S₂.n S₂.hn * reflOrth n₀ hn₀) = 1
      rw [orthDet_mul, reflOrth_det_neg_one S₂.hn, reflOrth_det_neg_one hn₀]; norm_num
    have hp₂m_S2 : p₂m.1 ∈ cS₂.source := by have h := hβ₂ 1; rw [β₂.target] at h; exact h
    have hg3_S2 : HasDevChartAff dev ⟨p₂m, (((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧⟩ cS₂ (T₁ * T₂⁻¹) := by
      obtain ⟨gS2, hgS2⟩ := hdev_loc ⟨p₂m, (((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧⟩ cS₂ hS₂_mem hp₂m_S2
      rcases htr₂m with ⟨r, hr, hsub, heq⟩
      have hch := hasDevChartAff_chart_change (T := T₂) hg3_cm hgS2 hT₂_SO hr hsub heq
      have heq_g : gS2 = T₁ * T₂⁻¹ := by rw [hch, mul_inv_cancel_right]
      exact heq_g ▸ hgS2
    -- Step 4: along `β₂.symm` in `cS₂` (`g = T₁ * T₂⁻¹`)
    have hβ₂_symm : ∀ t : I, (β₂.symm t).1 ∈ cS₂.source := fun t => hβ₂ (σ t)
    have hg4_S2 : HasDevChartAff dev ⟨p₂p, ((((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧).trans ⟦β₂.symm⟧⟩ cS₂ (T₁ * T₂⁻¹) :=
      hasDevChartAff_const_in_chart hdev_loc hS₂_mem _ β₂.symm hβ₂_symm hg3_S2
    -- Chart change `cS₂ → c₀` at `p₂p`: transition is `1`, so `g = T₁ * T₂⁻¹`!
    have hg4_c0 : HasDevChartAff dev ⟨p₂p, ((((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧).trans ⟦β₂.symm⟧⟩ c₀ (T₁ * T₂⁻¹) := by
      obtain ⟨gc0, hgc0⟩ := hdev_loc ⟨p₂p, ((((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧).trans ⟦β₂.symm⟧⟩ c₀ hc₀ hp₂p
      rcases htr₂p with ⟨r, hr, hsub, heq⟩
      have hch := hasDevChartAff_chart_change (T := 1) hgc0 hg4_S2
        (SpecialOrthGroup (EuclideanVec (k + 2))).one_mem hr hsub
        (fun w hw => by rw [affApply_one]; exact heq w hw)
      rw [mul_one] at hch
      exact hch ▸ hgc0
    -- Step 5: along `α₃` in `c₀` (`g = T₁ * T₂⁻¹`)
    have hg5_c0 : HasDevChartAff dev
        ⟨x₀, (((((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧).trans ⟦β₂.symm⟧).trans ⟦α₃⟧⟩ c₀ (T₁ * T₂⁻¹) :=
      hasDevChartAff_const_in_chart hdev_loc hc₀ _ α₃ hα₃ hg4_c0
    have hdeck_eq : (⟨x₀, (((((ucBase x₀).2.trans ⟦α₁⟧).trans ⟦β₁⟧).trans ⟦α₂⟧).trans ⟦β₂.symm⟧).trans ⟦α₃⟧⟩ :
        FlatUniversalCover (MReg M) x₀) = deckAct γ₀ (ucBase x₀) := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      change (((((Path.Homotopic.Quotient.refl x₀).trans (Path.Homotopic.Quotient.mk α₁)).trans
        (Path.Homotopic.Quotient.mk β₁)).trans (Path.Homotopic.Quotient.mk α₂)).trans
        (Path.Homotopic.Quotient.mk β₂.symm)).trans (Path.Homotopic.Quotient.mk α₃) =
        (FundamentalGroup.toPath (x := x₀) γ₀⁻¹).trans (Path.Homotopic.Quotient.refl x₀)
      rw [hγ₀_path]
      have hL : (Path.Homotopic.Quotient.refl x₀).trans (Path.Homotopic.Quotient.mk α₁) =
          Path.Homotopic.Quotient.mk α₁ := Path.Homotopic.Quotient.refl_trans _
      have hR : (Path.Homotopic.Quotient.mk α_loop).trans (Path.Homotopic.Quotient.refl x₀) =
          Path.Homotopic.Quotient.mk α_loop := Path.Homotopic.Quotient.trans_refl _
      rw [hL, hR]; rfl
    rw [hdeck_eq] at hg5_c0
    have hhol_eq : hol γ₀ = T₁ * T₂⁻¹ :=
      hasDevChartAff_unique (hasDevChartAff_deckAct hSO hdeck hbase1 γ₀) hg5_c0
    refine ⟨γ₀, Subgroup.mem_top _, ?_⟩
    change (hol γ₀).rot = reflOrth n₁ hn₁_unit * reflOrth n₂ hn₂_unit
    rw [hhol_eq]
    change (reflOrth S₁.n S₁.hn * J) * (reflOrth S₂.n S₂.hn * J)⁻¹ = reflOrth n₁ hn₁_unit * reflOrth n₂ hn₂_unit
    rw [mul_inv_rev, reflOrth_inv, reflOrth_inv, mul_assoc, ← mul_assoc J J,
      double_reflOrth_mul_self, one_mul]
    congr 1 <;> (apply Subtype.ext; apply Units.ext; ext w; simp [reflOrth_apply, hS₁_n, hS₂_n])

end DoubleHolonomy

end PolyhedralBilliards

end
