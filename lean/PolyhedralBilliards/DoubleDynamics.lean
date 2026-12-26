-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeMetric
public import PolyhedralBilliards.UnitTangentFlow
public import PolyhedralBilliards.DevelopingHolonomy
public import PolyhedralBilliards.PolytopeDouble
public import PolyhedralBilliards.BilliardFlow
public import PolyhedralBilliards.ArrangementCells
public import PolyhedralBilliards.EuclideanDouble
public import PolyhedralBilliards.DoubleHolonomy

/-!
# Billiard Folding Factor `π`, Specular Flow `Φ_Q`, and Deck-Involution Characterization (Prop. 2.6(b)–(c))

For the oriented metric double `M = D(Q)` of an arbitrary bounded Euclidean polytope `Q : BoundedPolytope (k + 2) hd`
with canonical Liouville geodesic flow `(ν, Φ_M)`:
1. Unit tangent bundle chart helpers (`chartRot_eq_of_local`, `utChartEquiv_snd_change`, Borel measurability).
2. `2`-to-`1` folding map `π : UnitTangent M → BilliardPhase (k + 2)` and `MeasurePreserving π ν (billiardMeasure Q)`.
3. Countable affine transition group `G_aff`, measure-zero avoidance of grazing directions `V_graze` and
   codimension-`≥ 2` seam hits `𝒩_Q`, discrete unbounded seam-crossing enumeration, and exact projection of
   every `z ∈ ℛ_Q` to a complete `BilliardFlightChain Q (π z)`.
4. Construction of `Φ_Q : MeasurePreservingFlow (BilliardPhase (k + 2)) (billiardMeasure Q)` intertwining `Φ_M`
   via `π` (`hcomm`) and agreeing a.e. with `billiardFlowMap Q`.
5. Canonical deck-involution characterization of `π^*(E_0(Φ_Q)) ⊂ E_0(Φ_M)` (Conjunct (5) of Proposition 2.6)!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology Classical
open MeasureTheory Set Metric Filter

/-! ## Section 1: Unit Tangent Bundle Helpers & Sphere Measure Hyperplane Zero -/

section UnitTangentHelpers

variable {d : ℕ} {hd : 2 ≤ d}

/-- `chartRot M c₁ c₂ x = R` whenever `c₂.toFun = orthApply R ∘ c₁.toFun + t` locally near `x`. -/
lemma chartRot_eq_of_local (M : FlatConeMfd d hd)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx : x ∈ c₁.source ∩ c₂.source)
    {R : OrthGroup (EuclideanVec d)} (hR : R ∈ SpecialOrthGroup (EuclideanVec d))
    {r : ℝ} (hr : 0 < r) (t : EuclideanVec d)
    (hsub : Metric.ball x r ⊆ c₁.source ∩ c₂.source)
    (heq : ∀ z ∈ Metric.ball x r, c₂.toFun z = orthApply R (c₁.toFun z) + t) :
    chartRot M c₁ c₂ x = R := by
  unfold chartRot
  have hcond : c₁ ∈ M.charts ∧ c₂ ∈ M.charts ∧ x ∈ c₁.source ∩ c₂.source := ⟨hc₁, hc₂, hx⟩
  simp only [hcond, ↓reduceDIte]
  exact (flatChart_transition_unique M hc₁ hc₂ hx).unique
    (Classical.choose_spec (flatChart_transition_unique M hc₁ hc₂ hx).exists)
    ⟨hR, r, t, hr, hsub, heq⟩

/-- Velocity transformation across overlapping charts in `UnitTangent M`. -/
lemma utChartEquiv_snd_change (M : FlatConeMfd d hd)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {z : UnitTangent M} (h₁ : (utProj M z).1 ∈ c₁.source) (h₂ : (utProj M z).1 ∈ c₂.source) :
    (utChartEquiv M c₂ hc₂ ⟨z, h₂⟩).2 =
      orthSphereMap (chartRot M c₁ c₂ (utProj M z).1) (utChartEquiv M c₁ hc₁ ⟨z, h₁⟩).2 := by
  dsimp only [utChartEquiv]
  let p : UnitTangentRaw M := Quotient.out z
  have hp_pt : p.pt = utProj M z := by
    have hq : Quotient.mk (unitTangentSetoid M) p = z := Quotient.out_eq z
    change utProj M (Quotient.mk (unitTangentSetoid M) p) = utProj M z; rw [hq]
  have hmul := chartRot_mul M p.hchart hc₁ hc₂ p.hpt (hp_pt ▸ h₁) (hp_pt ▸ h₂)
  apply Subtype.ext
  change orthApply (chartRot M p.chart c₂ p.pt.1) p.vel.1 =
    orthApply (chartRot M c₁ c₂ (utProj M z).1) (orthApply (chartRot M p.chart c₁ p.pt.1) p.vel.1)
  rw [← hp_pt, ← orthApply_mul, hmul]

/-- Evaluating `utChartEquiv` on `utMk` in the same chart returns `(⟨x, hx⟩, v)`. -/
lemma utChartEquiv_utMk (M : FlatConeMfd d hd)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    (x : MReg M) (hx : x.1 ∈ c.source) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    utChartEquiv M c hc ⟨utMk M c hc x hx v, hx⟩ = (⟨x, hx⟩, v) :=
  (utChartEquiv M c hc).apply_symm_apply (⟨x, hx⟩, v)

/-- `utMk` is continuous into `UnitTangent M`. -/
lemma continuous_utMk (M : FlatConeMfd d hd)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts) :
    Continuous (fun xv : { x : MReg M // x.1 ∈ c.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
      utMk M c hc xv.1.1 xv.1.2 xv.2) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup (fun c' : { c : FlatChart M.core.Carrier M.core.Sigma d // c ∈ M.charts } =>
    TopologicalSpace.coinduced
      (fun xv : { x : MReg M // x.1 ∈ c'.1.source } × Metric.sphere (0 : EuclideanVec d) 1 =>
        utMk M c'.1 c'.2 xv.1.1 xv.1.2 xv.2) inferInstance) ⟨c, hc⟩

/-- The unit tangent open set `{ z | (utProj M z).1 ∈ c.source }` is open in `UnitTangent M`. -/
lemma isOpen_utSource (M : FlatConeMfd d hd) (c : FlatChart M.core.Carrier M.core.Sigma d) :
    IsOpen { z : UnitTangent M | (utProj M z).1 ∈ c.source } := by
  rw [isOpen_iSup_iff]
  rintro ⟨c', hc'⟩
  rw [isOpen_coinduced]
  change IsOpen { xv : { x : MReg M // x.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1 |
    xv.1.1.1 ∈ c.source }
  exact c.isOpen_source.preimage (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))

/-- Every flat chart `c.toFun` is continuous on `c.source` (by `c.localIsom`). -/
lemma flatChart_continuousOn_toFun {M : Type*} [MetricSpace M] {Sigma : Set M}
    (c : FlatChart M Sigma d) : ContinuousOn c.toFun c.source := by
  intro x hx
  obtain ⟨r, hr, hsub, hisom⟩ := c.localIsom x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hr hε)))] with y hy
  have hyr : y ∈ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _) hy
  rw [hisom y hyr x (Metric.mem_ball_self hr)]
  exact lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)

/-- For any open `W ⊆ BilliardPhase d` and chart `c ∈ M.charts`, the chart-coordinate preimage
    of `W` in `UnitTangent M` is open! -/
lemma isOpen_preimage_utChart (M : FlatConeMfd d hd)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {W : Set (BilliardPhase d)} (hW : IsOpen W) :
    IsOpen { z : UnitTangent M | ∃ hz : (utProj M z).1 ∈ c.source,
      (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ W } := by
  rw [isOpen_iSup_iff]
  rintro ⟨c', hc'⟩
  rw [isOpen_coinduced]
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨⟨x, hx'⟩, v⟩ ⟨hxc, hmem⟩
  obtain ⟨r, hr, hsub_ball, hconst⟩ := chartRot_locally_const M hc' hc ⟨hx', hxc⟩
  let R := chartRot M c' c x.1
  let f : { y : MReg M // y.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1 → BilliardPhase d :=
    fun p => (c.toFun p.1.1.1, orthSphereMap R p.2)
  let B : Set ({ y : MReg M // y.1 ∈ c'.source } × Metric.sphere (0 : EuclideanVec d) 1) :=
    { p | p.1.1.1 ∈ Metric.ball x.1 r }
  have hB_open : IsOpen B :=
    Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))
  have hf_cont : ContinuousOn f B := by
    refine ContinuousOn.prodMk ?_ ((continuous_orthSphereMap R).comp continuous_snd).continuousOn
    exact (flatChart_continuousOn_toFun c).comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
      (fun p hp => (hsub_ball hp).2)
  have hU_open : IsOpen (B ∩ f ⁻¹' W) := by
    have h1 := hf_cont.isOpen_inter_preimage hB_open hW
    exact h1
  refine ⟨B ∩ f ⁻¹' W, ?_, hU_open, ?_⟩
  · rintro ⟨⟨y, hy'⟩, w⟩ ⟨hyB, hyW⟩
    have hyc : y.1 ∈ c.source := (hsub_ball hyB).2
    refine ⟨hyc, ?_⟩
    have hch := utChartEquiv_snd_change M hc' hc (z := utMk M c' hc' y hy' w) hy' hyc
    have hmk := congrArg Prod.snd (utChartEquiv_utMk M hc' y hy' w)
    rw [hmk] at hch
    change (c.toFun y.1, (utChartEquiv M c hc ⟨utMk M c' hc' y hy' w, hyc⟩).2) ∈ W
    rw [hch, show (utProj M (utMk M c' hc' y hy' w)).1 = y.1 from rfl, hconst y.1 hyB]
    exact hyW
  · refine ⟨Metric.mem_ball_self hr, ?_⟩
    have hch := utChartEquiv_snd_change M hc' hc (z := utMk M c' hc' x hx' v) hx' hxc
    have hmk := congrArg Prod.snd (utChartEquiv_utMk M hc' x hx' v)
    rw [hmk] at hch; dsimp only at hch
    have hR : chartRot M c' c (utProj M (utMk M c' hc' x hx' v)).1 = R := rfl
    rw [hR] at hch
    change (c.toFun x.1, orthSphereMap R v) ∈ W
    rw [← show (utProj M (utMk M c' hc' x hx' v)).1 = x.1 from rfl, ← hch]
    exact hmem

/-- Great hyperspheres `{ v ∈ S^{k+1} | ⟪a, v⟫ = 0 }` (`a ≠ 0`) have `sphereProbMeasure`-measure `0`. -/
lemma sphereProbMeasure_hyperplane_zero {k : ℕ} {a : EuclideanVec (k + 2)} (ha : a ≠ 0) :
    sphereProbMeasure (k + 2) { v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 | ⟪a, v.1⟫_ℝ = 0 } = 0 := by
  have h0 := sphSurfMeasure_hyperplane_zero (k := k + 1) ha
  have htoS : (volume : Measure (EuclideanVec (k + 2))).toSphere
      { v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 | ⟪a, v.1⟫_ℝ = 0 } = 0 := by
    change (volume : Measure (EuclideanVec (k + 2))).toSphere
      { v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 | ⟪a, v.1⟫_ℝ = 0 } = 0
    unfold sphSurfMeasure at h0
    exact h0
  unfold sphereProbMeasure
  rw [smul_apply, htoS, smul_zero]

end UnitTangentHelpers

/-! ## Section 2: Discrete Unbounded Set Enumeration & Countable Involution Subgroups -/

section DiscreteEnumAndCountable

/-- Every subgroup generated by a finite set of involutions is countable. -/
lemma countable_subgroup_closure_finite {G : Type*} [Group G] {S : Set G} (hS : S.Finite) :
    (Subgroup.closure S : Set G).Countable := by
  let eval : List ({ x // x ∈ S } × Bool) → G := fun l =>
    l.foldr (fun p acc => (if p.2 then p.1.1 else p.1.1⁻¹) * acc) 1
  have heval_append : ∀ l₁ l₂ : List ({ x // x ∈ S } × Bool), eval (l₁ ++ l₂) = eval l₁ * eval l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [eval]
    | cons hd tl ih => simp only [List.cons_append, eval, List.foldr_cons]; rw [mul_assoc]; exact congrArg _ ih
  have heval_rev : ∀ l : List ({ x // x ∈ S } × Bool),
      eval (l.map fun p => (p.1, !p.2)).reverse = (eval l)⁻¹ := by
    intro l
    induction l with
    | nil => simp [eval]
    | cons hd tl ih =>
      simp only [List.map_cons, List.reverse_cons, heval_append, ih]
      change (eval tl)⁻¹ * ((if !hd.2 then hd.1.1 else hd.1.1⁻¹) * 1) =
        ((if hd.2 then hd.1.1 else hd.1.1⁻¹) * eval tl)⁻¹
      rw [mul_inv_rev, mul_one]
      cases hd.2 <;> simp
  have hgen : (Subgroup.closure S : Set G) = Set.range eval := by
    apply Set.Subset.antisymm
    · intro g hg
      refine Subgroup.closure_induction (p := fun g _ => g ∈ Set.range eval) ?_ ?_ ?_ ?_ hg
      · intro x hx; exact ⟨[(⟨x, hx⟩, true)], by simp [eval]⟩
      · exact ⟨[], by simp [eval]⟩
      · rintro _ _ _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, heval_append l₁ l₂⟩
      · rintro _ _ ⟨l, rfl⟩; exact ⟨(l.map fun p => (p.1, !p.2)).reverse, heval_rev l⟩
    · rintro _ ⟨l, rfl⟩
      induction l with
      | nil => exact Subgroup.one_mem _
      | cons hd tl ih =>
        simp only [eval, List.foldr_cons]
        cases hd.2
        · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hd.1.2)) ih
        · exact Subgroup.mul_mem _ (Subgroup.subset_closure hd.1.2) ih
  rw [hgen]
  haveI : Finite { x // x ∈ S } := hS.to_subtype
  haveI : Countable (List ({ x // x ∈ S } × Bool)) := inferInstance
  exact Set.countable_range eval

/-- Every closed, discrete (isolated-point), unbounded-above-and-below subset `T ⊂ ℝ` with `0 ∉ T`
    is the range of a strictly monotone map `τ : ℤ → ℝ` with `τ 0 < 0 < τ 1`. -/
lemma exists_strictMono_enum_of_closed_discrete_unbounded {T : Set ℝ}
    (hclosed : IsClosed T) (h0 : (0 : ℝ) ∉ T)
    (hiso : ∀ t₀ ∈ T, ∃ δ > 0, ∀ t ∈ T, |t - t₀| < δ → t = t₀)
    (hunb_above : ∀ M : ℝ, ∃ t ∈ T, M < t)
    (hunb_below : ∀ M : ℝ, ∃ t ∈ T, t < M) :
    ∃ τ : ℤ → ℝ, StrictMono τ ∧ Set.range τ = T ∧ τ 0 < 0 ∧ 0 < τ 1 ∧
      (∀ M : ℝ, ∃ k : ℤ, τ k < M) ∧ (∀ M : ℝ, ∃ k : ℤ, M < τ k) := by
  classical
  have hfin_Icc : ∀ a b : ℝ, (T ∩ Set.Icc a b).Finite := by
    intro a b
    have hcomp : IsCompact (T ∩ Set.Icc a b) := isCompact_Icc.inter_left hclosed
    have hcov : T ∩ Set.Icc a b ⊆ ⋃ t : ↑(T ∩ Set.Icc a b), Metric.ball t.1 (Classical.choose (hiso t.1 t.2.1)) :=
      fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (Classical.choose_spec (hiso t ht.1)).1⟩
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
    refine (F.finite_toSet.image Subtype.val).subset fun t ht => ?_
    obtain ⟨u, huF, htu⟩ := Set.mem_iUnion₂.mp (hF ht)
    have heq : t = u.1 := (Classical.choose_spec (hiso u.1 u.2.1)).2 t ht.1 (by simpa [Metric.mem_ball, Real.dist_eq] using htu)
    exact ⟨u, huF, heq.symm⟩
  have hnext : ∀ a : ℝ, ∃ t ∈ T, a < t ∧ ∀ s ∈ T, a < s → t ≤ s := by
    intro a
    obtain ⟨b, hbT, hab⟩ := hunb_above a
    have hfin := hfin_Icc a b
    let S : Finset ℝ := hfin.toFinset.filter (fun s => a < s)
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hbT, hab.le, le_rfl⟩, hab⟩
    let t := S.min' ⟨b, hbS⟩
    have htS : t ∈ S := Finset.min'_mem S ⟨b, hbS⟩
    have ht_mem := hfin.mem_toFinset.mp (Finset.mem_filter.mp htS).1
    refine ⟨t, ht_mem.1, (Finset.mem_filter.mp htS).2, fun s hsT has => ?_⟩
    by_cases hsb : s ≤ b
    · exact Finset.min'_le S s (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hsT, has.le, hsb⟩, has⟩)
    · exact le_trans ht_mem.2.2 (le_of_not_ge hsb)
  have hprev : ∀ a : ℝ, ∃ t ∈ T, t < a ∧ ∀ s ∈ T, s < a → s ≤ t := by
    intro a
    obtain ⟨b, hbT, hba⟩ := hunb_below a
    have hfin := hfin_Icc b a
    let S : Finset ℝ := hfin.toFinset.filter (fun s => s < a)
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hbT, le_rfl, hba.le⟩, hba⟩
    let t := S.max' ⟨b, hbS⟩
    have htS : t ∈ S := Finset.max'_mem S ⟨b, hbS⟩
    have ht_mem := hfin.mem_toFinset.mp (Finset.mem_filter.mp htS).1
    refine ⟨t, ht_mem.1, (Finset.mem_filter.mp htS).2, fun s hsT hsa => ?_⟩
    by_cases hbs : b ≤ s
    · exact Finset.le_max' S s (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hsT, hbs, hsa.le⟩, hsa⟩)
    · exact le_trans (le_of_not_ge hbs) ht_mem.2.1
  let nextPt : ℝ → ℝ := fun a => Classical.choose (hnext a)
  have hnext_spec : ∀ a, nextPt a ∈ T ∧ a < nextPt a ∧ ∀ s ∈ T, a < s → nextPt a ≤ s :=
    fun a => Classical.choose_spec (hnext a)
  let prevPt : ℝ → ℝ := fun a => Classical.choose (hprev a)
  have hprev_spec : ∀ a, prevPt a ∈ T ∧ prevPt a < a ∧ ∀ s ∈ T, s < a → s ≤ prevPt a :=
    fun a => Classical.choose_spec (hprev a)
  let τp : ℕ → ℝ := Nat.rec (nextPt 0) (fun _ x => nextPt x)
  let τn : ℕ → ℝ := Nat.rec (prevPt 0) (fun _ x => prevPt x)
  have hτp_mem : ∀ n, τp n ∈ T := fun n => by cases n with | zero => exact (hnext_spec 0).1 | succ m => exact (hnext_spec _).1
  have hτn_mem : ∀ n, τn n ∈ T := fun n => by cases n with | zero => exact (hprev_spec 0).1 | succ m => exact (hprev_spec _).1
  have hτp_sm : StrictMono τp := strictMono_nat_of_lt_succ fun n => (hnext_spec (τp n)).2.1
  have hτn_sa : StrictAnti τn := strictAnti_nat_of_succ_lt fun n => (hprev_spec (τn n)).2.1
  have hτp_pos : ∀ n, 0 < τp n := fun n => lt_of_lt_of_le (hnext_spec 0).2.1 (hτp_sm.monotone (Nat.zero_le n))
  have hτn_neg : ∀ n, τn n < 0 := fun n => lt_of_le_of_lt (hτn_sa.antitone (Nat.zero_le n)) (hprev_spec 0).2.1
  have hτp_unb : ∀ M : ℝ, ∃ n : ℕ, M < τp n := by
    intro M; by_contra h; push Not at h
    have hsub : Set.range τp ⊆ T ∩ Set.Icc 0 M := by
      rintro _ ⟨n, rfl⟩; exact ⟨hτp_mem n, (hτp_pos n).le, h n⟩
    exact Set.infinite_range_of_injective hτp_sm.injective ((hfin_Icc 0 M).subset hsub)
  have hτn_unb : ∀ M : ℝ, ∃ n : ℕ, τn n < M := by
    intro M; by_contra h; push Not at h
    have hsub : Set.range τn ⊆ T ∩ Set.Icc M 0 := by
      rintro _ ⟨n, rfl⟩; exact ⟨hτn_mem n, h n, (hτn_neg n).le⟩
    exact Set.infinite_range_of_injective hτn_sa.injective ((hfin_Icc M 0).subset hsub)
  let τ : ℤ → ℝ := fun k => if 0 < k then τp (k - 1).toNat else τn (-k).toNat
  have hτ_sm : StrictMono τ := by
    intro a b hab
    simp only [τ]
    by_cases ha : 0 < a
    · have hb : 0 < b := lt_trans ha hab
      simp only [ha, hb, ↓reduceIte]
      exact hτp_sm (by omega)
    · by_cases hb : 0 < b
      · simp only [ha, hb, ↓reduceIte]
        exact lt_trans (hτn_neg _) (hτp_pos _)
      · simp only [ha, hb, ↓reduceIte]
        exact hτn_sa (by omega)
  have hτ_range : Set.range τ = T := by
    ext t; constructor
    · rintro ⟨k, rfl⟩; simp only [τ]; split_ifs <;> [exact hτp_mem _; exact hτn_mem _]
    · intro htT
      rcases lt_or_gt_of_ne (show t ≠ 0 from fun h => h0 (h ▸ htT)) with hneg | hpos
      · obtain ⟨N, hN⟩ := hτn_unb t
        have hex : ∃ m : ℕ, τn m ≤ t := ⟨N, hN.le⟩
        let n := @Nat.find (fun m : ℕ => τn m ≤ t) (Classical.decPred _) hex
        have hn_le : τn n ≤ t := @Nat.find_spec (fun m : ℕ => τn m ≤ t) (Classical.decPred _) hex
        have ht_eq : τn n = t := by
          cases hn : n with
          | zero =>
            rw [hn] at hn_le
            exact le_antisymm hn_le ((hprev_spec 0).2.2 t htT hneg)
          | succ m =>
            rw [hn] at hn_le
            have hm_gt : t < τn m := not_le.mp (@Nat.find_min (fun m : ℕ => τn m ≤ t) (Classical.decPred _) hex m (by omega))
            exact le_antisymm hn_le ((hprev_spec (τn m)).2.2 t htT hm_gt)
        refine ⟨-(n : ℤ), ?_⟩
        simp only [τ, show ¬ (0 < -(n : ℤ)) by omega, ↓reduceIte, neg_neg, Int.toNat_natCast]
        exact ht_eq
      · obtain ⟨N, hN⟩ := hτp_unb t
        have hex : ∃ m : ℕ, t ≤ τp m := ⟨N, hN.le⟩
        let n := @Nat.find (fun m : ℕ => t ≤ τp m) (Classical.decPred _) hex
        have hn_le : t ≤ τp n := @Nat.find_spec (fun m : ℕ => t ≤ τp m) (Classical.decPred _) hex
        have ht_eq : τp n = t := by
          cases hn : n with
          | zero =>
            rw [hn] at hn_le
            exact le_antisymm ((hnext_spec 0).2.2 t htT hpos) hn_le
          | succ m =>
            rw [hn] at hn_le
            have hm_lt : τp m < t := not_le.mp (@Nat.find_min (fun m : ℕ => t ≤ τp m) (Classical.decPred _) hex m (by omega))
            exact le_antisymm ((hnext_spec (τp m)).2.2 t htT hm_lt) hn_le
        refine ⟨(n : ℤ) + 1, ?_⟩
        simp only [τ, show (0 : ℤ) < (n : ℤ) + 1 by omega, ↓reduceIte, add_sub_cancel_right, Int.toNat_natCast]
        exact ht_eq
  refine ⟨τ, hτ_sm, hτ_range, ?_, ?_, ?_, ?_⟩
  · simp [τ, hτn_neg]
  · simp [τ, hτp_pos]
  · intro M; obtain ⟨n, hn⟩ := hτn_unb M
    refine ⟨-(n : ℤ), ?_⟩
    simp only [τ, show ¬ (0 < -(n : ℤ)) by omega, ↓reduceIte, neg_neg, Int.toNat_natCast]
    exact hn
  · intro M; obtain ⟨n, hn⟩ := hτp_unb M
    exact ⟨(n : ℤ) + 1, by simpa [τ, show (0 : ℤ) < (n : ℤ) + 1 by omega] using hn⟩

end DiscreteEnumAndCountable

/-! ## Section 3: Main Dynamical Theorem (Folding Map `π`, Billiard Flow `Φ_Q`, Deck Involution) -/

section PolytopeDoubleDynamics

/-- Affine reflection element `⟨reflOrth n hn, (2 * h) • n⟩ ∈ AffOrth d`. -/
noncomputable def affRefl {d : ℕ} (n : EuclideanVec d) (hn : ‖n‖ = 1) (h : ℝ) : AffOrth d :=
  ⟨reflOrth n hn, (2 * h) • n⟩

lemma affApply_affRefl {d : ℕ} (n : EuclideanVec d) (hn : ‖n‖ = 1) (h : ℝ) (x : EuclideanVec d) :
    affApply (affRefl n hn h) x = facetReflAffine n hn h x := rfl

lemma affRefl_neg {d : ℕ} (n : EuclideanVec d) (hn : ‖n‖ = 1) (h : ℝ) :
    affRefl (-n) (by rwa [norm_neg]) (-h) = affRefl n hn h := by
  apply AffOrth.ext
  · apply Subtype.ext; apply Units.ext; ext w
    change (orthApply (reflOrth (-n) (by rwa [norm_neg])) w) _ = (orthApply (reflOrth n hn) w) _
    simp [reflOrth_apply, inner_neg_left]
  · simp [affRefl]

set_option maxHeartbeats 3000000 in
/-- **Main Dynamical Package for Proposition 2.6(b)–(c):**
    Given the Euclidean double `M = D(Q)` and its canonical Liouville geodesic flow `(ν, Φ_M)`,
    constructs `Φ_Q` and `π : UnitTangent M → BilliardPhase (k + 2)` satisfying:
    - `hπ : MeasurePreserving π ν (billiardMeasure Q)`;
    - `hcomm : ∀ t, π ∘ Φ_M.flow t =ᵐ[ν] Φ_Q.flow t ∘ π`;
    - `∀ t, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t`;
    - Canonical deck-involution characterization for `r₀ = reflOrth n₀ hn₀`! -/
theorem polytope_double_dynamics_canonical {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    (B : PolytopeDoubleData Q)
    (ν : Measure (UnitTangent B.toFlatConeMfd)) [IsProbabilityMeasure ν]
    (Φ_M : MeasurePreservingFlow (UnitTangent B.toFlatConeMfd) ν)
    (hν_chart : ∀ (c : FlatChart B.toFlatConeMfd.core.Carrier B.toFlatConeMfd.core.Sigma (k + 2))
      (hc : c ∈ B.toFlatConeMfd.charts) (A : Set (BilliardPhase (k + 2))),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj B.toFlatConeMfd z).1 ∈ c.source),
            (c.toFun (utProj B.toFlatConeMfd z).1, (utChartEquiv B.toFlatConeMfd c hc ⟨z, hz⟩).2) ∈ A } =
        (B.toFlatConeMfd.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure (k + 2))) A))
    (ℛ : Set (UnitTangent B.toFlatConeMfd)) (hℛ_meas : MeasurableSet ℛ) (hℛ_null : ν ℛᶜ = 0)
    (hℛ_inv : ∀ t : ℝ, Φ_M.flow t ⁻¹' ℛ = ℛ)
    (hℛ_line : ∀ z ∈ ℛ, ∀ t₀ : ℝ,
      ∀ (c : FlatChart B.toFlatConeMfd.core.Carrier B.toFlatConeMfd.core.Sigma (k + 2))
        (hc : c ∈ B.toFlatConeMfd.charts)
        (h₀ : (utProj B.toFlatConeMfd (Φ_M.flow t₀ z)).1 ∈ c.source),
      ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
        ∃ (ht : (utProj B.toFlatConeMfd (Φ_M.flow t z)).1 ∈ c.source),
          let v₀ := (utChartEquiv B.toFlatConeMfd c hc ⟨Φ_M.flow t₀ z, h₀⟩).2
          c.toFun (utProj B.toFlatConeMfd (Φ_M.flow t z)).1 =
            c.toFun (utProj B.toFlatConeMfd (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
          (utChartEquiv B.toFlatConeMfd c hc ⟨Φ_M.flow t z, ht⟩).2 = v₀) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ (Φ_Q : MeasurePreservingFlow (BilliardPhase (k + 2)) (billiardMeasure Q))
      (π : UnitTangent B.toFlatConeMfd → BilliardPhase (k + 2))
      (hπ : MeasurePreserving π ν (billiardMeasure Q))
      (hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[ν] Φ_Q.flow t ∘ π),
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      (∀ᵐ p ∂billiardMeasure Q, Nonempty (BilliardFlightChain Q p)) ∧
      -- on `int(Q^+)` the folding map is the chart `c₀` itself
      (∀ (z : UnitTangent B.toFlatConeMfd) (hz : (utProj B.toFlatConeMfd z).1 ∈ B.c₀.source),
        π z = (B.c₀.toFun (utProj B.toFlatConeMfd z).1,
          (utChartEquiv B.toFlatConeMfd B.c₀ B.hc₀ ⟨z, hz⟩).2)) ∧
      (∀ (e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ]
          sphereInvariantSubspace (k + 2) (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure),
        (∀ f : Φ_M.eigenspace 0,
          ∀ᵐ z ∂ν, ∀ (hz : (utProj B.toFlatConeMfd z).1 ∈ B.c₀.source),
            f.1 z = (e_M f).1 (utChartEquiv B.toFlatConeMfd B.c₀ B.hc₀ ⟨z, hz⟩).2) →
        (∀ f : Φ_M.eigenspace 0,
          (∃ g : Φ_Q.eigenspace 0,
            MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0 g = f) ↔
          ∀ᵐ v ∂(sphereProbMeasure (k + 2)),
            (e_M f).1 (orthSphereMap (reflOrth B.n₀ B.hn₀) v) = (e_M f).1 v)) := by
  letI : CompactSpace (PathCompletion (polytopeOpenDomain Q)) := B.hComp
  letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
  haveI : IsProbabilityMeasure (sphereProbMeasure (k + 2)) := isProbabilityMeasure_sphereProbMeasure (by omega)
  let M := B.toFlatConeMfd
  let c₀ : FlatChart M.core.Carrier M.core.Sigma (k + 2) := B.c₀
  let c_minus : FlatChart M.core.Carrier M.core.Sigma (k + 2) := B.c_minus
  have hc₀ : c₀ ∈ M.charts := B.hc₀
  have hc_minus : c_minus ∈ M.charts := B.hc_minus
  have hvol_univ : M.core.vol Set.univ = 2 * volume (interior Q.carrier) := B.hvol_univ
  have hν_chart' : ∀ (c : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc : c ∈ M.charts)
      (A : Set (BilliardPhase (k + 2))), MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure (k + 2))) A) := hν_chart
  let hc₀_src := B.hc₀_src
  let hc₀_tgt := B.hc₀_tgt
  let hc₀_to := B.hc₀_to
  let hc_m_src := B.hc_m_src
  let hc_m_tgt := B.hc_m_tgt
  let hc_m_to := B.hc_m_to
  let hchart_class := B.hchart_class
  let htrans_all := B.htrans_all
  let n₀ := B.n₀
  let hn₀ := B.hn₀
  let D := polytopeOpenDomain Q
  let P : BoundaryPair (PathCompletion D) := euclidBoundaryPair Q B.hBne
  let J := reflOrth n₀ hn₀
  have hJ_invol : ∀ y : EuclideanVec (k + 2), orthApply J (orthApply J y) = y := fun y => by
    change orthApply (J * J) y = y; rw [double_reflOrth_mul_self, orthApply_one]
  have hJ_sph_invol : ∀ v : Metric.sphere (0 : EuclideanVec (k + 2)) 1,
      orthSphereMap J (orthSphereMap J v) = v := fun v => Subtype.ext (hJ_invol v.1)
  -- Finite hyperplane arrangement of `Q`
  obtain ⟨m, hyp_n, hyp_h, hhyp_unit, hhyp_dist, hhyp_compat⟩ := boundedPolytope_hyperplane_arrangement Q
  let Z : Set (EuclideanVec (k + 2)) :=
    ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), { y | ⟪hyp_n i, y⟫_ℝ = hyp_h i ∧ ⟪hyp_n j, y⟫_ℝ = hyp_h j }
  -- Volume positivity & finiteness of `interior Q.carrier`
  have hQ_comp : IsCompact Q.carrier := isCompact_polytope_carrier Q
  have hV_ne0 : volume (interior Q.carrier) ≠ 0 := isOpen_interior.measure_ne_zero volume Q.nonempty_interior
  have hV_lt_top : volume (interior Q.carrier) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) hQ_comp.measure_lt_top
  -- Disjointness of `c₀.source` and `c_minus.source`
  have hdisj_src : Disjoint c₀.source c_minus.source := by
    rw [hc₀_src, hc_m_src]; exact HeronDouble.disjoint_inl_inr_compl_B P
  -- Step 1: Define folding map `π` and prove `Measurable π` & `MeasurePreserving π ν (billiardMeasure Q)`!
  obtain ⟨x_def, hx_def⟩ := Q.nonempty_interior
  let v_def : Metric.sphere (0 : EuclideanVec (k + 2)) 1 := ⟨n₀, mem_sphere_zero_iff_norm.mpr hn₀⟩
  let z_def : BilliardPhase (k + 2) := (x_def, v_def)
  let U₀ : Set (UnitTangent M) := { z | (utProj M z).1 ∈ c₀.source }
  let U_m : Set (UnitTangent M) := { z | (utProj M z).1 ∈ c_minus.source }
  have hU₀_open : IsOpen U₀ := isOpen_utSource M c₀
  have hUm_open : IsOpen U_m := isOpen_utSource M c_minus
  have hdisj_U : Disjoint U₀ U_m := Set.disjoint_left.mpr fun z h1 h2 => Set.disjoint_left.mp hdisj_src h1 h2
  let J_phase : BilliardPhase (k + 2) → BilliardPhase (k + 2) := fun p => (orthApply J p.1, orthSphereMap J p.2)
  have hJ_phase_cont : Continuous J_phase :=
    ((isometry_orthApply J).continuous.comp continuous_fst).prodMk
      ((continuous_orthSphereMap J).comp continuous_snd)
  have hJ_phase_invol : ∀ p, J_phase (J_phase p) = p := fun p => Prod.ext (hJ_invol p.1) (hJ_sph_invol p.2)
  have hJ_phase_mp : MeasurePreserving J_phase (volume.prod (sphereProbMeasure (k + 2)))
      (volume.prod (sphereProbMeasure (k + 2))) :=
    (measurePreserving_orthApply J).prod (measurePreserving_orthSphereMap J)
  let π : UnitTangent M → BilliardPhase (k + 2) := fun z =>
    if h0 : (utProj M z).1 ∈ c₀.source then
      (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, h0⟩).2)
    else if hm : (utProj M z).1 ∈ c_minus.source then
      J_phase (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hm⟩).2)
    else z_def
  have hπ_U₀ : ∀ (z : UnitTangent M) (h0 : z ∈ U₀),
      π z = (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, h0⟩).2) := fun z h0 => by
    dsimp only [π]; exact dif_pos h0
  have hπ_Um : ∀ (z : UnitTangent M) (hm : z ∈ U_m),
      π z = J_phase (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hm⟩).2) := fun z hm => by
    have hn0 : (utProj M z).1 ∉ c₀.source := fun h0 => Set.disjoint_left.mp hdisj_src h0 hm
    dsimp only [π]; rw [dif_neg hn0]; exact dif_pos hm
  have hπ_meas : Measurable π := by
    refine measurable_of_isOpen fun W hW => ?_
    have hpre : π ⁻¹' W =
        { z | ∃ h0 : (utProj M z).1 ∈ c₀.source, (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, h0⟩).2) ∈ W } ∪
        { z | ∃ hm : (utProj M z).1 ∈ c_minus.source,
            (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hm⟩).2) ∈ J_phase ⁻¹' W } ∪
        ((U₀ ∪ U_m)ᶜ ∩ if z_def ∈ W then Set.univ else ∅) := by
      ext z; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases h0 : (utProj M z).1 ∈ c₀.source
      · have hnm : (utProj M z).1 ∉ c_minus.source := Set.disjoint_left.mp hdisj_src h0
        simp [π, h0, hnm, U₀, U_m]
      · by_cases hm : (utProj M z).1 ∈ c_minus.source
        · simp [π, h0, hm, U₀, U_m]
        · simp only [π, h0, hm, ↓reduceDIte, U₀, U_m, Set.mem_ofPred_eq, not_false_eq_true, or_self,
            exists_false, false_or, true_and]
          split_ifs with hdef <;> simp [hdef]
    rw [hpre]
    refine ((isOpen_preimage_utChart M hc₀ hW).measurableSet.union
      (isOpen_preimage_utChart M hc_minus (hW.preimage hJ_phase_cont)).measurableSet).union ?_
    refine (hU₀_open.union hUm_open).isClosed_compl.measurableSet.inter ?_
    split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]
  -- Measure of `U₀`, `U_m`, and the seam `(U₀ ∪ U_m)ᶜ`!
  have hν_U₀ : ν U₀ = 2⁻¹ := by
    have heq : U₀ = { z | ∃ hz : (utProj M z).1 ∈ c₀.source,
        (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) ∈ interior Q.carrier ×ˢ Set.univ } := by
      ext z; simp only [U₀, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun h => ⟨h, hc₀_tgt ▸ c₀.mapsTo h⟩, fun ⟨h, _⟩ => h⟩
    rw [heq, hν_chart' c₀ hc₀ (interior Q.carrier ×ˢ Set.univ) (isOpen_interior.measurableSet.prod MeasurableSet.univ)
      (by rw [hc₀_tgt]), hvol_univ, Measure.prod_prod, measure_univ, mul_one,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne, mul_one]
  have hν_Um : ν U_m = 2⁻¹ := by
    have heq : U_m = { z | ∃ hz : (utProj M z).1 ∈ c_minus.source,
        (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hz⟩).2) ∈
          (orthApply J '' interior Q.carrier) ×ˢ Set.univ } := by
      ext z; simp only [U_m, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun h => ⟨h, hc_m_tgt ▸ c_minus.mapsTo h⟩, fun ⟨h, _⟩ => h⟩
    have hopenJ : IsOpen (orthApply J '' interior Q.carrier) :=
      (orthToLinearIsometryEquiv J).toHomeomorph.isOpenMap _ isOpen_interior
    have hvolJ' : volume (orthApply J '' interior Q.carrier) = volume (interior Q.carrier) := by
      have hpre := Set.preimage_image_eq (interior Q.carrier) (isometry_orthApply J).injective
      have hmp := (measurePreserving_orthApply J).measure_preimage hopenJ.measurableSet.nullMeasurableSet
      rw [hpre] at hmp; exact hmp.symm
    rw [heq, hν_chart' c_minus hc_minus _ (hopenJ.measurableSet.prod MeasurableSet.univ) (by rw [hc_m_tgt]),
      hvol_univ, Measure.prod_prod, measure_univ, mul_one, hvolJ',
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne, mul_one]
  have hν_seam : ν (U₀ ∪ U_m)ᶜ = 0 := by
    have hsum := measure_add_measure_compl (μ := ν) (hU₀_open.union hUm_open).measurableSet
    rw [measure_union hdisj_U hUm_open.measurableSet, hν_U₀, hν_Um, ENNReal.inv_two_add_inv_two, measure_univ] at hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
  -- `MeasurePreserving π ν (billiardMeasure Q)`!
  have hπ : MeasurePreserving π ν (billiardMeasure Q) := by
    refine ⟨hπ_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hπ_meas hA]
    let A₀ := A ∩ (interior Q.carrier ×ˢ Set.univ)
    have hA₀_meas : MeasurableSet A₀ := hA.inter (isOpen_interior.measurableSet.prod MeasurableSet.univ)
    have hpre_split : π ⁻¹' A =
        (π ⁻¹' A ∩ U₀) ∪ (π ⁻¹' A ∩ U_m) ∪ (π ⁻¹' A ∩ (U₀ ∪ U_m)ᶜ) := by
      ext z; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have h1_eq : π ⁻¹' A ∩ U₀ = { z | ∃ hz : (utProj M z).1 ∈ c₀.source,
        (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) ∈ A₀ } := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, U₀, Set.mem_ofPred_eq, A₀, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨hzA, hz0⟩; simp only [π, hz0, ↓reduceDIte] at hzA
        exact ⟨hz0, hzA, hc₀_tgt ▸ c₀.mapsTo hz0⟩
      · rintro ⟨hz0, hzA, _⟩; exact ⟨by simp only [π, hz0, ↓reduceDIte]; exact hzA, hz0⟩
    have h2_eq : π ⁻¹' A ∩ U_m = { z | ∃ hz : (utProj M z).1 ∈ c_minus.source,
        (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hz⟩).2) ∈ J_phase ⁻¹' A₀ } := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, U_m, Set.mem_ofPred_eq, A₀, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨hzA, hzm⟩
        have hn0 : (utProj M z).1 ∉ c₀.source := fun h0 => Set.disjoint_left.mp hdisj_src h0 hzm
        simp only [π, hn0, hzm, ↓reduceDIte] at hzA
        have hmem_J : c_minus.toFun (utProj M z).1 ∈ orthApply J '' interior Q.carrier := hc_m_tgt ▸ c_minus.mapsTo hzm
        obtain ⟨y, hy, hyJ⟩ := hmem_J
        exact ⟨hzm, hzA, by change orthApply J (c_minus.toFun (utProj M z).1) ∈ interior Q.carrier; rw [← hyJ, hJ_invol]; exact hy⟩
      · rintro ⟨hzm, hzA, _⟩
        have hn0 : (utProj M z).1 ∉ c₀.source := fun h0 => Set.disjoint_left.mp hdisj_src h0 hzm
        exact ⟨by simp only [π, hn0, hzm, ↓reduceDIte]; exact hzA, hzm⟩
    have hA₀_sub_c0 : A₀ ⊆ c₀.target ×ˢ Set.univ := by rw [hc₀_tgt]; exact Set.inter_subset_right
    have hJA₀_sub_cm : J_phase ⁻¹' A₀ ⊆ c_minus.target ×ˢ Set.univ := by
      rintro ⟨y, v⟩ ⟨_, hy, _⟩
      rw [hc_m_tgt]; exact ⟨⟨orthApply J y, hy, hJ_invol y⟩, trivial⟩
    have h3_null : ν (π ⁻¹' A ∩ (U₀ ∪ U_m)ᶜ) = 0 := measure_mono_null Set.inter_subset_right hν_seam
    rw [hpre_split, measure_union (Set.disjoint_left.mpr fun z h1 h2 => by
          rcases h1 with h0 | hm; exact h2.2 (Or.inl h0.2); exact h2.2 (Or.inr hm.2))
        ((hA.preimage hπ_meas).inter (hU₀_open.union hUm_open).isClosed_compl.measurableSet),
      measure_union (hdisj_U.mono Set.inter_subset_right Set.inter_subset_right)
        ((hA.preimage hπ_meas).inter hUm_open.measurableSet),
      h3_null, add_zero, h1_eq, h2_eq,
      hν_chart' c₀ hc₀ A₀ hA₀_meas hA₀_sub_c0,
      hν_chart' c_minus hc_minus (J_phase ⁻¹' A₀) (hA₀_meas.preimage hJ_phase_cont.measurable) hJA₀_sub_cm,
      hJ_phase_mp.measure_preimage hA₀_meas.nullMeasurableSet]
    -- Compare with `billiardMeasure Q A`!
    have hbm_eq : billiardMeasure Q A = (volume (interior Q.carrier))⁻¹ * (volume.prod (sphereProbMeasure (k + 2))) A₀ := by
      unfold billiardMeasure
      rw [Measure.prod_apply hA, Measure.prod_apply hA₀_meas, lintegral_smul_measure, smul_eq_mul]
      congr 1
      rw [← lintegral_indicator isOpen_interior.measurableSet]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ interior Q.carrier
      · simp only [Set.indicator_of_mem hx, A₀]
        congr 1; ext v; simp [hx]
      · simp only [Set.indicator_of_notMem hx, A₀]
        have hemp : Prod.mk x ⁻¹' (A ∩ (interior Q.carrier ×ˢ Set.univ)) = ∅ := by ext v; simp [hx]
        rw [hemp, measure_empty]
    rw [hbm_eq, hvol_univ, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← two_mul, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  -- Step 2: Seam-chart hyperplane matching & countable affine transition group `G_aff`!
  have hseam_hyp : ∀ (S : PolytopeSeamData Q P M.core.Sigma),
      (∃ i₀ : Fin m, { y | ⟪S.n, y - PathCompletion.proj D S.p⟫_ℝ = 0 } = { y | ⟪hyp_n i₀, y⟫_ℝ = hyp_h i₀ } ∧
        affRefl S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ = affRefl (hyp_n i₀) (hhyp_unit i₀) (hyp_h i₀) ∧
        (S.n = hyp_n i₀ ∨ S.n = -hyp_n i₀)) ∧
      (∀ z ∈ Metric.ball (PathCompletion.proj D S.p) S.r,
        ⟪S.n, z - PathCompletion.proj D S.p⟫_ℝ = 0 → z ∉ Z →
        IsAmbientFacetPoint Q z S.n ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) := by
    intro S
    have hinside : ∀ y ∈ Metric.ball (PathCompletion.proj D S.p) (2 * (S.r / 2)),
        ⟪S.n, y - PathCompletion.proj D S.p⟫_ℝ < 0 → y ∈ interior Q.carrier := fun y hy hlt => by
      have hy' : y ∈ Metric.ball (PathCompletion.proj D S.p) S.r := by simpa [show 2 * (S.r / 2) = S.r by ring] using hy
      obtain ⟨x, rfl, _, _⟩ := S.hin_half_inl y hy' hlt; exact x.mem
    have hbdry : ∀ y ∈ Metric.ball (PathCompletion.proj D S.p) (2 * (S.r / 2)),
        ⟪S.n, y - PathCompletion.proj D S.p⟫_ℝ = 0 → y ∈ frontier Q.carrier := fun y hy h0 => by
      have hy' : y ∈ Metric.ball (PathCompletion.proj D S.p) S.r := by simpa [show 2 * (S.r / 2) = S.r by ring] using hy
      obtain ⟨q, hqB, rfl, _, _⟩ := S.hin_half_bdry y hy' h0
      rw [← frontier_interior_polytope Q]; exact PathCompletion.proj_mem_frontier_of_mem_bdry D hqB
    obtain ⟨⟨i₀, hi₀⟩, _, hfacet⟩ := local_hemisphere_hyperplane_and_facet Q hyp_n hyp_h hhyp_unit hhyp_dist hhyp_compat
      S.hn (half_pos S.hr) hinside hbdry
    set h_S := ⟪S.n, PathCompletion.proj D S.p⟫_ℝ
    have hH_eq : { y | ⟪S.n, y⟫_ℝ = h_S } = { y | ⟪hyp_n i₀, y⟫_ℝ = hyp_h i₀ } := by
      rw [← hi₀]; ext y; simp only [Set.mem_ofPred_eq, inner_sub_right, sub_eq_zero, h_S]
    -- Equal unit-normal hyperplanes satisfy `(S.n, h_S) = ± (hyp_n i₀, hyp_h i₀)`!
    have hpm : (S.n = hyp_n i₀ ∧ h_S = hyp_h i₀) ∨ (S.n = -hyp_n i₀ ∧ h_S = -hyp_h i₀) := by
      have hSn1 : ⟪S.n, S.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, S.hn]; norm_num
      have hmem1 : h_S • S.n ∈ { y | ⟪S.n, y⟫_ℝ = h_S } := by
        simp [inner_smul_right, S.hn]
      have hmem2 : h_S • S.n ∈ { y | ⟪hyp_n i₀, y⟫_ℝ = hyp_h i₀ } := hH_eq ▸ hmem1
      have hdir : ∀ w, ⟪S.n, w⟫_ℝ = 0 → ⟪hyp_n i₀, w⟫_ℝ = 0 := fun w hw => by
        have h1 : h_S • S.n + w ∈ { y | ⟪S.n, y⟫_ℝ = h_S } := by
          simp only [Set.mem_ofPred_eq, inner_add_right, hw, add_zero]; exact hmem1
        have h2 : h_S • S.n + w ∈ { y | ⟪hyp_n i₀, y⟫_ℝ = hyp_h i₀ } := hH_eq ▸ h1
        change ⟪hyp_n i₀, h_S • S.n + w⟫_ℝ = hyp_h i₀ at h2
        rw [inner_add_right] at h2; change ⟪hyp_n i₀, h_S • S.n⟫_ℝ = hyp_h i₀ at hmem2; linarith
      set c := ⟪S.n, hyp_n i₀⟫_ℝ
      let w := hyp_n i₀ - c • S.n
      have hw1 : ⟪S.n, w⟫_ℝ = 0 := by simp [w, inner_sub_right, inner_smul_right, S.hn, c]
      have hw2 : ⟪hyp_n i₀, w⟫_ℝ = 0 := hdir w hw1
      have hww : ⟪w, w⟫_ℝ = 0 := by
        have h1 : ⟪w, w⟫_ℝ = ⟪hyp_n i₀, w⟫_ℝ - c * ⟪S.n, w⟫_ℝ := by
          simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        rw [h1, hw1, hw2]; ring
      have hni_eq : hyp_n i₀ = c • S.n := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
      have hc_abs : |c| = 1 := by
        have := congrArg norm hni_eq
        rw [hhyp_unit i₀, norm_smul, Real.norm_eq_abs, S.hn, mul_one] at this; exact this.symm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with hc1 | hcm1
      · left; have hn : S.n = hyp_n i₀ := by rw [hni_eq, hc1, one_smul]
        refine ⟨hn, ?_⟩
        change ⟪hyp_n i₀, h_S • S.n⟫_ℝ = hyp_h i₀ at hmem2
        rw [← hn, inner_smul_right, hSn1, mul_one] at hmem2; exact hmem2
      · right; have hn : S.n = -hyp_n i₀ := by rw [hni_eq, hcm1, neg_one_smul, neg_neg]
        refine ⟨hn, ?_⟩
        change ⟪hyp_n i₀, h_S • S.n⟫_ℝ = hyp_h i₀ at hmem2
        rw [hni_eq, hcm1, neg_one_smul, inner_neg_left, inner_smul_right, hSn1, mul_one] at hmem2; linarith
    refine ⟨⟨i₀, hi₀, ?_, hpm.imp And.left And.left⟩, fun z hz h0 hzZ =>
      hfacet z (by simpa [show 2 * (S.r / 2) = S.r by ring] using hz) h0 hzZ⟩
    rcases hpm with ⟨hn, hh⟩ | ⟨hn, hh⟩
    · apply AffOrth.ext
      · apply Subtype.ext; apply Units.ext; ext w
        change (orthApply (reflOrth S.n S.hn) w) _ = (orthApply (reflOrth (hyp_n i₀) (hhyp_unit i₀)) w) _
        simp [reflOrth_apply, hn]
      · simp [affRefl, hn, hh]
    · rw [← affRefl_neg (hyp_n i₀) (hhyp_unit i₀) (hyp_h i₀)]
      apply AffOrth.ext
      · apply Subtype.ext; apply Units.ext; ext w
        change (orthApply (reflOrth S.n S.hn) w) _ = (orthApply (reflOrth (-hyp_n i₀) (by rw [norm_neg]; exact hhyp_unit i₀)) w) _
        simp [reflOrth_apply, hn]
      · simp [affRefl, hn, hh]
  -- Countable affine transition group `G_aff`!
  let affJ : AffOrth (k + 2) := ⟨J, 0⟩
  let genSet : Set (AffOrth (k + 2)) :=
    {affJ} ∪ Set.range (fun i : Fin m => affRefl (hyp_n i) (hhyp_unit i) (hyp_h i))
  let G_aff : Subgroup (AffOrth (k + 2)) := Subgroup.closure genSet
  have hG_aff_count : (G_aff : Set (AffOrth (k + 2))).Countable :=
    countable_subgroup_closure_finite ((Set.finite_singleton affJ).union (Set.finite_range _))
  haveI : Countable G_aff := hG_aff_count.to_subtype
  have haffJ_mem : affJ ∈ G_aff := Subgroup.subset_closure (Or.inl rfl)
  -- Every chart transition in `M.charts` lies in `G_aff`!
  have htrans_Gaff : ∀ c₁ ∈ M.charts, ∀ c₂ ∈ M.charts, ∀ x ∈ c₁.source ∩ c₂.source,
      ∃ (r : ℝ) (T : AffOrth (k + 2)), 0 < r ∧ T ∈ G_aff ∧ T.rot ∈ SpecialOrthGroup (EuclideanVec (k + 2)) ∧
        Metric.ball x r ⊆ c₁.source ∩ c₂.source ∧
        ∀ w ∈ Metric.ball x r, c₂.toFun w = affApply T (c₁.toFun w) := by
    intro c₁ hc₁ c₂ hc₂ x ⟨hx1, hx2⟩
    -- Compute the local transition from `c₁` to `c₂` via `htrans_all` and compare with `c₀` / `c_minus` / `S`!
    obtain ⟨r, R, t, hr, hRΓ, hsub, heq⟩ := htrans_all c₁ hc₁ c₂ hc₂ x ⟨hx1, hx2⟩
    refine ⟨r, ⟨R, t⟩, hr, ?_, hRΓ.2, hsub, heq⟩
    -- Show `⟨R, t⟩ ∈ G_aff` by checking the 3 cases for `x` (or evaluating on an open ball in `c₀.source` or `c_minus.source`!)
    -- Notice EVERY nonempty open ball `Metric.ball x r` intersects `c₀.source` (if `x ∈ c₀.source` or `x ∈ seam`) OR `c_minus.source`!
    have hT_eq : ∀ (g : AffOrth (k + 2)), (∃ y ∈ Metric.ball x r, ∃ δ > 0,
        Metric.ball y δ ⊆ Metric.ball x r ∧ ∀ w ∈ Metric.ball y δ, c₂.toFun w = affApply g (c₁.toFun w)) →
        (⟨R, t⟩ : AffOrth (k + 2)) = g := by
      rintro g ⟨y, hy, δ, hδ, hδ_sub, hgeq⟩
      have hy1 : y ∈ c₁.source := (hsub hy).1
      obtain ⟨r₁, hr₁, hsub₁, hisom₁⟩ := c₁.localIsom y hy1
      have hcontAt : ContinuousAt c₁.invFun (c₁.toFun y) :=
        (c₁.continuousOn_invFun (c₁.toFun y) (c₁.mapsTo hy1)).continuousAt (c₁.isOpen_target.mem_nhds (c₁.mapsTo hy1))
      have hpre : c₁.invFun ⁻¹' Metric.ball y δ ∈ 𝓝 (c₁.toFun y) :=
        hcontAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [c₁.left_inv y hy1]; exact Metric.mem_ball_self hδ))
      obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (c₁.isOpen_target.mem_nhds (c₁.mapsTo hy1)) hpre)
      refine affApply_eq_of_eqOn_ball (y₀ := c₁.toFun y) hη fun v hv => ?_
      have hw_ball : c₁.invFun v ∈ Metric.ball y δ := (hη_sub hv).2
      have h1 := heq (c₁.invFun v) (hδ_sub hw_ball)
      have h2 := hgeq (c₁.invFun v) hw_ball
      rw [c₁.right_inv v (hη_sub hv).1] at h1 h2
      exact h1.symm.trans h2
    -- Helper: on any open subset of `c₀.source`, every chart `c` is `c₀` or `S.chart` with `c.toFun = c₀.toFun`!
    have hto_on_c0 : ∀ c ∈ M.charts, ∀ w ∈ c.source ∩ c₀.source, c.toFun w = c₀.toFun w := by
      intro c hc w ⟨hwc, hw0⟩
      rcases hchart_class c hc with rfl | rfl | ⟨S, hS⟩
      · rfl
      · exfalso; exact Set.disjoint_left.mp hdisj_src hw0 hwc
      · rw [hS] at hwc ⊢
        obtain ⟨u, hu, rfl⟩ := hc₀_src ▸ hw0
        obtain ⟨xp, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hu
        rw [S.htoFun_inl xp hwc, hc₀_to xp]
    have hto_on_cm : ∀ c ∈ M.charts, ∀ y ∈ c.source ∩ c_minus.source,
        ∃ g ∈ G_aff, ∀ w ∈ c.source ∩ c_minus.source, c.toFun w = affApply g (c_minus.toFun w) := by
      intro c hc y ⟨hyc, hym⟩
      rcases hchart_class c hc with rfl | rfl | ⟨S, hS⟩
      · exfalso; exact Set.disjoint_left.mp hdisj_src hyc hym
      · exact ⟨1, G_aff.one_mem, fun w _ => (affApply_one _).symm⟩
      · obtain ⟨⟨i₀, _, haff_eq, _⟩, _⟩ := hseam_hyp S
        refine ⟨affRefl S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ * affJ, ?_, fun w ⟨hwc, hwm⟩ => ?_⟩
        · rw [haff_eq]; exact G_aff.mul_mem (Subgroup.subset_closure (Or.inr ⟨i₀, rfl⟩)) haffJ_mem
        · rw [hS] at hwc ⊢
          obtain ⟨u, hu, rfl⟩ := hc_m_src ▸ hwm
          obtain ⟨xp, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hu
          rw [S.htoFun_inr xp hwc, hc_m_to xp]
          change facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ xp.val =
            affApply (affRefl S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ * affJ) (orthApply J xp.val)
          rw [affApply_mul]
          have hJ_app : affApply affJ (orthApply J xp.val) = xp.val := by
            simp only [affJ, affApply, add_zero, hJ_invol]
          rw [hJ_app, affApply_affRefl]
    by_cases hx0 : x ∈ c₀.source
    · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter c₀.isOpen_source) x ⟨Metric.mem_ball_self hr, hx0⟩
      have heq1 : (⟨R, t⟩ : AffOrth (k + 2)) = 1 := hT_eq 1 ⟨x, Metric.mem_ball_self hr, δ, hδ,
        fun w hw => (hδ_sub hw).1, fun w hw => by
          rw [affApply_one, hto_on_c0 c₁ hc₁ w ⟨(hsub (hδ_sub hw).1).1, (hδ_sub hw).2⟩,
            hto_on_c0 c₂ hc₂ w ⟨(hsub (hδ_sub hw).1).2, (hδ_sub hw).2⟩]⟩
      rw [heq1]; exact G_aff.one_mem
    · by_cases hxm : x ∈ c_minus.source
      · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter c_minus.isOpen_source) x ⟨Metric.mem_ball_self hr, hxm⟩
        obtain ⟨g₁, hg₁, hge₁⟩ := hto_on_cm c₁ hc₁ x ⟨hx1, hxm⟩
        obtain ⟨g₂, hg₂, hge₂⟩ := hto_on_cm c₂ hc₂ x ⟨hx2, hxm⟩
        have heq12 : (⟨R, t⟩ : AffOrth (k + 2)) = g₂ * g₁⁻¹ := hT_eq (g₂ * g₁⁻¹) ⟨x, Metric.mem_ball_self hr, δ, hδ,
          fun w hw => (hδ_sub hw).1, fun w hw => by
            rw [hge₁ w ⟨(hsub (hδ_sub hw).1).1, (hδ_sub hw).2⟩,
              hge₂ w ⟨(hsub (hδ_sub hw).1).2, (hδ_sub hw).2⟩,
              ← affApply_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
        rw [heq12]; exact G_aff.mul_mem hg₂ (G_aff.inv_mem hg₁)
      · -- `x` is on the seam! Then `c₁` is a seam chart `S₁.chart`, so `Metric.ball x r` contains a point `y ∈ c₀.source`!
        have hc₁_seam : ∃ (S₁ : PolytopeSeamData Q P M.core.Sigma), c₁ = S₁.chart := by
          rcases hchart_class c₁ hc₁ with rfl | rfl | h
          · exact absurd hx1 hx0
          · exact absurd hx1 hxm
          · exact h
        obtain ⟨S₁, hS₁⟩ := hc₁_seam
        have hex_y : ∃ y ∈ Metric.ball x r, y ∈ c₀.source := by
          rw [hS₁] at hx1 hsub
          have hx_tgt : S₁.chart.toFun x ∈ Metric.ball (PathCompletion.proj D S₁.p) S₁.r :=
            S₁.htarget ▸ S₁.chart.mapsTo hx1
          have hx_bdry : ∃ q ∈ P.B, x = HeronDouble.inl q := by
            refine Quotient.inductionOn x (fun ⟨q, b⟩ hx0 hxm => ?_) hx0 hxm
            by_cases hqB : q ∈ P.B
            · exact ⟨q, hqB, by cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem hqB).symm⟩
            · cases b
              · exact absurd (by rw [hc₀_src]; exact ⟨q, hqB, rfl⟩) hx0
              · exact absurd (by rw [hc_m_src]; exact ⟨q, hqB, rfl⟩) hxm
          obtain ⟨q, hqB, rfl⟩ := hx_bdry
          have hq_to := S₁.htoFun_bdry q hqB hx1
          set ε := min (r / 2) ((S₁.r - dist (PathCompletion.proj D q) (PathCompletion.proj D S₁.p)) / 2)
          have hε : 0 < ε := lt_min (half_pos hr) (half_pos (sub_pos.mpr (by rw [hq_to.1] at hx_tgt; exact Metric.mem_ball.mp hx_tgt)))
          let yv := PathCompletion.proj D q - ε • S₁.n
          have hyv_ball : yv ∈ Metric.ball (PathCompletion.proj D S₁.p) S₁.r := by
            rw [Metric.mem_ball]
            have h1 : dist yv (PathCompletion.proj D q) = ε := by
              rw [dist_eq_norm]; have : yv - PathCompletion.proj D q = -(ε • S₁.n) := by simp [yv]
              rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le, S₁.hn, mul_one]
            linarith [dist_triangle yv (PathCompletion.proj D q) (PathCompletion.proj D S₁.p),
              min_le_right (r / 2) ((S₁.r - dist (PathCompletion.proj D q) (PathCompletion.proj D S₁.p)) / 2)]
          have hyv_neg : ⟪S₁.n, yv - PathCompletion.proj D S₁.p⟫_ℝ < 0 := by
            have h1 : yv - PathCompletion.proj D S₁.p = (PathCompletion.proj D q - PathCompletion.proj D S₁.p) - ε • S₁.n := by
              simp only [yv]; abel
            rw [h1, inner_sub_right, hq_to.2, inner_smul_right, real_inner_self_eq_norm_sq, S₁.hn]; linarith
          obtain ⟨xp, hxp_val, hxp_src, _⟩ := S₁.hin_half_inl yv hyv_ball hyv_neg
          refine ⟨HeronDouble.inl (PathCompletion.ofPt xp), ?_, by rw [hc₀_src]; exact ⟨PathCompletion.ofPt xp, fun h => h ⟨xp, rfl⟩, rfl⟩⟩
          change dist (HeronDouble.inl (PathCompletion.ofPt xp) : HeronDouble P) (HeronDouble.inl q) < r
          rw [← S₁.hisom ⟨_, S₁.hsource ▸ hxp_src⟩ ⟨_, S₁.hsource ▸ hx1⟩,
            S₁.htoFun_inl xp hxp_src, hq_to.1, hxp_val]
          have h1 : dist yv (PathCompletion.proj D q) = ε := by
            rw [dist_eq_norm]; have : yv - PathCompletion.proj D q = -(ε • S₁.n) := by simp [yv]
            rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le, S₁.hn, mul_one]
          rw [h1]; linarith [min_le_left (r / 2) ((S₁.r - dist (PathCompletion.proj D q) (PathCompletion.proj D S₁.p)) / 2)]
        obtain ⟨y, hy_ball, hy0⟩ := hex_y
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter c₀.isOpen_source) y ⟨hy_ball, hy0⟩
        have heq1 : (⟨R, t⟩ : AffOrth (k + 2)) = 1 := hT_eq 1 ⟨y, hy_ball, δ, hδ,
          fun w hw => (hδ_sub hw).1, fun w hw => by
            rw [affApply_one, hto_on_c0 c₁ hc₁ w ⟨(hsub (hδ_sub hw).1).1, (hδ_sub hw).2⟩,
              hto_on_c0 c₂ hc₂ w ⟨(hsub (hδ_sub hw).1).2, (hδ_sub hw).2⟩]⟩
        rw [heq1]; exact G_aff.one_mem
  -- Step 3: Global affine transport along ANY regular geodesic `z ∈ ℛ`!
  have hgeod_Gaff : ∀ z ∈ ℛ, ∀ (c_init : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc_init : c_init ∈ M.charts)
      (h_init : (utProj M z).1 ∈ c_init.source) (t₀ : ℝ)
      (c : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc : c ∈ M.charts)
      (h₀ : (utProj M (Φ_M.flow t₀ z)).1 ∈ c.source),
      ∃ g ∈ G_aff,
        let y_i := c_init.toFun (utProj M z).1
        let v_i := (utChartEquiv M c_init hc_init ⟨z, h_init⟩).2
        c.toFun (utProj M (Φ_M.flow t₀ z)).1 = affApply g (y_i + t₀ • v_i.1) ∧
        (utChartEquiv M c hc ⟨Φ_M.flow t₀ z, h₀⟩).2.1 = orthApply g.rot v_i.1 := by
    intro z hz c_init hc_init h_init t₀ c hc h₀
    set y_i := c_init.toFun (utProj M z).1
    set v_i := (utChartEquiv M c_init hc_init ⟨z, h_init⟩).2
    let P_t : ℝ → Prop := fun t => ∃ (c' : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc' : c' ∈ M.charts)
      (ht : (utProj M (Φ_M.flow t z)).1 ∈ c'.source),
      ∃ g ∈ G_aff, c'.toFun (utProj M (Φ_M.flow t z)).1 = affApply g (y_i + t • v_i.1) ∧
        (utChartEquiv M c' hc' ⟨Φ_M.flow t z, ht⟩).2.1 = orthApply g.rot v_i.1
    have hP_chart : ∀ t (c' : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc' : c' ∈ M.charts)
        (ht : (utProj M (Φ_M.flow t z)).1 ∈ c'.source),
        P_t t ↔ ∃ g ∈ G_aff, c'.toFun (utProj M (Φ_M.flow t z)).1 = affApply g (y_i + t • v_i.1) ∧
          (utChartEquiv M c' hc' ⟨Φ_M.flow t z, ht⟩).2.1 = orthApply g.rot v_i.1 := by
      intro t c' hc' ht
      constructor
      · rintro ⟨c'', hc'', ht'', g, hg, hy, hv⟩
        obtain ⟨r, T, hr, hT, hT_SO, hsub, heq⟩ := htrans_Gaff c'' hc'' c' hc' (utProj M (Φ_M.flow t z)).1 ⟨ht'', ht⟩
        refine ⟨T * g, G_aff.mul_mem hT hg, ?_, ?_⟩
        · rw [heq _ (Metric.mem_ball_self hr), hy, affApply_mul]
        · have hrot := chartRot_eq_of_local M hc'' hc' ⟨ht'', ht⟩ hT_SO hr T.trans hsub heq
          have hch := congrArg Subtype.val (utChartEquiv_snd_change M hc'' hc' ht'' ht)
          rw [hch, hrot]; change orthApply T.rot _ = _; rw [hv, ← orthApply_mul]; rfl
      · rintro ⟨g, hg, hy, hv⟩; exact ⟨c', hc', ht, g, hg, hy, hv⟩
    have hP_clopen : IsClopen { t : ℝ | P_t t } := by
      have hloc : ∀ t : ℝ, ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → (P_t s ↔ P_t t) := by
        intro t
        obtain ⟨c', hc', ht⟩ := M.oriented_atlas.1 (utProj M (Φ_M.flow t z)).1 (utProj M (Φ_M.flow t z)).2
        obtain ⟨δ, hδ, hline⟩ := hℛ_line z hz t c' hc' ht
        refine ⟨δ, hδ, fun s hs => ?_⟩
        obtain ⟨hs_src, hy_s, hv_s⟩ := hline s hs
        rw [hP_chart s c' hc' hs_src, hP_chart t c' hc' ht]
        constructor
        · rintro ⟨g, hg, hys, hvs⟩
          refine ⟨g, hg, ?_, by rw [← hv_s]; exact hvs⟩
          have hsub_y : c'.toFun (utProj M (Φ_M.flow t z)).1 =
              c'.toFun (utProj M (Φ_M.flow s z)).1 - (s - t) • (utChartEquiv M c' hc' ⟨Φ_M.flow t z, ht⟩).2.1 := by
            rw [hy_s]; abel
          rw [hsub_y, hys, ← hv_s, hvs]
          simp only [affApply, orthApply_map_add, orthApply_map_smul]
          module
        · rintro ⟨g, hg, hyt, hvt⟩
          refine ⟨g, hg, ?_, by rw [hv_s]; exact hvt⟩
          rw [hy_s, hyt, hvt]
          simp only [affApply, orthApply_map_add, orthApply_map_smul]
          module
      have hopen : IsOpen { t : ℝ | P_t t } := by
        rw [Metric.isOpen_iff]; intro t ht; obtain ⟨δ, hδ, hiff⟩ := hloc t
        exact ⟨δ, hδ, fun s hs => (hiff s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).mpr ht⟩
      have hopen_c : IsOpen { t : ℝ | P_t t }ᶜ := by
        rw [Metric.isOpen_iff]; intro t ht; obtain ⟨δ, hδ, hiff⟩ := hloc t
        exact ⟨δ, hδ, fun s hs hPs => ht ((hiff s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).mp hPs)⟩
      exact ⟨isOpen_compl_iff.mp hopen_c, hopen⟩
    have h0_mem : (0 : ℝ) ∈ { t : ℝ | P_t t } := by
      refine ⟨c_init, hc_init, by simpa [Φ_M.flow_zero] using h_init, 1, G_aff.one_mem, ?_, ?_⟩
      · simp [Φ_M.flow_zero, affApply_one, y_i]
      · simp only [Φ_M.flow_zero, orthApply_one, v_i]
        change (utChartEquiv M c_init hc_init ⟨z, _⟩).2.1 = (utChartEquiv M c_init hc_init ⟨z, h_init⟩).2.1; rfl
    have huniv : { t : ℝ | P_t t } = Set.univ := by
      rcases isClopen_iff.mp hP_clopen with hemp | huniv
      · exfalso; rw [hemp] at h0_mem; exact h0_mem
      · exact huniv
    have ht₀_mem : P_t t₀ := by change t₀ ∈ { t : ℝ | P_t t }; rw [huniv]; trivial
    exact (hP_chart t₀ c hc h₀).mp ht₀_mem
  -- Step 4: Grazing bad set `V_graze` and codim-≥ 2 seam-hit bad set `𝒩_Q` have measure `0`!
  let V_graze : Set (Metric.sphere (0 : EuclideanVec (k + 2)) 1) :=
    ⋃ g : G_aff, ⋃ i : Fin m, { v | ⟪hyp_n i, orthApply g.1.rot v.1⟫_ℝ = 0 }
  have hV_graze_meas : MeasurableSet V_graze :=
    MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun i =>
      (isClosed_eq ((innerSL ℝ (hyp_n i)).continuous.comp ((isometry_orthApply g.1.rot).continuous.comp continuous_subtypeVal))
        continuous_const).measurableSet
  have hV_graze_null : sphereProbMeasure (k + 2) V_graze = 0 := by
    refine measure_iUnion_null fun g => measure_iUnion_null fun i => ?_
    have heq : { v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 | ⟪hyp_n i, orthApply g.1.rot v.1⟫_ℝ = 0 } =
        { v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 | ⟪orthApply g.1.rot⁻¹ (hyp_n i), v.1⟫_ℝ = 0 } := by
      ext v; simp only [Set.mem_ofPred_eq]
      rw [← orthApply_inner g.1.rot (orthApply g.1.rot⁻¹ (hyp_n i)) v.1, orthApply_apply_inv]
    rw [heq]
    refine sphereProbMeasure_hyperplane_zero fun h0 => ?_
    have h1 := orthApply_norm g.1.rot⁻¹ (hyp_n i)
    rw [h0, norm_zero, hhyp_unit i] at h1; norm_num at h1
  let 𝒩_Q : Set (BilliardPhase (k + 2)) :=
    ⋃ g : G_aff, ⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), ⋃ n : ℕ,
      { p : BilliardPhase (k + 2) | ∃ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
        ⟪hyp_n i, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h i ∧
        ⟪hyp_n j, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h j }
  have hK_closed : ∀ (g : G_aff) (i j : Fin m) (n : ℕ),
      IsClosed { p : BilliardPhase (k + 2) | ∃ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
        ⟪hyp_n i, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h i ∧
        ⟪hyp_n j, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h j } := by
    intro g i j n
    let F : Set (BilliardPhase (k + 2) × Set.Icc (-(n : ℝ)) (n : ℝ)) :=
      { pt | ⟪hyp_n i, affApply g.1 (pt.1.1 + pt.2.1 • pt.1.2.1)⟫_ℝ = hyp_h i ∧
             ⟪hyp_n j, affApply g.1 (pt.1.1 + pt.2.1 • pt.1.2.1)⟫_ℝ = hyp_h j }
    have hF_closed : IsClosed F := by
      have hmap_cont : Continuous (fun pt : BilliardPhase (k + 2) × Set.Icc (-(n : ℝ)) (n : ℝ) =>
          affApply g.1 (pt.1.1 + pt.2.1 • pt.1.2.1)) :=
        (affApply_isometry g.1).continuous.comp
          ((continuous_fst.comp continuous_fst).add
            ((continuous_subtypeVal.comp continuous_snd).smul
              (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))))
      exact (isClosed_eq ((innerSL ℝ (hyp_n i)).continuous.comp hmap_cont) continuous_const).inter
        (isClosed_eq ((innerSL ℝ (hyp_n j)).continuous.comp hmap_cont) continuous_const)
    have him : Prod.fst '' F = { p : BilliardPhase (k + 2) | ∃ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
        ⟪hyp_n i, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h i ∧
        ⟪hyp_n j, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h j } := by
      ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, F]
      constructor
      · rintro ⟨⟨p', ⟨t, ht⟩⟩, h, hp_eq⟩; dsimp only at hp_eq; subst hp_eq; exact ⟨t, ht, h⟩
      · rintro ⟨t, ht, h⟩; exact ⟨⟨p, ⟨t, ht⟩⟩, h, rfl⟩
    rw [← him]
    haveI : CompactSpace (Set.Icc (-(n : ℝ)) (n : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isClosedMap_fst_of_compactSpace F hF_closed
  have h𝒩_Q_meas : MeasurableSet 𝒩_Q :=
    MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun n => (hK_closed g i j n).measurableSet
  have h𝒩_Q_null : billiardMeasure Q 𝒩_Q = 0 := by
    refine measure_iUnion_null fun g => measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => measure_iUnion_null fun n => ?_
    let K := { p : BilliardPhase (k + 2) | ∃ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ⟪hyp_n i, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h i ∧
      ⟪hyp_n j, affApply g.1 (p.1 + t • p.2.1)⟫_ℝ = hyp_h j }
    have hK_meas : MeasurableSet K := (hK_closed g i j n).measurableSet
    -- Apply Fubini (`Measure.prod_apply_symm`): each `v`-section has Lebesgue `volume = 0`!
    unfold billiardMeasure
    rw [Measure.prod_apply_symm hK_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hK_meas) |>.mpr (Filter.Eventually.of_forall fun v => ?_)
    have hsec_null : volume { x : EuclideanVec (k + 2) | (x, v) ∈ K } = 0 := by
      by_cases hemp : { y : EuclideanVec (k + 2) | ⟪hyp_n i, y⟫_ℝ = hyp_h i ∧ ⟪hyp_n j, y⟫_ℝ = hyp_h j } = ∅
      · have h0 : { x : EuclideanVec (k + 2) | (x, v) ∈ K } = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨t, _, h1, h2⟩
          have : affApply g.1 (x + t • v.1) ∈ { y | ⟪hyp_n i, y⟫_ℝ = hyp_h i ∧ ⟪hyp_n j, y⟫_ℝ = hyp_h j } := ⟨h1, h2⟩
          rw [hemp] at this; exact this
        rw [h0, measure_empty]
      · obtain ⟨y₀, hy₀i, hy₀j⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        -- Since `H_i ≠ H_j` and `y₀ ∈ H_i ∩ H_j`, `hyp_n i` and `hyp_n j` are linearly independent!
        have hli : hyp_n i ≠ hyp_n j ∧ hyp_n i ≠ -hyp_n j := by
          constructor
          · intro heq; apply hhyp_dist i j hij; ext y; simp only [Set.mem_ofPred_eq, heq]
            have hh : hyp_h i = hyp_h j := by rw [← hy₀i, ← hy₀j, heq]
            rw [hh]
          · intro heq; apply hhyp_dist i j hij; ext y; simp only [Set.mem_ofPred_eq, heq, inner_neg_left]
            have hh : hyp_h i = -hyp_h j := by rw [← hy₀i, ← hy₀j, heq, inner_neg_left]
            rw [hh]; constructor <;> (intro h; linarith)
        let W : Submodule ℝ (EuclideanVec (k + 2)) := (ℝ ∙ hyp_n i)ᗮ ⊓ (ℝ ∙ hyp_n j)ᗮ
        have hW_dim : Module.finrank ℝ W ≤ k := by
          have hspan2 : Module.finrank ℝ (Submodule.span ℝ ({hyp_n i, hyp_n j} : Set (EuclideanVec (k + 2)))) = 2 := by
            have hni0 : hyp_n i ≠ 0 := fun h0 => by have := hhyp_unit i; rw [h0, norm_zero] at this; norm_num at this
            have hnj_not : hyp_n j ∉ (ℝ ∙ hyp_n i) := by
              intro hmem; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
              have hc_abs : |c| = 1 := by
                have := congrArg norm hc
                rw [hhyp_unit j, norm_smul, Real.norm_eq_abs, hhyp_unit i, mul_one] at this; exact this
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with hc1 | hcm1
              · exact hli.1 (by rw [← hc, hc1, one_smul])
              · exact hli.2 (by rw [← hc, hcm1, neg_one_smul, neg_neg])
            have hpair : LinearIndependent ℝ ![hyp_n i, hyp_n j] := by
              rw [Fintype.linearIndependent_iff]; intro f hf
              have hsum : f 0 • hyp_n i + f 1 • hyp_n j = 0 := by simpa [Fin.sum_univ_two] using hf
              have hf1 : f 1 = 0 := by
                by_contra h1
                apply hnj_not
                rw [Submodule.mem_span_singleton]
                refine ⟨-(f 0 / f 1), ?_⟩
                have h2 : f 1 • hyp_n j = -(f 0 • hyp_n i) := eq_neg_of_add_eq_zero_right hsum
                have h3 := congrArg (fun u => (f 1)⁻¹ • u) h2
                simpa [smul_smul, inv_mul_cancel₀ h1, div_eq_inv_mul, mul_comm] using h3.symm
              have hf0 : f 0 = 0 := by
                rw [hf1, zero_smul, add_zero] at hsum
                exact (smul_eq_zero.mp hsum).resolve_right hni0
              intro idx; fin_cases idx <;> assumption
            have hrange : Set.range ![hyp_n i, hyp_n j] = ({hyp_n i, hyp_n j} : Set (EuclideanVec (k + 2))) := by
              ext u; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [← hrange, finrank_span_eq_card hpair, Fintype.card_fin]
          have hW_eq : W = (Submodule.span ℝ ({hyp_n i, hyp_n j} : Set (EuclideanVec (k + 2))))ᗮ := by
            ext w; simp only [W, Submodule.mem_inf, Submodule.mem_orthogonal]
            constructor
            · rintro ⟨h1, h2⟩ u hu
              refine Submodule.span_induction (fun y hy => ?_) (by simp)
                (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
                (fun r _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hu
              rcases hy with rfl | rfl
              · exact h1 _ (Submodule.mem_span_singleton_self _)
              · exact h2 _ (Submodule.mem_span_singleton_self _)
            · intro h
              refine ⟨fun u hu => ?_, fun u hu => ?_⟩
              · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
                rw [inner_smul_left, h _ (Submodule.subset_span (Or.inl rfl)), mul_zero]
              · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
                rw [inner_smul_left, h _ (Submodule.subset_span (Or.inr rfl)), mul_zero]
          have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({hyp_n i, hyp_n j} : Set (EuclideanVec (k + 2))))
          rw [finrank_euclideanSpace_fin, hspan2, ← hW_eq] at hsum; omega
        let W' : Submodule ℝ (EuclideanVec (k + 2)) := W.map (orthToLinearIsometryEquiv g.1.rot⁻¹).toLinearMap
        let L : Submodule ℝ (EuclideanVec (k + 2)) := W' ⊔ (ℝ ∙ v.1)
        have hL_dim : Module.finrank ℝ L ≤ k + 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W' (ℝ ∙ v.1)
          have hW'_dim : Module.finrank ℝ W' = Module.finrank ℝ W :=
            LinearEquiv.finrank_map_eq (orthToLinearIsometryEquiv g.1.rot⁻¹).toLinearEquiv W
          have hv_ne0 : v.1 ≠ 0 := fun h0 => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this
          have hv_dim : Module.finrank ℝ (ℝ ∙ v.1) = 1 := finrank_span_singleton hv_ne0
          dsimp only [L]; omega
        have hL_ne_top : L ≠ ⊤ := fun htop => by
          rw [htop, finrank_top, finrank_euclideanSpace_fin] at hL_dim; omega
        let x₀ := affApply g.1⁻¹ y₀
        have hsub : { x : EuclideanVec (k + 2) | (x, v) ∈ K } ⊆ (fun x => (-x₀) + x) ⁻¹' (L : Set (EuclideanVec (k + 2))) := by
          rintro x ⟨t, _, h1, h2⟩
          simp only [Set.mem_preimage, SetLike.mem_coe]
          have hdiff_W : affApply g.1 (x + t • v.1) - y₀ ∈ W := by
            simp only [W, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right,
              inner_sub_right, h1, h2, hy₀i, hy₀j, sub_self, and_self]
          have hmap : orthApply g.1.rot⁻¹ (affApply g.1 (x + t • v.1) - y₀) ∈ W' :=
            ⟨_, hdiff_W, rfl⟩
          have hcalc : orthApply g.1.rot⁻¹ (affApply g.1 (x + t • v.1) - y₀) = (x - x₀) + t • v.1 := by
            have hinv : affApply g.1⁻¹ (affApply g.1 (x + t • v.1)) = x + t • v.1 := by
              rw [← affApply_mul, inv_mul_cancel, affApply_one]
            have hlin : affApply g.1⁻¹ (affApply g.1 (x + t • v.1)) - affApply g.1⁻¹ y₀ =
                orthApply g.1.rot⁻¹ (affApply g.1 (x + t • v.1) - y₀) := by
              simp only [affApply, orthApply_map_sub]; abel
            rw [← hlin, hinv]; simp only [x₀]; abel
          have hmem_add : (-x₀ + x) + t • v.1 ∈ W' := by
            rw [show (-x₀ + x) + t • v.1 = (x - x₀) + t • v.1 by abel, ← hcalc]; exact hmap
          have hmem_neg : -(t • v.1) ∈ (ℝ ∙ v.1) := Submodule.neg_mem _ (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v.1))
          have hsum_mem : ((-x₀ + x) + t • v.1) + -(t • v.1) ∈ L :=
            Submodule.add_mem L (Submodule.mem_sup_left hmem_add) (Submodule.mem_sup_right hmem_neg)
          simpa using hsum_mem
        refine measure_mono_null hsub ?_
        rw [MeasureTheory.measure_preimage_add]
        exact Measure.addHaar_submodule volume L hL_ne_top
    change ((volume (interior Q.carrier))⁻¹ • volume.restrict (interior Q.carrier)) { x | (x, v) ∈ K } = 0
    have hrest0 : volume.restrict (interior Q.carrier) { x | (x, v) ∈ K } = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (interior Q.carrier) _).trans hsec_null.le)
    rw [smul_apply, smul_eq_mul, hrest0, mul_zero]
  -- Step 5: Define the full-measure regular billiard set `ℛ_Q ⊆ UnitTangent M`!
  let Bad_phase : Set (BilliardPhase (k + 2)) := (Set.univ ×ˢ V_graze) ∪ 𝒩_Q
  have hBad_meas : MeasurableSet Bad_phase :=
    (MeasurableSet.univ.prod hV_graze_meas).union h𝒩_Q_meas
  have hBad_null : billiardMeasure Q Bad_phase = 0 := by
    refine measure_union_null ?_ h𝒩_Q_null
    unfold billiardMeasure
    rw [Measure.prod_prod, hV_graze_null, mul_zero]
  let ℛ_Q : Set (UnitTangent M) := ℛ ∩ (U₀ ∪ U_m) ∩ (π ⁻¹' Bad_phase)ᶜ
  have hℛ_Q_meas : MeasurableSet ℛ_Q :=
    (hℛ_meas.inter (hU₀_open.union hUm_open).measurableSet).inter (hBad_meas.preimage hπ_meas).compl
  have hℛ_Q_null : ν ℛ_Qᶜ = 0 := by
    have hceq : ℛ_Qᶜ = ℛᶜ ∪ (U₀ ∪ U_m)ᶜ ∪ (π ⁻¹' Bad_phase) := by
      ext z; simp [ℛ_Q, not_and_or, or_assoc]
    rw [hceq]
    refine measure_union_null (measure_union_null hℛ_null hν_seam) ?_
    rw [← hπ.measure_preimage hBad_meas.nullMeasurableSet] at hBad_null
    exact hBad_null
  -- Step 6: **Core Theorem**: Every `z ∈ ℛ_Q` projects to a `BilliardFlightChain Q (π z)` matching `π (Φ_M.flow t z)`!
  have hflight_of_ℛQ : ∀ z ∈ ℛ_Q, ∃ ch : BilliardFlightChain Q (π z),
      (∀ t : ℝ, (Φ_M.flow t z ∉ U₀ ∪ U_m) ↔ ∃ k : ℤ, t = ch.time k) ∧
      (∀ t : ℝ, Φ_M.flow t z ∈ U₀ ∪ U_m → π (Φ_M.flow t z) = ch.eval Q t) ∧
      (Φ_M.flow 0 z ∈ U_m → ∀ t ∈ Set.Ioo (ch.time 1) (ch.time 2), Φ_M.flow t z ∈ U₀) := by
    intro z ⟨⟨hzℛ, hzU⟩, hzNotBad⟩
    have hz_noGraze : (π z).2 ∉ V_graze := fun h => hzNotBad (Or.inl ⟨trivial, h⟩)
    have hz_no𝒩 : π z ∉ 𝒩_Q := fun h => hzNotBad (Or.inr h)
    -- Relate initial chart `(c_init, y_i, v_i)` to `π z`:
    have hinit_Gaff : ∀ (t₀ : ℝ) (c : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ_M.flow t₀ z)).1 ∈ c.source),
        ∃ g ∈ G_aff,
          c.toFun (utProj M (Φ_M.flow t₀ z)).1 = affApply g ((π z).1 + t₀ • (π z).2.1) ∧
          (utChartEquiv M c hc ⟨Φ_M.flow t₀ z, h₀⟩).2.1 = orthApply g.rot (π z).2.1 := by
      intro t₀ c hc h₀
      rcases hzU with hz0 | hzm
      · obtain ⟨g, hg, hy, hv⟩ := hgeod_Gaff z hzℛ c₀ hc₀ hz0 t₀ c hc h₀
        refine ⟨g, hg, ?_, ?_⟩
        · rw [hπ_U₀ z hz0]; exact hy
        · rw [hπ_U₀ z hz0]; exact hv
      · obtain ⟨g, hg, hy, hv⟩ := hgeod_Gaff z hzℛ c_minus hc_minus hzm t₀ c hc h₀
        refine ⟨g * affJ, G_aff.mul_mem hg haffJ_mem, ?_, ?_⟩
        · rw [hπ_Um z hzm]; simp only [J_phase, affApply_mul]
          have hJ_sum : affApply affJ (orthApply J (c_minus.toFun (utProj M z).1) +
              t₀ • (orthSphereMap J (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2).1) =
              c_minus.toFun (utProj M z).1 + t₀ • (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2.1 := by
            simp only [affJ, affApply, add_zero, orthApply_map_add, orthApply_map_smul, hJ_invol]
            change c_minus.toFun (utProj M z).1 + t₀ • orthApply J (orthApply J (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2.1) = _
            rw [hJ_invol]
          rw [hJ_sum]; exact hy
        · rw [hπ_Um z hzm]; simp only [J_phase]
          change _ = orthApply (g.rot * J) (orthApply J (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2.1)
          rw [orthApply_mul, hJ_invol]; exact hv
    -- Continuity of `t ↦ (utProj M (Φ_M.flow t z)).1`!
    have hproj_cont : Continuous (fun t : ℝ => (utProj M (Φ_M.flow t z)).1) := by
      rw [continuous_iff_continuousAt]; intro t₀
      obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (Φ_M.flow t₀ z)).1 (utProj M (Φ_M.flow t₀ z)).2
      obtain ⟨δ, hδ, hline⟩ := hℛ_line z hzℛ t₀ c hc h₀
      let v₀ := (utChartEquiv M c hc ⟨Φ_M.flow t₀ z, h₀⟩).2
      have hloc : ∀ᶠ t in 𝓝 t₀,
          (utProj M (Φ_M.flow t z)).1 = c.invFun (c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with t ht
        obtain ⟨ht_src, hyt, _⟩ := hline t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
        rw [← hyt, c.left_inv _ ht_src]
      have hcont_rhs : ContinuousAt (fun t : ℝ => c.invFun (c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1)) t₀ := by
        have hmem : c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t₀ - t₀) • v₀.1 ∈ c.target := by
          simpa using c.mapsTo h₀
        have hlin_c : Continuous (fun t : ℝ => c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1) :=
          continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
        exact ContinuousAt.comp (g := c.invFun)
          (f := fun t : ℝ => c.toFun (utProj M (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1)
          ((c.continuousOn_invFun _ hmem).continuousAt (c.isOpen_target.mem_nhds hmem)) hlin_c.continuousAt
      exact hcont_rhs.congr (hloc.mono fun t ht => ht.symm)
    -- Seam crossing set `T`!
    let T : Set ℝ := { t : ℝ | Φ_M.flow t z ∉ U₀ ∪ U_m }
    have hT_closed : IsClosed T := by
      change IsClosed ((fun t => (utProj M (Φ_M.flow t z)).1) ⁻¹' (c₀.source ∪ c_minus.source)ᶜ)
      exact (c₀.isOpen_source.union c_minus.isOpen_source).isClosed_compl.preimage hproj_cont
    have h0_notT : (0 : ℝ) ∉ T := fun h => h (by simpa [Φ_M.flow_zero] using hzU)
    -- Local seam analysis at ANY `t₀ ∈ T`: transverse crossing at an ambient facet point!
    have hseam_at : ∀ t₀ ∈ T, ∃ (S : PolytopeSeamData Q P M.core.Sigma) (hS_mem : S.chart ∈ M.charts)
        (h₀ : (utProj M (Φ_M.flow t₀ z)).1 ∈ S.chart.source),
        let y₀ := S.chart.toFun (utProj M (Φ_M.flow t₀ z)).1
        let v₀ := (utChartEquiv M S.chart hS_mem ⟨Φ_M.flow t₀ z, h₀⟩).2
        ⟪S.n, v₀.1⟫_ℝ ≠ 0 ∧
        IsAmbientFacetPoint Q y₀ S.n ⟪S.n, y₀⟫_ℝ ∧
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          (t = t₀ → t ∈ T) ∧
          (t ≠ t₀ → t ∉ T) ∧
          ((t - t₀) * ⟪S.n, v₀.1⟫_ℝ < 0 → Φ_M.flow t z ∈ U₀ ∧ π (Φ_M.flow t z) = (y₀ + (t - t₀) • v₀.1, v₀)) ∧
          (0 < (t - t₀) * ⟪S.n, v₀.1⟫_ℝ → Φ_M.flow t z ∈ U_m ∧
            π (Φ_M.flow t z) = (y₀ + (t - t₀) • orthApply (reflOrth S.n S.hn) v₀.1, orthSphereMap (reflOrth S.n S.hn) v₀)) := by
      intro t₀ ht₀
      obtain ⟨c, hc, h₀⟩ := M.oriented_atlas.1 (utProj M (Φ_M.flow t₀ z)).1 (utProj M (Φ_M.flow t₀ z)).2
      have hc_seam : ∃ S : PolytopeSeamData Q P M.core.Sigma, c = S.chart := by
        rcases hchart_class c hc with rfl | rfl | h
        · exact absurd (Or.inl h₀) ht₀
        · exact absurd (Or.inr h₀) ht₀
        · exact h
      obtain ⟨S, rfl⟩ := hc_seam
      set cS := S.chart
      set y₀ := cS.toFun (utProj M (Φ_M.flow t₀ z)).1
      set v₀ := (utChartEquiv M cS hc ⟨Φ_M.flow t₀ z, h₀⟩).2
      obtain ⟨g, hg, hy₀_eq, hv₀_eq⟩ := hinit_Gaff t₀ cS hc h₀
      obtain ⟨⟨i₀, hi₀, _, hSn_pm⟩, hfacet_S⟩ := hseam_hyp S
      -- Transversality: `⟪S.n, v₀.1⟫ ≠ 0`!
      have htrans_v : ⟪S.n, v₀.1⟫_ℝ ≠ 0 := by
        intro h0_in
        apply hz_noGraze
        refine Set.mem_iUnion.mpr ⟨⟨g, hg⟩, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
        change ⟪hyp_n i₀, orthApply g.rot (π z).2.1⟫_ℝ = 0
        rw [← hv₀_eq]
        rcases hSn_pm with h1 | h1
        · rwa [← h1]
        · rw [h1, inner_neg_left] at h0_in; linarith
      -- `y₀ ∉ Z`!
      have hy₀_notZ : y₀ ∉ Z := by
        intro hyZ
        simp only [Z, Set.mem_iUnion, Set.mem_ofPred_eq] at hyZ
        rcases hyZ with ⟨i₁, i₂, hne, hi1, hi2⟩
        obtain ⟨N, hN⟩ := exists_nat_ge |t₀|
        apply hz_no𝒩
        refine Set.mem_iUnion.mpr ⟨⟨g, hg⟩, Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨i₂,
          Set.mem_iUnion.mpr ⟨hne, Set.mem_iUnion.mpr ⟨N, t₀, abs_le.mp hN, ?_, ?_⟩⟩⟩⟩⟩
        · rwa [← hy₀_eq]
        · rwa [← hy₀_eq]
      -- `y₀` lies on `H_S ∩ ball (proj S.p) S.r`!
      have hy₀_ball_and_H : y₀ ∈ Metric.ball (PathCompletion.proj D S.p) S.r ∧
          ⟪S.n, y₀ - PathCompletion.proj D S.p⟫_ℝ = 0 := by
        have hx_bdry : ∃ q ∈ P.B, (utProj M (Φ_M.flow t₀ z)).1 = HeronDouble.inl q := by
          have hn0 : (utProj M (Φ_M.flow t₀ z)).1 ∉ c₀.source := fun h => ht₀ (Or.inl h)
          have hnm : (utProj M (Φ_M.flow t₀ z)).1 ∉ c_minus.source := fun h => ht₀ (Or.inr h)
          refine Quotient.inductionOn (utProj M (Φ_M.flow t₀ z)).1 (fun ⟨q, b⟩ hn0 hnm => ?_) hn0 hnm
          by_cases hqB : q ∈ P.B
          · exact ⟨q, hqB, by cases b; rfl; exact (HeronDouble.inl_eq_inr_of_mem hqB).symm⟩
          · cases b
            · exact absurd (by rw [hc₀_src]; exact ⟨q, hqB, rfl⟩) hn0
            · exact absurd (by rw [hc_m_src]; exact ⟨q, hqB, rfl⟩) hnm
        obtain ⟨q, hqB, hq_eq⟩ := hx_bdry
        have hq_to := S.htoFun_bdry q hqB (hq_eq ▸ h₀)
        have hy_eq_q : y₀ = PathCompletion.proj D q := by
          change S.chart.toFun (utProj M (Φ_M.flow t₀ z)).1 = _; rw [hq_eq]; exact hq_to.1
        refine ⟨by rw [← S.htarget]; exact S.chart.mapsTo h₀, by rw [hy_eq_q]; exact hq_to.2⟩
      have hfp : IsAmbientFacetPoint Q y₀ S.n ⟪S.n, y₀⟫_ℝ := by
        have h := hfacet_S y₀ hy₀_ball_and_H.1 hy₀_ball_and_H.2 hy₀_notZ
        have hh_eq : ⟪S.n, PathCompletion.proj D S.p⟫_ℝ = ⟪S.n, y₀⟫_ℝ := by
          have := hy₀_ball_and_H.2; rw [inner_sub_right] at this; linarith
        rwa [hh_eq] at h
      obtain ⟨δ, hδ, hline⟩ := hℛ_line z hzℛ t₀ cS hc h₀
      refine ⟨S, hc, h₀, htrans_v, hfp, δ, hδ, fun t ht => ?_⟩
      obtain ⟨ht_src, hyt, hvt⟩ := hline t ht
      have hyt_ball : y₀ + (t - t₀) • v₀.1 ∈ Metric.ball (PathCompletion.proj D S.p) S.r := by
        have h1 : y₀ + (t - t₀) • v₀.1 ∈ cS.target := hyt ▸ cS.mapsTo ht_src
        exact S.htarget ▸ h1
      have hinner_t : ⟪S.n, (y₀ + (t - t₀) • v₀.1) - PathCompletion.proj D S.p⟫_ℝ = (t - t₀) * ⟪S.n, v₀.1⟫_ℝ := by
        have h1 : (y₀ + (t - t₀) • v₀.1) - PathCompletion.proj D S.p =
            (y₀ - PathCompletion.proj D S.p) + (t - t₀) • v₀.1 := by abel
        rw [h1, inner_add_right, hy₀_ball_and_H.2, zero_add, inner_smul_right]
      have hneg_side : (t - t₀) * ⟪S.n, v₀.1⟫_ℝ < 0 →
          Φ_M.flow t z ∈ U₀ ∧ π (Φ_M.flow t z) = (y₀ + (t - t₀) • v₀.1, v₀) := by
        intro hlt
        have hlt' : ⟪S.n, (y₀ + (t - t₀) • v₀.1) - PathCompletion.proj D S.p⟫_ℝ < 0 := by rwa [hinner_t]
        obtain ⟨xp, hxp_val, hxp_src, hxp_inv⟩ := S.hin_half_inl _ hyt_ball hlt'
        have hpt_eq : (utProj M (Φ_M.flow t z)).1 = (HeronDouble.inl (PathCompletion.ofPt xp) : HeronDouble P) := by
          have h1 := cS.left_inv _ ht_src
          rw [hyt] at h1; rw [← h1]; exact hxp_inv
        have ht_U0 : (utProj M (Φ_M.flow t z)).1 ∈ c₀.source := by
          rw [hpt_eq, hc₀_src]; exact ⟨PathCompletion.ofPt xp, fun h => h ⟨xp, rfl⟩, rfl⟩
        refine ⟨ht_U0, ?_⟩
        rw [hπ_U₀ _ ht_U0]
        apply Prod.ext
        · change c₀.toFun (utProj M (Φ_M.flow t z)).1 = y₀ + (t - t₀) • v₀.1
          rw [hpt_eq, hc₀_to xp, hxp_val]
        · -- `chartRot M cS c₀ = 1`!
          obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp (cS.isOpen_source.inter c₀.isOpen_source) _ ⟨ht_src, ht_U0⟩
          have hrot1 : chartRot M cS c₀ (utProj M (Φ_M.flow t z)).1 = 1 :=
            chartRot_eq_of_local M hc hc₀ ⟨ht_src, ht_U0⟩ (SpecialOrthGroup (EuclideanVec (k + 2))).one_mem hr1 0 hsub1
              fun w hw => by
                simp only [orthApply_one, add_zero]
                obtain ⟨u, hu, rfl⟩ := hc₀_src ▸ (hsub1 hw).2
                obtain ⟨xw, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hu
                rw [hc₀_to xw, S.htoFun_inl xw (hsub1 hw).1]
          rw [utChartEquiv_snd_change M hc hc₀ ht_src ht_U0, hrot1, hvt]
          exact Subtype.ext (orthApply_one _)
      have hpos_side : 0 < (t - t₀) * ⟪S.n, v₀.1⟫_ℝ →
          Φ_M.flow t z ∈ U_m ∧
          π (Φ_M.flow t z) = (y₀ + (t - t₀) • orthApply (reflOrth S.n S.hn) v₀.1, orthSphereMap (reflOrth S.n S.hn) v₀) := by
        intro hgt
        have hgt' : 0 < ⟪S.n, (y₀ + (t - t₀) • v₀.1) - PathCompletion.proj D S.p⟫_ℝ := by rwa [hinner_t]
        obtain ⟨xm, hxm_val, hxm_src, hxm_inv⟩ := S.hin_half_inr _ hyt_ball hgt'
        have hpt_eq : (utProj M (Φ_M.flow t z)).1 = (HeronDouble.inr (PathCompletion.ofPt xm) : HeronDouble P) := by
          have h1 := cS.left_inv _ ht_src
          rw [hyt] at h1; rw [← h1]; exact hxm_inv
        have ht_Um : (utProj M (Φ_M.flow t z)).1 ∈ c_minus.source := by
          rw [hpt_eq, hc_m_src]; exact ⟨PathCompletion.ofPt xm, fun h => h ⟨xm, rfl⟩, rfl⟩
        have hn0 : (utProj M (Φ_M.flow t z)).1 ∉ c₀.source := fun h => Set.disjoint_left.mp hdisj_src h ht_Um
        refine ⟨ht_Um, ?_⟩
        simp only [π, hn0, ht_Um, ↓reduceDIte, J_phase]
        have hSn1 : ⟪S.n, S.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, S.hn]; norm_num
        have hh_eq : ⟪S.n, PathCompletion.proj D S.p⟫_ℝ = ⟪S.n, y₀⟫_ℝ := by
          have := hy₀_ball_and_H.2; rw [inner_sub_right] at this; linarith
        apply Prod.ext
        · have hxm_pos : orthApply J (c_minus.toFun (utProj M (Φ_M.flow t z)).1) = xm.val := by
            rw [hpt_eq, hc_m_to xm, hJ_invol]
          rw [hxm_pos]
          have hrefl_invol : ∀ w, facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ
              (facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ w) = w := fun w => by
            simp only [facetReflAffine, reflOrth_apply, inner_add_right, inner_sub_right, inner_smul_right, hSn1]; module
          have hxm_eq : xm.val = facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ (y₀ + (t - t₀) • v₀.1) := by
            rw [← hxm_val, hrefl_invol]
          rw [hxm_eq, facetReflAffine, orthApply_map_add, orthApply_map_smul, hh_eq]
          have hy0_fix : orthApply (reflOrth S.n S.hn) y₀ + (2 * ⟪S.n, y₀⟫_ℝ) • S.n = y₀ := by
            simp [reflOrth_apply]
          calc orthApply (reflOrth S.n S.hn) y₀ + (t - t₀) • orthApply (reflOrth S.n S.hn) v₀.1 + (2 * ⟪S.n, y₀⟫_ℝ) • S.n
              = (orthApply (reflOrth S.n S.hn) y₀ + (2 * ⟪S.n, y₀⟫_ℝ) • S.n) + (t - t₀) • orthApply (reflOrth S.n S.hn) v₀.1 := by abel
            _ = y₀ + (t - t₀) • orthApply (reflOrth S.n S.hn) v₀.1 := by rw [hy0_fix]
        · -- `chartRot M cS c_minus = J * reflOrth S.n S.hn`!
          obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp (cS.isOpen_source.inter c_minus.isOpen_source) _ ⟨ht_src, ht_Um⟩
          have hRJ_SO : J * reflOrth S.n S.hn ∈ SpecialOrthGroup (EuclideanVec (k + 2)) :=
            doubleGluingMap_linear_part_mem_SO n₀ S.n hn₀ S.hn
          have hrot_m : chartRot M cS c_minus (utProj M (Φ_M.flow t z)).1 = J * reflOrth S.n S.hn :=
            chartRot_eq_of_local M hc hc_minus ⟨ht_src, ht_Um⟩ hRJ_SO hr1
              (orthApply J ((2 * ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) • S.n)) hsub1 fun w hw => by
                obtain ⟨u, hu, rfl⟩ := hc_m_src ▸ (hsub1 hw).2
                obtain ⟨xw, rfl⟩ : u ∈ Set.range (PathCompletion.ofPt : PathMetric D → _) := by simpa [P, euclidBoundaryPair, PathCompletion.bdry] using hu
                rw [hc_m_to xw, S.htoFun_inr xw (hsub1 hw).1]
                change orthApply J xw.val =
                  orthApply (J * reflOrth S.n S.hn) (facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ xw.val) +
                    orthApply J ((2 * ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) • S.n)
                have h1 : orthApply (reflOrth S.n S.hn) (facetReflAffine S.n S.hn ⟪S.n, PathCompletion.proj D S.p⟫_ℝ xw.val) +
                    (2 * ⟪S.n, PathCompletion.proj D S.p⟫_ℝ) • S.n = xw.val := by
                  simp only [facetReflAffine, reflOrth_apply, inner_add_right, inner_sub_right, inner_smul_right, hSn1]
                  module
                rw [orthApply_mul, ← orthApply_map_add, h1]
          rw [utChartEquiv_snd_change M hc hc_minus ht_src ht_Um, hrot_m, hvt]
          apply Subtype.ext
          change orthApply J (orthApply (J * reflOrth S.n S.hn) v₀.1) = orthApply (reflOrth S.n S.hn) v₀.1
          rw [← orthApply_mul, ← mul_assoc, double_reflOrth_mul_self, one_mul]
      refine ⟨fun h => h ▸ ht₀, fun hne => ?_, hneg_side, hpos_side⟩
      have hprod_ne : (t - t₀) * ⟪S.n, v₀.1⟫_ℝ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) htrans_v
      rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
      · exact fun hT => hT (Or.inl (hneg_side hlt).1)
      · exact fun hT => hT (Or.inr (hpos_side hgt).1)
    -- Helper: on any open interval `(a, b)` disjoint from `T`, `Φ_M.flow t z` stays in one sheet and `π (Φ_M.flow t z)` is linear!
    have hlinear_on_gap : ∀ (a b : ℝ), a < b → (∀ t ∈ Set.Ioo a b, t ∉ T) →
        ((∀ t ∈ Set.Ioo a b, Φ_M.flow t z ∈ U₀) ∨ (∀ t ∈ Set.Ioo a b, Φ_M.flow t z ∈ U_m)) ∧
        ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b,
          (π (Φ_M.flow t₂ z)).1 = (π (Φ_M.flow t₁ z)).1 + (t₂ - t₁) • (π (Φ_M.flow t₁ z)).2.1 ∧
          (π (Φ_M.flow t₂ z)).2 = (π (Φ_M.flow t₁ z)).2 := by
      intro a b hab hgap
      haveI : ConnectedSpace (Set.Ioo a b) := Subtype.connectedSpace (isConnected_Ioo hab)
      have hpre0_open : IsOpen ((fun t : Set.Ioo a b => (utProj M (Φ_M.flow t.1 z)).1) ⁻¹' c₀.source) :=
        c₀.isOpen_source.preimage (hproj_cont.comp continuous_subtypeVal)
      have hprem_open : IsOpen ((fun t : Set.Ioo a b => (utProj M (Φ_M.flow t.1 z)).1) ⁻¹' c_minus.source) :=
        c_minus.isOpen_source.preimage (hproj_cont.comp continuous_subtypeVal)
      have hcompl_eq : ((fun t : Set.Ioo a b => (utProj M (Φ_M.flow t.1 z)).1) ⁻¹' c₀.source)ᶜ =
          (fun t : Set.Ioo a b => (utProj M (Φ_M.flow t.1 z)).1) ⁻¹' c_minus.source := by
        ext ⟨t, ht⟩; simp only [Set.mem_compl_iff, Set.mem_preimage]
        have htU : Φ_M.flow t z ∈ U₀ ∪ U_m := by by_contra h; exact hgap t ht h
        exact ⟨fun h0 => htU.resolve_left h0, fun hm h0 => Set.disjoint_left.mp hdisj_src h0 hm⟩
      have hsheet : (∀ t ∈ Set.Ioo a b, Φ_M.flow t z ∈ U₀) ∨ (∀ t ∈ Set.Ioo a b, Φ_M.flow t z ∈ U_m) := by
        rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp (hcompl_eq.symm ▸ hprem_open), hpre0_open⟩ with hemp | huniv
        · right; intro t ht
          have hmem : (⟨t, ht⟩ : Set.Ioo a b) ∈ ((fun s : Set.Ioo a b => (utProj M (Φ_M.flow s.1 z)).1) ⁻¹' c₀.source)ᶜ := by
            rw [hemp]; exact Set.mem_compl (Set.notMem_empty _)
          rwa [hcompl_eq] at hmem
        · left; intro t ht
          have hmem : (⟨t, ht⟩ : Set.Ioo a b) ∈ (fun s : Set.Ioo a b => (utProj M (Φ_M.flow s.1 z)).1) ⁻¹' c₀.source := by
            rw [huniv]; trivial
          exact hmem
      refine ⟨hsheet, fun t₁ ht₁ t₂ ht₂ => ?_⟩
      -- Track linear trajectory inside the single sheet chart (`c₀` or `c_minus`) by clopenness on `Ioo a b`!
      have hsingle : ∀ (c : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc : c ∈ M.charts),
          (∀ t ∈ Set.Ioo a b, (utProj M (Φ_M.flow t z)).1 ∈ c.source) →
          ∀ (ht₁c : (utProj M (Φ_M.flow t₁ z)).1 ∈ c.source) (ht₂c : (utProj M (Φ_M.flow t₂ z)).1 ∈ c.source),
            let y₁ := c.toFun (utProj M (Φ_M.flow t₁ z)).1
            let v₁ := (utChartEquiv M c hc ⟨Φ_M.flow t₁ z, ht₁c⟩).2
            c.toFun (utProj M (Φ_M.flow t₂ z)).1 = y₁ + (t₂ - t₁) • v₁.1 ∧
            (utChartEquiv M c hc ⟨Φ_M.flow t₂ z, ht₂c⟩).2 = v₁ := by
        intro c hc hall ht₁c ht₂c
        set y₁ := c.toFun (utProj M (Φ_M.flow t₁ z)).1
        set v₁ := (utChartEquiv M c hc ⟨Φ_M.flow t₁ z, ht₁c⟩).2
        let S : Set (Set.Ioo a b) := { t | c.toFun (utProj M (Φ_M.flow t.1 z)).1 = y₁ + (t.1 - t₁) • v₁.1 ∧
          (utChartEquiv M c hc ⟨Φ_M.flow t.1 z, hall t.1 t.2⟩).2 = v₁ }
        have hloc : ∀ t : Set.Ioo a b, ∃ U : Set (Set.Ioo a b), IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, (s ∈ S ↔ t ∈ S) := by
          intro t
          obtain ⟨δ, hδ, hline⟩ := hℛ_line z hzℛ t.1 c hc (hall t.1 t.2)
          refine ⟨Metric.ball t δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun s hs => ?_⟩
          obtain ⟨_, hys, hvs⟩ := hline s.1 (by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs)
          constructor
          · rintro ⟨hys1, hvs1⟩
            have hvt : (utChartEquiv M c hc ⟨Φ_M.flow t.1 z, hall t.1 t.2⟩).2 = v₁ := by rw [← hvs]; exact hvs1
            refine ⟨?_, hvt⟩
            have : c.toFun (utProj M (Φ_M.flow t.1 z)).1 = c.toFun (utProj M (Φ_M.flow s.1 z)).1 - (s.1 - t.1) • v₁.1 := by
              rw [hys, hvt]; abel
            rw [this, hys1]; module
          · rintro ⟨hyt1, hvt1⟩
            exact ⟨by rw [hys, hyt1, hvt1]; module, by rw [hvs, hvt1]⟩
        have hS_open : IsOpen S := by
          rw [isOpen_iff_forall_mem_open]; intro t ht; obtain ⟨U, hU, htU, hiff⟩ := hloc t
          exact ⟨U, fun s hs => (hiff s hs).mpr ht, hU, htU⟩
        have hSc_open : IsOpen Sᶜ := by
          rw [isOpen_iff_forall_mem_open]; intro t ht; obtain ⟨U, hU, htU, hiff⟩ := hloc t
          exact ⟨U, fun s hs h => ht ((hiff s hs).mp h), hU, htU⟩
        have ht1_mem : (⟨t₁, ht₁⟩ : Set.Ioo a b) ∈ S := by simp [S, y₁, v₁]
        have hS_univ : S = Set.univ := by
          rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ with hemp | huniv
          · exfalso; rw [hemp] at ht1_mem; exact ht1_mem
          · exact huniv
        have ht2_mem : (⟨t₂, ht₂⟩ : Set.Ioo a b) ∈ S := by rw [hS_univ]; trivial
        exact ht2_mem
      rcases hsheet with h0 | hm
      · have h := hsingle c₀ hc₀ h0 (h0 t₁ ht₁) (h0 t₂ ht₂)
        rw [hπ_U₀ _ (h0 t₁ ht₁), hπ_U₀ _ (h0 t₂ ht₂)]; exact h
      · have h := hsingle c_minus hc_minus hm (hm t₁ ht₁) (hm t₂ ht₂)
        rw [hπ_Um _ (hm t₁ ht₁), hπ_Um _ (hm t₂ ht₂)]
        simp only [J_phase]
        refine ⟨?_, congrArg (orthSphereMap J) h.2⟩
        rw [h.1, orthApply_map_add, orthApply_map_smul]; rfl
    -- Unboundedness of `T` above and below (since `Q.carrier` is compact, hence bounded!):
    obtain ⟨R_Q, hR_Q⟩ := hQ_comp.isBounded.subset_closedBall (0 : EuclideanVec (k + 2))
    have hunb_above : ∀ B : ℝ, ∃ t ∈ T, B < t := by
      intro B; by_contra h; push Not at h
      have hgap : ∀ t ∈ Set.Ioo B (B + 2 * (max R_Q 0) + 4), t ∉ T := fun t ht htT => by linarith [h t htT, ht.1]
      have hlin := (hlinear_on_gap B (B + 2 * (max R_Q 0) + 4) (by linarith [le_max_right R_Q 0]) hgap).2
      set t₁ := B + 1
      set t₂ := B + 2 * (max R_Q 0) + 3
      have ht₁ : t₁ ∈ Set.Ioo B (B + 2 * (max R_Q 0) + 4) := ⟨by linarith, by linarith [le_max_right R_Q 0]⟩
      have ht₂ : t₂ ∈ Set.Ioo B (B + 2 * (max R_Q 0) + 4) := ⟨by linarith [le_max_right R_Q 0], by linarith⟩
      have hpt_in : ∀ t ∈ Set.Ioo B (B + 2 * (max R_Q 0) + 4), (π (Φ_M.flow t z)).1 ∈ Q.carrier := fun t ht => by
        have htU : Φ_M.flow t z ∈ U₀ ∪ U_m := by by_contra h'; exact hgap t ht h'
        rcases htU with h0 | hm
        · rw [hπ_U₀ _ h0]; exact interior_subset (hc₀_tgt ▸ c₀.mapsTo h0)
        · rw [hπ_Um _ hm]; simp only [J_phase]
          obtain ⟨y, hy, hyJ⟩ := hc_m_tgt ▸ c_minus.mapsTo hm
          rw [← hyJ, hJ_invol]; exact interior_subset hy
      have hn1 : ‖(π (Φ_M.flow t₁ z)).1‖ ≤ max R_Q 0 := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_Q (hpt_in t₁ ht₁)) (le_max_left _ _)
      have hn2 : ‖(π (Φ_M.flow t₂ z)).1‖ ≤ max R_Q 0 := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_Q (hpt_in t₂ ht₂)) (le_max_left _ _)
      have hdiff : (π (Φ_M.flow t₂ z)).1 - (π (Φ_M.flow t₁ z)).1 = (t₂ - t₁) • (π (Φ_M.flow t₁ z)).2.1 := by
        rw [(hlin t₁ ht₁ t₂ ht₂).1]; abel
      have hnorm : ‖(π (Φ_M.flow t₂ z)).1 - (π (Φ_M.flow t₁ z)).1‖ = t₂ - t₁ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by dsimp only [t₁, t₂]; linarith [le_max_right R_Q 0]),
          mem_sphere_zero_iff_norm.mp (π (Φ_M.flow t₁ z)).2.2, mul_one]
      have htri : ‖(π (Φ_M.flow t₂ z)).1 - (π (Φ_M.flow t₁ z)).1‖ ≤ ‖(π (Φ_M.flow t₂ z)).1‖ + ‖(π (Φ_M.flow t₁ z)).1‖ := norm_sub_le _ _
      dsimp only [t₁, t₂] at hnorm; linarith
    have hunb_below : ∀ B : ℝ, ∃ t ∈ T, t < B := by
      intro B; by_contra h; push Not at h
      have hgap : ∀ t ∈ Set.Ioo (B - 2 * (max R_Q 0) - 4) B, t ∉ T := fun t ht htT => by linarith [h t htT, ht.2]
      have hlin := (hlinear_on_gap (B - 2 * (max R_Q 0) - 4) B (by linarith [le_max_right R_Q 0]) hgap).2
      set t₁ := B - 2 * (max R_Q 0) - 3
      set t₂ := B - 1
      have ht₁ : t₁ ∈ Set.Ioo (B - 2 * (max R_Q 0) - 4) B := ⟨by linarith, by linarith [le_max_right R_Q 0]⟩
      have ht₂ : t₂ ∈ Set.Ioo (B - 2 * (max R_Q 0) - 4) B := ⟨by linarith [le_max_right R_Q 0], by linarith⟩
      have hpt_in : ∀ t ∈ Set.Ioo (B - 2 * (max R_Q 0) - 4) B, (π (Φ_M.flow t z)).1 ∈ Q.carrier := fun t ht => by
        have htU : Φ_M.flow t z ∈ U₀ ∪ U_m := by by_contra h'; exact hgap t ht h'
        rcases htU with h0 | hm
        · rw [hπ_U₀ _ h0]; exact interior_subset (hc₀_tgt ▸ c₀.mapsTo h0)
        · rw [hπ_Um _ hm]; simp only [J_phase]
          obtain ⟨y, hy, hyJ⟩ := hc_m_tgt ▸ c_minus.mapsTo hm
          rw [← hyJ, hJ_invol]; exact interior_subset hy
      have hn1 : ‖(π (Φ_M.flow t₁ z)).1‖ ≤ max R_Q 0 := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_Q (hpt_in t₁ ht₁)) (le_max_left _ _)
      have hn2 : ‖(π (Φ_M.flow t₂ z)).1‖ ≤ max R_Q 0 := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_Q (hpt_in t₂ ht₂)) (le_max_left _ _)
      have hdiff : (π (Φ_M.flow t₂ z)).1 - (π (Φ_M.flow t₁ z)).1 = (t₂ - t₁) • (π (Φ_M.flow t₁ z)).2.1 := by
        rw [(hlin t₁ ht₁ t₂ ht₂).1]; abel
      have hnorm : ‖(π (Φ_M.flow t₂ z)).1 - (π (Φ_M.flow t₁ z)).1‖ = t₂ - t₁ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by dsimp only [t₁, t₂]; linarith [le_max_right R_Q 0]),
          mem_sphere_zero_iff_norm.mp (π (Φ_M.flow t₁ z)).2.2, mul_one]
      have htri : ‖(π (Φ_M.flow t₂ z)).1 - (π (Φ_M.flow t₁ z)).1‖ ≤ ‖(π (Φ_M.flow t₂ z)).1‖ + ‖(π (Φ_M.flow t₁ z)).1‖ := norm_sub_le _ _
      dsimp only [t₁, t₂] at hnorm; linarith
    -- Enumerate `T` as `τ : ℤ → ℝ`!
    have hiso : ∀ t₀ ∈ T, ∃ δ > 0, ∀ t ∈ T, |t - t₀| < δ → t = t₀ := fun t₀ ht₀ => by
      obtain ⟨_, _, _, _, _, δ, hδ, hstep⟩ := hseam_at t₀ ht₀
      exact ⟨δ, hδ, fun t htT hlt => by by_contra hne; exact (hstep t hlt).2.1 hne htT⟩
    obtain ⟨τ, hτ_sm, hτ_range, hτ0_neg, hτ1_pos, hτ_below, hτ_above⟩ :=
      exists_strictMono_enum_of_closed_discrete_unbounded hT_closed h0_notT hiso hunb_above hunb_below
    -- Extract seam data at each collision time `τ j` (`j : ℤ`)!
    have hτ_mem : ∀ j : ℤ, τ j ∈ T := fun j => hτ_range ▸ ⟨j, rfl⟩
    have hgap_j : ∀ j : ℤ, ∀ t ∈ Set.Ioo (τ j) (τ (j + 1)), t ∉ T := fun j t ht htT => by
      obtain ⟨l, rfl⟩ := hτ_range ▸ htT
      have h1 : j < l := hτ_sm.lt_iff_lt.mp ht.1
      have h2 : l < j + 1 := hτ_sm.lt_iff_lt.mp ht.2
      omega
    choose S_j hSj_mem hSj_src hSj_trans hSj_fp δ_j hδj hSj_step using fun j : ℤ => hseam_at (τ j) (hτ_mem j)
    let pt_j : ℤ → EuclideanVec (k + 2) := fun j => (S_j j).chart.toFun (utProj M (Φ_M.flow (τ j) z)).1
    let v_j : ℤ → Metric.sphere (0 : EuclideanVec (k + 2)) 1 := fun j =>
      (utChartEquiv M (S_j j).chart (hSj_mem j) ⟨Φ_M.flow (τ j) z, hSj_src j⟩).2
    let mid_j : ℤ → ℝ := fun j => (τ j + τ (j + 1)) / 2
    have hmid_mem : ∀ j : ℤ, mid_j j ∈ Set.Ioo (τ j) (τ (j + 1)) := fun j => by
      dsimp only [mid_j]; constructor <;> linarith [hτ_sm (lt_add_one j)]
    let dir_j : ℤ → Metric.sphere (0 : EuclideanVec (k + 2)) 1 := fun j => (π (Φ_M.flow (mid_j j) z)).2
    -- Relate `π (Φ_M.flow t z)` on `(τ j, τ (j + 1))` to `pt_j j` and `dir_j j` (and to `pt_j (j + 1)`!)
    have hright_lim : ∀ j : ℤ, ∀ t ∈ Set.Ioo (τ j) (τ (j + 1)),
        π (Φ_M.flow t z) = (pt_j j + (t - τ j) • (dir_j j).1, dir_j j) ∧
        pt_j j + (t - τ j) • (dir_j j).1 ∈ interior Q.carrier := by
      intro j t ht
      have hlin := (hlinear_on_gap (τ j) (τ (j + 1)) (hτ_sm (lt_add_one j)) (hgap_j j)).2
      set ε := min (δ_j j / 2) ((τ (j + 1) - τ j) / 2)
      have hε : 0 < ε := lt_min (half_pos (hδj j)) (half_pos (sub_pos.mpr (hτ_sm (lt_add_one j))))
      have htε_mem : τ j + ε ∈ Set.Ioo (τ j) (τ (j + 1)) :=
        ⟨by linarith, by linarith [min_le_right (δ_j j / 2) ((τ (j + 1) - τ j) / 2)]⟩
      have htε_δ : |(τ j + ε) - τ j| < δ_j j := by
        rw [add_sub_cancel_left, abs_of_pos hε]; linarith [min_le_left (δ_j j / 2) ((τ (j + 1) - τ j) / 2)]
      have hdir_eq : (π (Φ_M.flow (τ j + ε) z)).2 = dir_j j :=
        ((hlin (τ j + ε) htε_mem (mid_j j) (hmid_mem j)).2).symm
      have hstep := hSj_step j (τ j + ε) htε_δ
      have hπ_ε : π (Φ_M.flow (τ j + ε) z) = (pt_j j + ε • (dir_j j).1, dir_j j) := by
        rcases lt_or_gt_of_ne (hSj_trans j) with hneg | hpos
        · have h1 := (hstep.2.2.1 (by rw [add_sub_cancel_left]; exact mul_neg_of_pos_of_neg hε hneg)).2
          have hd : dir_j j = v_j j := by rw [← hdir_eq, h1]
          rw [add_sub_cancel_left] at h1
          exact h1.trans (by rw [hd])
        · have h1 := (hstep.2.2.2 (by rw [add_sub_cancel_left]; exact mul_pos hε hpos)).2
          have hd : dir_j j = orthSphereMap (reflOrth (S_j j).n (S_j j).hn) (v_j j) := by rw [← hdir_eq, h1]
          rw [add_sub_cancel_left] at h1
          exact h1.trans (by rw [hd]; rfl)
      have hlin_t := hlin (τ j + ε) htε_mem t ht
      have hπ_t : π (Φ_M.flow t z) = (pt_j j + (t - τ j) • (dir_j j).1, dir_j j) := by
        apply Prod.ext
        · rw [hlin_t.1, hπ_ε]; simp only; module
        · rw [hlin_t.2, hπ_ε]
      refine ⟨hπ_t, ?_⟩
      have htU : Φ_M.flow t z ∈ U₀ ∪ U_m := by by_contra h'; exact hgap_j j t ht h'
      have hfst : (π (Φ_M.flow t z)).1 = pt_j j + (t - τ j) • (dir_j j).1 := congrArg Prod.fst hπ_t
      rw [← hfst]
      rcases htU with h0 | hm
      · rw [hπ_U₀ _ h0]; exact hc₀_tgt ▸ c₀.mapsTo h0
      · rw [hπ_Um _ hm]; simp only [J_phase]
        obtain ⟨y, hy, hyJ⟩ := hc_m_tgt ▸ c_minus.mapsTo hm
        rwa [← hyJ, hJ_invol]
    -- Left limit at `τ (j + 1)` gives `flight` AND `specular`!
    have hflight_and_spec : ∀ j : ℤ,
        pt_j (j + 1) = pt_j j + (τ (j + 1) - τ j) • (dir_j j).1 ∧
        (dir_j (j + 1)).1 = orthApply (reflOrth (S_j (j + 1)).n (S_j (j + 1)).hn) (dir_j j).1 := by
      intro j
      have hj2 : j + 1 + 1 = j + 2 := by ring
      have h01 : τ j < τ (j + 1) := hτ_sm (by omega)
      have h12 : τ (j + 1) < τ (j + 2) := hτ_sm (by omega)
      set ε := min (δ_j (j + 1) / 2) (min ((τ (j + 1) - τ j) / 2) ((τ (j + 2) - τ (j + 1)) / 2))
      have hε : 0 < ε := lt_min (half_pos (hδj (j + 1)))
        (lt_min (half_pos (sub_pos.mpr h01)) (half_pos (sub_pos.mpr h12)))
      have hε_le1 : ε ≤ δ_j (j + 1) / 2 := min_le_left _ _
      have hε_le2 : ε ≤ (τ (j + 1) - τ j) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le3 : ε ≤ (τ (j + 2) - τ (j + 1)) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hleft_mem : τ (j + 1) - ε ∈ Set.Ioo (τ j) (τ (j + 1)) := ⟨by linarith, by linarith⟩
      have hright_mem : τ (j + 1) + ε ∈ Set.Ioo (τ (j + 1)) (τ (j + 1 + 1)) := by
        rw [hj2]; exact ⟨by linarith, by linarith⟩
      have hsub_ε : (τ (j + 1) - ε) - τ (j + 1) = -ε := by ring
      have hleft_δ : |(τ (j + 1) - ε) - τ (j + 1)| < δ_j (j + 1) := by
        rw [hsub_ε, abs_neg, abs_of_pos hε]; linarith
      have hright_δ : |(τ (j + 1) + ε) - τ (j + 1)| < δ_j (j + 1) := by
        rw [add_sub_cancel_left, abs_of_pos hε]; linarith
      have hL1 := (hright_lim j (τ (j + 1) - ε) hleft_mem).1
      have hR1 := (hright_lim (j + 1) (τ (j + 1) + ε) hright_mem).1
      have hstepL := hSj_step (j + 1) (τ (j + 1) - ε) hleft_δ
      have hstepR := hSj_step (j + 1) (τ (j + 1) + ε) hright_δ
      rcases lt_or_gt_of_ne (hSj_trans (j + 1)) with hneg | hpos
      · have hL2 := (hstepL.2.2.2 (by rw [hsub_ε]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε) hneg)).2
        have hR2 := (hstepR.2.2.1 (by rw [add_sub_cancel_left]; exact mul_neg_of_pos_of_neg hε hneg)).2
        have hL_eq := hL1.symm.trans hL2
        have hR_eq := hR1.symm.trans hR2
        have hdL : dir_j j = orthSphereMap (reflOrth (S_j (j + 1)).n (S_j (j + 1)).hn) (v_j (j + 1)) := congrArg Prod.snd hL_eq
        have hdR : dir_j (j + 1) = v_j (j + 1) := congrArg Prod.snd hR_eq
        refine ⟨?_, ?_⟩
        · have hpos_eq : pt_j j + (τ (j + 1) - ε - τ j) • (dir_j j).1 =
              pt_j (j + 1) + (-ε) • (dir_j j).1 := by
            have hfst := congrArg Prod.fst hL_eq
            dsimp only at hfst
            rw [hsub_ε] at hfst
            exact hfst.trans (by rw [hdL]; rfl)
          have : pt_j (j + 1) = pt_j j + (τ (j + 1) - ε - τ j) • (dir_j j).1 - (-ε) • (dir_j j).1 :=
            eq_sub_of_add_eq hpos_eq.symm
          rw [this]; module
        · rw [hdR, hdL]
          change (v_j (j + 1)).1 = orthApply (reflOrth (S_j (j + 1)).n (S_j (j + 1)).hn)
            (orthApply (reflOrth (S_j (j + 1)).n (S_j (j + 1)).hn) (v_j (j + 1)).1)
          rw [← orthApply_mul, double_reflOrth_mul_self, orthApply_one]
      · have hL2 := (hstepL.2.2.1 (by rw [hsub_ε]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hpos)).2
        have hR2 := (hstepR.2.2.2 (by rw [add_sub_cancel_left]; exact mul_pos hε hpos)).2
        have hL_eq := hL1.symm.trans hL2
        have hR_eq := hR1.symm.trans hR2
        have hdL : dir_j j = v_j (j + 1) := congrArg Prod.snd hL_eq
        have hdR : dir_j (j + 1) = orthSphereMap (reflOrth (S_j (j + 1)).n (S_j (j + 1)).hn) (v_j (j + 1)) := congrArg Prod.snd hR_eq
        refine ⟨?_, ?_⟩
        · have hpos_eq : pt_j j + (τ (j + 1) - ε - τ j) • (dir_j j).1 =
              pt_j (j + 1) + (-ε) • (dir_j j).1 := by
            have hfst := congrArg Prod.fst hL_eq
            dsimp only at hfst
            rw [hsub_ε] at hfst
            exact hfst.trans (by rw [hdL])
          have : pt_j (j + 1) = pt_j j + (τ (j + 1) - ε - τ j) • (dir_j j).1 - (-ε) • (dir_j j).1 :=
            eq_sub_of_add_eq hpos_eq.symm
          rw [this]; module
        · rw [hdR, hdL]; rfl
    -- Assemble `ch : BilliardFlightChain Q (π z)`!
    have h0_in : (0 : ℝ) ∈ Set.Ioo (τ 0) (τ 1) := ⟨hτ0_neg, hτ1_pos⟩
    have hπ0 := (hright_lim 0 0 h0_in).1
    rw [Φ_M.flow_zero] at hπ0
    let ch : BilliardFlightChain Q (π z) :=
      { time := τ
        point := pt_j
        dir := dir_j
        normal := fun j => (S_j j).n
        offset := fun j => ⟪(S_j j).n, pt_j j⟫_ℝ
        strictMono_time := hτ_sm
        unbounded_below := hτ_below
        unbounded_above := hτ_above
        zero_before := hτ0_neg
        zero_after := hτ1_pos
        on_facet := fun j => hSj_fp j
        flight := fun j => (hflight_and_spec j).1
        inside := fun j t h1 h2 => (hright_lim j t ⟨h1, h2⟩).2
        start_point := by simpa [zero_sub] using congrArg Prod.fst hπ0
        start_dir := by rw [hπ0]
        specular := fun j => by
          have h := (hflight_and_spec (j - 1)).2
          have hj : j - 1 + 1 = j := by ring
          simpa [hj] using h }
    refine ⟨ch, fun t => ?_, fun t htU => ?_, fun hz_m t ht12 => ?_⟩
    · change t ∈ T ↔ ∃ l : ℤ, t = τ l
      rw [← hτ_range]; exact ⟨fun ⟨l, hl⟩ => ⟨l, hl.symm⟩, fun ⟨l, hl⟩ => ⟨l, hl.symm⟩⟩
    · obtain ⟨j, hj_lo, hj_hi⟩ := (ch.existsUnique_interval Q t).exists
      have ht_ne : t ≠ τ j := fun h => hτ_mem j (h ▸ htU)
      have hj_lt : τ j < t := lt_of_le_of_ne hj_lo ht_ne.symm
      rw [ch.eval_eq_of_interval Q hj_lo hj_hi]
      exact (hright_lim j t ⟨hj_lt, hj_hi⟩).1
    · -- If `z ∈ U_m`, then on `(τ 0, τ 1)` we stay in `U_m`, so at `τ 1` we cross from `U_m` into `U₀`,
      -- hence for all `t ∈ (τ 1, τ 2)` we lie in `U₀`!
      have h01 : τ 0 < τ 1 := hτ_sm (by omega)
      have h12 : τ 1 < τ 2 := hτ_sm (by omega)
      have hsheet0 := (hlinear_on_gap (τ 0) (τ 1) h01 (hgap_j 0)).1
      have hsheet1 := (hlinear_on_gap (τ 1) (τ 2) h12 (hgap_j 1)).1
      have hall0_m : ∀ s ∈ Set.Ioo (τ 0) (τ 1), Φ_M.flow s z ∈ U_m := by
        rcases hsheet0 with h0 | hm
        · exfalso; exact Set.disjoint_left.mp hdisj_U (h0 0 h0_in) hz_m
        · exact hm
      set ε := min (δ_j 1 / 2) (min ((τ 1 - τ 0) / 2) ((τ 2 - τ 1) / 2))
      have hε : 0 < ε := lt_min (half_pos (hδj 1))
        (lt_min (half_pos (sub_pos.mpr h01)) (half_pos (sub_pos.mpr h12)))
      have hε_le1 : ε ≤ δ_j 1 / 2 := min_le_left _ _
      have hε_le2 : ε ≤ (τ 1 - τ 0) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le3 : ε ≤ (τ 2 - τ 1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hL_mem : τ 1 - ε ∈ Set.Ioo (τ 0) (τ 1) := ⟨by linarith, by linarith⟩
      have hR_mem : τ 1 + ε ∈ Set.Ioo (τ 1) (τ 2) := ⟨by linarith, by linarith⟩
      have hsub_ε : (τ 1 - ε) - τ 1 = -ε := by ring
      have hL_δ : |(τ 1 - ε) - τ 1| < δ_j 1 := by
        rw [hsub_ε, abs_neg, abs_of_pos hε]; linarith
      have hR_δ : |(τ 1 + ε) - τ 1| < δ_j 1 := by
        rw [add_sub_cancel_left, abs_of_pos hε]; linarith
      have hneg_v1 : ⟪(S_j 1).n, (v_j 1).1⟫_ℝ < 0 := by
        rcases lt_or_gt_of_ne (hSj_trans 1) with hneg | hpos
        · exact hneg
        · exfalso
          have h0 := ((hSj_step 1 (τ 1 - ε) hL_δ).2.2.1
            (by rw [hsub_ε]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hpos)).1
          exact Set.disjoint_left.mp hdisj_U h0 (hall0_m (τ 1 - ε) hL_mem)
      have hR_U0 : Φ_M.flow (τ 1 + ε) z ∈ U₀ :=
        ((hSj_step 1 (τ 1 + ε) hR_δ).2.2.1 (by rw [add_sub_cancel_left]; exact mul_neg_of_pos_of_neg hε hneg_v1)).1
      rcases hsheet1 with h0 | hm
      · exact h0 t ht12
      · exfalso; exact Set.disjoint_left.mp hdisj_U hR_U0 (hm (τ 1 + ε) hR_mem)
  -- Step 7: Immediate consequence: for every `t`, `π (Φ_M.flow t z) = billiardFlowMap Q t (π z)` for `ν`-a.e. `z`!
  have hπ_billiard : ∀ t : ℝ, (fun z => π (Φ_M.flow t z)) =ᵐ[ν] (fun z => billiardFlowMap Q t (π z)) := by
    intro t
    have hseam_t : ν (Φ_M.flow t ⁻¹' (U₀ ∪ U_m)ᶜ) = 0 := by
      rw [(Φ_M.measurePreserving t).measure_preimage (hU₀_open.union hUm_open).isClosed_compl.measurableSet.nullMeasurableSet]
      exact hν_seam
    have hae_R : ∀ᵐ z ∂ν, z ∈ ℛ_Q := by rw [ae_iff]; exact hℛ_Q_null
    have hae_t : ∀ᵐ z ∂ν, Φ_M.flow t z ∈ U₀ ∪ U_m := by rw [ae_iff]; exact hseam_t
    filter_upwards [hae_R, hae_t] with z hzR hzt
    obtain ⟨ch, _, heval, _⟩ := hflight_of_ℛQ z hzR
    rw [heval t hzt, billiardFlowMap_eq_eval Q ch t]
  -- Step 8: Define `+`-sheet lift `ι_+ : BilliardPhase (k + 2) → UnitTangent M` and `Φ_Q`!
  let x₀_reg : MReg M := ⟨c₀.invFun x_def, Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo (hc₀_tgt.symm ▸ hx_def))⟩
  let z_ut_def : UnitTangent M := utMk M c₀ hc₀ x₀_reg (c₀.invMapsTo (hc₀_tgt.symm ▸ hx_def)) v_def
  let ι_plus : BilliardPhase (k + 2) → UnitTangent M := fun p =>
    if hp : p.1 ∈ interior Q.carrier then
      let x : MReg M := ⟨c₀.invFun p.1, Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo (hc₀_tgt.symm ▸ hp))⟩
      utMk M c₀ hc₀ x (c₀.invMapsTo (hc₀_tgt.symm ▸ hp)) p.2
    else z_ut_def
  have hι_meas : Measurable ι_plus := by
    refine measurable_of_isOpen fun W hW => ?_
    let S_int : Set (BilliardPhase (k + 2)) := interior Q.carrier ×ˢ Set.univ
    have hS_open : IsOpen S_int := isOpen_interior.prod isOpen_univ
    let g_int : S_int → { x : MReg M // x.1 ∈ c₀.source } × Metric.sphere (0 : EuclideanVec (k + 2)) 1 :=
      fun p => (⟨⟨c₀.invFun p.1.1, Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo (hc₀_tgt.symm ▸ p.2.1))⟩,
        c₀.invMapsTo (hc₀_tgt.symm ▸ p.2.1)⟩, p.1.2)
    have hg_cont : Continuous g_int := by
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtypeVal)
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact c₀.continuousOn_invFun.comp_continuous (continuous_fst.comp continuous_subtypeVal)
        (fun p => hc₀_tgt.symm ▸ p.2.1)
    have hcomp_cont : Continuous (fun p : S_int => ι_plus p.1) := by
      have heq : (fun p : S_int => ι_plus p.1) =
          (fun xv : { x : MReg M // x.1 ∈ c₀.source } × Metric.sphere (0 : EuclideanVec (k + 2)) 1 =>
            utMk M c₀ hc₀ xv.1.1 xv.1.2 xv.2) ∘ g_int := by
        funext ⟨p, hp⟩; simp [ι_plus, hp.1, g_int]
      rw [heq]; exact (continuous_utMk M hc₀).comp hg_cont
    have hpre_split : ι_plus ⁻¹' W =
        (Subtype.val '' ((fun p : S_int => ι_plus p.1) ⁻¹' W)) ∪
        (S_intᶜ ∩ if z_ut_def ∈ W then Set.univ else ∅) := by
      ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hp : p.1 ∈ interior Q.carrier
      · have hpS : p ∈ S_int := ⟨hp, trivial⟩
        simp only [hpS, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => ⟨⟨p, hpS⟩, h, rfl⟩, fun ⟨⟨q, _⟩, hq, heq⟩ => heq ▸ hq⟩
      · have hpS : p ∉ S_int := fun h => hp h.1
        simp only [ι_plus, hp, ↓reduceDIte, hpS, not_false_eq_true, true_and]
        constructor
        · intro h; right; simp [h]
        · rintro (⟨⟨q, hq⟩, _, rfl⟩ | h)
          · exact absurd hq hpS
          · split_ifs at h with hdef; exact hdef; exact absurd h (Set.notMem_empty _)
    rw [hpre_split]
    refine MeasurableSet.union ?_ (hS_open.isClosed_compl.measurableSet.inter (by split_ifs <;> simp))
    exact (hS_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hcomp_cont)).measurableSet
  have hπ_ι : ∀ p : BilliardPhase (k + 2), p.1 ∈ interior Q.carrier → π (ι_plus p) = p := fun p hp => by
    have hsrc : (utProj M (ι_plus p)).1 ∈ c₀.source := by
      simp only [ι_plus, hp, ↓reduceDIte]; exact c₀.invMapsTo (hc₀_tgt.symm ▸ hp)
    simp only [π, hsrc, ↓reduceDIte]
    have hto : c₀.toFun (utProj M (ι_plus p)).1 = p.1 := by
      simp only [ι_plus, hp, ↓reduceDIte]; exact c₀.right_inv p.1 (hc₀_tgt.symm ▸ hp)
    have hvel : (utChartEquiv M c₀ hc₀ ⟨ι_plus p, hsrc⟩).2 = p.2 := by
      simp only [ι_plus, hp, ↓reduceDIte]
      exact congrArg Prod.snd (utChartEquiv_utMk M hc₀ _ _ p.2)
    exact Prod.ext hto hvel
  have hι_qmp : QuasiMeasurePreserving ι_plus (billiardMeasure Q) ν := by
    refine ⟨hι_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hνE => ?_⟩
    have hsub : ι_plus ⁻¹' E ∩ (interior Q.carrier ×ˢ Set.univ) ⊆
        { p ∈ interior Q.carrier ×ˢ Set.univ | ι_plus p ∈ E } := fun _ h => ⟨h.2, h.1⟩
    -- Notice `ι_plus ⁻¹' E ∩ (interior Q.carrier ×ˢ Set.univ)` has `billiardMeasure Q` = `2 * ν (E ∩ U₀) = 0`!
    have hbm_int : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ)ᶜ = 0 := by
      have h1 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ) = 1 := by
        unfold billiardMeasure
        rw [Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply_self, ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne]
      have hsum := measure_add_measure_compl (μ := billiardMeasure Q) (s := interior Q.carrier ×ˢ Set.univ)
        (isOpen_interior.measurableSet.prod MeasurableSet.univ)
      rw [h1, measure_univ] at hsum
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
    let A := ι_plus ⁻¹' E ∩ (interior Q.carrier ×ˢ Set.univ)
    have hA_meas : MeasurableSet A := (hE.preimage hι_meas).inter (isOpen_interior.measurableSet.prod MeasurableSet.univ)
    have hA_sub : A ⊆ c₀.target ×ˢ Set.univ := by rw [hc₀_tgt]; exact Set.inter_subset_right
    have hpre_A : { z | ∃ hz : (utProj M z).1 ∈ c₀.source,
        (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) ∈ A } ⊆ E := by
      rintro z ⟨hz0, hzA⟩
      have hzeq : ι_plus (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz0⟩).2) = z := by
        have hmem : c₀.toFun (utProj M z).1 ∈ interior Q.carrier := hc₀_tgt ▸ c₀.mapsTo hz0
        simp only [ι_plus, hmem, ↓reduceDIte]
        have hx_eq : (⟨c₀.invFun (c₀.toFun (utProj M z).1),
            Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo (hc₀_tgt.symm ▸ hmem))⟩ : MReg M) = utProj M z :=
          Subtype.ext (c₀.left_inv _ hz0)
        have h1 : (utChartEquiv M c₀ hc₀).symm (⟨⟨c₀.invFun (c₀.toFun (utProj M z).1),
            Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo (hc₀_tgt.symm ▸ hmem))⟩,
            c₀.invMapsTo (hc₀_tgt.symm ▸ hmem)⟩,
            (utChartEquiv M c₀ hc₀ ⟨z, hz0⟩).2) = ⟨z, hz0⟩ := by
          have hpair : (⟨⟨c₀.invFun (c₀.toFun (utProj M z).1),
              Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo (hc₀_tgt.symm ▸ hmem))⟩,
              c₀.invMapsTo (hc₀_tgt.symm ▸ hmem)⟩ : { x : MReg M // x.1 ∈ c₀.source }) = ⟨utProj M z, hz0⟩ :=
            Subtype.ext hx_eq
          rw [hpair]; exact (utChartEquiv M c₀ hc₀).symm_apply_apply ⟨z, hz0⟩
        exact congrArg Subtype.val h1
      rw [← hzeq]; exact hzA.1
    have hνA0 : (M.core.vol Set.univ)⁻¹ * (volume.prod (sphereProbMeasure (k + 2))) A = 0 := by
      rw [← hν_chart' c₀ hc₀ A hA_meas hA_sub]
      exact measure_mono_null hpre_A hνE
    have hvolA0 : (volume.prod (sphereProbMeasure (k + 2))) A = 0 := by
      rw [hvol_univ, mul_eq_zero] at hνA0
      refine hνA0.resolve_left ?_
      rw [ENNReal.inv_eq_zero]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hV_lt_top.ne
    have hbmA0 : billiardMeasure Q A = 0 := by
      unfold billiardMeasure
      rw [Measure.prod_apply hA_meas, lintegral_smul_measure, smul_eq_mul]
      have h0 : ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' A) ∂volume = 0 := by
        rw [← Measure.prod_apply hA_meas]; exact hvolA0
      have hle : ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' A) ∂(volume.restrict (interior Q.carrier)) ≤
          ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' A) ∂volume :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      have hle0 : ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' A) ∂(volume.restrict (interior Q.carrier)) = 0 :=
        nonpos_iff_eq_zero.mp (h0 ▸ hle)
      rw [hle0, mul_zero]
    rw [Measure.map_apply hι_meas hE,
      show ι_plus ⁻¹' E = A ∪ (ι_plus ⁻¹' E ∩ (interior Q.carrier ×ˢ Set.univ)ᶜ) by ext p; by_cases h : p ∈ interior Q.carrier ×ˢ Set.univ <;> simp [A, h]]
    exact measure_union_null hbmA0 (measure_mono_null Set.inter_subset_right hbm_int)
  -- Define `Φ_Q`!
  let flowQ : ℝ → BilliardPhase (k + 2) → BilliardPhase (k + 2) := fun t p =>
    if t = 0 then p else π (Φ_M.flow t (ι_plus p))
  have hflowQ_meas : ∀ t, Measurable (flowQ t) := fun t => by
    dsimp only [flowQ]; split_ifs
    · exact measurable_id
    · exact hπ_meas.comp ((Φ_M.measurable_flow t).comp hι_meas)
  have hbm_int : ∀ᵐ p ∂(billiardMeasure Q), p.1 ∈ interior Q.carrier := by
    rw [ae_iff]
    have h1 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ) = 1 := by
      unfold billiardMeasure
      rw [Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply_self, ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne]
    have hsum := measure_add_measure_compl (μ := billiardMeasure Q) (s := interior Q.carrier ×ˢ Set.univ) (isOpen_interior.measurableSet.prod MeasurableSet.univ)
    rw [h1, measure_univ] at hsum
    have h0 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ)ᶜ = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
    exact measure_mono_null (t := (interior Q.carrier ×ˢ Set.univ)ᶜ) (fun p hp hmem => hp hmem.1) h0
  have hflight_ae : ∀ᵐ p ∂billiardMeasure Q, Nonempty (BilliardFlightChain Q p) := by
    have hgood : ∀ᵐ z ∂ν, z ∈ ℛ_Q := by rw [ae_iff]; exact hℛ_Q_null
    filter_upwards [hι_qmp.ae hgood, hbm_int] with p hgood' hp
    obtain ⟨ch,_⟩ := hflight_of_ℛQ (ι_plus p) hgood'
    rw [← hπ_ι p hp]
    exact ⟨ch⟩
  have hflowQ_billiard : ∀ t : ℝ, flowQ t =ᵐ[billiardMeasure Q] billiardFlowMap Q t := by
    intro t
    by_cases ht : t = 0
    · subst ht; exact Filter.Eventually.of_forall fun p => by simp [flowQ, billiardFlowMap_zero]
    ·
      filter_upwards [hι_qmp.ae (hπ_billiard t), hbm_int] with p hp1 hp2
      simp only [flowQ, ht, ↓reduceIte]
      rw [hp1, hπ_ι p hp2]
  have hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[ν] flowQ t ∘ π := by
    intro t
    filter_upwards [hπ_billiard t, hπ.quasiMeasurePreserving.ae (hflowQ_billiard t)] with z hz1 hz2
    exact hz1.trans hz2.symm
  have hflowQ_mp : ∀ t : ℝ, MeasurePreserving (flowQ t) (billiardMeasure Q) (billiardMeasure Q) := by
    intro t
    refine ⟨hflowQ_meas t, ?_⟩
    ext A hA
    rw [Measure.map_apply (hflowQ_meas t) hA, ← hπ.measure_preimage (hA.preimage (hflowQ_meas t)).nullMeasurableSet]
    have heq_set : (π ⁻¹' (flowQ t ⁻¹' A) : Set (UnitTangent M)) =ᵐ[ν] (Φ_M.flow t ⁻¹' (π ⁻¹' A) : Set (UnitTangent M)) := by
      filter_upwards [hcomm t] with z hz
      dsimp only [Function.comp_apply] at hz
      change (flowQ t (π z) ∈ A) ↔ (π (Φ_M.flow t z) ∈ A); rw [← hz]
    rw [measure_congr heq_set, (Φ_M.measurePreserving t).measure_preimage (hA.preimage hπ_meas).nullMeasurableSet,
      hπ.measure_preimage hA.nullMeasurableSet]
  have hflowQ_add : ∀ s t : ℝ, flowQ (s + t) =ᵐ[billiardMeasure Q] flowQ s ∘ flowQ t := by
    intro s t
    have hcomp_ae : (fun z => flowQ (s + t) (π z)) =ᵐ[ν] (fun z => flowQ s (flowQ t (π z))) := by
      filter_upwards [hcomm (s + t), Φ_M.flow_add s t, (Φ_M.measurePreserving t).quasiMeasurePreserving.ae (hcomm s),
        hcomm t] with z hst hadd hs ht
      calc flowQ (s + t) (π z) = π (Φ_M.flow (s + t) z) := hst.symm
        _ = π (Φ_M.flow s (Φ_M.flow t z)) := congrArg π hadd
        _ = flowQ s (π (Φ_M.flow t z)) := hs
        _ = flowQ s (flowQ t (π z)) := congrArg (flowQ s) ht
    have hmeas_diff : MeasurableSet { p : BilliardPhase (k + 2) | flowQ (s + t) p ≠ flowQ s (flowQ t p) } :=
      (measurableSet_eq_fun (hflowQ_meas (s + t)) ((hflowQ_meas s).comp (hflowQ_meas t))).compl
    rw [Filter.EventuallyEq, ae_iff]
    change billiardMeasure Q { p | flowQ (s + t) p ≠ flowQ s (flowQ t p) } = 0
    rw [← hπ.measure_preimage hmeas_diff.nullMeasurableSet]
    exact hcomp_ae
  let Φ_Q : MeasurePreservingFlow (BilliardPhase (k + 2)) (billiardMeasure Q) :=
    { flow := flowQ
      measurable_flow := hflowQ_meas
      measurePreserving := hflowQ_mp
      flow_zero := fun p => by simp [flowQ]
      flow_add := hflowQ_add }
  refine ⟨Φ_Q, π, hπ, hcomm, hflowQ_billiard, hflight_ae, hπ_U₀, ?_⟩
  -- Step 9: Deck-involution characterization (Conjunct (5))!
  intro e_M he_M f
  set c_f : Lp ℂ 2 (sphereProbMeasure (k + 2)) := (e_M f).1
  -- Show `Γp := orientPreservingSubgroup (facetReflectionGroup Q)` is countable!
  have hΓp_count : Countable (orientPreservingSubgroup (facetReflectionGroup Q)) := by
    have hsub : facetReflectionGroup Q ≤
        Subgroup.closure (Set.range fun i : Fin m => reflOrth (hyp_n i) (hhyp_unit i)) := by
      rw [facetReflectionGroup, reflectionSubgroup, Subgroup.closure_le]
      rintro _ ⟨n, ⟨hn_unit, h, x, r, hr, hfr, hnx, hball⟩, rfl⟩
      have hinside : ∀ y ∈ Metric.ball x (2 * (r / 2)), ⟪n, y - x⟫_ℝ < 0 → y ∈ interior Q.carrier := fun y hy hlt => by
        rw [hball y (by simpa [show 2 * (r / 2) = r by ring] using hy)]; rw [inner_sub_right, hnx] at hlt; linarith
      have hbdry : ∀ y ∈ Metric.ball x (2 * (r / 2)), ⟪n, y - x⟫_ℝ = 0 → y ∈ frontier Q.carrier := fun y hy h0 => by
        have hy' : y ∈ Metric.ball x r := by simpa [show 2 * (r / 2) = r by ring] using hy
        have hny : ⟪n, y⟫_ℝ = h := by rw [inner_sub_right, hnx] at h0; linarith
        refine ⟨?_, fun hy_int => by linarith [(hball y hy').mp hy_int]⟩
        apply subset_closure
        rw [← Q.closure_interior_eq, Metric.mem_closure_iff]; intro ε hε
        set δ := min (ε / 2) ((r - dist y x) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hy')))
        refine ⟨y - δ • n, (hball _ ?_).mpr ?_, ?_⟩
        · rw [Metric.mem_ball]
          have h1 : dist (y - δ • n) y = δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn_unit, mul_one]
          linarith [dist_triangle (y - δ • n) y x, min_le_right (ε / 2) ((r - dist y x) / 2)]
        · rw [inner_sub_right, hny, inner_smul_right, real_inner_self_eq_norm_sq, hn_unit]; linarith
        · rw [dist_comm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hn_unit, mul_one]
          linarith [min_le_left (ε / 2) ((r - dist y x) / 2)]
      obtain ⟨⟨i₀, hi₀⟩, _, _⟩ := local_hemisphere_hyperplane_and_facet Q hyp_n hyp_h hhyp_unit hhyp_dist hhyp_compat
        hn_unit (half_pos hr) hinside hbdry
      -- Hence `n = ± hyp_n i₀`, so `reflOrth n hn_unit = reflOrth (hyp_n i₀) (hhyp_unit i₀)`!
      have hSn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn_unit]; norm_num
      have hH_eq : { y | ⟪n, y⟫_ℝ = h } = { y | ⟪hyp_n i₀, y⟫_ℝ = hyp_h i₀ } := by
        rw [← hi₀]; ext y; simp only [Set.mem_ofPred_eq, inner_sub_right, hnx, sub_eq_zero]
      have hmem2 : ⟪hyp_n i₀, h • n⟫_ℝ = hyp_h i₀ := by
        have h1 : h • n ∈ { y | ⟪n, y⟫_ℝ = h } := by
          change ⟪n, h • n⟫_ℝ = h; rw [inner_smul_right, hSn1, mul_one]
        rw [hH_eq] at h1; exact h1
      have hdir : ∀ w, ⟪n, w⟫_ℝ = 0 → ⟪hyp_n i₀, w⟫_ℝ = 0 := fun w hw => by
        have h1 : h • n + w ∈ { y | ⟪n, y⟫_ℝ = h } := by
          change ⟪n, h • n + w⟫_ℝ = h; rw [inner_add_right, inner_smul_right, hSn1, mul_one, hw, add_zero]
        rw [hH_eq] at h1
        change ⟪hyp_n i₀, h • n + w⟫_ℝ = hyp_h i₀ at h1
        rw [inner_add_right, hmem2] at h1; linarith
      set c := ⟪n, hyp_n i₀⟫_ℝ
      let w := hyp_n i₀ - c • n
      have hww : ⟪w, w⟫_ℝ = 0 := by
        have hw1 : ⟪n, w⟫_ℝ = 0 := by
          change ⟪n, hyp_n i₀ - c • n⟫_ℝ = 0
          rw [inner_sub_right, inner_smul_right, hSn1, mul_one]; ring
        have hw2 : ⟪hyp_n i₀, w⟫_ℝ = 0 := hdir w hw1
        calc ⟪w, w⟫_ℝ = ⟪hyp_n i₀ - c • n, w⟫_ℝ := rfl
          _ = ⟪hyp_n i₀, w⟫_ℝ - c * ⟪n, w⟫_ℝ := by rw [inner_sub_left, inner_smul_left]; simp
          _ = 0 := by rw [hw1, hw2]; ring
      have hni_eq : hyp_n i₀ = c • n := sub_eq_zero.mp (inner_self_eq_zero.mp hww)
      have hc_abs : |c| = 1 := by
        have := congrArg norm hni_eq
        rw [hhyp_unit i₀, norm_smul, Real.norm_eq_abs, hn_unit, mul_one] at this; exact this.symm
      have hrefl_eq : reflOrth n hn_unit = reflOrth (hyp_n i₀) (hhyp_unit i₀) := by
        apply Subtype.ext; apply Units.ext; ext u
        change (orthApply (reflOrth n hn_unit) u) _ = (orthApply (reflOrth (hyp_n i₀) (hhyp_unit i₀)) u) _
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with hc1 | hcm1
        · have hne : n = hyp_n i₀ := by rw [hni_eq, hc1, one_smul]
          simp [reflOrth_apply, hne]
        · have hne : n = -hyp_n i₀ := by rw [hni_eq, hcm1, neg_one_smul, neg_neg]
          simp [reflOrth_apply, hne, inner_neg_left]
      rw [hrefl_eq]; exact Subgroup.subset_closure ⟨i₀, rfl⟩
    have hcount := (countable_subgroup_closure_finite (Set.finite_range _)).mono (show (facetReflectionGroup Q : Set _) ⊆ _ from fun _ hx => hsub hx)
    exact (hcount.mono (fun g (hg : g ∈ orientPreservingSubgroup (facetReflectionGroup Q)) => hg.1)).to_subtype
  -- Velocity transport on `M` lies in `Γ^+(Q)`!
  have hvel_Γp : ∀ z ∈ ℛ, ∀ (c₁ : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc₁ : c₁ ∈ M.charts)
      (h₁ : (utProj M z).1 ∈ c₁.source) (t₀ : ℝ)
      (c₂ : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc₂ : c₂ ∈ M.charts)
      (h₂ : (utProj M (Φ_M.flow t₀ z)).1 ∈ c₂.source),
      ∃ g ∈ orientPreservingSubgroup (facetReflectionGroup Q),
        (utChartEquiv M c₂ hc₂ ⟨Φ_M.flow t₀ z, h₂⟩).2 =
          orthSphereMap g (utChartEquiv M c₁ hc₁ ⟨z, h₁⟩).2 := by
    intro z hz c₁ hc₁ h₁ t₀ c₂ hc₂ h₂
    let Γp := orientPreservingSubgroup (facetReflectionGroup Q)
    set v₁ := (utChartEquiv M c₁ hc₁ ⟨z, h₁⟩).2
    let P_t : ℝ → Prop := fun t => ∃ (c : FlatChart M.core.Carrier M.core.Sigma (k + 2)) (hc : c ∈ M.charts)
      (ht : (utProj M (Φ_M.flow t z)).1 ∈ c.source),
      ∃ g ∈ Γp, (utChartEquiv M c hc ⟨Φ_M.flow t z, ht⟩).2 = orthSphereMap g v₁
    have hP_chart : ∀ t c (hc : c ∈ M.charts) (ht : (utProj M (Φ_M.flow t z)).1 ∈ c.source),
        P_t t ↔ ∃ g ∈ Γp, (utChartEquiv M c hc ⟨Φ_M.flow t z, ht⟩).2 = orthSphereMap g v₁ := by
      intro t c hc ht; constructor
      · rintro ⟨c', hc', ht', g, hg, hv⟩
        obtain ⟨r, R, tr, hr, hRΓ, hsub, heq⟩ := htrans_all c' hc' c hc (utProj M (Φ_M.flow t z)).1 ⟨ht', ht⟩
        refine ⟨R * g, Γp.mul_mem hRΓ hg, ?_⟩
        rw [utChartEquiv_snd_change M hc' hc ht' ht, chartRot_eq_of_local M hc' hc ⟨ht', ht⟩ hRΓ.2 hr tr hsub heq, hv]
        exact Subtype.ext rfl
      · rintro ⟨g, hg, hv⟩; exact ⟨c, hc, ht, g, hg, hv⟩
    have hP_clopen : IsClopen { t : ℝ | P_t t } := by
      have hloc : ∀ t : ℝ, ∃ δ > 0, ∀ s, |s - t| < δ → (P_t s ↔ P_t t) := by
        intro t
        obtain ⟨c, hc, ht⟩ := M.oriented_atlas.1 (utProj M (Φ_M.flow t z)).1 (utProj M (Φ_M.flow t z)).2
        obtain ⟨δ, hδ, hline⟩ := hℛ_line z hz t c hc ht
        refine ⟨δ, hδ, fun s hs => ?_⟩
        obtain ⟨hs_src, _, hvs⟩ := hline s hs
        rw [hP_chart s c hc hs_src, hP_chart t c hc ht, hvs]
      refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
      · rw [Metric.isOpen_iff]; intro t ht; obtain ⟨δ, hδ, hiff⟩ := hloc t
        exact ⟨δ, hδ, fun s hs hPs => ht ((hiff s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).mp hPs)⟩
      · rw [Metric.isOpen_iff]; intro t ht; obtain ⟨δ, hδ, hiff⟩ := hloc t
        exact ⟨δ, hδ, fun s hs => (hiff s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).mpr ht⟩
    have h0_mem : (0 : ℝ) ∈ { t : ℝ | P_t t } :=
      ⟨c₁, hc₁, by simpa [Φ_M.flow_zero] using h₁, 1, Γp.one_mem, by
        apply Subtype.ext; simp [Φ_M.flow_zero, v₁]⟩
    have huniv : { t : ℝ | P_t t } = Set.univ := by
      rcases isClopen_iff.mp hP_clopen with hemp | huniv
      · exfalso; rw [hemp] at h0_mem; exact h0_mem
      · exact huniv
    exact (hP_chart t₀ c₂ hc₂ h₂).mp (by change t₀ ∈ { t : ℝ | P_t t }; rw [huniv]; trivial)
  -- Helper: pull back an a.e. statement on `S^{k+1}` to `U₀` or `U_m`!
  have hae_pull_U₀ : ∀ {P_v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 → Prop},
      (∀ᵐ v ∂(sphereProbMeasure (k + 2)), P_v v) →
      ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c₀.source), P_v (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2 := by
    intro P_v hPv
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hPv)
    have hA_meas : MeasurableSet (c₀.target ×ˢ N) := c₀.isOpen_target.measurableSet.prod hN_meas
    have hν0 : ν { z | ∃ hz : (utProj M z).1 ∈ c₀.source,
        (c₀.toFun (utProj M z).1, (utChartEquiv M c₀ hc₀ ⟨z, hz⟩).2) ∈ c₀.target ×ˢ N } = 0 := by
      rw [hν_chart' c₀ hc₀ _ hA_meas (Set.prod_mono Subset.rfl (Set.subset_univ _)),
        Measure.prod_prod, hN_zero, mul_zero, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hν0
    push Not at hz
    rcases hz with ⟨hz0, hnotP⟩
    exact ⟨hz0, c₀.mapsTo hz0, hN_sub hnotP⟩
  have hae_pull_Um : ∀ {P_v : Metric.sphere (0 : EuclideanVec (k + 2)) 1 → Prop},
      (∀ᵐ v ∂(sphereProbMeasure (k + 2)), P_v v) →
      ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c_minus.source), P_v (utChartEquiv M c_minus hc_minus ⟨z, hz⟩).2 := by
    intro P_v hPv
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hPv)
    have hA_meas : MeasurableSet (c_minus.target ×ˢ N) := c_minus.isOpen_target.measurableSet.prod hN_meas
    have hν0 : ν { z | ∃ hz : (utProj M z).1 ∈ c_minus.source,
        (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hz⟩).2) ∈ c_minus.target ×ˢ N } = 0 := by
      rw [hν_chart' c_minus hc_minus _ hA_meas (Set.prod_mono Subset.rfl (Set.subset_univ _)),
        Measure.prod_prod, hN_zero, mul_zero, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hν0
    push Not at hz
    rcases hz with ⟨hzm, hnotP⟩
    exact ⟨hzm, c_minus.mapsTo hzm, hN_sub hnotP⟩
  -- Key lemma: `f.1 z = c_f (utChartEquiv c_minus z).2` for `ν`-a.e. `z ∈ U_m`!
  have hf_on_Um : ∀ᵐ z ∂ν, ∀ (hz : (utProj M z).1 ∈ c_minus.source),
      f.1 z = c_f (utChartEquiv M c_minus hc_minus ⟨z, hz⟩).2 := by
    have hf_inv_Q : ∀ q : ℚ, ∀ᵐ z ∂ν, f.1 (Φ_M.flow (q : ℝ) z) = f.1 z := by
      intro q
      have hft := f.2 (q : ℝ)
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] at hft
      have h1 := Lp.coeFn_compMeasurePreserving f.1 (Φ_M.measurePreserving (q : ℝ))
      have h2 : (Φ_M.koopmanOp (q : ℝ) f.1 : UnitTangent M → ℂ) =ᵐ[ν] (f.1 : UnitTangent M → ℂ) := by rw [hft]
      filter_upwards [h1, h2] with z hz1 hz2
      exact hz1.symm.trans hz2
    have h1 := ae_all_iff.mpr hf_inv_Q
    have h2 := ae_all_iff.mpr fun q : ℚ => (Φ_M.measurePreserving (q : ℝ)).quasiMeasurePreserving.ae (he_M f)
    have h3 := ae_all_iff.mpr fun g : orientPreservingSubgroup (facetReflectionGroup Q) =>
      hae_pull_Um ((e_M f).2 g.1 (subset_closure g.2))
    have hR_ae : ∀ᵐ z ∂ν, z ∈ ℛ_Q := by rw [ae_iff]; exact hℛ_Q_null
    filter_upwards [h1, h2, h3, hR_ae] with z hz1 hz2 hz3 hzR hzm
    obtain ⟨ch, _, _, hcross⟩ := hflight_of_ℛQ z hzR
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (ch.strictMono_time (lt_add_one 1))
    have hq_U0 : (utProj M (Φ_M.flow (q : ℝ) z)).1 ∈ c₀.source :=
      hcross (by change (utProj M (Φ_M.flow 0 z)).1 ∈ c_minus.source; rw [Φ_M.flow_zero]; exact hzm) (q : ℝ) ⟨hq1, hq2⟩
    obtain ⟨g, hg, hv_eq⟩ := hvel_Γp z hzR.1.1 c_minus hc_minus hzm (q : ℝ) c₀ hc₀ hq_U0
    calc f.1 z = f.1 (Φ_M.flow (q : ℝ) z) := (hz1 q).symm
      _ = c_f (utChartEquiv M c₀ hc₀ ⟨Φ_M.flow (q : ℝ) z, hq_U0⟩).2 := hz2 q hq_U0
      _ = c_f (orthSphereMap g (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2) := by rw [hv_eq]
      _ = c_f (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2 := hz3 ⟨g, hg⟩ hzm
  -- Now prove both directions of Conjunct (5)!
  constructor
  · -- `(→)` If `g ∈ E_0(Φ_Q)` pulls back to `f`, then `c_f (orthSphereMap J v) = c_f v` a.e.!
    rintro ⟨g, hg⟩
    have hfg : (f.1 : UnitTangent M → ℂ) =ᵐ[ν] fun z => g.1 (π z) := by
      have h1 : f.1 = MeasurePreservingFlow.lpPullback π hπ g.1 := (congrArg Subtype.val hg).symm
      rw [h1]
      exact Lp.coeFn_compMeasurePreserving g.1 hπ
    -- From `U₀`: `g.1 (x, v) = c_f v` for `billiardMeasure Q`-a.e. `(x, v)`!
    have hg_U0 : ∀ᵐ p ∂(billiardMeasure Q), g.1 p = c_f p.2 := by
      have hbm_int : ∀ᵐ p ∂(billiardMeasure Q), p.1 ∈ interior Q.carrier := by
        rw [ae_iff]
        have h1 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ) = 1 := by
          unfold billiardMeasure
          rw [Measure.prod_prod, measure_univ, mul_one, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply_self, ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne]
        have hsum := measure_add_measure_compl (μ := billiardMeasure Q) (s := interior Q.carrier ×ˢ Set.univ) (isOpen_interior.measurableSet.prod MeasurableSet.univ)
        rw [h1, measure_univ] at hsum
        have h0 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ)ᶜ = 0 :=
          (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
        exact measure_mono_null (t := (interior Q.carrier ×ˢ Set.univ)ᶜ) (fun p hp hm => hp hm.1) h0
      filter_upwards [hι_qmp.ae hfg, hι_qmp.ae (he_M f), hbm_int] with p hp1 hp2 hp_int
      have hsrc : (utProj M (ι_plus p)).1 ∈ c₀.source := by
        simp only [ι_plus, hp_int, ↓reduceDIte]; exact c₀.invMapsTo (hc₀_tgt.symm ▸ hp_int)
      have hvel : (utChartEquiv M c₀ hc₀ ⟨ι_plus p, hsrc⟩).2 = p.2 := by
        simp only [ι_plus, hp_int, ↓reduceDIte]; exact congrArg Prod.snd (utChartEquiv_utMk M hc₀ _ _ p.2)
      calc g.1 p = g.1 (π (ι_plus p)) := by rw [hπ_ι p hp_int]
        _ = f.1 (ι_plus p) := hp1.symm
        _ = c_f (utChartEquiv M c₀ hc₀ ⟨ι_plus p, hsrc⟩).2 := hp2 hsrc
        _ = c_f p.2 := by rw [hvel]
    -- From `U_m`: `g.1 (π z) = c_f (orthSphereMap J (π z).2)` on `U_m`, hence `g.1 p = c_f (orthSphereMap J p.2)` a.e.!
    have hae_Um_g : ∀ᵐ z ∂ν, ∀ hzm : (utProj M z).1 ∈ c_minus.source,
        g.1 (π z) = c_f (orthSphereMap J (π z).2) := by
      filter_upwards [hfg, hf_on_Um] with z hz1 hz2 hzm
      have hvel : orthSphereMap J (π z).2 = (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2 := by
        rw [hπ_Um z hzm]; simp only [J_phase, hJ_sph_invol]
      rw [← hz1, hz2 hzm, hvel]
    -- Transfer `g.1 p = c_f (orthSphereMap J p.2)` to `billiardMeasure Q` via `c_minus` chart formula!
    have hμ_space_prob : IsProbabilityMeasure ((volume (interior Q.carrier))⁻¹ • volume.restrict (interior Q.carrier)) := by
      constructor; simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne
    have hsnd_mp_Q : MeasurePreserving (Prod.snd : BilliardPhase (k + 2) → Metric.sphere (0 : EuclideanVec (k + 2)) 1)
        (billiardMeasure Q) (sphereProbMeasure (k + 2)) := MeasureTheory.measurePreserving_snd
    have hmeas_g : AEStronglyMeasurable (fun p : BilliardPhase (k + 2) => g.1 p) (billiardMeasure Q) :=
      Lp.aestronglyMeasurable g.1
    have hmeas_cf : AEStronglyMeasurable (fun p : BilliardPhase (k + 2) => c_f (orthSphereMap J p.2)) (billiardMeasure Q) :=
      (Lp.aestronglyMeasurable c_f).comp_quasiMeasurePreserving
        ((measurePreserving_orthSphereMap J).comp hsnd_mp_Q).quasiMeasurePreserving
    let g_mk := hmeas_g.mk _
    let cf_mk := hmeas_cf.mk _
    let Bad_eq : Set (BilliardPhase (k + 2)) := { p | g_mk p ≠ cf_mk p } ∩ (interior Q.carrier ×ˢ Set.univ)
    have hBad_eq_meas : MeasurableSet Bad_eq :=
      (measurableSet_eq_fun hmeas_g.stronglyMeasurable_mk.measurable hmeas_cf.stronglyMeasurable_mk.measurable).compl.inter
        (isOpen_interior.measurableSet.prod MeasurableSet.univ)
    have hBad_eq_null : billiardMeasure Q Bad_eq = 0 := by
      have hν_Bad : ν { z | ∃ hzm : (utProj M z).1 ∈ c_minus.source,
          (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2) ∈ J_phase ⁻¹' Bad_eq } = 0 := by
        have hae1 := hπ.quasiMeasurePreserving.ae hmeas_g.ae_eq_mk
        have hae2 := hπ.quasiMeasurePreserving.ae hmeas_cf.ae_eq_mk
        have hall : ∀ᵐ z ∂ν, ¬ ∃ hzm : (utProj M z).1 ∈ c_minus.source,
            (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2) ∈ J_phase ⁻¹' Bad_eq := by
          filter_upwards [hae1, hae2, hae_Um_g] with z hz1 hz2 hz3 ⟨hzm, hmem⟩
          have hπz : J_phase (c_minus.toFun (utProj M z).1, (utChartEquiv M c_minus hc_minus ⟨z, hzm⟩).2) = π z :=
            (hπ_Um z hzm).symm
          have hmem' : π z ∈ Bad_eq := by rwa [← hπz]
          exact hmem'.1 (hz1.symm.trans ((hz3 hzm).trans hz2))
        simpa [ae_iff] using hall
      have hJ_sub : J_phase ⁻¹' Bad_eq ⊆ c_minus.target ×ˢ Set.univ := by
        rintro ⟨y, v⟩ ⟨_, hy, _⟩; rw [hc_m_tgt]; exact ⟨⟨orthApply J y, hy, hJ_invol y⟩, trivial⟩
      rw [hν_chart' c_minus hc_minus _ (hBad_eq_meas.preimage hJ_phase_cont.measurable) hJ_sub,
        hJ_phase_mp.measure_preimage hBad_eq_meas.nullMeasurableSet, hvol_univ, mul_eq_zero] at hν_Bad
      have hvol0 : (volume.prod (sphereProbMeasure (k + 2))) Bad_eq = 0 :=
        hν_Bad.resolve_left (by rw [ENNReal.inv_eq_zero]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hV_lt_top.ne)
      unfold billiardMeasure
      rw [Measure.prod_apply hBad_eq_meas, lintegral_smul_measure, smul_eq_mul]
      have h0 : ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' Bad_eq) ∂volume = 0 := by
        rw [← Measure.prod_apply hBad_eq_meas]; exact hvol0
      have hle : ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' Bad_eq) ∂(volume.restrict (interior Q.carrier)) ≤
          ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' Bad_eq) ∂volume :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      have hle0 : ∫⁻ x, sphereProbMeasure (k + 2) (Prod.mk x ⁻¹' Bad_eq) ∂(volume.restrict (interior Q.carrier)) = 0 :=
        nonpos_iff_eq_zero.mp (h0 ▸ hle)
      rw [hle0, mul_zero]
    have hg_Um : ∀ᵐ p ∂(billiardMeasure Q), g.1 p = c_f (orthSphereMap J p.2) := by
      have hbm_int : ∀ᵐ p ∂(billiardMeasure Q), p.1 ∈ interior Q.carrier := by
        rw [ae_iff]
        have h1 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ) = 1 := by
          unfold billiardMeasure
          rw [Measure.prod_prod, measure_univ, mul_one, smul_apply, smul_eq_mul,
            Measure.restrict_apply_self, ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne]
        have hsum := measure_add_measure_compl (μ := billiardMeasure Q) (s := interior Q.carrier ×ˢ Set.univ) (isOpen_interior.measurableSet.prod MeasurableSet.univ)
        rw [h1, measure_univ] at hsum
        have h0 : billiardMeasure Q (interior Q.carrier ×ˢ Set.univ)ᶜ = 0 :=
          (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum)
        exact measure_mono_null (t := (interior Q.carrier ×ˢ Set.univ)ᶜ) (fun p hp hm => hp hm.1) h0
      have hnotBad : ∀ᵐ p ∂(billiardMeasure Q), p ∉ Bad_eq := by rw [ae_iff]; simpa using hBad_eq_null
      filter_upwards [hmeas_g.ae_eq_mk, hmeas_cf.ae_eq_mk, hbm_int, hnotBad] with p h1 h2 hint hnb
      have heq : g_mk p = cf_mk p := by by_contra hne; exact hnb ⟨hne, hint, trivial⟩
      exact h1.trans (heq.trans h2.symm)
    have hprod_ae : ∀ᵐ p ∂(billiardMeasure Q), c_f (orthSphereMap J p.2) = c_f p.2 := by
      filter_upwards [hg_U0, hg_Um] with p h0 hm; exact hm.symm.trans h0
    -- Project from `billiardMeasure Q = μ_space.prod (sphereProbMeasure (k + 2))` via `hsnd_mp_Q`!
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hprod_ae)
    have hmeas_c1 : AEStronglyMeasurable (fun v => c_f (orthSphereMap J v)) (sphereProbMeasure (k + 2)) :=
      (Lp.aestronglyMeasurable c_f).comp_quasiMeasurePreserving (measurePreserving_orthSphereMap J).quasiMeasurePreserving
    have hmeas_c2 : AEStronglyMeasurable (fun v => c_f v) (sphereProbMeasure (k + 2)) :=
      Lp.aestronglyMeasurable c_f
    let D_v : Set (Metric.sphere (0 : EuclideanVec (k + 2)) 1) := { v | hmeas_c1.mk _ v ≠ hmeas_c2.mk _ v }
    have hDv_meas : MeasurableSet D_v :=
      (measurableSet_eq_fun hmeas_c1.stronglyMeasurable_mk.measurable hmeas_c2.stronglyMeasurable_mk.measurable).compl
    have hDv_null : sphereProbMeasure (k + 2) D_v = 0 := by
      rw [← hsnd_mp_Q.measure_preimage hDv_meas.nullMeasurableSet]
      have hae_Dv : ∀ᵐ p ∂(billiardMeasure Q), p ∉ Prod.snd ⁻¹' D_v := by
        filter_upwards [hprod_ae, hsnd_mp_Q.quasiMeasurePreserving.ae hmeas_c1.ae_eq_mk,
          hsnd_mp_Q.quasiMeasurePreserving.ae hmeas_c2.ae_eq_mk] with p hp h1 h2 hmem
        exact hmem (h1.symm.trans (hp.trans h2))
      have h0 := ae_iff.mp hae_Dv
      convert h0 using 2
      ext p; simp
    have hnotDv : ∀ᵐ v ∂(sphereProbMeasure (k + 2)), v ∉ D_v := by rw [ae_iff]; simpa using hDv_null
    filter_upwards [hmeas_c1.ae_eq_mk, hmeas_c2.ae_eq_mk, hnotDv] with v h1 h2 hnv
    have heq : hmeas_c1.mk _ v = hmeas_c2.mk _ v := by by_contra hne; exact hnv hne
    exact h1.trans (heq.trans h2.symm)
  · -- `(←)` If `c_f (orthSphereMap J v) = c_f v` a.e., define `g₀ := lpPullback Prod.snd c_f`!
    intro hJ_inv
    have hsnd_mp : MeasurePreserving (Prod.snd : BilliardPhase (k + 2) → Metric.sphere (0 : EuclideanVec (k + 2)) 1)
        (billiardMeasure Q) (sphereProbMeasure (k + 2)) := by
      let μ_space := (volume (interior Q.carrier))⁻¹ • volume.restrict (interior Q.carrier)
      haveI : IsProbabilityMeasure μ_space := by
        constructor; simp only [μ_space, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        exact ENNReal.inv_mul_cancel hV_ne0 hV_lt_top.ne
      exact MeasureTheory.measurePreserving_snd
    let g₀ : Lp ℂ 2 (billiardMeasure Q) := MeasurePreservingFlow.lpPullback Prod.snd hsnd_mp c_f
    have hpull_eq : MeasurePreservingFlow.lpPullback π hπ g₀ = f.1 := by
      apply Lp.ext
      have h1 := Lp.coeFn_compMeasurePreserving g₀ hπ
      have h2 := hπ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving c_f hsnd_mp)
      have h3 := hae_pull_Um hJ_inv
      have hU_ae : ∀ᵐ z ∂ν, z ∈ U₀ ∪ U_m := by rw [ae_iff]; exact hν_seam
      filter_upwards [h1, h2, he_M f, hf_on_Um, h3, hU_ae] with z hz1 hz2 hU0 hUm hJ_m hU
      change (Lp.compMeasurePreserving π hπ g₀ : UnitTangent M → ℂ) z = f.1 z
      rw [hz1]
      change (Lp.compMeasurePreserving Prod.snd hsnd_mp c_f : BilliardPhase (k + 2) → ℂ) (π z) = f.1 z
      rw [hz2]
      rcases hU with h0 | hm
      · rw [hU0 h0, hπ_U₀ z h0]; rfl
      · rw [hUm hm, hπ_Um z hm]; exact hJ_m hm
    have hg₀_mem : g₀ ∈ Φ_Q.eigenspace 0 := by
      intro t
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
      apply (MeasurePreservingFlow.lpPullback π hπ).injective
      rw [← MeasurePreservingFlow.koopmanOp_lpPullback Φ_M Φ_Q π hπ hcomm t g₀, hpull_eq]
      have hft := f.2 t
      simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] using hft
    exact ⟨⟨g₀, hg₀_mem⟩, Subtype.ext hpull_eq⟩

/-- `polytope_double_dynamics` in its original form (projection of the canonical version). -/
theorem polytope_double_dynamics {k : ℕ} (Q : BoundedPolytope (k + 2) (by omega))
    (B : PolytopeDoubleData Q)
    (ν : Measure (UnitTangent B.toFlatConeMfd)) [IsProbabilityMeasure ν]
    (Φ_M : MeasurePreservingFlow (UnitTangent B.toFlatConeMfd) ν)
    (hν_chart : ∀ (c : FlatChart B.toFlatConeMfd.core.Carrier B.toFlatConeMfd.core.Sigma (k + 2))
      (hc : c ∈ B.toFlatConeMfd.charts) (A : Set (BilliardPhase (k + 2))),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj B.toFlatConeMfd z).1 ∈ c.source),
            (c.toFun (utProj B.toFlatConeMfd z).1, (utChartEquiv B.toFlatConeMfd c hc ⟨z, hz⟩).2) ∈ A } =
        (B.toFlatConeMfd.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure (k + 2))) A))
    (ℛ : Set (UnitTangent B.toFlatConeMfd)) (hℛ_meas : MeasurableSet ℛ) (hℛ_null : ν ℛᶜ = 0)
    (hℛ_inv : ∀ t : ℝ, Φ_M.flow t ⁻¹' ℛ = ℛ)
    (hℛ_line : ∀ z ∈ ℛ, ∀ t₀ : ℝ,
      ∀ (c : FlatChart B.toFlatConeMfd.core.Carrier B.toFlatConeMfd.core.Sigma (k + 2))
        (hc : c ∈ B.toFlatConeMfd.charts)
        (h₀ : (utProj B.toFlatConeMfd (Φ_M.flow t₀ z)).1 ∈ c.source),
      ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
        ∃ (ht : (utProj B.toFlatConeMfd (Φ_M.flow t z)).1 ∈ c.source),
          let v₀ := (utChartEquiv B.toFlatConeMfd c hc ⟨Φ_M.flow t₀ z, h₀⟩).2
          c.toFun (utProj B.toFlatConeMfd (Φ_M.flow t z)).1 =
            c.toFun (utProj B.toFlatConeMfd (Φ_M.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
          (utChartEquiv B.toFlatConeMfd c hc ⟨Φ_M.flow t z, ht⟩).2 = v₀) :
    letI : IsProbabilityMeasure (billiardMeasure Q) := billiardMeasure_isProbabilityMeasure Q
    ∃ (Φ_Q : MeasurePreservingFlow (BilliardPhase (k + 2)) (billiardMeasure Q))
      (π : UnitTangent B.toFlatConeMfd → BilliardPhase (k + 2))
      (hπ : MeasurePreserving π ν (billiardMeasure Q))
      (hcomm : ∀ t : ℝ, π ∘ Φ_M.flow t =ᵐ[ν] Φ_Q.flow t ∘ π),
      (∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure Q] billiardFlowMap Q t) ∧
      (∀ (e_M : Φ_M.eigenspace 0 ≃ₗᵢ[ℂ]
          sphereInvariantSubspace (k + 2) (orientPreservingSubgroup (facetReflectionGroup Q)).topologicalClosure),
        (∀ f : Φ_M.eigenspace 0,
          ∀ᵐ z ∂ν, ∀ (hz : (utProj B.toFlatConeMfd z).1 ∈ B.c₀.source),
            f.1 z = (e_M f).1 (utChartEquiv B.toFlatConeMfd B.c₀ B.hc₀ ⟨z, hz⟩).2) →
        (∀ f : Φ_M.eigenspace 0,
          (∃ g : Φ_Q.eigenspace 0,
            MeasurePreservingFlow.eigenspace_pullback Φ_M Φ_Q π hπ hcomm 0 g = f) ↔
          ∀ᵐ v ∂(sphereProbMeasure (k + 2)),
            (e_M f).1 (orthSphereMap (reflOrth B.n₀ B.hn₀) v) = (e_M f).1 v)) := by
  obtain ⟨Φ_Q, π, hπ, hcomm, h1, _, _, h2⟩ := polytope_double_dynamics_canonical Q B ν Φ_M
    hν_chart ℛ hℛ_meas hℛ_null hℛ_inv hℛ_line
  exact ⟨Φ_Q, π, hπ, hcomm, h1, h2⟩

/-- Almost every starting point has a complete specular flight chain. -/
theorem billiard_flights_ae {d : ℕ} {hd : 2 ≤ d} (Q : BoundedPolytope d hd) :
    ∀ᵐ p ∂billiardMeasure Q, Nonempty (BilliardFlightChain Q p) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k + 2 := ⟨d-2, by omega⟩
  obtain ⟨B⟩ := exists_polytope_double_data Q
  let M := B.toFlatConeMfd
  obtain ⟨ν, hν, Φ, hchart, _, ℛ, hm, hn, hi, hl, _⟩ :=
    exists_liouville_and_geodesic_flow M (flatBounds M)
  obtain ⟨_, _, _, _, _, hreg, _⟩ := polytope_double_dynamics_canonical Q B ν Φ hchart ℛ hm hn hi hl
  exact hreg

end PolytopeDoubleDynamics

end PolyhedralBilliards

end
