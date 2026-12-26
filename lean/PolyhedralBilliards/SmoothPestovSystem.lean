-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovMfd
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Flat Pestov System on `SM°` (Section 3, Lemma 3.1)

Proves:
1. Dimension-free Euclidean integration by parts `ibp_euclidean` via dominated convergence
   and translation invariance of Lebesgue measure (`integral_add_right_eq_self`).
2. Algebra, uniqueness, and smooth-cutoff product rule for `HasWeakGrad`, plus exact `L²` energy
   identity `eLpNorm_gradOnM_eq` linking `gradOnM M ψ` to `spatialGradNormSqOnM M ψ`.
3. Smooth compactly supported scalar and tangential vector-field submodules
   `SmoothScalarSubmodule` and `SmoothTanVecSubmodule` on `SM°`, instantiation of
   `FlatPestovSystem` (`mfdPestovSystem`), `HarmonicMode` for every smooth harmonic mode,
   and all-dimension smooth mode Pestov identities `(P1)`, `(P2)`, `(P3)`, `(P3-d3)`, `(P2-d2)`,
   and pairwise adjointness `(X_+)^* = -X_-`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

/-! ## Section 1: Dimension-Free Euclidean Integration by Parts -/

section EuclideanIBP

/-- For any `h ∈ C_c^1(ℝ^d, ℂ)` and any direction `v : ℝ^d`, `∫ y, fderiv ℝ h y v = 0`.
    Proved directly by applying dominated convergence to the difference quotients
    `(h (y + (n+1)⁻¹ • v) - h y) / (n+1)⁻¹`, whose integrals vanish identically by
    translation invariance of Lebesgue measure (`integral_add_right_eq_self`). -/
theorem integral_fderiv_eq_zero_of_hasCompactSupport {d : ℕ}
    {h : EuclideanVec d → ℂ} (hh_cd : ContDiff ℝ (1 : WithTop ℕ∞) h)
    (hh_supp : HasCompactSupport h) (v : EuclideanVec d) :
    ∫ y : EuclideanVec d, fderiv ℝ h y v = 0 := by
  have hfd_cont : Continuous (fderiv ℝ h) := hh_cd.continuous_fderiv one_ne_zero
  have hfd_supp : HasCompactSupport (fderiv ℝ h) := hh_supp.fderiv ℝ
  obtain ⟨C₀, hC₀⟩ := hfd_cont.bounded_above_of_compact_support hfd_supp
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hfd_le : ∀ y : EuclideanVec d, ‖fderiv ℝ h y‖ ≤ C := fun y =>
    (hC₀ y).trans (le_max_left C₀ 0)
  obtain ⟨R, hR⟩ := hh_supp.isBounded.subset_closedBall (0 : EuclideanVec d)
  set R₁ : ℝ := max R 0 + ‖v‖
  set B : Set (EuclideanVec d) := Metric.closedBall (0 : EuclideanVec d) R₁
  -- Difference quotients `F n y = (n+1) * (h (y + (n+1)⁻¹ • v) - h y)`
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_le1 : ∀ n, t n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let F : ℕ → EuclideanVec d → ℂ := fun n y => (((t n)⁻¹ : ℝ) : ℂ) * (h (y + t n • v) - h y)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (continuous_const.mul ((hh_cd.continuous.comp (continuous_id.add continuous_const)).sub
      hh_cd.continuous)).aestronglyMeasurable
  -- Integrable dominating function `B.indicator (fun _ => C * ‖v‖)`
  let bound : EuclideanVec d → ℝ := B.indicator (fun _ => C * ‖v‖)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hF_bound : ∀ n, ∀ᵐ y ∂volume, ‖F n y‖ ≤ bound y := fun n => Eventually.of_forall fun y => by
    by_cases hy : y ∈ B
    · dsimp only [bound]
      rw [Set.indicator_of_mem hy]
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos n))]
      have hmvt : ‖h (y + t n • v) - h y‖ ≤ C * ‖(y + t n • v) - y‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hh_cd.differentiable one_ne_zero z)
          (fun z _ => hfd_le z) convex_univ (Set.mem_univ _) (Set.mem_univ _)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hmvt
      calc (t n)⁻¹ * ‖h (y + t n • v) - h y‖
          ≤ (t n)⁻¹ * (C * (t n * ‖v‖)) := mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr (ht_pos n)).le
        _ = C * ‖v‖ := by field_simp [(ht_pos n).ne']
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hy1 : y ∉ tsupport h := fun hmem => by
        have := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at this
        have : R ≤ max R 0 := le_max_left R 0
        linarith [norm_nonneg v]
      have hy2 : y + t n • v ∉ tsupport h := fun hmem => by
        have hle := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖y‖ - ‖t n • v‖ ≤ ‖y + t n • v‖ := by
          have := norm_sub_le (y + t n • v) (t n • v)
          rw [add_sub_cancel_right] at this
          linarith
        rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le] at htri
        have htv : t n * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) (ht_le1 n)
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport hy1, image_eq_zero_of_notMem_tsupport hy2,
        sub_self, mul_zero, norm_zero]
  -- Pointwise convergence `F n y → fderiv ℝ h y v`
  have hF_lim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (fderiv ℝ h y v)) :=
    Eventually.of_forall fun y => by
      have hderiv : HasDerivAt (fun s : ℝ => h (y + s • v)) (fderiv ℝ h y v) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
        have h2 : HasFDerivAt h (fderiv ℝ h y) (y + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact ((hh_cd.differentiable one_ne_zero) y).hasFDerivAt
        exact h2.comp_hasDerivAt 0 h1
      have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv
      have ht_nhds : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => (ht_pos n).ne'⟩
        simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hcomp := hsl.comp ht_nhds
      refine hcomp.congr fun n => ?_
      simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul, add_zero, F]
      rw [Complex.real_smul]
  -- Every `∫ y, F n y = 0` by translation invariance!
  have hF_int0 : ∀ n, ∫ y : EuclideanVec d, F n y = 0 := fun n => by
    have hh_int : Integrable h volume := hh_cd.continuous.integrable_of_hasCompactSupport hh_supp
    have hshift_int : Integrable (fun y : EuclideanVec d => h (y + t n • v)) volume :=
      hh_int.comp_add_right (t n • v)
    dsimp only [F]
    rw [integral_const_mul, integral_sub hshift_int hh_int,
      MeasureTheory.integral_add_right_eq_self h (t n • v), sub_self, mul_zero]
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  simp_rw [hF_int0] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Dimension-free Euclidean integration by parts on `ℝ^d`:
    for `f, g ∈ C^1(ℝ^d, ℂ)` with `HasCompactSupport (fun y => f y * g y)` and any `v : ℝ^d`,
    `∫ y, fderiv ℝ f y v * g y = - ∫ y, f y * fderiv ℝ g y v`. -/
theorem ibp_euclidean {d : ℕ} {f g : EuclideanVec d → ℂ}
    (hf : ContDiff ℝ (1 : WithTop ℕ∞) f) (hg : ContDiff ℝ (1 : WithTop ℕ∞) g)
    (hsupp : HasCompactSupport (fun y => f y * g y)) (v : EuclideanVec d) :
    ∫ y : EuclideanVec d, fderiv ℝ f y v * g y = - ∫ y : EuclideanVec d, f y * fderiv ℝ g y v := by
  have hfg_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => f y * g y) := hf.mul hg
  have hzero := integral_fderiv_eq_zero_of_hasCompactSupport hfg_cd hsupp v
  have hprod : (fun y : EuclideanVec d => fderiv ℝ (fun z => f z * g z) y v) =
      fun y => fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := by
    ext y
    have h1 := ((hf.differentiable one_ne_zero y).hasFDerivAt.fun_mul
      (hg.differentiable one_ne_zero y).hasFDerivAt).fderiv
    have h2 := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L v) h1
    simpa [add_comm, mul_comm] using h2
  rw [hprod] at hzero
  have hint1 : Integrable (fun y => fderiv ℝ f y v * g y) volume := by
    have hcont : Continuous (fun y => fderiv ℝ f y v * g y) :=
      ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hf.continuous_fderiv one_ne_zero)).mul hg.continuous
    refine hcont.integrable_of_hasCompactSupport ?_
    have hsub : Function.support (fun y => fderiv ℝ f y v * g y) ⊆ tsupport (fun y => f y * g y) := by
      intro y hy
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      by_contra hnot
      have hopen : IsOpen (tsupport (fun z => f z * g z))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hgz_ne : ∀ᶠ z in 𝓝 y, g z ≠ 0 :=
        hg.continuous.continuousAt.eventually_ne hy.2
      have hfg0 : ∀ᶠ z in 𝓝 y, f z * g z = 0 := by
        filter_upwards [hopen.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport (f := fun z => f z * g z) (show z ∉ tsupport (fun z => f z * g z) from hz)
      have hf0 : f =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hgz_ne, hfg0] with z hz1 hz2
        exact (mul_eq_zero.mp hz2).resolve_right hz1
      have hfd0 : fderiv ℝ f y = 0 := by rw [hf0.fderiv_eq]; simp
      exact hy.1 (by rw [hfd0]; simp)
    exact hsupp.of_isClosed_subset isClosed_closure (closure_minimal hsub (isClosed_tsupport _))
  have hint2 : Integrable (fun y => f y * fderiv ℝ g y v) volume := by
    have hcont : Continuous (fun y => f y * fderiv ℝ g y v) :=
      hf.continuous.mul ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hg.continuous_fderiv one_ne_zero))
    refine hcont.integrable_of_hasCompactSupport ?_
    have hsub : Function.support (fun y => f y * fderiv ℝ g y v) ⊆ tsupport (fun y => f y * g y) := by
      intro y hy
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
      by_contra hnot
      have hopen : IsOpen (tsupport (fun z => f z * g z))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hfz_ne : ∀ᶠ z in 𝓝 y, f z ≠ 0 :=
        hf.continuous.continuousAt.eventually_ne hy.1
      have hfg0 : ∀ᶠ z in 𝓝 y, f z * g z = 0 := by
        filter_upwards [hopen.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport (f := fun z => f z * g z) (show z ∉ tsupport (fun z => f z * g z) from hz)
      have hg0 : g =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hfz_ne, hfg0] with z hz1 hz2
        exact (mul_eq_zero.mp hz2).resolve_left hz1
      have hfd0 : fderiv ℝ g y = 0 := by rw [hg0.fderiv_eq]; simp
      exact hy.2 (by rw [hfd0]; simp)
    exact hsupp.of_isClosed_subset isClosed_closure (closure_minimal hsub (isClosed_tsupport _))
  rw [integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end EuclideanIBP

/-! ## Section 2: `HasWeakGrad` Algebra, Uniqueness, and Smooth-Cutoff Product Rule -/

section WeakGradProps

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Pullback of a real scalar function `ψ : MReg M → ℝ` into a flat chart `c`. -/
noncomputable def chartScalarR (c : FlatChart M.core.Carrier M.core.Sigma d)
    (ψ : MReg M → ℝ) (y : EuclideanVec d) : ℝ :=
  if hy : y ∈ c.target then
    ψ ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
  else 0

/-- Smoothness of `chartScalarR` on `c.target` from `IsSmoothCompactOnM`. -/
lemma IsSmoothCompactOnM.contDiffOn_chartScalarR {ψ : MReg M → ℝ}
    (hψ : IsSmoothCompactOnM M ψ) {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartScalarR M c ψ) c.target := hψ.2 c hc

/-- `SO(d)` covariance of the spatial gradient of `ψ : MReg M → ℝ` across overlapping flat charts. -/
lemma fderiv_chartScalarR_transition {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d} (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : MReg M} (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source) (w : EuclideanVec d) :
    fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (orthApply (chartRot M c₁ c₂ x.1) w) =
      fderiv ℝ (chartScalarR M c₁ ψ) (c₁.toFun x.1) w := by
  have huniq := flatChart_transition_unique M hc₁ hc₂ ⟨hx₁, hx₂⟩
  set R : OrthGroup (EuclideanVec d) := chartRot M c₁ c₂ x.1
  have hR_spec : R ∈ SpecialOrthGroup (EuclideanVec d) ∧
      ∃ (r : ℝ) (t : EuclideanVec d), 0 < r ∧ Metric.ball x.1 r ⊆ c₁.source ∩ c₂.source ∧
        ∀ z ∈ Metric.ball x.1 r, c₂.toFun z = orthApply R (c₁.toFun z) + t := by
    have : R = Classical.choose huniq.exists := by
      simp only [R, chartRot, hc₁, hc₂, Set.mem_inter_iff, hx₁, hx₂, and_self, ↓reduceDIte]
    rw [this]; exact Classical.choose_spec huniq.exists
  rcases hR_spec.2 with ⟨r, t, hr, hsub, haff⟩
  -- Pull back `ball x.1 r` through `c₁.invFun` to get a neighborhood of `y₁ = c₁.toFun x.1`
  set y₁ : EuclideanVec d := c₁.toFun x.1
  set y₂ : EuclideanVec d := c₂.toFun x.1
  have hy₁_t : y₁ ∈ c₁.target := c₁.mapsTo hx₁
  have hopen : IsOpen (c₁.target ∩ c₁.invFun ⁻¹' Metric.ball x.1 r) := by
    have hcont : ContinuousOn c₁.invFun c₁.target := c₁.continuousOn_invFun
    exact hcont.isOpen_inter_preimage c₁.isOpen_target Metric.isOpen_ball
  have hy₁_mem : y₁ ∈ c₁.target ∩ c₁.invFun ⁻¹' Metric.ball x.1 r := by
    refine ⟨hy₁_t, ?_⟩
    rw [Set.mem_preimage, c₁.left_inv x.1 hx₁]
    exact Metric.mem_ball_self hr
  -- On this neighborhood, `chartScalarR M c₂ ψ (orthApply R y + t) = chartScalarR M c₁ ψ y`!
  have hev : (fun y : EuclideanVec d => chartScalarR M c₂ ψ (orthApply R y + t)) =ᶠ[𝓝 y₁]
      chartScalarR M c₁ ψ := by
    filter_upwards [hopen.mem_nhds hy₁_mem] with y ⟨hyt, hyb⟩
    have hz1 : c₁.invFun y ∈ c₁.source := (hsub hyb).1
    have hz2 : c₁.invFun y ∈ c₂.source := (hsub hyb).2
    have haff_y : c₂.toFun (c₁.invFun y) = orthApply R y + t := by
      have := haff (c₁.invFun y) hyb
      rwa [c₁.right_inv y hyt] at this
    have hy2t : orthApply R y + t ∈ c₂.target := by
      rw [← haff_y]; exact c₂.mapsTo hz2
    simp only [chartScalarR, hyt, hy2t, ↓reduceDIte]
    have hinv_eq : c₂.invFun (orthApply R y + t) = c₁.invFun y := by
      rw [← haff_y, c₂.left_inv _ hz2]
    congr 1
    exact Subtype.ext hinv_eq
  have haff_x : y₂ = orthApply R y₁ + t := haff x.1 (Metric.mem_ball_self hr)
  have hdiff2 : DifferentiableAt ℝ (chartScalarR M c₂ ψ) (orthApply R y₁ + t) := by
    rw [← haff_x]
    exact ((hψ.2 c₂ hc₂).contDiffAt (c₂.isOpen_target.mem_nhds (c₂.mapsTo hx₂))).differentiableAt
      (by simp)
  have hlin : HasFDerivAt (fun y : EuclideanVec d => orthApply R y + t) R.1.val.toContinuousLinearMap y₁ :=
    (R.1.val.toContinuousLinearMap.hasFDerivAt (x := y₁)).add_const t
  have hcomp := (hdiff2.hasFDerivAt.comp y₁ hlin).fderiv
  have heq := congrArg (fun L : EuclideanVec d →L[ℝ] ℝ => L w) (hev.fderiv_eq.symm.trans hcomp)
  rw [← haff_x] at heq
  exact heq.symm

/-- For any real continuous linear functional `L : EuclideanVec d →L[ℝ] ℝ`,
    `‖L‖² = ∑ a : Fin d, (L (eVec d a))²`. -/
lemma opNorm_sq_eq_sum_eVec_sq {d : ℕ} (L : EuclideanVec d →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ a : Fin d, (L (eVec d a)) ^ 2 := by
  set v : EuclideanVec d := (InnerProductSpace.toDual ℝ (EuclideanVec d)).symm L
  have hnorm : ‖L‖ = ‖v‖ := by
    rw [← (InnerProductSpace.toDual ℝ (EuclideanVec d)).symm.norm_map L]
  have hcoord : ∀ a : Fin d, L (eVec d a) = v a := fun a => by
    have h1 : L (eVec d a) = (InnerProductSpace.toDual ℝ (EuclideanVec d)) v (eVec d a) := by
      simp [v]
    rw [h1]
    exact inner_eVec_right v a
  rw [hnorm, ← sum_coord_sq_eq_norm_sq v]
  refine Finset.sum_congr rfl fun a _ => by rw [hcoord a]

/-- `spatialGradNormSqOnM M ψ x` equals `∑ a, (∂_a (chartScalarR c ψ) (c x))²` in ANY flat chart `c`! -/
lemma spatialGradNormSqOnM_eq_chart {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {x : MReg M} (hx : x.1 ∈ c.source) :
    spatialGradNormSqOnM M ψ x =
      ∑ a : Fin d, (fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1) (eVec d a)) ^ 2 := by
  unfold spatialGradNormSqOnM
  dsimp only
  set c₀ := Classical.choose (M.oriented_atlas.1 x.1 x.2)
  have hc₀_spec := Classical.choose_spec (M.oriented_atlas.1 x.1 x.2)
  have hc₀ : c₀ ∈ M.charts := hc₀_spec.1
  have hx₀ : x.1 ∈ c₀.source := hc₀_spec.2
  rw [← opNorm_sq_eq_sum_eVec_sq]
  -- Both `fderiv (chartScalarR c₀ ψ)` and `fderiv (chartScalarR c ψ)` differ by precomposition with `R ∈ O(d)`,
  -- hence have equal operator norm!
  set R := chartRot M c₀ c x.1
  have hcomp_eq : fderiv ℝ (chartScalarR M c₀ ψ) (c₀.toFun x.1) =
      (fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)).comp R.1.val.toContinuousLinearMap := by
    ext w
    exact (fderiv_chartScalarR_transition M hψ hc₀ hc hx₀ hx w).symm
  have hdef : (fun y : EuclideanVec d =>
      if hy : y ∈ c₀.target then ψ ⟨c₀.invFun y, Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo hy)⟩ else 0) =
      chartScalarR M c₀ ψ := rfl
  rw [hdef, hcomp_eq]
  congr 1
  have hle1 : ‖(fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)).comp R.1.val.toContinuousLinearMap‖ ≤
      ‖fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    change ‖fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1) (orthApply R w)‖ ≤ _
    calc ‖fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1) (orthApply R w)‖
        ≤ ‖fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)‖ * ‖orthApply R w‖ :=
          (fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)).le_opNorm _
      _ = ‖fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)‖ * ‖w‖ := by rw [haar_orthApply_norm]
  have hle2 : ‖fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)‖ ≤
      ‖(fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)).comp R.1.val.toContinuousLinearMap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    have hrew : fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1) w =
        ((fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)).comp R.1.val.toContinuousLinearMap) (orthApply R⁻¹ w) := by
      change fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1) w =
        fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1) (orthApply R (orthApply R⁻¹ w))
      rw [← haar_orthApply_mul, mul_inv_cancel, haar_orthApply_one]
    rw [hrew]
    calc _ ≤ ‖(fderiv ℝ (chartScalarR M c ψ) (c.toFun x.1)).comp R.1.val.toContinuousLinearMap‖ *
          ‖orthApply R⁻¹ w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [haar_orthApply_norm]
  exact le_antisymm hle1 hle2

/-- Covariant spatial gradient `∇_x ψ : UnitTangent M → ℂ^d` of `ψ : MReg M → ℝ` in the `frameChart` frame. -/
noncomputable def gradOnM (ψ : MReg M → ℝ) (z : UnitTangent M) : EuclideanSpace ℂ (Fin d) :=
  let c := frameChart M (utProj M z)
  WithLp.toLp 2 (fun a : Fin d =>
    (fderiv ℝ (chartScalarR M c ψ) (c.toFun (utProj M z).1) (eVec d a) : ℂ))

/-- In ANY chart `c ∈ M.charts`, rotating `gradOnM M ψ z` by `frameToChartRot M c z` gives
    the exact coordinate gradient `(∂_a (chartScalarR M c ψ) (c x))`! -/
lemma orthApplyC_frameToChartRot_gradOnM {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {z : UnitTangent M} (hz : (utProj M z).1 ∈ c.source) (a : Fin d) :
    orthApplyC (frameToChartRot M c z) (gradOnM M ψ z) a =
      (fderiv ℝ (chartScalarR M c ψ) (c.toFun (utProj M z).1) (eVec d a) : ℂ) := by
  set c₀ := frameChart M (utProj M z)
  have hc₀ : c₀ ∈ M.charts := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  set R := frameToChartRot M c z
  rw [orthApplyC_apply, orthApplyCLinear_apply]
  have hsum : ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) *
        (fderiv ℝ (chartScalarR M c₀ ψ) (c₀.toFun (utProj M z).1) (eVec d b) : ℂ) =
      ((∑ b : Fin d, (orthApply R (eVec d b) a) *
        fderiv ℝ (chartScalarR M c₀ ψ) (c₀.toFun (utProj M z).1) (eVec d b) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun b _ => (Complex.ofReal_mul _ _).symm
  change ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) *
      (fderiv ℝ (chartScalarR M c₀ ψ) (c₀.toFun (utProj M z).1) (eVec d b) : ℂ) = _
  rw [hsum]
  congr 1
  -- Express `R⁻¹ e_a = ∑ b, (R e_b)_a • e_b` by orthogonality of `R`!
  have hinv_e : orthApply R⁻¹ (eVec d a) = ∑ b : Fin d, (orthApply R (eVec d b) a) • eVec d b := by
    ext k
    have hcoord : (∑ b : Fin d, (orthApply R (eVec d b) a) • eVec d b) k = orthApply R (eVec d k) a := by
      change EuclideanSpace.proj k (∑ b : Fin d, (orthApply R (eVec d b) a) • eVec d b) = _
      rw [map_sum, Finset.sum_eq_single k]
      · simp [EuclideanSpace.proj, eVec_apply]
      · intro b _ hbk; simp [EuclideanSpace.proj, eVec_apply, Ne.symm hbk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hcoord]
    have hip1 : orthApply R⁻¹ (eVec d a) k = ⟪orthApply R⁻¹ (eVec d a), eVec d k⟫_ℝ :=
      (inner_eVec_right _ k).symm
    have hip2 : orthApply R (eVec d k) a = ⟪eVec d a, orthApply R (eVec d k)⟫_ℝ := by
      rw [real_inner_comm, inner_eVec_right]
    rw [hip1, hip2, ← haar_orthApply_inner R (orthApply R⁻¹ (eVec d a)) (eVec d k),
      ← haar_orthApply_mul, mul_inv_cancel, haar_orthApply_one]
  have htr := fderiv_chartScalarR_transition M hψ hc₀ hc hx₀ hz (orthApply R⁻¹ (eVec d a))
  have hRR : orthApply R (orthApply R⁻¹ (eVec d a)) = eVec d a := by
    rw [← haar_orthApply_mul, mul_inv_cancel, haar_orthApply_one]
  change fderiv ℝ (chartScalarR M c ψ) (c.toFun (utProj M z).1) (orthApply R (orthApply R⁻¹ (eVec d a))) = _ at htr
  rw [hRR, hinv_e, map_sum] at htr
  simp_rw [map_smul, smul_eq_mul] at htr
  exact htr.symm

/-- Pointwise norm squared of `gradOnM M ψ z` equals `spatialGradNormSqOnM M ψ (utProj M z)`! -/
lemma norm_sq_gradOnM {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ) (z : UnitTangent M) :
    ‖gradOnM M ψ z‖ ^ 2 = spatialGradNormSqOnM M ψ (utProj M z) := by
  rw [spatialGradNormSqOnM_eq_chart M hψ (frameChart_mem M (utProj M z)) (mem_frameChart_source M (utProj M z))]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [gradOnM, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma measurable_gradOnM {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ) :
    Measurable (gradOnM M ψ) := by
  -- Piecewise continuous on `S(framePiece M n)`!
  have hpiece : ∀ n : ℕ, Measurable (fun z : UnitTangent M =>
      if (utProj M z).1 ∈ (atlasSeq M n).source then
        WithLp.toLp 2 (fun a : Fin d =>
          (fderiv ℝ (chartScalarR M (atlasSeq M n) ψ) ((atlasSeq M n).toFun (utProj M z).1) (eVec d a) : ℂ))
      else 0) := by
    intro n
    set cₙ := atlasSeq M n
    have hcₙ := atlasSeq_mem M n
    have hfd_cont : ContinuousOn (fderiv ℝ (chartScalarR M cₙ ψ)) cₙ.target :=
      ((hψ.2 cₙ hcₙ).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen
        cₙ.isOpen_target le_rfl
    let g_dom : utChartDomain M cₙ → EuclideanSpace ℂ (Fin d) := fun z =>
      WithLp.toLp 2 (fun a : Fin d =>
        (fderiv ℝ (chartScalarR M cₙ ψ) (utChartHomeomorph M cₙ hcₙ z).1.1 (eVec d a) : ℂ))
    have hg_cont : Continuous g_dom := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      have h1 : ContinuousOn (fun y : EuclideanVec d => (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a) : ℂ))
          cₙ.target :=
        Complex.continuous_ofReal.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp_continuousOn hfd_cont)
      exact h1.comp_continuous
        (continuous_subtypeVal.comp (continuous_fst.comp (utChartHomeomorph M cₙ hcₙ).continuous))
        fun z => (utChartHomeomorph M cₙ hcₙ z).1.2
    have hemb := MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M cₙ).measurableSet
    intro s hs
    by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
    · have heq : (fun z : UnitTangent M =>
            if (utProj M z).1 ∈ cₙ.source then
              WithLp.toLp 2 (fun a : Fin d =>
                (fderiv ℝ (chartScalarR M cₙ ψ) (cₙ.toFun (utProj M z).1) (eVec d a) : ℂ)) else 0) ⁻¹' s =
          (utChartDomain M cₙ)ᶜ ∪ Subtype.val '' (g_dom ⁻¹' s) := by
        ext z; by_cases hz : (utProj M z).1 ∈ cₙ.source
        · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_union, Set.mem_compl_iff,
            utChartDomain, Set.mem_ofPred_eq, not_true_eq_false, false_or, Set.mem_image, Subtype.exists]
          exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
        · simp [hz, h0, utChartDomain]
      rw [heq]; exact (isOpen_utChartDomain M cₙ).measurableSet.compl.union
        (hemb.measurableSet_image.mpr (hg_cont.measurable hs))
    · have heq : (fun z : UnitTangent M =>
            if (utProj M z).1 ∈ cₙ.source then
              WithLp.toLp 2 (fun a : Fin d =>
                (fderiv ℝ (chartScalarR M cₙ ψ) (cₙ.toFun (utProj M z).1) (eVec d a) : ℂ)) else 0) ⁻¹' s =
          Subtype.val '' (g_dom ⁻¹' s) := by
        ext z; by_cases hz : (utProj M z).1 ∈ cₙ.source
        · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_image, Subtype.exists]
          exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
        · simp only [Set.mem_preimage, hz, ↓reduceIte, h0, Set.mem_image, Subtype.exists,
            false_iff, not_exists]
          rintro w hw ⟨_, he⟩; subst he; exact hz hw
      rw [heq]; exact hemb.measurableSet_image.mpr (hg_cont.measurable hs)
  intro s hs
  have heq : gradOnM M ψ ⁻¹' s =
      ⋃ n : ℕ, ({ z : UnitTangent M | utProj M z ∈ framePiece M n } ∩
        (fun z : UnitTangent M =>
          if (utProj M z).1 ∈ (atlasSeq M n).source then
            WithLp.toLp 2 (fun a : Fin d =>
              (fderiv ℝ (chartScalarR M (atlasSeq M n) ψ) ((atlasSeq M n).toFun (utProj M z).1) (eVec d a) : ℂ))
          else 0) ⁻¹' s) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨frameIdx M (utProj M z), rfl, ?_⟩
      have hsrc := mem_frameChart_source M (utProj M z)
      simp only [show (utProj M z).1 ∈ (atlasSeq M (frameIdx M (utProj M z))).source from hsrc, ↓reduceIte]
      exact hz
    · rintro ⟨n, hn, hzn⟩
      have hidx : frameIdx M (utProj M z) = n := hn
      have hsrc : (utProj M z).1 ∈ (atlasSeq M n).source := by
        change (utProj M z).1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M (utProj M z)
      simp only [hsrc, ↓reduceIte] at hzn
      have hfc : frameChart M (utProj M z) = atlasSeq M n := by unfold frameChart; rw [hidx]
      unfold gradOnM; rw [hfc]; exact hzn
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable).inter (hpiece n hs)

lemma continuous_of_isSmoothCompactOnM {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ) :
    Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨c, hc, hx⟩ := M.oriented_atlas.1 x.1 x.2
  have hcd := (hψ.2 c hc).continuousOn
  have hopen : IsOpen { y : MReg M | y.1 ∈ c.source } :=
    c.isOpen_source.preimage continuous_subtypeVal
  have heq : ψ =ᶠ[𝓝 x] fun y : MReg M => chartScalarR M c ψ (c.toFun y.1) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp only [chartScalarR, c.mapsTo hy, ↓reduceDIte]
    congr 1; apply Subtype.ext; exact (c.left_inv y.1 hy).symm
  refine ContinuousAt.congr ?_ heq.symm
  have hcomp_c : ContinuousAt (fun y : MReg M => c.toFun y.1) x :=
    (c.continuousOn_toFun.continuousAt (c.isOpen_source.mem_nhds hx)).comp (f := Subtype.val)
      continuous_subtypeVal.continuousAt
  exact (hcd.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo hx))).comp (f := fun y : MReg M => c.toFun y.1) hcomp_c

/-- Exact `L²` gradient energy identity for `ψ ∈ C_c^∞(M°)`:
    `eLpNorm (gradOnM M ψ) 2 ν = ((vol M°)⁻¹ * ∫⁻ x, ENNReal.ofReal (spatialGradNormSqOnM M ψ x) ∂volM°) ^ (1/2)`. -/
theorem eLpNorm_gradOnM_eq {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ) :
    eLpNorm (gradOnM M ψ) 2 ν =
      ((M.core.vol Set.univ)⁻¹ *
        ∫⁻ x : MReg M, ENNReal.ofReal (spatialGradNormSqOnM M ψ x)
          ∂(Measure.comap Subtype.val M.core.vol)) ^ (1 / 2 : ℝ) := by
  have : NeZero d := neZero_of_two_le hd
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    (measurable_gradOnM M hψ).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  -- Split both sides across the disjoint countable partition `framePiece M n`!
  let S_n : ℕ → Set (UnitTangent M) := fun n => { z : UnitTangent M | utProj M z ∈ framePiece M n }
  have hS_meas : ∀ n, MeasurableSet (S_n n) := fun n =>
    (measurableSet_framePiece M n).preimage (continuous_utProj M).measurable
  have hS_disj : Pairwise (Function.onFun Disjoint S_n) := fun i j hij =>
    Set.disjoint_left.mpr fun z hi hj => hij (hi.symm.trans hj)
  have hS_union : ⋃ n, S_n n = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨frameIdx M (utProj M z), rfl⟩
  have hfp_disj : Pairwise (Function.onFun Disjoint (framePiece M)) := fun i j hij =>
    Set.disjoint_left.mpr fun x hi hj => hij (hi.symm.trans hj)
  have hfp_union : ⋃ n, framePiece M n = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨frameIdx M x, rfl⟩
  rw [← Measure.restrict_univ (μ := ν), ← hS_union, lintegral_iUnion hS_meas hS_disj]
  rw [← Measure.restrict_univ (μ := Measure.comap Subtype.val M.core.vol), ← hfp_union,
    lintegral_iUnion (measurableSet_framePiece M) hfp_disj, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  set cₙ := atlasSeq M n
  have hcₙ := atlasSeq_mem M n
  set E_n : Set (EuclideanVec d) := cₙ.toFun '' (Subtype.val '' framePiece M n)
  have hE_meas : MeasurableSet E_n := by
    have heq : E_n = cₙ.target ∩ cₙ.invFun ⁻¹' (Subtype.val '' framePiece M n) := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hidx : frameIdx M x = n := hx
        have hxs : x.1 ∈ cₙ.source := by change x.1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M x
        exact ⟨cₙ.mapsTo hxs, by rw [Set.mem_preimage, cₙ.left_inv x.1 hxs]; exact ⟨x, hx, rfl⟩⟩
      · rintro ⟨hyt, x, hx, hxy⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, by rw [hxy, cₙ.right_inv y hyt]⟩
    rw [heq]
    have hfp_m : MeasurableSet (Subtype.val '' framePiece M n : Set M.core.Carrier) :=
      (MeasurableEmbedding.subtypeVal (s := { x : M.core.Carrier | x ∉ M.core.Sigma })
        M.core.isClosed_Sigma.isOpen_compl.measurableSet).measurableSet_image.mpr
        (measurableSet_framePiece M n)
    have hinv_m : Measurable (fun y : { y : EuclideanVec d // y ∈ cₙ.target } => cₙ.invFun y.1) :=
      (cₙ.continuousOn_invFun.comp_continuous continuous_subtypeVal fun y => y.2).measurable
    have heq2 : cₙ.target ∩ cₙ.invFun ⁻¹' (Subtype.val '' framePiece M n) =
        Subtype.val '' ((fun y : { y : EuclideanVec d // y ∈ cₙ.target } => cₙ.invFun y.1) ⁻¹'
          (Subtype.val '' framePiece M n)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨y, h1, h2, rfl⟩, fun ⟨y', hy', h2, he⟩ => by subst he; exact ⟨hy', h2⟩⟩
    rw [heq2]
    exact (MeasurableEmbedding.subtypeVal cₙ.isOpen_target.measurableSet).measurableSet_image.mpr (hinv_m hfp_m)
  set g_n : EuclideanVec d → ℝ≥0∞ := fun y =>
    if y ∈ E_n then ENNReal.ofReal (∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2) else 0
  have hg_meas : Measurable g_n := by
    have hfd_cont : ContinuousOn (fderiv ℝ (chartScalarR M cₙ ψ)) cₙ.target :=
      ((hψ.2 cₙ hcₙ).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen
        cₙ.isOpen_target le_rfl
    have hsum_cont : ContinuousOn (fun y => ∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2)
        cₙ.target := by
      have hterm : ∀ a : Fin d, ContinuousOn (fun y => (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2)
          cₙ.target := fun a =>
        ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp_continuousOn hfd_cont).pow 2
      exact Finset.induction_on (Finset.univ : Finset (Fin d)) (by simp [continuousOn_const])
        fun a s ha ih => by simp only [Finset.sum_insert ha]; exact (hterm a).add ih
    have hsubE : E_n ⊆ cₙ.target := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hidx : frameIdx M x = n := hx
      exact cₙ.mapsTo (by change x.1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M x)
    have h1 : Measurable (fun y => if y ∈ cₙ.target then
        ENNReal.ofReal (∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2) else 0) := by
      let f_dom : { y : EuclideanVec d // y ∈ cₙ.target } → ℝ≥0∞ := fun y =>
        ENNReal.ofReal (∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y.1 (eVec d a)) ^ 2)
      have hf_cont : Continuous f_dom :=
        ENNReal.continuous_ofReal.comp (hsum_cont.comp_continuous continuous_subtypeVal fun y => y.2)
      have hemb_t := MeasurableEmbedding.subtypeVal cₙ.isOpen_target.measurableSet
      intro s hs
      by_cases h0 : (0 : ℝ≥0∞) ∈ s
      · have heq : (fun y => if y ∈ cₙ.target then
            ENNReal.ofReal (∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2) else 0) ⁻¹' s =
            cₙ.targetᶜ ∪ Subtype.val '' (f_dom ⁻¹' s) := by
          ext y; by_cases hy : y ∈ cₙ.target
          · simp only [Set.mem_preimage, hy, ↓reduceIte, Set.mem_union, Set.mem_compl_iff,
              not_true_eq_false, false_or, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨y, hy, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp [hy, h0]
        rw [heq]; exact cₙ.isOpen_target.measurableSet.compl.union (hemb_t.measurableSet_image.mpr (hf_cont.measurable hs))
      · have heq : (fun y => if y ∈ cₙ.target then
            ENNReal.ofReal (∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2) else 0) ⁻¹' s =
            Subtype.val '' (f_dom ⁻¹' s) := by
          ext y; by_cases hy : y ∈ cₙ.target
          · simp only [Set.mem_preimage, hy, ↓reduceIte, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨y, hy, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp only [Set.mem_preimage, hy, ↓reduceIte, h0, Set.mem_image, Subtype.exists,
              false_iff, not_exists]
            rintro w hw ⟨_, he⟩; subst he; exact hy hw
        rw [heq]; exact hemb_t.measurableSet_image.mpr (hf_cont.measurable hs)
    have hEq : g_n = fun y => if y ∈ E_n then
        (if y ∈ cₙ.target then ENNReal.ofReal (∑ a : Fin d, (fderiv ℝ (chartScalarR M cₙ ψ) y (eVec d a)) ^ 2) else 0)
        else 0 := by
      ext y; by_cases hy : y ∈ E_n
      · simp [g_n, hy, hsubE hy]
      · simp [g_n, hy]
    rw [hEq]
    exact Measurable.ite hE_meas h1 measurable_const
  have hmem_E_iff : ∀ (x : MReg M) (hx : x.1 ∈ cₙ.source), cₙ.toFun x.1 ∈ E_n ↔ x ∈ framePiece M n := fun x hx => by
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, hto⟩
      have hidx : frameIdx M x' = n := hx'
      have hx's : x'.1 ∈ cₙ.source := by change x'.1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M x'
      have heq : x' = x := Subtype.ext (by rw [← cₙ.left_inv x'.1 hx's, ← cₙ.left_inv x.1 hx, hto])
      exact heq ▸ hx'
    · intro hxf; exact ⟨x.1, ⟨x, hxf, rfl⟩, rfl⟩
  -- Compute LHS on `S_n n` via `lintegral_chart_domain`
  have hlhs : ∫⁻ z in S_n n, ‖gradOnM M ψ z‖ₑ ^ (2 : ℝ) ∂ν =
      (M.core.vol Set.univ)⁻¹ * ∫⁻ y in cₙ.target, g_n y ∂volume := by
    have hprod : ∫⁻ q, g_n q.1 ∂((volume.restrict cₙ.target).prod (sphereProbMeasure d)) =
        ∫⁻ y in cₙ.target, g_n y ∂volume := by
      have hm : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => g_n q.1) :=
        hg_meas.comp measurable_fst
      rw [lintegral_prod _ hm.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
    rw [← hprod, ← lintegral_chart_domain M hν_chart cₙ hcₙ (fun q => g_n q.1) (hg_meas.comp measurable_fst)]
    rw [← lintegral_indicator (hS_meas n), ← lintegral_indicator (isOpen_utChartDomain M cₙ).measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hzS : z ∈ S_n n
    · have hidx : frameIdx M (utProj M z) = n := hzS
      have hz : (utProj M z).1 ∈ cₙ.source := by
        change (utProj M z).1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M (utProj M z)
      rw [Set.indicator_of_mem hzS, Set.indicator_of_mem (show z ∈ utChartDomain M cₙ from hz)]
      simp only [hz, ↓reduceDIte, utChartFwd, g_n, (hmem_E_iff (utProj M z) hz).mpr hzS, ↓reduceIte]
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        norm_sq_gradOnM M hψ z, spatialGradNormSqOnM_eq_chart M hψ hcₙ hz]
    · rw [Set.indicator_of_notMem hzS]
      by_cases hz : (utProj M z).1 ∈ cₙ.source
      · rw [Set.indicator_of_mem (show z ∈ utChartDomain M cₙ from hz)]
        simp only [hz, ↓reduceDIte, utChartFwd, g_n]
        have hnot : cₙ.toFun (utProj M z).1 ∉ E_n := fun h => hzS ((hmem_E_iff (utProj M z) hz).mp h)
        simp [hnot]
      · rw [Set.indicator_of_notMem (show z ∉ utChartDomain M cₙ from hz)]
  -- Compute RHS on `framePiece M n` via `chart_measure_comap` (change of variables `cₙ.invFun`)!
  have hrhs : ∫⁻ x in framePiece M n, ENNReal.ofReal (spatialGradNormSqOnM M ψ x)
        ∂(Measure.comap Subtype.val M.core.vol) = ∫⁻ y in cₙ.target, g_n y ∂volume := by
    -- Pushforward of `volume.restrict cₙ.target` by `y ↦ ⟨cₙ.invFun y, ...⟩` equals `(comap Subtype.val vol).restrict {x | x.1 ∈ cₙ.source}`!
    let ι : { y : EuclideanVec d // y ∈ cₙ.target } → MReg M := fun y =>
      ⟨cₙ.invFun y.1, Set.disjoint_left.mp cₙ.disjoint_sigma (cₙ.invMapsTo y.2)⟩
    have hι_meas : Measurable ι :=
      (cₙ.continuousOn_invFun.comp_continuous continuous_subtypeVal fun y => y.2).measurable.subtype_mk
    let μ_reg : Measure (MReg M) := Measure.comap Subtype.val M.core.vol
    have hmp : Measure.map ι (Measure.comap Subtype.val (volume.restrict cₙ.target)) =
        μ_reg.restrict { x : MReg M | x.1 ∈ cₙ.source } := by
      ext A hA
      have hopen_src : IsOpen { x : MReg M | x.1 ∈ cₙ.source } :=
        cₙ.isOpen_source.preimage continuous_subtypeVal
      rw [Measure.map_apply hι_meas hA, Measure.restrict_apply hA]
      have hval_emb : MeasurableEmbedding (Subtype.val : MReg M → M.core.Carrier) :=
        MeasurableEmbedding.subtypeVal (s := M.core.Sigmaᶜ) M.core.isClosed_Sigma.isOpen_compl.measurableSet
      have htgt_emb := MeasurableEmbedding.subtypeVal cₙ.isOpen_target.measurableSet
      dsimp only [μ_reg]
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => htgt_emb.measurableSet_image.mpr hs) (volume.restrict cₙ.target) (hι_meas hA)]
      rw [Measure.comap_apply (Subtype.val : MReg M → M.core.Carrier) Subtype.val_injective
        (fun s hs => hval_emb.measurableSet_image.mpr hs) M.core.vol (hA.inter hopen_src.measurableSet)]
      have hsub_src : Subtype.val '' (A ∩ { x : MReg M | x.1 ∈ cₙ.source }) ⊆ cₙ.source := by
        rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      have hmeas_img : MeasurableSet (Subtype.val '' (A ∩ { x : MReg M | x.1 ∈ cₙ.source })) :=
        hval_emb.measurableSet_image.mpr (hA.inter hopen_src.measurableSet)
      rw [M.vol_chart cₙ hcₙ _ hmeas_img hsub_src]
      have heq_set : cₙ.toFun '' (Subtype.val '' (A ∩ { x : MReg M | x.1 ∈ cₙ.source })) =
          Subtype.val '' (ι ⁻¹' A) := by
        ext y; constructor
        · rintro ⟨_, ⟨x, ⟨hxA, hxs⟩, rfl⟩, rfl⟩
          refine ⟨⟨cₙ.toFun x.1, cₙ.mapsTo hxs⟩, ?_, rfl⟩
          have hιeq : ι ⟨cₙ.toFun x.1, cₙ.mapsTo hxs⟩ = x :=
            Subtype.ext (cₙ.left_inv x.1 hxs)
          simpa only [Set.mem_preimage, hιeq] using hxA
        · rintro ⟨⟨y', hy'⟩, hyA, rfl⟩
          refine ⟨cₙ.invFun y', ⟨ι ⟨y', hy'⟩, ⟨hyA, cₙ.invMapsTo hy'⟩, rfl⟩, cₙ.right_inv y' hy'⟩
      rw [heq_set, Measure.restrict_apply (htgt_emb.measurableSet_image.mpr (hι_meas hA))]
      have hsub_t : Subtype.val '' (ι ⁻¹' A) ⊆ cₙ.target := by rintro _ ⟨y, _, rfl⟩; exact y.2
      rw [Set.inter_eq_left.mpr hsub_t]
    have hfp_sub : framePiece M n ⊆ { x : MReg M | x.1 ∈ cₙ.source } := fun x hx => by
      have hidx : frameIdx M x = n := hx
      change x.1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M x
    have h1 : ∫⁻ x in framePiece M n, ENNReal.ofReal (spatialGradNormSqOnM M ψ x) ∂μ_reg =
        ∫⁻ x, (framePiece M n).indicator (fun x => ENNReal.ofReal (spatialGradNormSqOnM M ψ x)) x
          ∂(μ_reg.restrict { x : MReg M | x.1 ∈ cₙ.source }) := by
      rw [← lintegral_indicator (measurableSet_framePiece M n),
        ← lintegral_indicator (s := { x : MReg M | x.1 ∈ cₙ.source })
          (cₙ.isOpen_source.preimage continuous_subtypeVal).measurableSet]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ framePiece M n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hfp_sub hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        by_cases hxs : x.1 ∈ cₙ.source
        · rw [Set.indicator_of_mem (show x ∈ { x : MReg M | x.1 ∈ cₙ.source } from hxs),
            Set.indicator_of_notMem hx]
        · rw [Set.indicator_of_notMem (show x ∉ { x : MReg M | x.1 ∈ cₙ.source } from hxs)]
    rw [h1, ← hmp, lintegral_map' _ hι_meas.aemeasurable]
    · have hmap_val : Measure.map (Subtype.val : { y : EuclideanVec d // y ∈ cₙ.target } → EuclideanVec d)
          (Measure.comap (Subtype.val : { y : EuclideanVec d // y ∈ cₙ.target } → EuclideanVec d)
            (volume.restrict cₙ.target)) =
          volume.restrict cₙ.target := by
        have htgt_emb := MeasurableEmbedding.subtypeVal cₙ.isOpen_target.measurableSet
        ext A hA
        rw [Measure.map_apply continuous_subtypeVal.measurable hA,
          Measure.comap_apply Subtype.val Subtype.val_injective
            (fun s hs => htgt_emb.measurableSet_image.mpr hs) (volume.restrict cₙ.target)
            (continuous_subtypeVal.measurable hA),
          Measure.restrict_apply (htgt_emb.measurableSet_image.mpr (continuous_subtypeVal.measurable hA)),
          Measure.restrict_apply hA, Subtype.image_preimage_coe]
        congr 1; ext y; simp only [Set.mem_inter_iff]; tauto
      conv_rhs => rw [← hmap_val]
      rw [lintegral_map hg_meas continuous_subtypeVal.measurable]
      refine lintegral_congr fun y => ?_
      have hmem : ι y ∈ framePiece M n ↔ y.1 ∈ E_n := by
        have := hmem_E_iff (ι y) (cₙ.invMapsTo y.2)
        simpa only [ι, cₙ.right_inv y.1 y.2] using this.symm
      by_cases h1' : ι y ∈ framePiece M n
      · rw [Set.indicator_of_mem h1']
        simp only [g_n, hmem.mp h1', ↓reduceIte]
        exact congrArg ENNReal.ofReal (by
          rw [spatialGradNormSqOnM_eq_chart M hψ hcₙ (cₙ.invMapsTo y.2)]
          dsimp only [ι]
          rw [show (atlasSeq M n).toFun (cₙ.invFun y.1) = y.1 from cₙ.right_inv y.1 y.2])
      · rw [Set.indicator_of_notMem h1']
        simp only [g_n, mt hmem.mpr h1', ↓reduceIte]
    · rw [hmp]
      have hmeas_on : Measurable (fun x : { x : MReg M // x.1 ∈ cₙ.source } =>
          g_n (cₙ.toFun x.1.1)) :=
        hg_meas.comp ((cₙ.continuousOn_toFun.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
          fun x => x.2).measurable)
      have h_eq_src : (framePiece M n).indicator (fun x => ENNReal.ofReal (spatialGradNormSqOnM M ψ x)) =ᵐ[μ_reg.restrict { x : MReg M | x.1 ∈ cₙ.source }]
          fun x => if hx : x.1 ∈ cₙ.source then g_n (cₙ.toFun x.1) else 0 := by
        filter_upwards [ae_restrict_mem (s := { x : MReg M | x.1 ∈ cₙ.source })
          (cₙ.isOpen_source.preimage continuous_subtypeVal).measurableSet] with x hx
        simp only [hx, ↓reduceDIte]
        by_cases hxf : x ∈ framePiece M n
        · rw [Set.indicator_of_mem hxf]
          simp only [g_n, (hmem_E_iff x hx).mpr hxf, ↓reduceIte]
          exact congrArg ENNReal.ofReal (spatialGradNormSqOnM_eq_chart M hψ hcₙ hx)
        · rw [Set.indicator_of_notMem hxf]
          simp only [g_n, mt (hmem_E_iff x hx).mp hxf, ↓reduceIte]
      have hmeas_ext : Measurable (fun x : MReg M => if hx : x.1 ∈ cₙ.source then g_n (cₙ.toFun x.1) else 0) := by
        have hopen_src : IsOpen { x : MReg M | x.1 ∈ cₙ.source } :=
          cₙ.isOpen_source.preimage continuous_subtypeVal
        have hemb_s := MeasurableEmbedding.subtypeVal hopen_src.measurableSet
        intro s hs
        by_cases h0 : (0 : ℝ≥0∞) ∈ s
        · have heq : (fun x : MReg M => if hx : x.1 ∈ cₙ.source then g_n (cₙ.toFun x.1) else 0) ⁻¹' s =
              { x : MReg M | x.1 ∈ cₙ.source }ᶜ ∪ Subtype.val '' ((fun x : { x : MReg M // x.1 ∈ cₙ.source } => g_n (cₙ.toFun x.1.1)) ⁻¹' s) := by
            ext x; by_cases hx : x.1 ∈ cₙ.source
            · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_compl_iff,
                Set.mem_ofPred_eq, not_true_eq_false, false_or, Set.mem_image]
              exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨y, _⟩, h, he⟩ => by cases he; exact h⟩
            · simp [hx, h0]
          rw [heq]; exact hopen_src.measurableSet.compl.union (hemb_s.measurableSet_image.mpr (hmeas_on hs))
        · have heq : (fun x : MReg M => if hx : x.1 ∈ cₙ.source then g_n (cₙ.toFun x.1) else 0) ⁻¹' s =
              Subtype.val '' ((fun x : { x : MReg M // x.1 ∈ cₙ.source } => g_n (cₙ.toFun x.1.1)) ⁻¹' s) := by
            ext x; by_cases hx : x.1 ∈ cₙ.source
            · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_image]
              exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨y, _⟩, h, he⟩ => by cases he; exact h⟩
            · simp only [Set.mem_preimage, hx, ↓reduceDIte, h0, Set.mem_image, false_iff, not_exists]
              rintro ⟨y, hy⟩ ⟨_, he⟩; cases he; exact hx hy
          rw [heq]; exact hemb_s.measurableSet_image.mpr (hmeas_on hs)
      exact hmeas_ext.aemeasurable.congr h_eq_src.symm
  rw [hlhs, hrhs]

/-! ### Linearity, uniqueness, and smooth-cutoff product rule for `HasWeakGrad` -/

lemma vecChartPullback_ae_eq {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {G₁ G₂ : UnitTangent M → EuclideanSpace ℂ (Fin d)} (h : G₁ =ᵐ[ν] G₂) :
    vecChartPullback M c hc G₁ =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
      vecChartPullback M c hc G₂ := by
  have h' : (fun z => if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (G₁ z) else 0) =ᵐ[ν]
      (fun z => if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (G₂ z) else 0) := by
    filter_upwards [h] with z hz; rw [hz]
  filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc h'] with q hq
  by_cases hy : q.1 ∈ c.target
  · simp only [chartPullbackFn, vecChartPullback, hy, ↓reduceDIte,
      utChartInv_mem_domain M c hc q.1 hy q.2, ↓reduceIte] at hq ⊢
    exact hq
  · simp [vecChartPullback, hy]

/-- Helper: integrability of `F q * φ q.1 * conj (g q.2)` on `(volume.restrict c.target).prod σ`
    for `F ∈ L²`, `φ ∈ C_c(ℝ^d)`, `g ∈ L²(σ)`. -/
lemma integrable_mul_compact_mul_conj {c : FlatChart M.core.Carrier M.core.Sigma d}
    {F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hF : MemLp F 2 ((volume.restrict c.target).prod (sphereProbMeasure d)))
    {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ} (hg : MemLp g 2 (sphereProbMeasure d)) :
    Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        F q * φ q.1 * conj (g q.2))
      ((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  let g₀ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[sphereProbMeasure d] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  obtain ⟨Cφ, hCφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hfin : volume (tsupport φ) < ⊤ := hφ_supp.measure_lt_top
  have hψ_mem : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      φ q.1 * conj (g q.2)) 2 μc := by
    have hmeas0 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        φ q.1 * conj (g₀ q.2)) :=
      (hφ_cont.comp continuous_fst).measurable.mul
        ((Complex.continuous_conj.measurable.comp hg₀_meas).comp measurable_snd)
    have hae_eq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => φ q.1 * conj (g₀ q.2)) =ᵐ[μc]
        fun q => φ q.1 * conj (g q.2) := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict c.target)
        (ν := sphereProbMeasure d)).ae hg_ae] with q hq
      rw [hq]
    have hmem0 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        φ q.1 * conj (g₀ q.2)) 2 μc := by
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas0.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      have hpt : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          ‖φ q.1 * conj (g₀ q.2)‖ₑ ^ (2 : ℝ) ≤
          (tsupport φ).indicator (fun _ => ENNReal.ofReal ((max Cφ 0) ^ 2)) q.1 * ‖g₀ q.2‖ₑ ^ (2 : ℝ) := by
        intro q
        by_cases hq : q.1 ∈ tsupport φ
        · rw [Set.indicator_of_mem hq, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          have hconj_e : ‖conj (g₀ q.2)‖ₑ = ‖g₀ q.2‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
          rw [hconj_e]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hCφ q.1).trans (le_max_left Cφ 0)) 2)
        · rw [Set.indicator_of_notMem hq, zero_mul, image_eq_zero_of_notMem_tsupport hq, zero_mul]; simp
      calc ∫⁻ q, ‖φ q.1 * conj (g₀ q.2)‖ₑ ^ (2 : ℝ) ∂μc
          ≤ ∫⁻ q, (tsupport φ).indicator (fun _ => ENNReal.ofReal ((max Cφ 0) ^ 2)) q.1 * ‖g₀ q.2‖ₑ ^ (2 : ℝ) ∂μc :=
            lintegral_mono hpt
        _ = (∫⁻ y in c.target, (tsupport φ).indicator (fun _ => ENNReal.ofReal ((max Cφ 0) ^ 2)) y ∂volume) *
            (∫⁻ v, ‖g₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) :=
            lintegral_prod_mul ((measurable_const.indicator (isClosed_tsupport φ).measurableSet).aemeasurable)
              (hg₀_meas.eNorm.pow_const (2 : ℝ)).aemeasurable
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ?_ ?_
            · rw [lintegral_indicator (isClosed_tsupport φ).measurableSet, lintegral_const, Measure.restrict_apply_univ]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (Measure.restrict_apply_le c.target _) hfin)
            · have hlt := (hg.ae_eq hg_ae).eLpNorm_lt_top
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg₀_meas.aestronglyMeasurable] at hlt
              simp only [ENNReal.toReal_ofNat] at hlt
              by_contra htop; rw [not_lt, top_le_iff] at htop
              rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
    exact hmem0.ae_eq hae_eq
  exact (hF.integrable_mul hψ_mem).congr (Eventually.of_forall fun q => by simp only [Pi.mul_apply, mul_assoc])

lemma hasWeakGrad_zero {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A)) :
    HasWeakGrad M (0 : Lp ℂ 2 ν) (0 : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) := by
  intro c hc φ _ _ _ g _ a
  have h1 : (fun q => chartPullbackFn M c hc (0 : Lp ℂ 2 ν) q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)) =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)] 0 := by
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (Lp.coeFn_zero ℂ 2 ν)] with q hq
    rw [hq]; simp [chartPullbackFn]
  have h2 : (fun q => vecChartPullback M c hc (0 : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) q a * φ q.1 * conj (g q.2)) =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)] 0 := by
    filter_upwards [vecChartPullback_ae_eq M hne hν_chart c hc (Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 ν)] with q hq
    rw [hq]; simp [vecChartPullback]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  simp

lemma hasWeakGrad_add {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {u₁ u₂ : Lp ℂ 2 ν} {G₁ G₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h₁ : HasWeakGrad M u₁ G₁) (h₂ : HasWeakGrad M u₂ G₂) :
    HasWeakGrad M (u₁ + u₂) (G₁ + G₂) := by
  intro c hc φ hφ_cd hφ_supp hφ_sub g hg a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  have hfd_cont : Continuous (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
      ((hφ_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv one_ne_zero)
  have hfd_supp : HasCompactSupport (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    HasCompactSupport.comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) (hφ_supp.fderiv ℝ) rfl
  have hlhs_ae : (fun q => chartPullbackFn M c hc (u₁ + u₂) q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)) =ᵐ[μc]
      fun q => chartPullbackFn M c hc u₁ q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2) +
               chartPullbackFn M c hc u₂ q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2) := by
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (Lp.coeFn_add u₁ u₂)] with q hq
    rw [hq]; by_cases hy : q.1 ∈ c.target <;> simp [chartPullbackFn, hy, add_mul]
  set G12 : Lp (EuclideanSpace ℂ (Fin d)) 2 ν := G₁ + G₂
  have hrhs_ae : (fun q => vecChartPullback M c hc G12 q a * φ q.1 * conj (g q.2)) =ᵐ[μc]
      fun q => vecChartPullback M c hc G₁ q a * φ q.1 * conj (g q.2) +
               vecChartPullback M c hc G₂ q a * φ q.1 * conj (g q.2) := by
    filter_upwards [vecChartPullback_ae_eq M hne hν_chart c hc (Lp.coeFn_add G₁ G₂)] with q hq
    change (vecChartPullback M c hc (G₁ + G₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) q).ofLp a * φ q.1 * conj (g q.2) = _
    rw [hq]; by_cases hy : q.1 ∈ c.target
    · simp only [vecChartPullback, hy, ↓reduceDIte, Pi.add_apply, map_add, PiLp.add_apply]; ring
    · simp [vecChartPullback, hy]
  have hi1 := integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc u₁) hfd_cont hfd_supp hg
  have hi2 := integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc u₂) hfd_cont hfd_supp hg
  have hmem_G1a : MemLp (fun q => vecChartPullback M c hc G₁ q a) 2 μc :=
    (vecChartPullback_memLp M hne hν_chart c hc G₁).of_le
      ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable (vecChartPullback_memLp M hne hν_chart c hc G₁).aestronglyMeasurable)
      (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
  have hmem_G2a : MemLp (fun q => vecChartPullback M c hc G₂ q a) 2 μc :=
    (vecChartPullback_memLp M hne hν_chart c hc G₂).of_le
      ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable (vecChartPullback_memLp M hne hν_chart c hc G₂).aestronglyMeasurable)
      (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
  have hi3 := integrable_mul_compact_mul_conj M hmem_G1a hφ_cd.continuous hφ_supp hg
  have hi4 := integrable_mul_compact_mul_conj M hmem_G2a hφ_cd.continuous hφ_supp hg
  rw [integral_congr_ae hlhs_ae, integral_add hi1 hi2, neg_add,
    h₁ c hc φ hφ_cd hφ_supp hφ_sub g hg a, h₂ c hc φ hφ_cd hφ_supp hφ_sub g hg a,
    ← integral_add hi3 hi4,
    show (fun q => vecChartPullback M c hc (G₁ + G₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) q a * φ q.1 * conj (g q.2)) =
      fun q => vecChartPullback M c hc G12 q a * φ q.1 * conj (g q.2) from rfl,
    integral_congr_ae hrhs_ae]

lemma hasWeakGrad_smul {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (α : ℂ) {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G) :
    HasWeakGrad M (α • u) (α • G) := by
  intro c hc φ hφ_cd hφ_supp hφ_sub g hg a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  have hlhs_ae : (fun q => chartPullbackFn M c hc (α • u) q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)) =ᵐ[μc]
      fun q => α * (chartPullbackFn M c hc u q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)) := by
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (Lp.coeFn_smul α u)] with q hq
    rw [hq]; by_cases hy : q.1 ∈ c.target <;> simp [chartPullbackFn, hy, mul_assoc]
  set αG : Lp (EuclideanSpace ℂ (Fin d)) 2 ν := α • G
  have hrhs_ae : (fun q => vecChartPullback M c hc αG q a * φ q.1 * conj (g q.2)) =ᵐ[μc]
      fun q => α * (vecChartPullback M c hc G q a * φ q.1 * conj (g q.2)) := by
    filter_upwards [vecChartPullback_ae_eq M hne hν_chart c hc (Lp.coeFn_smul α G)] with q hq
    change (vecChartPullback M c hc (α • G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) q).ofLp a * φ q.1 * conj (g q.2) = _
    rw [hq]; by_cases hy : q.1 ∈ c.target
    · simp only [vecChartPullback, hy, ↓reduceDIte, Pi.smul_apply, map_smul, PiLp.smul_apply, smul_eq_mul]; ring
    · simp [vecChartPullback, hy]
  rw [integral_congr_ae hlhs_ae, show (fun q => vecChartPullback M c hc (α • G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) q a * φ q.1 * conj (g q.2)) =
      fun q => vecChartPullback M c hc αG q a * φ q.1 * conj (g q.2) from rfl,
    integral_congr_ae hrhs_ae, integral_const_mul, integral_const_mul,
    ← mul_neg, h c hc φ hφ_cd hφ_supp hφ_sub g hg a]

lemma hasWeakGrad_sub {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {u₁ u₂ : Lp ℂ 2 ν} {G₁ G₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h₁ : HasWeakGrad M u₁ G₁) (h₂ : HasWeakGrad M u₂ G₂) :
    HasWeakGrad M (u₁ - u₂) (G₁ - G₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ u₂, ← neg_one_smul ℂ G₂]
  exact hasWeakGrad_add M hne hν_chart h₁ (hasWeakGrad_smul M hne hν_chart (-1) h₂)

/-- **Uniqueness of weak spatial gradients**: `HasWeakGrad M u G₁` and `HasWeakGrad M u G₂` imply `G₁ = G₂`. -/
theorem hasWeakGrad_unique {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {u : Lp ℂ 2 ν} {G₁ G₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h₁ : HasWeakGrad M u G₁) (h₂ : HasWeakGrad M u G₂) :
    G₁ = G₂ := by
  have : NeZero d := neZero_of_two_le hd
  have h0 : HasWeakGrad M 0 (G₁ - G₂) := by
    have := hasWeakGrad_sub M hne hν_chart h₁ h₂
    rwa [sub_self] at this
  suffices hdiff : G₁ - G₂ = 0 from sub_eq_zero.mp hdiff
  set H : Lp (EuclideanSpace ℂ (Fin d)) 2 ν := G₁ - G₂
  -- On every chart `c ∈ M.charts`, every coordinate `a` of `vecChartPullback M c hc H` is 0 a.e.!
  have hchart_zero : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts),
      ∀ᵐ z ∂(ν.restrict (utChartDomain M c)), H z = 0 := by
    intro c hc
    have hcoord : ∀ a : Fin d,
        ∀ᵐ q ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
          vecChartPullback M c hc H q a = 0 := by
      intro a
      have hcoord_mem : MemLp (fun q => vecChartPullback M c hc H q a) 2
          ((volume.restrict c.target).prod (sphereProbMeasure d)) :=
        (vecChartPullback_memLp M hne hν_chart c hc H).of_le
          ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
            (vecChartPullback_memLp M hne hν_chart c hc H).aestronglyMeasurable)
          (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
      refine ae_zero_on_open_of_orthogonal_tensors hd c.isOpen_target hcoord_mem ?_
      intro φ hφ_cd hφ_supp hφ_sub k α
      let φc : EuclideanVec d → ℂ := fun y => conj (φ y)
      have hφc_cd : ContDiff ℝ (⊤ : ℕ∞) φc := Complex.conjCLE.contDiff.comp hφ_cd
      have hφc_tsupp : tsupport φc ⊆ tsupport φ :=
        closure_minimal (fun y hy => subset_closure (by
          simp only [Function.mem_support, φc, ne_eq, map_eq_zero] at hy ⊢; exact hy))
          (isClosed_tsupport φ)
      have hφc_supp : HasCompactSupport φc := hφ_supp.of_isClosed_subset isClosed_closure hφc_tsupp
      have htest := h0 c hc φc hφc_cd hφc_supp (hφc_tsupp.trans hφ_sub)
        (fun v => evalPolyVec (harmBasisPoly d k α) v.1)
        (Lp.memLp (polyToSphereLp d (harmBasisPoly d k α)) |>.ae_eq
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d)
            (polyToSphereC (harmBasisPoly d k α)))) a
      have hlhs0 : ∫ q, chartPullbackFn M c hc (0 : Lp ℂ 2 ν) q * fderiv ℝ φc q.1 (eVec d a) *
            conj (evalPolyVec (harmBasisPoly d k α) q.2.1)
            ∂((volume.restrict c.target).prod (sphereProbMeasure d)) = 0 := by
        have hzero : (fun q => chartPullbackFn M c hc (0 : Lp ℂ 2 ν) q * fderiv ℝ φc q.1 (eVec d a) *
            conj (evalPolyVec (harmBasisPoly d k α) q.2.1)) =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
            fun _ => (0 : ℂ) := by
          filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (Lp.coeFn_zero ℂ 2 ν)] with q hq
          rw [hq]; simp [chartPullbackFn]
        rw [integral_congr_ae hzero, integral_zero]
      rw [hlhs0, neg_zero] at htest
      rw [← htest.symm]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [φc]; ring
    have hall : ∀ᵐ q ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
        vecChartPullback M c hc H q = 0 := by
      filter_upwards [ae_all_iff.mpr hcoord] with q hq
      ext a; exact hq a
    -- Push `hall` back to `ν.restrict (utChartDomain M c)` via `hν_chart`!
    set H₀ := (Lp.aestronglyMeasurable H).mk H
    have hH₀_meas : Measurable H₀ := (Lp.aestronglyMeasurable H).stronglyMeasurable_mk.measurable
    have hH_ae : (H : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] H₀ := (Lp.aestronglyMeasurable H).ae_eq_mk
    have hall₀ : ∀ᵐ q ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
        vecChartPullback M c hc H₀ q = 0 := by
      filter_upwards [hall, vecChartPullback_ae_eq M hne hν_chart c hc hH_ae] with q h1 h2
      rw [← h2, h1]
    set B : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      { q | q.1 ∈ c.target ∧ vecChartPullback M c hc H₀ q ≠ 0 }
    have hB_meas : MeasurableSet B := by
      have hm_rot := measurable_frameToChartRot_apply M c hc hH₀_meas
      have hm_pb : Measurable (vecChartPullback M c hc H₀) := by
        have heq_pb : vecChartPullback M c hc H₀ =
            chartPullbackFn M c hc (fun z => if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (H₀ z) else 0) := by
          ext q; by_cases hy : q.1 ∈ c.target
          · simp [chartPullbackFn, vecChartPullback, hy, utChartInv_mem_domain M c hc q.1 hy q.2]
          · simp [chartPullbackFn, vecChartPullback, hy]
        rw [heq_pb]
        exact measurable_chartPullbackFn M c hc hm_rot
      exact (c.isOpen_target.measurableSet.preimage measurable_fst).inter
        (hm_pb (isClosed_singleton.measurableSet.compl))
    have hB_sub : B ⊆ c.target ×ˢ Set.univ := fun q hq => ⟨hq.1, Set.mem_univ _⟩
    have hB_zero : (volume.prod (sphereProbMeasure d)) B = 0 := by
      have h1 : ((volume.restrict c.target).prod (sphereProbMeasure d)) B = 0 := by
        rw [ae_iff] at hall₀
        exact measure_mono_null (fun q hq => hq.2) hall₀
      rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict,
        Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub] at h1
      exact h1
    have hν_B : ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ B } = 0 := by
      rw [hν_chart c hc B hB_meas (fun q hq => ⟨hq.1, Set.mem_univ _⟩), hB_zero, mul_zero]
    filter_upwards [ae_restrict_of_ae hH_ae,
      ae_restrict_of_ae (show ∀ᵐ z ∂ν, z ∉ { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ B } from by rw [ae_iff]; simpa using hν_B),
      ae_restrict_mem (isOpen_utChartDomain M c).measurableSet] with z hz_eq hz_not hz_dom
    rw [hz_eq]
    by_contra hne0
    apply hz_not
    refine ⟨hz_dom, c.mapsTo hz_dom, ?_⟩
    simp only [vecChartPullback, c.mapsTo hz_dom, ↓reduceDIte]
    have hinv_eq : utChartInv M c hc (c.toFun (utProj M z).1) (c.mapsTo hz_dom)
        (utChartEquiv M c hc ⟨z, hz_dom⟩).2 = z := utChartInv_utChartFwd M c hc z hz_dom
    rw [hinv_eq]
    intro h0'
    apply hne0
    have := congrArg (orthApplyC (frameToChartRot M c z)⁻¹) h0'
    simpa only [orthApplyC_inv_apply, map_zero] using this
  -- Cover `UnitTangent M` by countably many `utChartDomain M (atlasSeq M n)`
  apply Lp.ext
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 ν, show ∀ᵐ z ∂ν, H z = 0 from by
    rw [ae_iff]
    have hsub : { z : UnitTangent M | ¬ H z = 0 } ⊆
        ⋃ n : ℕ, ({ z : UnitTangent M | ¬ H z = 0 } ∩ utChartDomain M (atlasSeq M n)) := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨frameIdx M (utProj M z), hz, mem_frameChart_source M (utProj M z)⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hn := hchart_zero (atlasSeq M n) (atlasSeq_mem M n)
    rw [ae_iff, Measure.restrict_apply' (isOpen_utChartDomain M (atlasSeq M n)).measurableSet] at hn
    exact hn] with z h0z hHz
  rw [hHz, h0z]; rfl

/-- Product of `u : Lp ℂ 2 ν` with a smooth compactly supported scalar `ψ : MReg M → ℝ`. -/
lemma mulSmoothOnM_memLp {ν : Measure (UnitTangent M)} {ψ : MReg M → ℝ}
    (hψ : IsSmoothCompactOnM M ψ) (u : Lp ℂ 2 ν) :
    MemLp (fun z : UnitTangent M => (ψ (utProj M z) : ℂ) * u z) 2 ν := by
  -- `ψ` is continuous and vanishes outside `{x | δ ≤ distToSigma x}` (which is compact!), so bounded!
  obtain ⟨δ, hδ, hsupp⟩ := hψ.1
  have hK : IsCompact { x : MReg M | δ ≤ distToSigma M x } := by
    have himg : Subtype.val '' { x : MReg M | δ ≤ distToSigma M x } =
        { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } := by
      ext x; constructor
      · rintro ⟨⟨x', _⟩, hx', rfl⟩; exact hx'
      · intro hx
        have hx' : δ ≤ regularScale x M.core.Sigma := hx
        have hnot : x ∉ M.core.Sigma := fun hmem => by
          rw [regularScale_zero_of_mem hmem] at hx'; linarith
        exact ⟨⟨x, hnot⟩, hx, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : MReg M → M.core.Carrier) := ⟨rfl⟩
    exact (hind.isCompact_iff (s := { x : MReg M | δ ≤ distToSigma M x })).mpr
      (by rw [himg]; exact isCompact_infDist_ge M δ)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (continuous_of_isSmoothCompactOnM M hψ).continuousOn
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hle : ∀ x : MReg M, ‖(ψ x : ℂ)‖ ≤ C := fun x => by
    by_cases hx : δ ≤ distToSigma M x
    · rw [Complex.norm_real]; exact (hC₀ x hx).trans (le_max_left C₀ 0)
    · rw [hsupp x (not_le.mp hx), Complex.ofReal_zero, norm_zero]; exact hC_nn
  have hmeas : AEStronglyMeasurable (fun z : UnitTangent M => (ψ (utProj M z) : ℂ) * u z) ν :=
    ((Complex.continuous_ofReal.comp ((continuous_of_isSmoothCompactOnM M hψ).comp (continuous_utProj M))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)
  refine ((Lp.memLp u).const_smul C).of_le hmeas (Eventually.of_forall fun z => ?_)
  rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC_nn]
  exact mul_le_mul_of_nonneg_right (hle (utProj M z)) (norm_nonneg _)

noncomputable def mulSmoothOnMLp {ν : Measure (UnitTangent M)} {ψ : MReg M → ℝ}
    (hψ : IsSmoothCompactOnM M ψ) (u : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (mulSmoothOnM_memLp M hψ u).toLp (fun z => (ψ (utProj M z) : ℂ) * u z)

/-- Covariant gradient `ψ • G + u • ∇_x ψ` in `Lp ℂ^d 2 ν` for `ψ ∈ C_c^∞(M°)` and `u ∈ L²`, `G ∈ L²`. -/
lemma prodGradSmoothOnM_memLp {ν : Measure (UnitTangent M)} {ψ : MReg M → ℝ}
    (hψ : IsSmoothCompactOnM M ψ) (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    MemLp (fun z : UnitTangent M => (ψ (utProj M z) : ℝ) • G z + u z • gradOnM M ψ z) 2 ν := by
  obtain ⟨δ, hδ, hsupp⟩ := hψ.1
  have hK : IsCompact { x : MReg M | δ ≤ distToSigma M x } := by
    have himg : Subtype.val '' { x : MReg M | δ ≤ distToSigma M x } =
        { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } := by
      ext x; constructor
      · rintro ⟨⟨x', _⟩, hx', rfl⟩; exact hx'
      · intro hx
        have hx' : δ ≤ regularScale x M.core.Sigma := hx
        have hnot : x ∉ M.core.Sigma := fun hmem => by
          rw [regularScale_zero_of_mem hmem] at hx'; linarith
        exact ⟨⟨x, hnot⟩, hx, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : MReg M → M.core.Carrier) := ⟨rfl⟩
    exact (hind.isCompact_iff (s := { x : MReg M | δ ≤ distToSigma M x })).mpr
      (by rw [himg]; exact isCompact_infDist_ge M δ)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (continuous_of_isSmoothCompactOnM M hψ).continuousOn
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hψ_le : ∀ x : MReg M, |ψ x| ≤ C := fun x => by
    by_cases hx : δ ≤ distToSigma M x
    · exact (hC₀ x hx).trans (le_max_left C₀ 0)
    · rw [hsupp x (not_le.mp hx), abs_zero]; exact hC_nn
  -- Also `spatialGradNormSqOnM M ψ` is continuous on `MReg M` and vanishes on `{distToSigma < δ}`, hence bounded!
  have hgn_cont : Continuous (fun x : MReg M => spatialGradNormSqOnM M ψ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨c, hc, hx⟩ := M.oriented_atlas.1 x.1 x.2
    have hopen : IsOpen { y : MReg M | y.1 ∈ c.source } := c.isOpen_source.preimage continuous_subtypeVal
    have heq : (fun y : MReg M => spatialGradNormSqOnM M ψ y) =ᶠ[𝓝 x]
        fun y : MReg M => ∑ a : Fin d, (fderiv ℝ (chartScalarR M c ψ) (c.toFun y.1) (eVec d a)) ^ 2 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact spatialGradNormSqOnM_eq_chart M hψ hc hy
    refine ContinuousAt.congr ?_ heq.symm
    have hfd_cont : ContinuousOn (fderiv ℝ (chartScalarR M c ψ)) c.target :=
      ((hψ.2 c hc).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen c.isOpen_target le_rfl
    have hsum_cont : ContinuousOn (fun y : EuclideanVec d =>
        ∑ a : Fin d, (fderiv ℝ (chartScalarR M c ψ) y (eVec d a)) ^ 2) c.target := by
      have hterm : ∀ a : Fin d, ContinuousOn (fun y => (fderiv ℝ (chartScalarR M c ψ) y (eVec d a)) ^ 2) c.target :=
        fun a => ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp_continuousOn hfd_cont).pow 2
      exact Finset.induction_on (Finset.univ : Finset (Fin d)) (by simp [continuousOn_const])
        fun a s ha ih => by simp only [Finset.sum_insert ha]; exact (hterm a).add ih
    have hcomp_c : ContinuousAt (fun y : MReg M => c.toFun y.1) x :=
      (c.continuousOn_toFun.continuousAt (c.isOpen_source.mem_nhds hx)).comp (f := Subtype.val)
        continuous_subtypeVal.continuousAt
    exact (hsum_cont.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo hx))).comp (f := fun y : MReg M => c.toFun y.1) hcomp_c
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn hgn_cont.continuousOn
  set D : ℝ := Real.sqrt (max D₀ 0)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hg_le : ∀ z : UnitTangent M, ‖gradOnM M ψ z‖ ≤ D := fun z => by
    have hsq : ‖gradOnM M ψ z‖ ^ 2 ≤ max D₀ 0 := by
      rw [norm_sq_gradOnM M hψ z]
      by_cases hx : δ ≤ distToSigma M (utProj M z)
      · have := hD₀ (utProj M z) hx
        rw [Real.norm_of_nonneg (by rw [← norm_sq_gradOnM M hψ z]; exact sq_nonneg _)] at this
        exact this.trans (le_max_left D₀ 0)
      · obtain ⟨c, hc, hxs⟩ := M.oriented_atlas.1 (utProj M z).1 (utProj M z).2
        rw [spatialGradNormSqOnM_eq_chart M hψ hc hxs]
        have hop2 : IsOpen (c.target ∩ (fun y => regularScale (c.invFun y) M.core.Sigma) ⁻¹' Set.Iio δ) :=
          (continuous_regularScale_pt M.core.Sigma |>.comp_continuousOn c.continuousOn_invFun).isOpen_inter_preimage
            c.isOpen_target isOpen_Iio
        have hmem : c.toFun (utProj M z).1 ∈
            c.target ∩ (fun y => regularScale (c.invFun y) M.core.Sigma) ⁻¹' Set.Iio δ := by
          refine ⟨c.mapsTo hxs, ?_⟩
          rw [Set.mem_preimage, Set.mem_Iio, c.left_inv _ hxs]; exact not_le.mp hx
        have hev0 : chartScalarR M c ψ =ᶠ[𝓝 (c.toFun (utProj M z).1)] fun _ => (0 : ℝ) := by
          filter_upwards [hop2.mem_nhds hmem] with y ⟨hyt, hylt⟩
          simp only [chartScalarR, hyt, ↓reduceDIte]
          exact hsupp _ hylt
        have hfd0 : fderiv ℝ (chartScalarR M c ψ) (c.toFun (utProj M z).1) = 0 := by
          rw [hev0.fderiv_eq]; simp
        simp [hfd0]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hm1 : MemLp (fun z : UnitTangent M => (ψ (utProj M z) : ℝ) • G z) 2 ν := by
    refine ((Lp.memLp G).const_smul C).of_le
      (((continuous_of_isSmoothCompactOnM M hψ).comp (continuous_utProj M)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable G))
      (Eventually.of_forall fun z => ?_)
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC_nn]
    exact mul_le_mul_of_nonneg_right (hψ_le (utProj M z)) (norm_nonneg _)
  have hm2 : MemLp (fun z : UnitTangent M => u z • gradOnM M ψ z) 2 ν := by
    have hsm : AEStronglyMeasurable (fun z : UnitTangent M => u z • gradOnM M ψ z) ν :=
      (Lp.aestronglyMeasurable u).smul (measurable_gradOnM M hψ).aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hsm]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hpt : ∀ z : UnitTangent M, ‖u z • gradOnM M ψ z‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (D ^ 2) * ‖u z‖ₑ ^ (2 : ℝ) := fun z => by
      rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hg_le z) 2)
    calc ∫⁻ z, ‖u z • gradOnM M ψ z‖ₑ ^ (2 : ℝ) ∂ν
        ≤ ∫⁻ z, ENNReal.ofReal (D ^ 2) * ‖u z‖ₑ ^ (2 : ℝ) ∂ν := lintegral_mono hpt
      _ = ENNReal.ofReal (D ^ 2) * ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          have hlt := (Lp.memLp u).eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u)] at hlt
          simp only [ENNReal.toReal_ofNat] at hlt
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
  exact hm1.add hm2

noncomputable def prodGradSmoothOnMLp {ν : Measure (UnitTangent M)} {ψ : MReg M → ℝ}
    (hψ : IsSmoothCompactOnM M ψ) (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  (prodGradSmoothOnM_memLp M hψ u G).toLp (fun z => (ψ (utProj M z) : ℝ) • G z + u z • gradOnM M ψ z)

/-- **Product rule for weak spatial gradients with `ψ ∈ C_c^∞(M°)`**:
    `HasWeakGrad M u G → HasWeakGrad M (ψ u) (ψ G + u ∇_x ψ)`! -/
theorem hasWeakGrad_mul_smoothCompact {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {ψ : MReg M → ℝ} (hψ : IsSmoothCompactOnM M ψ)
    {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (hgrad : HasWeakGrad M u G) :
    HasWeakGrad M (mulSmoothOnMLp M hψ u) (prodGradSmoothOnMLp M hψ u G) := by
  intro c hc φ hφ_cd hφ_supp hφ_sub g hg a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  let φ' : EuclideanVec d → ℂ := fun y => (chartScalarR M c ψ y : ℂ) * φ y
  have hφ'_cd : ContDiff ℝ (⊤ : ℕ∞) φ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ c.target
    · exact ((Complex.ofRealCLM.contDiff.contDiffOn.comp (hψ.2 c hc) (Set.mapsTo_univ _ _)).contDiffAt
        (c.isOpen_target.mem_nhds hy)).mul hφ_cd.contDiffAt
    · have hnot : y ∉ tsupport φ := fun h => hy (hφ_sub h)
      have hev0 : φ' =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
        simp only [φ', image_eq_zero_of_notMem_tsupport hz, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hφ'_sub : tsupport φ' ⊆ tsupport φ :=
    closure_minimal (fun y hy => subset_closure (by
      simp only [Function.mem_support, φ', ne_eq, mul_eq_zero, not_or] at hy ⊢; exact hy.2))
      (isClosed_tsupport φ)
  have hφ'_supp : HasCompactSupport φ' := hφ_supp.of_isClosed_subset isClosed_closure hφ'_sub
  have htest := hgrad c hc φ' hφ'_cd hφ'_supp (hφ'_sub.trans hφ_sub) g hg a
  -- On `c.target`, `fderiv ℝ φ' y (eVec d a) = (fderiv (chartScalarR c ψ) y (eVec d a)) * φ y + (chartScalarR c ψ y) * fderiv φ y (eVec d a)`
  have hfd_φ' : ∀ y ∈ c.target, fderiv ℝ φ' y (eVec d a) =
      (fderiv ℝ (chartScalarR M c ψ) y (eVec d a) : ℂ) * φ y +
      (chartScalarR M c ψ y : ℂ) * fderiv ℝ φ y (eVec d a) := fun y hy => by
    have hd1 : HasFDerivAt (fun z => (chartScalarR M c ψ z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (chartScalarR M c ψ) y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        (((hψ.2 c hc).contDiffAt (c.isOpen_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt φ (fderiv ℝ φ y) y := (hφ_cd.differentiable (by simp) y).hasFDerivAt
    have hmul := (hd1.fun_mul hd2).fderiv
    have heval := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) hmul
    simpa [φ', add_comm, mul_comm] using heval
  -- Identify `chartPullbackFn (mulSmoothOnMLp u)` and `vecChartPullback (prodGradSmoothOnMLp u G)` a.e.
  have hpb_u : chartPullbackFn M c hc (mulSmoothOnMLp M hψ u) =ᵐ[μc]
      fun q => (chartScalarR M c ψ q.1 : ℂ) * chartPullbackFn M c hc u q := by
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (MemLp.coeFn_toLp (mulSmoothOnM_memLp M hψ u))] with q hq
    unfold mulSmoothOnMLp
    rw [hq]
    by_cases hy : q.1 ∈ c.target
    · simp only [chartPullbackFn, chartScalarR, hy, ↓reduceDIte]
      have hproj : utProj M (utChartInv M c hc q.1 hy q.2) =
          ⟨c.invFun q.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ := rfl
      rw [hproj]
    · simp [chartPullbackFn, chartScalarR, hy]
  have hpb_G : (fun q => vecChartPullback M c hc (prodGradSmoothOnMLp M hψ u G) q a) =ᵐ[μc]
      fun q => (chartScalarR M c ψ q.1 : ℂ) * vecChartPullback M c hc G q a +
        chartPullbackFn M c hc u q * (fderiv ℝ (chartScalarR M c ψ) q.1 (eVec d a) : ℂ) := by
    filter_upwards [vecChartPullback_ae_eq M hne hν_chart c hc (MemLp.coeFn_toLp (prodGradSmoothOnM_memLp M hψ u G))] with q hq
    unfold prodGradSmoothOnMLp
    rw [hq]
    by_cases hy : q.1 ∈ c.target
    · simp only [vecChartPullback, chartPullbackFn, chartScalarR, hy, ↓reduceDIte]
      set z := utChartInv M c hc q.1 hy q.2
      have hzc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc q.1 hy q.2
      have hproj : utProj M z = ⟨c.invFun q.1, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩ := rfl
      have hto : c.toFun (utProj M z).1 = q.1 := by rw [hproj]; exact c.right_inv q.1 hy
      have hsm_r : (ψ (utProj M z) : ℝ) • G z = ((ψ (utProj M z) : ℝ) : ℂ) • G z := by
        ext b; simp [PiLp.smul_apply, Complex.real_smul]
      rw [hsm_r, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        orthApplyC_frameToChartRot_gradOnM M hψ hc hzc a, hto, hproj]
      simp only [smul_eq_mul]
    · simp [vecChartPullback, chartPullbackFn, chartScalarR, hy]
  -- Split `htest` into the two integrals!
  have hfd_φ_cont : Continuous (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
      ((hφ_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv one_ne_zero)
  have hfd_φ_supp : HasCompactSupport (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    HasCompactSupport.comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) (hφ_supp.fderiv ℝ) rfl
  let η₁ : EuclideanVec d → ℂ := fun y => (chartScalarR M c ψ y : ℂ) * fderiv ℝ φ y (eVec d a)
  let η₂ : EuclideanVec d → ℂ := fun y =>
    if y ∈ c.target then (fderiv ℝ (chartScalarR M c ψ) y (eVec d a) : ℂ) * φ y else 0
  have hη₁_cont : Continuous η₁ := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ c.target
    · exact ((Complex.continuous_ofReal.comp_continuousOn (hψ.2 c hc).continuousOn).continuousAt
        (c.isOpen_target.mem_nhds hy)).mul hfd_φ_cont.continuousAt
    · have hnot : y ∉ tsupport (fun z => fderiv ℝ φ z (eVec d a)) := fun h =>
        hy (hφ_sub (tsupport_fderiv_subset ℝ (closure_minimal (fun z hz => subset_closure (by
          intro h0; exact hz (by dsimp only; rw [h0]; simp))) (isClosed_tsupport _) h)))
      have hev0 : η₁ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [η₁, image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr hev0.symm
  have hη₁_supp : HasCompactSupport η₁ :=
    hfd_φ_supp.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => subset_closure (by
      simp only [Function.mem_support, η₁, ne_eq, mul_eq_zero, not_or] at hy ⊢; exact hy.2))
      (isClosed_tsupport _))
  have hη₂_cont : Continuous η₂ := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ c.target
    · have hfd_c : ContinuousOn (fderiv ℝ (chartScalarR M c ψ)) c.target :=
        ((hψ.2 c hc).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen c.isOpen_target le_rfl
      have hev : η₂ =ᶠ[𝓝 y] fun z => (fderiv ℝ (chartScalarR M c ψ) z (eVec d a) : ℂ) * φ z := by
        filter_upwards [c.isOpen_target.mem_nhds hy] with z hz; simp [η₂, hz]
      refine ContinuousAt.congr ?_ hev.symm
      exact ((Complex.continuous_ofReal.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp_continuousOn hfd_c)).continuousAt
        (c.isOpen_target.mem_nhds hy)).mul hφ_cd.continuous.continuousAt
    · have hnot : y ∉ tsupport φ := fun h => hy (hφ_sub h)
      have hev0 : η₂ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
        simp [η₂, image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr hev0.symm
  have hη₂_supp : HasCompactSupport η₂ :=
    hφ_supp.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => subset_closure (by
      simp only [Function.mem_support, η₂, ne_eq] at hy ⊢
      intro h0; exact hy (by simp [h0]))) (isClosed_tsupport φ))
  have hi1 := integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc u) hη₁_cont hη₁_supp hg
  have hi2 := integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc u) hη₂_cont hη₂_supp hg
  have hmem_Ga : MemLp (fun q => vecChartPullback M c hc G q a) 2 μc :=
    (vecChartPullback_memLp M hne hν_chart c hc G).of_le
      ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
        (vecChartPullback_memLp M hne hν_chart c hc G).aestronglyMeasurable)
      (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
  have hi3 := integrable_mul_compact_mul_conj M hmem_Ga hφ'_cd.continuous hφ'_supp hg
  have hsplit_lhs : ∫ q, chartPullbackFn M c hc u q * fderiv ℝ φ' q.1 (eVec d a) * conj (g q.2) ∂μc =
      (∫ q, chartPullbackFn M c hc u q * η₂ q.1 * conj (g q.2) ∂μc) +
      (∫ q, chartPullbackFn M c hc u q * η₁ q.1 * conj (g q.2) ∂μc) := by
    rw [← integral_add hi2 hi1]
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target)
      (ν := sphereProbMeasure d)).ae (ae_restrict_mem c.isOpen_target.measurableSet)] with q hqt
    rw [hfd_φ' q.1 hqt]
    simp only [η₁, η₂, hqt, ↓reduceIte]; ring
  rw [hsplit_lhs, neg_add] at htest
  -- Rewrite goal LHS and RHS in terms of these three integrals!
  have hgoal_lhs : ∫ q, chartPullbackFn M c hc (mulSmoothOnMLp M hψ u) q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2) ∂μc =
      ∫ q, chartPullbackFn M c hc u q * η₁ q.1 * conj (g q.2) ∂μc := by
    apply integral_congr_ae
    filter_upwards [hpb_u] with q hq; rw [hq]; simp only [η₁]; ring
  have hgoal_rhs : ∫ q, vecChartPullback M c hc (prodGradSmoothOnMLp M hψ u G) q a * φ q.1 * conj (g q.2) ∂μc =
      (∫ q, vecChartPullback M c hc G q a * φ' q.1 * conj (g q.2) ∂μc) +
      (∫ q, chartPullbackFn M c hc u q * η₂ q.1 * conj (g q.2) ∂μc) := by
    rw [← integral_add hi3 hi2]
    apply integral_congr_ae
    filter_upwards [hpb_G, (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target)
      (ν := sphereProbMeasure d)).ae (ae_restrict_mem c.isOpen_target.measurableSet)] with q hq hqt
    rw [hq]; simp only [φ', η₂, hqt, ↓reduceIte]; ring
  rw [hgoal_lhs, hgoal_rhs]
  linear_combination htest

end WeakGradProps

end PolyhedralBilliards

end

