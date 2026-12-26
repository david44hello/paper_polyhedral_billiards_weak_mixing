-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovInst
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Harmonic Modes and All-Dimension Smooth Pestov Identities on `C_c^∞(SM°)` (§3)

Completes Section 3 on `SmoothScalarSubmodule M ν`:
1. Smoothness of parametric integrals over `S^{d-1}` (`contDiffOn_integral_sphere`).
2. Closure of `SmoothScalarSubmodule M ν` under fiberwise harmonic projection `projHarmonic M j`
   (`smProjHarmonic`) and containment of `chartTensorLp` (`chartTensorLp_mem_smoothScalarSubmodule`).
3. Instantiation of `HarmonicMode (mfdPestovSystem M hne hν_chart) j` for every smooth compactly
   supported degree-`j` harmonic mode `u ∈ SmoothScalarSubmodule M ν ∩ harmSubspace M j`.
4. All-dimension smooth mode Pestov identities `(P1)`, `(P2)`, `(P3)`, `(P3-d3)`, `(P2-d2)` (for
   `d = 2` via `SO(2)` Wirtinger Stokes/IBP), and pairwise adjointness `(X_+)^* = -X_-`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section SmoothPestovHarmonic

/-! ### Part 1: Smoothness of Parametric Integrals over `S^{d-1}` -/

section ParametricSphereIntegral

variable {d : ℕ}

lemma isOpenPosMeasure_sphereProbMeasure_of_neZero [NeZero d] :
    (sphereProbMeasure d).IsOpenPosMeasure :=
  ⟨fun _ hU hne => (sphereProbMeasure_open_pos hU hne).ne'⟩

lemma continuous_sum_finset {α β E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset β) (f : β → α → E)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma lp_coeFn_sum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → Lp ℂ 2 μ) :
    ((∑ b ∈ s, f b : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun x => ∑ b ∈ s, (f b : α → ℂ) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    exact hx
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

/-- `ContDiffOn ℝ (n : ℕ∞)` for parametric integrals `y ↦ ∫ v : S^{d-1}, F y v.1 ∂(sphereProbMeasure d)`
    into any real Banach space `E`, by induction on `n : ℕ`. -/
lemma contDiffOn_integral_sphere_nat {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set (EuclideanVec d)} (hU : IsOpen U) :
    ∀ (n : ℕ) (F : EuclideanVec d → EuclideanVec d → E),
      ContDiffOn ℝ (n : ℕ∞) (Function.uncurry F) (U ×ˢ ({0}ᶜ : Set (EuclideanVec d))) →
      ContDiffOn ℝ (n : ℕ∞)
        (fun y => ∫ v : Metric.sphere (0 : EuclideanVec d) 1, F y v.1 ∂(sphereProbMeasure d)) U := by
  intro n
  induction n generalizing E with
  | zero =>
    intro F hF
    rw [Nat.cast_zero, WithTop.coe_zero, contDiffOn_zero] at hF ⊢
    haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
    intro y₀ hy₀
    obtain ⟨r, hr, hcb⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
    have hcb' : Metric.closedBall y₀ (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hcb
    have hK_comp : IsCompact (Metric.closedBall y₀ (r / 2) ×ˢ Metric.sphere (0 : EuclideanVec d) 1) :=
      (isCompact_closedBall y₀ (r / 2)).prod (isCompact_sphere 0 1)
    have hK_sub : Metric.closedBall y₀ (r / 2) ×ˢ Metric.sphere (0 : EuclideanVec d) 1 ⊆
        U ×ˢ ({0}ᶜ : Set (EuclideanVec d)) :=
      Set.prod_mono hcb' (fun v hv h0 => by
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv; norm_num at hv)
    have hnorm_cont : ContinuousOn (fun p : EuclideanVec d × EuclideanVec d => ‖Function.uncurry F p‖)
        (Metric.closedBall y₀ (r / 2) ×ˢ Metric.sphere (0 : EuclideanVec d) 1) :=
      (hF.mono hK_sub).norm
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hnorm_cont
    have hcont_ball : ContinuousOn
        (fun y => ∫ v : Metric.sphere (0 : EuclideanVec d) 1, F y v.1 ∂(sphereProbMeasure d))
        (Metric.ball y₀ (r / 2)) := by
      refine continuousOn_of_dominated (bound := fun _ : Metric.sphere (0 : EuclideanVec d) 1 => M) ?_ ?_ ?_ ?_
      · intro y hy
        have hvc : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 => F y v.1) :=
          (hF.mono hK_sub).comp_continuous (continuous_const.prodMk continuous_subtypeVal)
            (fun v => ⟨Metric.ball_subset_closedBall hy, v.2⟩)
        exact hvc.aestronglyMeasurable
      · intro y hy
        refine Eventually.of_forall fun v => ?_
        have hle := hM (y, v.1) ⟨Metric.ball_subset_closedBall hy, v.2⟩
        simpa only [Function.uncurry, Real.norm_eq_abs, abs_norm] using hle
      · exact integrable_const M
      · refine Eventually.of_forall fun v => ?_
        exact (hF.mono hK_sub).comp (continuousOn_id.prodMk continuousOn_const)
          (fun y hy => ⟨Metric.ball_subset_closedBall hy, v.2⟩)
    exact (hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))).continuousWithinAt
  | succ n ih =>
    intro F hF
    haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
    have hopen : IsOpen (U ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := hU.prod isOpen_compl_singleton
    let F' : EuclideanVec d → EuclideanVec d → (EuclideanVec d →L[ℝ] E) :=
      fun y w => (fderiv ℝ (Function.uncurry F) (y, w)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanVec d) (EuclideanVec d))
    have hF'_cd : ContDiffOn ℝ (n : ℕ∞) (Function.uncurry F') (U ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := by
      have hfd_cd : ContDiffOn ℝ (n : ℕ∞) (fderiv ℝ (Function.uncurry F)) (U ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := by
        have h1 : ContDiffOn ℝ ((n : ℕ∞) + 1) (Function.uncurry F) (U ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := by
          simpa [Nat.cast_succ] using hF
        exact h1.fderiv_of_isOpen hopen le_rfl
      let preL : (EuclideanVec d × EuclideanVec d →L[ℝ] E) →L[ℝ] (EuclideanVec d →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (EuclideanVec d) (EuclideanVec d × EuclideanVec d) E).flip
          (ContinuousLinearMap.inl ℝ (EuclideanVec d) (EuclideanVec d))
      have heq : Function.uncurry F' = fun p => preL (fderiv ℝ (Function.uncurry F) p) := rfl
      rw [heq]
      exact preL.contDiff.contDiffOn.comp hfd_cd (Set.mapsTo_univ _ _)
    have hF_hasFD : ∀ y ∈ U, ∀ w : EuclideanVec d, w ≠ 0 →
        HasFDerivAt (fun y' => F y' w) (F' y w) y := by
      intro y hy w hw
      have hdiff : DifferentiableAt ℝ (Function.uncurry F) (y, w) :=
        (hF.contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hw))).differentiableAt
          (by exact_mod_cast (Nat.succ_ne_zero n))
      exact hdiff.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const w y))
    have hint_hasFD : ∀ y ∈ U,
        HasFDerivAt
          (fun y' => ∫ v : Metric.sphere (0 : EuclideanVec d) 1, F y' v.1 ∂(sphereProbMeasure d))
          (∫ v : Metric.sphere (0 : EuclideanVec d) 1, F' y v.1 ∂(sphereProbMeasure d)) y := by
      intro y hy
      obtain ⟨r, hr, hcb⟩ := Metric.isOpen_iff.mp hU y hy
      have hcb' : Metric.closedBall y (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hcb
      have hK_comp : IsCompact (Metric.closedBall y (r / 2) ×ˢ Metric.sphere (0 : EuclideanVec d) 1) :=
        (isCompact_closedBall y (r / 2)).prod (isCompact_sphere 0 1)
      have hK_sub : Metric.closedBall y (r / 2) ×ˢ Metric.sphere (0 : EuclideanVec d) 1 ⊆
          U ×ˢ ({0}ᶜ : Set (EuclideanVec d)) :=
        Set.prod_mono hcb' (fun v hv h0 => by
          rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hv; norm_num at hv)
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF'_cd.continuousOn.mono hK_sub).norm
      have hbound_int : Integrable (fun _ : Metric.sphere (0 : EuclideanVec d) 1 => M) (sphereProbMeasure d) :=
        integrable_const M
      have hF_meas : ∀ᶠ y' in 𝓝 y, AEStronglyMeasurable (fun v : Metric.sphere (0 : EuclideanVec d) 1 => F y' v.1) (sphereProbMeasure d) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr))] with y' hy'
        exact ((hF.continuousOn.mono hK_sub).comp_continuous (continuous_const.prodMk continuous_subtypeVal)
          (fun v => ⟨Metric.ball_subset_closedBall hy', v.2⟩)).aestronglyMeasurable
      have hF_int : Integrable (fun v : Metric.sphere (0 : EuclideanVec d) 1 => F y v.1) (sphereProbMeasure d) := by
        have hcont : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 => F y v.1) :=
          (hF.continuousOn.mono hK_sub).comp_continuous (continuous_const.prodMk continuous_subtypeVal)
            (fun v => ⟨Metric.mem_closedBall_self (half_pos hr).le, v.2⟩)
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hF'_meas : AEStronglyMeasurable (fun v : Metric.sphere (0 : EuclideanVec d) 1 => F' y v.1) (sphereProbMeasure d) :=
        ((hF'_cd.continuousOn.mono hK_sub).comp_continuous (continuous_const.prodMk continuous_subtypeVal)
          (fun v => ⟨Metric.mem_closedBall_self (half_pos hr).le, v.2⟩)).aestronglyMeasurable
      have h_bd : ∀ᵐ v : Metric.sphere (0 : EuclideanVec d) 1 ∂(sphereProbMeasure d),
          ∀ y' ∈ Metric.ball y (r / 2), ‖F' y' v.1‖ ≤ M :=
        Eventually.of_forall fun v y' hy' => by
          have hle := hM (y', v.1) ⟨Metric.ball_subset_closedBall hy', v.2⟩
          simpa only [Function.uncurry, Real.norm_eq_abs, abs_norm] using hle
      have h_diff : ∀ᵐ v : Metric.sphere (0 : EuclideanVec d) 1 ∂(sphereProbMeasure d),
          ∀ y' ∈ Metric.ball y (r / 2), HasFDerivAt (fun z => F z v.1) (F' y' v.1) y' :=
        Eventually.of_forall fun v y' hy' =>
          hF_hasFD y' (hcb' (Metric.ball_subset_closedBall hy')) v.1 (fun h0 => by
            have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this)
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.ball_mem_nhds y (half_pos hr)) hF_meas hF_int hF'_meas h_bd hbound_int h_diff
    have hsucc : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (((n : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 := by
      norm_cast
    rw [hsucc, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun y hy => (hint_hasFD y hy).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hfd_eq : Set.EqOn
        (fderivWithin ℝ (fun y => ∫ v : Metric.sphere (0 : EuclideanVec d) 1, F y v.1 ∂(sphereProbMeasure d)) U)
        (fun y => ∫ v : Metric.sphere (0 : EuclideanVec d) 1, F' y v.1 ∂(sphereProbMeasure d)) U := by
      intro y hy
      rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hy) (hint_hasFD y hy).differentiableAt,
        (hint_hasFD y hy).fderiv]
    exact (ih F' hF'_cd).congr hfd_eq

/-- Smoothness (`ContDiffOn ℝ ⊤`) of parametric integrals over `S^{d-1}`. -/
theorem contDiffOn_integral_sphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set (EuclideanVec d)} (hU : IsOpen U)
    {F : EuclideanVec d → EuclideanVec d → E}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∫ v : Metric.sphere (0 : EuclideanVec d) 1, F y v.1 ∂(sphereProbMeasure d)) U := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_sphere_nat hU n F (hF.of_le (WithTop.coe_le_coe.mpr le_top))

end ParametricSphereIntegral

/-! ### Part 2: Smoothness of `chartTensorLp` and Fiberwise Harmonic Projection `smProjHarmonic` -/

section SmoothHarmonicProjection

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Every smooth chart-localized tensor `chartTensorFn M c hc φ p` is `IsSmoothCompactScalar`. -/
lemma isSmoothCompactScalar_chartTensorFn
    (hne : FlatBounds M)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
    (p : MvPolynomial (Fin d) ℂ) :
    IsSmoothCompactScalar M (chartTensorFn M c hc φ p) := by
  refine ⟨?_, ?_⟩
  · -- Compact support away from `Σ`
    set K : Set M.core.Carrier := c.invFun '' tsupport φ
    have hK_comp : IsCompact K := hφ_supp.image_of_continuousOn (c.continuousOn_invFun.mono hφ_sub)
    have hK_reg : K ⊆ M.core.Sigmaᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo (hφ_sub hy))
    have hdist_ex : ∃ δ > 0, ∀ x ∈ K, δ ≤ regularScale x M.core.Sigma := by
      by_cases hKne : K.Nonempty
      · obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_comp.exists_isMinOn hKne (continuous_regularScale_pt M.core.Sigma).continuousOn
        have hpos : 0 < regularScale x₀ M.core.Sigma := by
          rcases lt_or_eq_of_le (regularScale_nonneg (x := x₀) (s := M.core.Sigma)) with h | h
          · exact h
          · exfalso
            have hmem := mem_closure_of_regularScale_zero h.symm
            rw [M.core.isClosed_Sigma.closure_eq] at hmem
            exact hK_reg hx₀K hmem
        exact ⟨regularScale x₀ M.core.Sigma, hpos, fun x hx => hx₀min hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨1, one_pos, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩
    obtain ⟨δ, hδ, hdist⟩ := hdist_ex
    refine ⟨δ, hδ, fun z hz => ?_⟩
    unfold chartTensorFn
    split_ifs with hzs
    · have hnot : c.toFun (utProj M z).1 ∉ tsupport φ := fun hmem => by
        have hmemK : (utProj M z).1 ∈ K := ⟨c.toFun (utProj M z).1, hmem, c.left_inv _ hzs⟩
        have := hdist (utProj M z).1 hmemK
        unfold distToSigma at hz; linarith
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · rfl
  · -- `ContDiffOn ℝ ⊤` in every flat chart `c' ∈ M.charts`
    intro c' hc'
    rintro ⟨y₀, w₀⟩ ⟨hy₀, hw₀⟩
    have hw₀' : w₀ ≠ 0 := hw₀
    set x₀ : MReg M := ⟨c'.invFun y₀, Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hy₀)⟩
    set K : Set M.core.Carrier := c.invFun '' tsupport φ
    have hK_comp : IsCompact K := hφ_supp.image_of_continuousOn (c.continuousOn_invFun.mono hφ_sub)
    have hK_sub : K ⊆ c.source := by rintro _ ⟨y, hy, rfl⟩; exact c.invMapsTo (hφ_sub hy)
    by_cases hx₀ : x₀.1 ∈ c.source
    · -- Use `chartExtScalar_transition` on `(c', c)` at `x₀`!
      have hx₀' : x₀.1 ∈ c'.source := c'.invMapsTo hy₀
      set R := chartRot M c' c x₀.1
      obtain ⟨b, _, hev_nhds⟩ := chartExt_transition_nhds M hc' hc hx₀' hx₀
      have hc'x₀ : c'.toFun x₀.1 = y₀ := c'.right_inv y₀ hy₀
      rw [hc'x₀] at hev_nhds
      have hev : Function.uncurry (chartExtScalar M c' hc' (chartTensorFn M c hc φ p)) =ᶠ[𝓝 (y₀, w₀)]
          fun q : EuclideanVec d × EuclideanVec d =>
            φ (orthApply R q.1 + b) * evalPolyVec p (orthApply R (‖q.2‖⁻¹ • q.2)) := by
        rw [nhds_prod_eq]
        filter_upwards [hev_nhds.prod_mk (isOpen_compl_singleton.mem_nhds hw₀')] with ⟨y, w⟩ ⟨⟨hyt, hyt2, hinv⟩, hw⟩
        have hw' : w ≠ 0 := hw
        have hRw : orthApply R w ≠ 0 := fun h => hw' (by
          have := haar_orthApply_norm R w; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
        simp only [Function.uncurry, chartExtScalar, hyt, hw', and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
        rw [← (hinv w hw').1]
        unfold chartTensorFn
        have hsrc : (utProj M (utChartInv M c hc (orthApply R y + b) hyt2 (normSphere (orthApply R w) hRw))).1 ∈ c.source :=
          c.invMapsTo hyt2
        rw [dif_pos hsrc]
        have hto : c.toFun (utProj M (utChartInv M c hc (orthApply R y + b) hyt2 (normSphere (orthApply R w) hRw))).1 =
            orthApply R y + b := c.right_inv _ hyt2
        have hvel : (utChartEquiv M c hc ⟨utChartInv M c hc (orthApply R y + b) hyt2 (normSphere (orthApply R w) hRw), hsrc⟩).2 =
            normSphere (orthApply R w) hRw := congrArg Prod.snd (utChartFwd_utChartInv M c hc _ hyt2 _)
        rw [hto, hvel]
        have hns : (normSphere (orthApply R w) hRw).1 = orthApply R (‖w‖⁻¹ • w) := by
          change ‖orthApply R w‖⁻¹ • orthApply R w = orthApply R (‖w‖⁻¹ • w)
          rw [haar_orthApply_norm, orthApply_smul]
        rw [hns]
      have hcd_rhs : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q : EuclideanVec d × EuclideanVec d =>
            φ (orthApply R q.1 + b) * evalPolyVec p (orthApply R (‖q.2‖⁻¹ • q.2))) (y₀, w₀) := by
        let RL : EuclideanVec d →L[ℝ] EuclideanVec d := R.1.val
        have haff_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : EuclideanVec d × EuclideanVec d => orthApply R q.1 + b) (y₀, w₀) :=
          ((RL.contDiff.comp contDiff_fst).add contDiff_const).contDiffAt
        have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : EuclideanVec d × EuclideanVec d => (‖q.2‖⁻¹ : ℝ) • q.2) (y₀, w₀) :=
          (((contDiffAt_norm ℝ hw₀').inv (norm_ne_zero_iff.mpr hw₀')).comp (y₀, w₀) contDiffAt_snd).smul contDiffAt_snd
        have hv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : EuclideanVec d × EuclideanVec d => orthApply R ((‖q.2‖⁻¹ : ℝ) • q.2)) (y₀, w₀) :=
          RL.contDiff.contDiffAt.comp (y₀, w₀) hnorm_cd
        exact (hφ_cd.contDiffAt.comp (y₀, w₀) haff_cd).mul ((contDiff_evalPolyVec p).contDiffAt.comp (y₀, w₀) hv_cd)
      exact (hcd_rhs.congr_of_eventuallyEq hev).contDiffWithinAt
    · -- Outside `c.source`, hence outside closed compact `K`, so identically `0` near `(y₀, w₀)`!
      have hx₀_notK : x₀.1 ∉ K := fun hm => hx₀ (hK_sub hm)
      have hU'_open : IsOpen (c'.target ∩ c'.invFun ⁻¹' Kᶜ) :=
        c'.continuousOn_invFun.isOpen_inter_preimage c'.isOpen_target hK_comp.isClosed.isOpen_compl
      have hy₀U' : y₀ ∈ c'.target ∩ c'.invFun ⁻¹' Kᶜ := ⟨hy₀, hx₀_notK⟩
      have hev : Function.uncurry (chartExtScalar M c' hc' (chartTensorFn M c hc φ p)) =ᶠ[𝓝 (y₀, w₀)]
          fun _ => (0 : ℂ) := by
        filter_upwards [(hU'_open.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod hy₀U' hw₀')] with ⟨y, w⟩ ⟨⟨hyt, hy_notK⟩, hw⟩
        have hw' : w ≠ 0 := hw
        simp only [Function.uncurry, chartExtScalar, hyt, hw', and_self, ne_eq, not_false_eq_true, ↓reduceDIte,
          chartTensorFn]
        by_cases hzs : (utProj M (utChartInv M c' hc' y hyt (normSphere w hw'))).1 ∈ c.source
        · rw [dif_pos hzs]
          have hnot : c.toFun (utProj M (utChartInv M c' hc' y hyt (normSphere w hw'))).1 ∉ tsupport φ := fun hmem =>
            hy_notK ⟨c.toFun (c'.invFun y), hmem, c.left_inv _ hzs⟩
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
        · rw [dif_neg hzs]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

lemma chartTensorLp_mem_smoothScalarSubmodule
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
    (p : MvPolynomial (Fin d) ℂ) :
    chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub p ∈ SmoothScalarSubmodule M ν :=
  ⟨chartTensorFn M c hc φ p,
   isSmoothCompactScalar_chartTensorFn M hne c hc hφ_cd hφ_supp hφ_sub p,
   MemLp.coeFn_toLp _⟩

/-- Fiberwise harmonic projection of a smooth scalar function `f` on `SM°` at degree `j`,
    defined via the frame chart and `harmBasisPoly d j`. -/
noncomputable def rawProjHarmonic (j : ℕ) (f : UnitTangent M → ℂ) (z : UnitTangent M) : ℂ :=
  let c := frameChart M (utProj M z)
  have hc := frameChart_mem M (utProj M z)
  ∑ α : Fin (harmDim d j),
    (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d j α) w.1) *
        chartExtScalar M c hc f (c.toFun (utProj M z).1) w.1 ∂(sphereProbMeasure d)) *
    evalPolyVec (harmBasisPoly d j α) (frameVel M z).1

/-- Chart-independent formula for `rawProjHarmonic M j f` in ANY flat chart `c ∈ M.charts`! -/
lemma chartExtScalar_rawProjHarmonic {j : ℕ} {f : UnitTangent M → ℂ}
    (hf : IsSmoothCompactScalar M f)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) :
    chartExtScalar M c hc (rawProjHarmonic M j f) y w =
      ∑ α : Fin (harmDim d j),
        (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c hc f y v.1
          ∂(sphereProbMeasure d)) *
        homogZeroExt j (harmBasisPoly d j α) w := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : (sphereProbMeasure d).IsOpenPosMeasure := isOpenPosMeasure_sphereProbMeasure_of_neZero
  set x : MReg M := ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
  set c₀ := frameChart M x
  have hc₀ := frameChart_mem M x
  have hx₀ : x.1 ∈ c₀.source := mem_frameChart_source M x
  have hx : x.1 ∈ c.source := c.invMapsTo hy
  set R : OrthGroup (EuclideanVec d) := chartRot M c₀ c x
  -- Fiber slices in charts `c₀` and `c` as continuous maps `S^{d-1} → ℂ`
  have hopen₀ : IsOpen (c₀.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c₀.isOpen_target.prod isOpen_compl_singleton
  have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
  let φ₀ : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) :=
    ⟨fun v => chartExtScalar M c₀ hc₀ f (c₀.toFun x.1) v.1,
     (hf.2 c₀ hc₀).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
       (fun v => ⟨c₀.mapsTo hx₀, fun h0 => by
         change v.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
  let φ : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) :=
    ⟨fun v => chartExtScalar M c hc f y v.1,
     (hf.2 c hc).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
       (fun v => ⟨hy, fun h0 => by
         change v.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
  -- Transition: `φ (orthSphereMap R v) = φ₀ v` for all `v ∈ S^{d-1}`!
  have htr : ∀ v : Metric.sphere (0 : EuclideanVec d) 1, φ (orthSphereMap R v) = φ₀ v := by
    intro v
    have hv0 : v.1 ≠ 0 := fun h0 => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this
    obtain ⟨_, _, _, htr_v⟩ := chartExtScalar_transition M hc₀ hc hx₀ hx f
    have h1 : chartExtScalar M c hc f (c.toFun x.1) (orthApply R v.1) =
        chartExtScalar M c₀ hc₀ f (c₀.toFun x.1) v.1 := mem_of_mem_nhds (htr_v v.1 hv0)
    have hcy : c.toFun x.1 = y := c.right_inv y hy
    rw [hcy] at h1
    exact h1
  -- Hence in `L²(S^{d-1})`, `φ₀.toLp = compMeasurePreserving (orthSphereMap R) φ.toLp`!
  have hLp_eq : φ₀.toLp 2 (sphereProbMeasure d) ℂ =
      Lp.compMeasurePreserving (orthSphereMap R) (haar_measurePreserving_orthSphereMap R)
        (φ.toLp 2 (sphereProbMeasure d) ℂ) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) φ₀,
      Lp.coeFn_compMeasurePreserving (φ.toLp 2 (sphereProbMeasure d) ℂ) (haar_measurePreserving_orthSphereMap R),
      (haar_measurePreserving_orthSphereMap R).quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) φ)] with v hv1 hv2 hv3
    rw [hv1, hv2, Function.comp_apply, hv3, htr v]
  -- Apply `sphereHarmonicProj_orth`!
  have hproj_eq : sphereHarmonicProj d j (φ₀.toLp 2 (sphereProbMeasure d) ℂ) =
      Lp.compMeasurePreserving (orthSphereMap R) (haar_measurePreserving_orthSphereMap R)
        (sphereHarmonicProj d j (φ.toLp 2 (sphereProbMeasure d) ℂ)) := by
    rw [hLp_eq, ← sphereHarmonicProj_orth hd j R]
  -- Evaluate both sides via `sphereHarmonicProj_eq_sum` as continuous functions on `S^{d-1}`!
  let lhsC : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) :=
    ⟨fun v => ∑ α : Fin (harmDim d j),
      (∫ u : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ₀ u ∂(sphereProbMeasure d)) *
      evalPolyVec (harmBasisPoly d j α) v.1,
     continuous_sum_finset _ _ fun α _ => continuous_const.mul (polyToSphereC (harmBasisPoly d j α)).continuous⟩
  let rhsC : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) :=
    ⟨fun v => ∑ α : Fin (harmDim d j),
      (∫ u : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ u ∂(sphereProbMeasure d)) *
      evalPolyVec (harmBasisPoly d j α) (orthSphereMap R v).1,
     continuous_sum_finset _ _ fun α _ => continuous_const.mul
       ((polyToSphereC (harmBasisPoly d j α)).continuous.comp
         ((R.1.val.continuous.comp continuous_subtypeVal).subtype_mk _))⟩
  have hlhs_ae : (sphereHarmonicProj d j (φ₀.toLp 2 (sphereProbMeasure d) ℂ) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] lhsC := by
    rw [sphereHarmonicProj_eq_sum]
    have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim d j)))
      (fun α => ⟪polyToSphereLp d (harmBasisPoly d j α), φ₀.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
        polyToSphereLp d (harmBasisPoly d j α))
    have hterm_ae : ∀ α : Fin (harmDim d j),
        ((⟪polyToSphereLp d (harmBasisPoly d j α), φ₀.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
          polyToSphereLp d (harmBasisPoly d j α) : Lp ℂ 2 (sphereProbMeasure d)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
        fun v => (∫ u : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ₀ u ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) v.1 := fun α => by
      have hip : ⟪polyToSphereLp d (harmBasisPoly d j α), φ₀.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ =
          ∫ u : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ₀ u ∂(sphereProbMeasure d) := by
        rw [inner_polyToSphereLp_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) φ₀] with u hu
        rw [hu]
      filter_upwards [Lp.coeFn_smul ⟪polyToSphereLp d (harmBasisPoly d j α), φ₀.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ
          (polyToSphereLp d (harmBasisPoly d j α)),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (harmBasisPoly d j α))] with v hv1 hv2
      rw [hv1, Pi.smul_apply, smul_eq_mul, hip]
      change _ * ((polyToSphereC (harmBasisPoly d j α)).toLp 2 (sphereProbMeasure d) ℂ v) = _
      rw [hv2]; rfl
    have hall : ∀ᵐ v ∂(sphereProbMeasure d), ∀ α : Fin (harmDim d j),
        ((⟪polyToSphereLp d (harmBasisPoly d j α), φ₀.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
          polyToSphereLp d (harmBasisPoly d j α) : Lp ℂ 2 (sphereProbMeasure d)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v =
        (∫ u : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ₀ u ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) v.1 := ae_all_iff.mpr hterm_ae
    filter_upwards [hsum_ae, hall] with v hv1 hv2
    rw [hv1]; exact Finset.sum_congr rfl fun α _ => hv2 α
  have hrhs_ae : (Lp.compMeasurePreserving (orthSphereMap R) (haar_measurePreserving_orthSphereMap R)
      (sphereHarmonicProj d j (φ.toLp 2 (sphereProbMeasure d) ℂ)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] rhsC := by
    have hbase : (sphereHarmonicProj d j (φ.toLp 2 (sphereProbMeasure d) ℂ) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
        fun v => ∑ α : Fin (harmDim d j),
          (∫ u : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ u ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) v.1 := by
      rw [sphereHarmonicProj_eq_sum]
      have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim d j)))
        (fun α => ⟪polyToSphereLp d (harmBasisPoly d j α), φ.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
          polyToSphereLp d (harmBasisPoly d j α))
      have hall : ∀ᵐ v ∂(sphereProbMeasure d), ∀ α : Fin (harmDim d j),
          ((⟪polyToSphereLp d (harmBasisPoly d j α), φ.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
            polyToSphereLp d (harmBasisPoly d j α) : Lp ℂ 2 (sphereProbMeasure d)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v =
          (∫ u : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ u ∂(sphereProbMeasure d)) *
            evalPolyVec (harmBasisPoly d j α) v.1 := ae_all_iff.mpr fun α => by
        have hip : ⟪polyToSphereLp d (harmBasisPoly d j α), φ.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ =
            ∫ u : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) u.1) * φ u ∂(sphereProbMeasure d) := by
          rw [inner_polyToSphereLp_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) φ] with u hu
          rw [hu]
        filter_upwards [Lp.coeFn_smul ⟪polyToSphereLp d (harmBasisPoly d j α), φ.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ
            (polyToSphereLp d (harmBasisPoly d j α)),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (harmBasisPoly d j α))] with v hv1 hv2
        rw [hv1, Pi.smul_apply, smul_eq_mul, hip]
        change _ * ((polyToSphereC (harmBasisPoly d j α)).toLp 2 (sphereProbMeasure d) ℂ v) = _
        rw [hv2]; rfl
      filter_upwards [hsum_ae, hall] with v hv1 hv2
      rw [hv1]; exact Finset.sum_congr rfl fun α _ => hv2 α
    filter_upwards [Lp.coeFn_compMeasurePreserving (sphereHarmonicProj d j (φ.toLp 2 (sphereProbMeasure d) ℂ))
        (haar_measurePreserving_orthSphereMap R),
      (haar_measurePreserving_orthSphereMap R).quasiMeasurePreserving.ae hbase] with v hv1 hv2
    rw [hv1, Function.comp_apply, hv2]; rfl
  have hpt : ∀ v : Metric.sphere (0 : EuclideanVec d) 1, lhsC v = rhsC v := by
    have hae : (lhsC : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] rhsC := by
      have h1 : (lhsC : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
          (Lp.compMeasurePreserving (orthSphereMap R) (haar_measurePreserving_orthSphereMap R)
            (sphereHarmonicProj d j (φ.toLp 2 (sphereProbMeasure d) ℂ)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) := by
        rw [← hproj_eq]; exact hlhs_ae.symm
      exact h1.trans hrhs_ae
    exact congrFun ((Continuous.ae_eq_iff_eq (sphereProbMeasure d) lhsC.continuous rhsC.continuous).mp hae)
  -- Now evaluate at `v := frameVel M z` where `z := utChartInv M c hc y hy (normSphere w hw)`!
  set z : UnitTangent M := utChartInv M c hc y hy (normSphere w hw)
  have hxz : utProj M z = x := rfl
  have hrot_v : orthSphereMap R (frameVel M z) = normSphere w hw := by
    have htr_z := utChartEquiv_transition M c₀ c hc₀ hc z hx₀ hx
    have hfwd := congrArg Prod.snd (utChartFwd_utChartInv M c hc y hy (normSphere w hw))
    exact htr_z.symm.trans hfwd
  simp only [chartExtScalar, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  have heval := hpt (frameVel M z)
  dsimp only [rhsC, ContinuousMap.coe_mk] at heval
  rw [hrot_v] at heval
  have hlhs_eq : rawProjHarmonic M j f z = lhsC (frameVel M z) := rfl
  rw [hlhs_eq, heval]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hv0 : v.1 ≠ 0 := fun h0 => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this
    simp [φ, chartExtScalar, hy, hv0]
  · -- `evalPolyVec p_α (normSphere w hw).1 = homogZeroExt j p_α w` by degree-`j` homogeneity of `p_α`!
    have hhom := (harmBasisPoly_mem d j α).1
    unfold homogZeroExt evalPolyVec
    have hscale : (fun a : Fin d => (((normSphere w hw).1 a : ℝ) : ℂ)) =
        ((‖w‖⁻¹ : ℝ) : ℂ) • (fun a : Fin d => (w a : ℂ)) := by
      ext a; change ((‖w‖⁻¹ * w a : ℝ) : ℂ) = _; push_cast; rfl
    rw [hscale]
    have hmv := MvPolynomial.IsHomogeneous.eval_smul hhom ((‖w‖⁻¹ : ℝ) : ℂ) (fun a : Fin d => (w a : ℂ))
    rw [hmv, Complex.real_smul]
    push_cast [inv_pow]
    rfl

/-- `rawProjHarmonic M j f` is `IsSmoothCompactScalar` whenever `f` is! -/
lemma isSmoothCompactScalar_rawProjHarmonic {j : ℕ} {f : UnitTangent M → ℂ}
    (hf : IsSmoothCompactScalar M f) :
    IsSmoothCompactScalar M (rawProjHarmonic M j f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, hs⟩ := hf.1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    unfold rawProjHarmonic
    refine Finset.sum_eq_zero fun α _ => ?_
    have h0 : ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) w.1) *
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) f
            ((frameChart M (utProj M z)).toFun (utProj M z).1) w.1
        ∂(sphereProbMeasure d) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
      dsimp only [Pi.zero_apply]
      have hw0 : w.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
      have hx := mem_frameChart_source M (utProj M z)
      have hxt := (frameChart M (utProj M z)).mapsTo hx
      simp only [chartExtScalar, hxt, hw0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hdist_eq : distToSigma M (utProj M (utChartInv M (frameChart M (utProj M z))
          (frameChart_mem M (utProj M z)) ((frameChart M (utProj M z)).toFun (utProj M z).1) hxt (normSphere w.1 hw0))) =
          distToSigma M (utProj M z) := by
        unfold distToSigma; congr 1
        exact (frameChart M (utProj M z)).left_inv _ hx
      rw [hs _ (hdist_eq.symm ▸ hz), mul_zero]
    rw [h0, zero_mul]
  · intro c hc
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have heq : Set.EqOn (Function.uncurry (chartExtScalar M c hc (rawProjHarmonic M j f)))
        (fun q : EuclideanVec d × EuclideanVec d =>
          ∑ α : Fin (harmDim d j),
            (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c hc f q.1 v.1
              ∂(sphereProbMeasure d)) *
            homogZeroExt j (harmBasisPoly d j α) q.2)
        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := by
      rintro ⟨y, w⟩ ⟨hy, hw⟩
      exact chartExtScalar_rawProjHarmonic M hf hc hy hw
    refine ContDiffOn.congr ?_ heq
    refine ContDiffOn.sum fun α _ => ?_
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun y w => conj (evalPolyVec (harmBasisPoly d j α) w) * chartExtScalar M c hc f y w)
        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := by
      have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : EuclideanVec d × EuclideanVec d => conj (evalPolyVec (harmBasisPoly d j α) q.2))
          (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
        Complex.conjCLE.contDiff.contDiffOn.comp
          ((contDiff_evalPolyVec (harmBasisPoly d j α)).contDiffOn.comp contDiffOn_snd (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)
      exact hp_cd.mul (hf.2 c hc)
    have hcoeff_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c hc f y v.1
          ∂(sphereProbMeasure d)) c.target :=
      contDiffOn_integral_sphere c.isOpen_target hF_cd
    exact (hcoeff_cd.comp (contDiffOn_fst (s := c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) (fun _ hp => hp.1)).mul
      ((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).comp
        (contDiffOn_snd (s := c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) (fun _ hp => hp.2))

section WithMeasure

variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

include hne hν_chart

/-- Reusable helper: if `f` and `g` agree a.e. in every chart pullback, then `f =ᵐ[ν] g` globally! -/
lemma ae_eq_of_chartPullbackFn_ae_eq {E : Type*} [Zero E] {f g : UnitTangent M → E}
    (hchart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts),
      chartPullbackFn M c hc f =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
        chartPullbackFn M c hc g) :
    f =ᵐ[ν] g := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : { z : UnitTangent M | ¬ f z = g z } ⊆
      ⋃ n : ℕ, { z : UnitTangent M | ¬ f z = g z ∧ (utProj M z).1 ∈ (atlasSeq M n).source } := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨frameIdx M (utProj M z), hz, mem_frameChart_source M (utProj M z)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  set cₙ := atlasSeq M n
  have hcₙ := atlasSeq_mem M n
  set μₙ := (volume.restrict cₙ.target).prod (sphereProbMeasure d)
  have hnull : μₙ { q | ¬ chartPullbackFn M cₙ hcₙ f q = chartPullbackFn M cₙ hcₙ g q } = 0 :=
    ae_iff.mp (hchart cₙ hcₙ)
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  have hprod_zero : (volume.prod (sphereProbMeasure d)) (N ∩ (cₙ.target ×ˢ Set.univ)) = 0 := by
    have hrest : μₙ = (volume.prod (sphereProbMeasure d)).restrict (cₙ.target ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hrest, Measure.restrict_apply hN_meas] at hN_zero
    exact hN_zero
  have hν_null : ν { z | ∃ (hz : (utProj M z).1 ∈ cₙ.source),
      (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) ∈ N ∩ (cₙ.target ×ˢ Set.univ) } = 0 := by
    rw [hν_chart cₙ hcₙ _ (hN_meas.inter (cₙ.isOpen_target.measurableSet.prod MeasurableSet.univ))
      Set.inter_subset_right, hprod_zero, mul_zero]
  refine measure_mono_null ?_ hν_null
  intro z ⟨hz_neq, hz_src⟩
  refine ⟨hz_src, ⟨hN_sub ?_, cₙ.mapsTo hz_src, Set.mem_univ _⟩⟩
  change ¬ chartPullbackFn M cₙ hcₙ f (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz_src⟩).2) =
      chartPullbackFn M cₙ hcₙ g (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz_src⟩).2)
  have ht : cₙ.toFun (utProj M z).1 ∈ cₙ.target := cₙ.mapsTo hz_src
  have hz_inv : utChartInv M cₙ hcₙ (cₙ.toFun (utProj M z).1) ht (utChartEquiv M cₙ hcₙ ⟨z, hz_src⟩).2 = z :=
    utChartInv_utChartFwd M cₙ hcₙ z hz_src
  simp only [chartPullbackFn, ht, ↓reduceDIte, hz_inv]
  exact hz_neq

/-- For `u ∈ SmoothScalarSubmodule M ν`, `projHarmonic M j u.1` is represented by `rawProjHarmonic M j (smRep M u)`! -/
lemma projHarmonic_ae_eq_rawProjHarmonic (j : ℕ) (u : SmoothScalarSubmodule M ν) :
    (projHarmonic M j u.1 : UnitTangent M → ℂ) =ᵐ[ν] rawProjHarmonic M j (smRep M u) := by
  haveI : NeZero d := neZero_of_two_le hd
  refine ae_eq_of_chartPullbackFn_ae_eq M hne hν_chart fun c hc => ?_
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  have hform := projHarmonic_chart_formula M hne hν_chart c hc j u.1
  have hpb_u := chartPullbackFn_ae_eq M hne hν_chart c hc (smRep_ae_eq M u)
  have hslice_u := Measure.ae_ae_of_ae_prod hpb_u
  have hfst_u := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d)).ae hslice_u
  have hfst_t := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d)).ae
    (ae_restrict_mem c.isOpen_target.measurableSet)
  filter_upwards [hform, hfst_u, hfst_t] with q hq hqu hqt
  rw [hq]
  have hv0 : q.2.1 ≠ 0 := fun h0 => by have := mem_sphere_zero_iff_norm.mp q.2.2; rw [h0, norm_zero] at this; norm_num at this
  have h1 := chartExtScalar_rawProjHarmonic M (j := j) (smRep_smooth M u) hc hqt hv0
  rw [chartExtScalar_unit M c hc (rawProjHarmonic M j (smRep M u)) hqt q.2] at h1
  simp only [chartPullbackFn, hqt, ↓reduceDIte]
  rw [h1]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hv1 : ‖q.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
  have hhom1 : homogZeroExt j (harmBasisPoly d j α) q.2.1 = evalPolyVec (harmBasisPoly d j α) q.2.1 := by
    simp [homogZeroExt, hv1]
  rw [hhom1]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [hqu] with v hv
  simp only [chartPullbackFn, hqt, ↓reduceDIte] at hv ⊢
  rw [hv, chartExtScalar_unit M c hc (smRep M u) hqt v]

/-- `SmoothScalarSubmodule M ν` is closed under fiberwise harmonic projection `projHarmonic M j`! -/
theorem projHarmonic_mem_smoothScalarSubmodule (j : ℕ) (u : SmoothScalarSubmodule M ν) :
    projHarmonic M j u.1 ∈ SmoothScalarSubmodule M ν :=
  ⟨rawProjHarmonic M j (smRep M u),
   isSmoothCompactScalar_rawProjHarmonic M (smRep_smooth M u),
   projHarmonic_ae_eq_rawProjHarmonic M hne hν_chart j u⟩

/-- Linear fiberwise harmonic projection `P_j` on `SmoothScalarSubmodule M ν`. -/
noncomputable def smProjHarmonic (j : ℕ) :
    SmoothScalarSubmodule M ν →ₗ[ℂ] SmoothScalarSubmodule M ν where
  toFun u := ⟨projHarmonic M j u.1, projHarmonic_mem_smoothScalarSubmodule M hne hν_chart j u⟩
  map_add' u v := Subtype.ext (map_add (projHarmonic M j) u.1 v.1)
  map_smul' α u := Subtype.ext (map_smul (projHarmonic M j) α u.1)

lemma smProjHarmonic_val (j : ℕ) (u : SmoothScalarSubmodule M ν) :
    (smProjHarmonic M hne hν_chart j u).1 = projHarmonic M j u.1 := rfl

lemma smRep_smProjHarmonic (j : ℕ) (u : SmoothScalarSubmodule M ν) :
    smRep M (smProjHarmonic M hne hν_chart j u) = rawProjHarmonic M j (smRep M u) :=
  eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart
    (smRep_smooth M (smProjHarmonic M hne hν_chart j u))
    (isSmoothCompactScalar_rawProjHarmonic M (smRep_smooth M u))
    ((smRep_ae_eq M (smProjHarmonic M hne hν_chart j u)).symm.trans
      (projHarmonic_ae_eq_rawProjHarmonic M hne hν_chart j u))

lemma smRep_eq_rawProjHarmonic_of_mem {j : ℕ} {u : SmoothScalarSubmodule M ν}
    (hu : u.1 ∈ harmSubspace M j) :
    smRep M u = rawProjHarmonic M j (smRep M u) := by
  haveI : CompleteSpace (harmSubspace (ν := ν) M j) := (isClosed_harmSubspace (ν := ν) M j).completeSpace_coe
  have hproj : smProjHarmonic M hne hν_chart j u = u := by
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr hu
  conv_lhs => rw [← hproj]
  exact smRep_smProjHarmonic M hne hν_chart j u

/-! ### Part 3: `HarmonicMode` Instantiation and All-Dimension Smooth Mode Pestov Identities -/

/-- For any smooth degree-`j` harmonic mode `u`, `smLapV u = -j(j+d-2) • u`. -/
theorem smLapV_of_mem_harmSubspace {j : ℕ} {u : SmoothScalarSubmodule M ν}
    (hu : u.1 ∈ harmSubspace M j) :
    smLapV M hne hν_chart u = -(kappa (d : ℝ) (j : ℝ) : ℂ) • u := by
  apply smoothScalar_ext M
  rw [smRep_smul M hne hν_chart]
  simp only [smLapV, smDivV, smGradV, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    smRep_mkSmoothScalar M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
  ext z
  set c := frameChart M (utProj M z)
  have hc := frameChart_mem M (utProj M z)
  have hx := mem_frameChart_source M (utProj M z)
  have hv1 : ‖(frameVel M z).1‖ = 1 := mem_sphere_zero_iff_norm.mp (frameVel M z).2
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
  have hu_sm := smRep_smooth M u
  have hrep := smRep_eq_rawProjHarmonic_of_mem M hne hν_chart hu
  -- Express `rawDivV (rawGradV (smRep u)) z = lapV (chartExtScalar c (smRep u)) (c x) v`
  have hz_inv : utChartInv M c hc (c.toFun (utProj M z).1) (c.mapsTo hx) (frameVel M z) = z :=
    utChartInv_utChartFwd M c hc z hx
  have hlap := chartExtScalar_rawLapV_unit M hu_sm hc (c.mapsTo hx) hv1
  rw [chartExtScalar_unit M c hc (rawLapV M (smRep M u)) (c.mapsTo hx) (frameVel M z), hz_inv] at hlap
  change rawLapV M (smRep M u) z = -(kappa (d : ℝ) (j : ℝ) : ℂ) * smRep M u z
  rw [hlap]
  dsimp only [c]
  -- On `{0}ᶜ`, `chartExtScalar c (smRep u) (c x) w = ∑ α, coeff_α * homogZeroExt j p_α w`!
  let coeff : Fin (harmDim d j) → ℂ := fun α =>
    ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) v.1
      ∂(sphereProbMeasure d)
  have hslice_eq : ∀ w : EuclideanVec d, w ≠ 0 →
      chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w =
        ∑ α : Fin (harmDim d j), coeff α * homogZeroExt j (harmBasisPoly d j α) w := fun w hw => by
    conv_lhs => rw [hrep]
    exact chartExtScalar_rawProjHarmonic M hu_sm hc (c.mapsTo hx) hw
  have hcd_h : ∀ α : Fin (harmDim d j),
      ContDiffAt ℝ (2 : WithTop ℕ∞) (homogZeroExt j (harmBasisPoly d j α)) (frameVel M z).1 := fun α =>
    ((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).contDiffAt (isOpen_compl_singleton.mem_nhds hv0)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  -- Linearity of `lapV` on finite sums in `w` at `(c x, v)`!
  have hlap_sum : lapV (chartExtScalar M c hc (smRep M u)) (c.toFun (utProj M z).1) (frameVel M z).1 =
      ∑ α : Fin (harmDim d j), coeff α * lapV (fun _ w => homogZeroExt j (harmBasisPoly d j α) w)
        (c.toFun (utProj M z).1) (frameVel M z).1 := by
    unfold lapV divV gradV
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hev_a : (fun w => fderiv ℝ (fun w' => chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w') w (eVec d a)) =ᶠ[𝓝 (frameVel M z).1]
        fun w => ∑ α : Fin (harmDim d j), coeff α * fderiv ℝ (homogZeroExt j (harmBasisPoly d j α)) w (eVec d a) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
      have hev_w : (fun w' => chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w') =ᶠ[𝓝 w]
          fun w' => ∑ α : Fin (harmDim d j), coeff α * homogZeroExt j (harmBasisPoly d j α) w' := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w' hw'
        exact hslice_eq w' hw'
      rw [hev_w.fderiv_eq]
      have hd_α : ∀ α ∈ (Finset.univ : Finset (Fin (harmDim d j))),
          DifferentiableAt ℝ (fun w' => coeff α * homogZeroExt j (harmBasisPoly d j α) w') w := fun α _ =>
        (((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).contDiffAt (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)).const_mul (coeff α)
      have hsum_ev1 : (∑ α : Fin (harmDim d j), fderiv ℝ (fun w' => coeff α * homogZeroExt j (harmBasisPoly d j α) w') w) (eVec d a) =
          ∑ α : Fin (harmDim d j), fderiv ℝ (fun w' => coeff α * homogZeroExt j (harmBasisPoly d j α) w') w (eVec d a) :=
        map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) _ _
      rw [fderiv_fun_sum hd_α, hsum_ev1]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hd0 : DifferentiableAt ℝ (homogZeroExt j (harmBasisPoly d j α)) w :=
        ((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).contDiffAt (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)
      rw [fderiv_const_mul hd0 (coeff α)]; rfl
    rw [hev_a.fderiv_eq]
    have hd2_α : ∀ α ∈ (Finset.univ : Finset (Fin (harmDim d j))),
        DifferentiableAt ℝ (fun w => coeff α * fderiv ℝ (homogZeroExt j (harmBasisPoly d j α)) w (eVec d a)) (frameVel M z).1 := fun α _ => by
      have hfd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ (homogZeroExt j (harmBasisPoly d j α))) (frameVel M z).1 :=
        (hcd_h α).fderiv_right (by norm_num)
      have hfd_a : DifferentiableAt ℝ (fun w => fderiv ℝ (homogZeroExt j (harmBasisPoly d j α)) w (eVec d a)) (frameVel M z).1 :=
        ((ContinuousLinearMap.apply ℝ ℂ (eVec d a)).contDiff.contDiffAt.comp _ hfd1).differentiableAt one_ne_zero
      exact hfd_a.const_mul (coeff α)
    have hsum_ev2 : (∑ α : Fin (harmDim d j), fderiv ℝ (fun w => coeff α * fderiv ℝ (homogZeroExt j (harmBasisPoly d j α)) w (eVec d a)) (frameVel M z).1) (eVec d a) =
        ∑ α : Fin (harmDim d j), fderiv ℝ (fun w => coeff α * fderiv ℝ (homogZeroExt j (harmBasisPoly d j α)) w (eVec d a)) (frameVel M z).1 (eVec d a) :=
      map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) _ _
    rw [fderiv_fun_sum hd2_α, hsum_ev2]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hd2_0 : DifferentiableAt ℝ (fun w => fderiv ℝ (homogZeroExt j (harmBasisPoly d j α)) w (eVec d a)) (frameVel M z).1 := by
      have hfd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (fderiv ℝ (homogZeroExt j (harmBasisPoly d j α))) (frameVel M z).1 :=
        (hcd_h α).fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℂ (eVec d a)).contDiff.contDiffAt.comp _ hfd1).differentiableAt one_ne_zero
    rw [fderiv_const_mul hd2_0 (coeff α)]; rfl
  rw [hlap_sum]
  have hval_u : smRep M u z = ∑ α : Fin (harmDim d j), coeff α * evalPolyVec (harmBasisPoly d j α) (frameVel M z).1 := by
    have h1 := hslice_eq (frameVel M z).1 hv0
    rw [chartExtScalar_unit M c hc (smRep M u) (c.mapsTo hx) (frameVel M z), hz_inv] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun α _ => by simp [homogZeroExt, hv1]
  rw [hval_u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [lapV_homogHarmonic_eq hd (harmBasisPoly_mem d j α) (c.toFun (utProj M z).1) (frameVel M z).1 hv1]
  unfold kappa
  push_cast
  ring

/-- For any smooth degree-`j` harmonic mode `u`, `smX u` splits cleanly into `Ω_{j+1} ⊕ Ω_{j-1}`! -/
theorem smX_split_of_mem_harmSubspace {j : ℕ} {u : SmoothScalarSubmodule M ν}
    (hu : u.1 ∈ harmSubspace M j) :
    smX M hne hν_chart u =
      smProjHarmonic M hne hν_chart (j + 1) (smX M hne hν_chart u) +
      (if j = 0 then 0 else smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u)) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : (sphereProbMeasure d).IsOpenPosMeasure := isOpenPosMeasure_sphereProbMeasure_of_neZero
  haveI : CompleteSpace (sphereHarmonicSubspace d (j + 1)) :=
    (isClosed_sphereHarmonicSubspace d (j + 1)).completeSpace_coe
  haveI : CompleteSpace (sphereHarmonicSubspace d (j - 1)) :=
    (isClosed_sphereHarmonicSubspace d (j - 1)).completeSpace_coe
  apply smoothScalar_ext M
  rw [smRep_add M hne hν_chart, smRep_smProjHarmonic M hne hν_chart]
  have hrep_m : smRep M (if j = 0 then (0 : SmoothScalarSubmodule M ν) else smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u)) =
      fun z => if j = 0 then 0 else rawProjHarmonic M (j - 1) (smRep M (smX M hne hν_chart u)) z := by
    split_ifs with hj
    · ext z
      have h0 : smRep M (0 : SmoothScalarSubmodule M ν) = fun _ => 0 :=
        eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M 0)
          ⟨⟨1, one_pos, fun _ _ => rfl⟩, fun c hc => by
            have : Function.uncurry (chartExtScalar M c hc (fun _ => (0 : ℂ))) = fun _ => 0 := by
              ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
            rw [this]; exact contDiffOn_const⟩
          ((smRep_ae_eq M 0).symm.trans (Lp.coeFn_zero ℂ 2 ν))
      rw [h0]
    · exact smRep_smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u)
  rw [hrep_m]
  -- Pointwise at every `z : UnitTangent M`, show the fiber slice of `smRep (smX u)` at `x = utProj M z` lies in `Ω_{j+1} ⊕ Ω_{j-1}`!
  ext z
  set c := frameChart M (utProj M z)
  have hc := frameChart_mem M (utProj M z)
  have hx := mem_frameChart_source M (utProj M z)
  have hxt := c.mapsTo hx
  have hu_sm := smRep_smooth M u
  have hXu_sm := smRep_smooth M (smX M hne hν_chart u)
  have hrep_u := smRep_eq_rawProjHarmonic_of_mem M hne hν_chart hu
  have hrep_Xu : smRep M (smX M hne hν_chart u) = rawX M (smRep M u) :=
    smRep_mkSmoothScalar M hne hν_chart (rawX M (smRep M u)) (isSmoothCompactScalar_rawX M hu_sm)
  -- Define smooth chart coefficients `coeff_α(y)` on `c.target`
  let coeff : Fin (harmDim d j) → EuclideanVec d → ℂ := fun α y =>
    ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c hc (smRep M u) y v.1
      ∂(sphereProbMeasure d)
  have hcoeff_diff : ∀ α : Fin (harmDim d j), DifferentiableAt ℝ (coeff α) (c.toFun (utProj M z).1) := fun α => by
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun y w => conj (evalPolyVec (harmBasisPoly d j α) w) * chartExtScalar M c hc (smRep M u) y w)
        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      (Complex.conjCLE.contDiff.contDiffOn.comp
        ((contDiff_evalPolyVec _).contDiffOn.comp contDiffOn_snd (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)).mul (hu_sm.2 c hc)
    exact ((contDiffOn_integral_sphere c.isOpen_target hF_cd).contDiffAt (c.isOpen_target.mem_nhds hxt)).differentiableAt (by simp)
  -- For EVERY `v ∈ S^{d-1}`, compute `chartExtScalar c (smRep (smX u)) (c x) v.1`!
  let sliceC : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) :=
    ⟨fun v => chartExtScalar M c hc (smRep M (smX M hne hν_chart u)) (c.toFun (utProj M z).1) v.1,
     (hXu_sm.2 c hc).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
       (fun v => ⟨hxt, fun h0 => by
         change v.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp v.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
  have hslice_formula : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
      sliceC v = ∑ a : Fin d, ∑ α : Fin (harmDim d j),
        (fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a)) *
          ((v.1 a : ℂ) * evalPolyVec (harmBasisPoly d j α) v.1) := by
    intro v
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv0 : v.1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    change chartExtScalar M c hc (smRep M (smX M hne hν_chart u)) (c.toFun (utProj M z).1) v.1 = _
    rw [hrep_Xu, chartExtScalar_rawX M hu_sm hc hxt hv0, geodesicX_of_norm_eq_one _ hv1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hev_y : (fun y => chartExtScalar M c hc (smRep M u) y v.1) =ᶠ[𝓝 (c.toFun (utProj M z).1)]
        fun y => ∑ α : Fin (harmDim d j), coeff α y * evalPolyVec (harmBasisPoly d j α) v.1 := by
      filter_upwards [c.isOpen_target.mem_nhds hxt] with y hy
      conv_lhs => rw [hrep_u]
      rw [chartExtScalar_rawProjHarmonic M hu_sm hc hy hv0]
      exact Finset.sum_congr rfl fun α _ => by simp only [homogZeroExt, hv1, one_pow, inv_one, one_smul, coeff, c]
    change (v.1 a : ℂ) * fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y v.1) (c.toFun (utProj M z).1) (eVec d a) = _
    rw [hev_y.fderiv_eq]
    have hd_α : ∀ α ∈ (Finset.univ : Finset (Fin (harmDim d j))),
        DifferentiableAt ℝ (fun y => coeff α y * evalPolyVec (harmBasisPoly d j α) v.1) (c.toFun (utProj M z).1) :=
      fun α _ => (hcoeff_diff α).mul_const _
    have hsum_ev : (∑ α : Fin (harmDim d j), fderiv ℝ (fun y => coeff α y * evalPolyVec (harmBasisPoly d j α) v.1) (c.toFun (utProj M z).1)) (eVec d a) =
        ∑ α : Fin (harmDim d j), fderiv ℝ (fun y => coeff α y * evalPolyVec (harmBasisPoly d j α) v.1) (c.toFun (utProj M z).1) (eVec d a) :=
      map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) _ _
    rw [fderiv_fun_sum hd_α, hsum_ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [fderiv_mul_const (hcoeff_diff α)]
    change (v.1 a : ℂ) * (evalPolyVec (harmBasisPoly d j α) v.1 * fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a)) = _
    ring
  -- By `coord_mul_harmonic_split`, `sliceC.toLp = g_plus + g_minus` with `g_plus ∈ Ω_{j+1}` and `g_minus ∈ Ω_{j-1}` (or `0` if `j = 0`)!
  have hsplit_Lp : ∃ (gp gm : Lp ℂ 2 (sphereProbMeasure d)),
      gp ∈ sphereHarmonicSubspace d (j + 1) ∧
      (if j = 0 then gm = 0 else gm ∈ sphereHarmonicSubspace d (j - 1)) ∧
      sliceC.toLp 2 (sphereProbMeasure d) ℂ = gp + gm := by
    let qp : Fin d → Fin (harmDim d j) → MvPolynomial (Fin d) ℂ := fun a α =>
      Classical.choose (coord_mul_harmonic_split hd (harmBasisPoly_mem d j α) a)
    let qm : Fin d → Fin (harmDim d j) → MvPolynomial (Fin d) ℂ := fun a α =>
      Classical.choose (Classical.choose_spec (coord_mul_harmonic_split hd (harmBasisPoly_mem d j α) a))
    have hq_spec : ∀ a α, qp a α ∈ homogHarmonicPoly d (j + 1) ∧
        (if j = 0 then qm a α = 0 else qm a α ∈ homogHarmonicPoly d (j - 1)) ∧
        ∀ v : EuclideanVec d, ‖v‖ = 1 →
          (v a : ℂ) * evalPolyVec (harmBasisPoly d j α) v = evalPolyVec (qp a α) v + evalPolyVec (qm a α) v :=
      fun a α => Classical.choose_spec (Classical.choose_spec (coord_mul_harmonic_split hd (harmBasisPoly_mem d j α) a))
    refine ⟨∑ a : Fin d, ∑ α : Fin (harmDim d j),
        (fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a)) • polyToSphereLp d (qp a α),
      ∑ a : Fin d, ∑ α : Fin (harmDim d j),
        (fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a)) • polyToSphereLp d (qm a α), ?_, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨qp a α, (hq_spec a α).1, rfl⟩
    · split_ifs with hj0
      · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun α _ => ?_
        have hqm0 : qm a α = 0 := by simpa [hj0] using (hq_spec a α).2.1
        rw [hqm0, show polyToSphereLp d (0 : MvPolynomial (Fin d) ℂ) = 0 from map_zero (polyToSphereLpLinear d), smul_zero]
      · refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
        have hqmm : qm a α ∈ homogHarmonicPoly d (j - 1) := by simpa [hj0] using (hq_spec a α).2.1
        exact Submodule.subset_span ⟨qm a α, hqmm, rfl⟩
    · -- Equality in `Lp ℂ 2 (sphereProbMeasure d)` from pointwise equality on `S^{d-1}`!
      rw [← Finset.sum_add_distrib]
      have hterm_eq : ∀ a : Fin d,
          (∑ α : Fin (harmDim d j), fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a) • polyToSphereLp d (qp a α)) +
          (∑ α : Fin (harmDim d j), fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a) • polyToSphereLp d (qm a α)) =
          ∑ α : Fin (harmDim d j), fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a) •
            polyToSphereLp d (qp a α + qm a α) := fun a => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => by
          rw [← smul_add]
          change _ • (polyToSphereLpLinear d (qp a α) + polyToSphereLpLinear d (qm a α)) = _
          rw [← map_add]; rfl
      simp_rw [hterm_eq]
      -- Convert RHS finite sum into `polyToSphereLp d P` for a single polynomial `P`!
      let P : MvPolynomial (Fin d) ℂ :=
        ∑ a : Fin d, ∑ α : Fin (harmDim d j),
          (fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a)) • (qp a α + qm a α)
      have hP_lp : polyToSphereLp d P =
          ∑ a : Fin d, ∑ α : Fin (harmDim d j),
            (fderiv ℝ (coeff α) (c.toFun (utProj M z).1) (eVec d a)) • polyToSphereLp d (qp a α + qm a α) := by
        change polyToSphereLpLinear d P = _
        simp only [P, map_sum, map_smul]; rfl
      rw [← hP_lp]
      apply Lp.ext
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) sliceC,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC P)] with v hv1 hv2
      rw [hv1, show (polyToSphereLp d P : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v =
          (polyToSphereC P).toLp 2 (sphereProbMeasure d) ℂ v from rfl, hv2, hslice_formula v]
      change _ = evalPolyVec P v.1
      simp only [P, evalPolyVec, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_add]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
      have hsp := (hq_spec a α).2.2 v.1 (mem_sphere_zero_iff_norm.mp v.2)
      unfold evalPolyVec at hsp
      rw [hsp]
  obtain ⟨gp, gm, hgp_mem, hgm_mem, hslice_sum⟩ := hsplit_Lp
  -- Projecting `sliceC.toLp = gp + gm` gives `sphereHarmonicProj (j+1) = gp` and `(if j=0 then 0 else sphereHarmonicProj (j-1)) = gm`!
  have hproj_zero : ∀ (k : ℕ) (g : Lp ℂ 2 (sphereProbMeasure d)),
      (∀ w ∈ sphereHarmonicSubspace d k, ⟪w, g⟫_ℂ = 0) → sphereHarmonicProj d k g = 0 := by
    intro k g h
    rw [sphereHarmonicProj_eq_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [h _ (Submodule.subset_span ⟨_, harmBasisPoly_mem d k α, rfl⟩), zero_smul]
  have hproj_sum : sliceC.toLp 2 (sphereProbMeasure d) ℂ =
      sphereHarmonicProj d (j + 1) (sliceC.toLp 2 (sphereProbMeasure d) ℂ) +
      (if j = 0 then 0 else sphereHarmonicProj d (j - 1) (sliceC.toLp 2 (sphereProbMeasure d) ℂ)) := by
    have hP_gp : sphereHarmonicProj d (j + 1) gp = gp :=
      Submodule.starProjection_eq_self_iff.mpr hgp_mem
    have hP_gm : sphereHarmonicProj d (j + 1) gm = 0 := by
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at hgm_mem; rw [hgm_mem, map_zero]
      · simp only [hj0, ↓reduceIte] at hgm_mem
        exact hproj_zero (j + 1) gm fun w hw => sphereHarmonicSubspace_orthogonal hd (by omega) w hw gm hgm_mem
    have hPm_gp : (if j = 0 then 0 else sphereHarmonicProj d (j - 1) gp) = 0 := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte]
        exact hproj_zero (j - 1) gp fun w hw => sphereHarmonicSubspace_orthogonal hd (by omega) w hw gp hgp_mem
    have hPm_gm : (if j = 0 then 0 else sphereHarmonicProj d (j - 1) gm) = gm := by
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at hgm_mem ⊢; exact hgm_mem.symm
      · simp only [hj0, ↓reduceIte] at hgm_mem ⊢; exact Submodule.starProjection_eq_self_iff.mpr hgm_mem
    rw [hslice_sum, map_add, hP_gp, hP_gm, add_zero]
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte] at hgm_mem ⊢; rw [hgm_mem, add_zero]
    · simp only [hj0, ↓reduceIte] at hPm_gp hPm_gm ⊢; rw [map_add, hPm_gp, hPm_gm, zero_add]
  -- Evaluate both continuous functions at `v = frameVel M z`!
  let rhsC : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) :=
    ⟨fun v =>
      (∑ α : Fin (harmDim d (j + 1)),
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d (j + 1) α) w.1) * sliceC w ∂(sphereProbMeasure d)) *
        evalPolyVec (harmBasisPoly d (j + 1) α) v.1) +
      (if j = 0 then 0 else
        ∑ α : Fin (harmDim d (j - 1)),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d (j - 1) α) w.1) * sliceC w ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d (j - 1) α) v.1),
     (continuous_sum_finset _ _ fun α _ => continuous_const.mul (polyToSphereC _).continuous).add
       (by split_ifs; exact continuous_const; exact continuous_sum_finset _ _ fun α _ => continuous_const.mul (polyToSphereC _).continuous)⟩
  have hproj_ae_sum : ∀ k : ℕ,
      (sphereHarmonicProj d k (sliceC.toLp 2 (sphereProbMeasure d) ℂ) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
      fun v => ∑ α : Fin (harmDim d k),
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d k α) w.1) * sliceC w ∂(sphereProbMeasure d)) *
        evalPolyVec (harmBasisPoly d k α) v.1 := fun k => by
    rw [sphereHarmonicProj_eq_sum]
    have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim d k)))
      (fun α => ⟪polyToSphereLp d (harmBasisPoly d k α), sliceC.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
        polyToSphereLp d (harmBasisPoly d k α))
    have hall : ∀ᵐ v ∂(sphereProbMeasure d), ∀ α : Fin (harmDim d k),
        ((⟪polyToSphereLp d (harmBasisPoly d k α), sliceC.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ •
          polyToSphereLp d (harmBasisPoly d k α) : Lp ℂ 2 (sphereProbMeasure d)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v =
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d k α) w.1) * sliceC w ∂(sphereProbMeasure d)) *
        evalPolyVec (harmBasisPoly d k α) v.1 := ae_all_iff.mpr fun α => by
      have hip : ⟪polyToSphereLp d (harmBasisPoly d k α), sliceC.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ =
          ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d k α) w.1) * sliceC w ∂(sphereProbMeasure d) := by
        rw [inner_polyToSphereLp_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) sliceC] with w hw
        rw [hw]
      filter_upwards [Lp.coeFn_smul ⟪polyToSphereLp d (harmBasisPoly d k α), sliceC.toLp 2 (sphereProbMeasure d) ℂ⟫_ℂ
          (polyToSphereLp d (harmBasisPoly d k α)),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (harmBasisPoly d k α))] with v hv1 hv2
      rw [hv1, Pi.smul_apply, smul_eq_mul, hip]
      change _ * ((polyToSphereC (harmBasisPoly d k α)).toLp 2 (sphereProbMeasure d) ℂ v) = _
      rw [hv2]; rfl
    filter_upwards [hsum_ae, hall] with v hv1 hv2
    rw [hv1]; exact Finset.sum_congr rfl fun α _ => hv2 α
  have hae_eq : (sliceC : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] rhsC := by
    have h1 := (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) sliceC).symm
    have h2 : ((sphereHarmonicProj d (j + 1) (sliceC.toLp 2 (sphereProbMeasure d) ℂ) +
        (if j = 0 then 0 else sphereHarmonicProj d (j - 1) (sliceC.toLp 2 (sphereProbMeasure d) ℂ)) :
        Lp ℂ 2 (sphereProbMeasure d)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d] rhsC := by
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, add_zero]
        filter_upwards [hproj_ae_sum (j + 1)] with v hv
        simp only [rhsC, ContinuousMap.coe_mk, hj0, ↓reduceIte, add_zero]
        simpa only [hj0] using hv
      · simp only [hj0, ↓reduceIte]
        filter_upwards [Lp.coeFn_add (sphereHarmonicProj d (j + 1) (sliceC.toLp 2 (sphereProbMeasure d) ℂ))
            (sphereHarmonicProj d (j - 1) (sliceC.toLp 2 (sphereProbMeasure d) ℂ)),
          hproj_ae_sum (j + 1), hproj_ae_sum (j - 1)] with v hv1 hv2 hv3
        rw [hv1, Pi.add_apply, hv2, hv3]
        simp only [rhsC, ContinuousMap.coe_mk, hj0, ↓reduceIte]
    exact h1.trans (by rw [hproj_sum]; exact h2)
  have hpt := congrFun ((Continuous.ae_eq_iff_eq (sphereProbMeasure d) sliceC.continuous rhsC.continuous).mp hae_eq) (frameVel M z)
  have hz_inv : utChartInv M c hc (c.toFun (utProj M z).1) hxt (frameVel M z) = z :=
    utChartInv_utChartFwd M c hc z hx
  have hlhs_at : sliceC (frameVel M z) = smRep M (smX M hne hν_chart u) z := by
    change chartExtScalar M c hc (smRep M (smX M hne hν_chart u)) (c.toFun (utProj M z).1) (frameVel M z).1 = _
    rw [chartExtScalar_unit M c hc _ hxt (frameVel M z), hz_inv]
  rw [← hlhs_at, hpt]; rfl

/-- For `u ∈ SmoothScalarSubmodule M ν` with `u.1 ∈ harmSubspace M j`,
    `(smGradV u).1 = gradVHarmOp M hne hν_chart j u.1`! -/
theorem smGradV_eq_gradVHarmOp {j : ℕ} {u : SmoothScalarSubmodule M ν}
    (hu : u.1 ∈ harmSubspace M j) :
    (smGradV M hne hν_chart u).1 = gradVHarmOp M hne hν_chart j u.1 := by
  haveI : NeZero d := neZero_of_two_le hd
  apply Lp.ext
  have hmem_raw : MemLp (gradVHarmRaw M j u.1) 2 ν :=
    ((Classical.choose_spec (gradVHarmRaw_memLp_and_bound M hne hν_chart j)).2 u.1).1
  have hcoe_op : (gradVHarmOp M hne hν_chart j u.1 : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      gradVHarmRaw M j u.1 := MemLp.coeFn_toLp hmem_raw
  have hcoe_sm : ((smGradV M hne hν_chart u).1 : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      rawGradV M (smRep M u) :=
    MemLp.coeFn_toLp (memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradV M (smRep_smooth M u)))
  refine hcoe_sm.trans (Filter.EventuallyEq.trans ?_ hcoe_op.symm)
  -- Show `rawGradV M (smRep M u) =ᵐ[ν] gradVHarmRaw M j u.1` piece-by-piece on `framePiece M n`!
  have hmk_ae : ((Lp.aestronglyMeasurable u.1).mk u.1 : UnitTangent M → ℂ) =ᵐ[ν] smRep M u :=
    (Lp.aestronglyMeasurable u.1).ae_eq_mk.symm.trans (smRep_ae_eq M u)
  have hpiece : ∀ n : ℕ, ∀ᵐ z ∂(ν.restrict { z | utProj M z ∈ framePiece M n }),
      rawGradV M (smRep M u) z = gradVHarmRaw M j u.1 z := by
    intro n
    set cₙ := atlasSeq M n
    have hcₙ := atlasSeq_mem M n
    have hpb := chartPullbackFn_ae_eq M hne hν_chart cₙ hcₙ hmk_ae
    have hslice := Measure.ae_ae_of_ae_prod hpb
    have hbad_y : volume.restrict cₙ.target { y | ¬ (y ∈ cₙ.target ∧
        ∀ᵐ w ∂(sphereProbMeasure d),
          chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u.1).mk u.1) (y, w) =
            chartPullbackFn M cₙ hcₙ (smRep M u) (y, w)) } = 0 := by
      rw [← ae_iff]
      filter_upwards [ae_restrict_mem cₙ.isOpen_target.measurableSet, hslice] with y hy1 hy2
      exact ⟨hy1, hy2⟩
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hbad_y
    have hN_int : (volume.prod (sphereProbMeasure d)) ((N ∩ cₙ.target) ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, ← Measure.restrict_apply hN_meas, hN_zero, zero_mul]
    have hν_null : ν { z | ∃ (hz : (utProj M z).1 ∈ cₙ.source),
        (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) ∈ (N ∩ cₙ.target) ×ˢ Set.univ } = 0 := by
      rw [hν_chart cₙ hcₙ _ ((hN_meas.inter cₙ.isOpen_target.measurableSet).prod MeasurableSet.univ)
        (Set.prod_mono Set.inter_subset_right subset_rfl), hN_int, mul_zero]
    rw [ae_iff, Measure.restrict_apply' (s := { z | utProj M z ∈ framePiece M n })
      ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable)]
    refine measure_mono_null ?_ hν_null
    intro z ⟨hz_neq, hz_fp⟩
    have hidx : frameIdx M (utProj M z) = n := hz_fp
    have hz_src : (utProj M z).1 ∈ cₙ.source := by
      change (utProj M z).1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M (utProj M z)
    refine ⟨hz_src, ⟨hN_sub ?_, cₙ.mapsTo hz_src⟩, Set.mem_univ _⟩
    rintro ⟨hy_t, hy_sl⟩
    apply hz_neq
    -- At `z`, `frameChart M (utProj M z) = cₙ`, so compute both sides explicitly!
    have hfc : frameChart M (utProj M z) = cₙ := congrArg (atlasSeq M) hidx
    have hv1 : ‖(frameVel M z).1‖ = 1 := mem_sphere_zero_iff_norm.mp (frameVel M z).2
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    have hrep_u := smRep_eq_rawProjHarmonic_of_mem M hne hν_chart hu
    ext a
    -- First compute `rawGradV M (smRep M u) z a` using `hrep_u`!
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hxt₀ := c₀.mapsTo hx₀
    have hev_w : (fun w => chartExtScalar M c₀ hc₀ (smRep M u) (c₀.toFun (utProj M z).1) w) =ᶠ[𝓝 (frameVel M z).1]
        fun w => ∑ α : Fin (harmDim d j),
          (∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
              chartExtScalar M c₀ hc₀ (smRep M u) (c₀.toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d)) *
          homogZeroExt j (harmBasisPoly d j α) w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
      conv_lhs => rw [hrep_u]
      exact chartExtScalar_rawProjHarmonic M (smRep_smooth M u) hc₀ hxt₀ hw
    have hraw_eq : (rawGradV M (smRep M u) z).ofLp a =
        ∑ α : Fin (harmDim d j),
          (∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
              chartExtScalar M c₀ hc₀ (smRep M u) (c₀.toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d)) *
          (polyGradV j (harmBasisPoly d j α) (frameVel M z)).ofLp a := by
      simp only [rawGradV, PiLp.toLp_apply, gradV0_of_norm_eq_one _ hv1, gradV, polyGradV]
      rw [hev_w.fderiv_eq]
      have hd_α : ∀ α ∈ (Finset.univ : Finset (Fin (harmDim d j))),
          DifferentiableAt ℝ (fun w =>
            (∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
                chartExtScalar M c₀ hc₀ (smRep M u) (c₀.toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d)) *
            homogZeroExt j (harmBasisPoly d j α) w) (frameVel M z).1 := fun α _ =>
        (((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).contDiffAt (isOpen_compl_singleton.mem_nhds hv0)).differentiableAt (by simp)).const_mul _
      have hsum_ev : (∑ α : Fin (harmDim d j), fderiv ℝ (fun w =>
            (∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
                chartExtScalar M c₀ hc₀ (smRep M u) (c₀.toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d)) *
            homogZeroExt j (harmBasisPoly d j α) w) (frameVel M z).1) (eVec d a) =
          ∑ α : Fin (harmDim d j), fderiv ℝ (fun w =>
            (∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
                chartExtScalar M c₀ hc₀ (smRep M u) (c₀.toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d)) *
            homogZeroExt j (harmBasisPoly d j α) w) (frameVel M z).1 (eVec d a) :=
        map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) _ _
      rw [fderiv_fun_sum hd_α, hsum_ev]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hd0 : DifferentiableAt ℝ (homogZeroExt j (harmBasisPoly d j α)) (frameVel M z).1 :=
        ((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).contDiffAt (isOpen_compl_singleton.mem_nhds hv0)).differentiableAt (by simp)
      rw [fderiv_const_mul hd0 _]; rfl
    rw [hraw_eq]
    unfold gradVHarmRaw
    have hsum_lp : (∑ α : Fin (harmDim d j),
        (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) *
            chartPullbackFn M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
              ((Lp.aestronglyMeasurable u.1).mk u.1)
              ((frameChart M (utProj M z)).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
          polyGradV j (harmBasisPoly d j α) (frameVel M z)).ofLp a =
        ∑ α : Fin (harmDim d j),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) *
              chartPullbackFn M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                ((Lp.aestronglyMeasurable u.1).mk u.1)
                ((frameChart M (utProj M z)).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) *
            (polyGradV j (harmBasisPoly d j α) (frameVel M z)).ofLp a := by
      have h1 := map_sum (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ)
        (fun α : Fin (harmDim d j) =>
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) *
              chartPullbackFn M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                ((Lp.aestronglyMeasurable u.1).mk u.1)
                ((frameChart M (utProj M z)).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
            polyGradV j (harmBasisPoly d j α) (frameVel M z)) Finset.univ
      simpa [PiLp.smul_apply, smul_eq_mul] using h1
    rw [hsum_lp]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    -- Match integrals via `hfc` and `hy_sl`!
    have hint_eq : ∀ (k₁ k₂ : ℕ), k₁ = k₂ →
        ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
            chartExtScalar M (atlasSeq M k₁) (atlasSeq_mem M k₁) (smRep M u)
              ((atlasSeq M k₁).toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d) =
        ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
            chartExtScalar M (atlasSeq M k₂) (atlasSeq_mem M k₂) (smRep M u)
              ((atlasSeq M k₂).toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d) := by
      rintro k₁ _ rfl; rfl
    have hint_eq2 : ∀ (k₁ k₂ : ℕ), k₁ = k₂ →
        ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
            chartPullbackFn M (atlasSeq M k₁) (atlasSeq_mem M k₁) ((Lp.aestronglyMeasurable u.1).mk u.1)
              ((atlasSeq M k₁).toFun (utProj M z).1, ω) ∂(sphereProbMeasure d) =
        ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
            chartPullbackFn M (atlasSeq M k₂) (atlasSeq_mem M k₂) ((Lp.aestronglyMeasurable u.1).mk u.1)
              ((atlasSeq M k₂).toFun (utProj M z).1, ω) ∂(sphereProbMeasure d) := by
      rintro k₁ _ rfl; rfl
    change ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
          chartExtScalar M (atlasSeq M (frameIdx M (utProj M z))) (atlasSeq_mem M (frameIdx M (utProj M z)))
            (smRep M u) ((atlasSeq M (frameIdx M (utProj M z))).toFun (utProj M z).1) ω.1 ∂(sphereProbMeasure d) =
      ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
          chartPullbackFn M (atlasSeq M (frameIdx M (utProj M z))) (atlasSeq_mem M (frameIdx M (utProj M z)))
            ((Lp.aestronglyMeasurable u.1).mk u.1) ((atlasSeq M (frameIdx M (utProj M z))).toFun (utProj M z).1, ω)
            ∂(sphereProbMeasure d)
    rw [hint_eq _ n hidx, hint_eq2 _ n hidx]
    refine integral_congr_ae ?_
    filter_upwards [hy_sl] with ω hω
    rw [hω]
    simp only [chartPullbackFn, hy_t, ↓reduceDIte]
    rw [chartExtScalar_unit M cₙ hcₙ (smRep M u) hy_t ω]
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : { z : UnitTangent M | ¬ rawGradV M (smRep M u) z = gradVHarmRaw M j u.1 z } ⊆
      ⋃ n : ℕ, ({ z : UnitTangent M | ¬ rawGradV M (smRep M u) z = gradVHarmRaw M j u.1 z } ∩
        { z : UnitTangent M | utProj M z ∈ framePiece M n }) := fun z hz =>
    Set.mem_iUnion.mpr ⟨frameIdx M (utProj M z), hz, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  have hn := hpiece n
  rw [ae_iff, Measure.restrict_apply' (s := { z | utProj M z ∈ framePiece M n })
    ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable)] at hn
  exact hn

/-- Construction of `HarmonicMode (mfdPestovSystem M hne hν_chart) j` for every smooth
    compactly supported degree-`j` harmonic mode `u ∈ SmoothScalarSubmodule M ν ∩ harmSubspace M j`! -/
noncomputable def smoothHarmonicMode {j : ℕ} (u : SmoothScalarSubmodule M ν)
    (hu : u.1 ∈ harmSubspace M j) :
    HarmonicMode (mfdPestovSystem M hne hν_chart) j where
  u := u
  Xp := smProjHarmonic M hne hν_chart (j + 1) (smX M hne hν_chart u)
  Xm := if j = 0 then 0 else smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u)
  X_split := smX_split_of_mem_harmSubspace M hne hν_chart hu
  Xm_zero hj := by simp [hj]
  orth := by
    split_ifs with hj0
    · simp [ip]
    · exact harmSubspace_orthogonal M hne hν_chart (j := j - 1) (k := j + 1) (by omega)
        (projHarmonic_mem M (j - 1) _) (projHarmonic_mem M (j + 1) _)
  lap_u := smLapV_of_mem_harmSubspace M hne hν_chart hu
  lap_Xp := by
    have h1 := smLapV_of_mem_harmSubspace M hne hν_chart (j := j + 1)
      (u := smProjHarmonic M hne hν_chart (j + 1) (smX M hne hν_chart u))
      (projHarmonic_mem M (j + 1) _)
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1
  lap_Xm := by
    split_ifs with hj0
    · simp
    · have h1 := smLapV_of_mem_harmSubspace M hne hν_chart (j := j - 1)
        (u := smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u))
        (projHarmonic_mem M (j - 1) _)
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj0), Nat.cast_one]
      rw [hcast] at h1
      exact h1

lemma smoothHarmonicMode_Xp_val {j : ℕ} (u : SmoothScalarSubmodule M ν)
    (hu : u.1 ∈ harmSubspace M j) :
    (smoothHarmonicMode M hne hν_chart u hu).Xp.1 = vecXp M j (smGradX M u) := by
  change projHarmonic M (j + 1) (smX M hne hν_chart u).1 =
    projHarmonic M (j + 1) (vecGeodesicX M (smGradX M u))
  rw [vecGeodesicX_smGradX M hne hν_chart u]

lemma smoothHarmonicMode_Xm_val {j : ℕ} (u : SmoothScalarSubmodule M ν)
    (hu : u.1 ∈ harmSubspace M j) :
    (smoothHarmonicMode M hne hν_chart u hu).Xm.1 = vecXm M j (smGradX M u) := by
  change (if j = 0 then (0 : SmoothScalarSubmodule M ν) else smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u)).1 =
    (if j = 0 then (0 : Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν) else (projHarmonic M (j - 1)).comp (vecGeodesicX M)) (smGradX M u)
  split_ifs with hj0
  · rfl
  · change projHarmonic M (j - 1) (smX M hne hν_chart u).1 =
      projHarmonic M (j - 1) (vecGeodesicX M (smGradX M u))
    rw [vecGeodesicX_smGradX M hne hν_chart u]

lemma smoothHarmonicMode_hodgeDiv0_val {j : ℕ} (hj : 1 ≤ j) (hd3 : 3 ≤ d)
    (u : SmoothScalarSubmodule M ν) (hu : u.1 ∈ harmSubspace M j) :
    (hodgeDiv0 (mfdPestovSystem M hne hν_chart) (smoothHarmonicMode M hne hν_chart u hu)).1 =
      vecHodgeDiv0 M hne hν_chart j (smGradX M u) := by
  set S := mfdPestovSystem M hne hν_chart
  set mode := smoothHarmonicMode M hne hν_chart u hu
  have h1 : (hodgeDiv0 S mode).1 =
      (S.gradPerp mode.u).1 - (S.gradV (hodgePhi S mode)).1 := rfl
  rw [h1]
  have hgp : (S.gradPerp mode.u).1 = vecGradPerp M (smGradX M u) :=
    (vecGradPerp_smGradX M hne hν_chart u).symm
  -- Expand `hodgePhi S mode = (1/(j+1)) • Xp - (if 2 ≤ j then (1/(j+d-3)) • Xm else 0)`!
  have hphi : (S.gradV (hodgePhi S mode)).1 =
      ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (gradVHarmOp M hne hν_chart (j + 1) (vecXp M j (smGradX M u))) -
      (if 2 ≤ j then
        ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (gradVHarmOp M hne hν_chart (j - 1) (vecXm M j (smGradX M u)))
      else 0) := by
    unfold hodgePhi
    rw [map_sub, map_smul]
    change (((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (smGradV M hne hν_chart mode.Xp).1) -
        (smGradV M hne hν_chart (if 2 ≤ j then ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • mode.Xm else 0)).1 = _
    rw [smGradV_eq_gradVHarmOp M hne hν_chart (projHarmonic_mem M (j + 1) _),
      smoothHarmonicMode_Xp_val M hne hν_chart u hu]
    congr 1
    by_cases hj2 : 2 ≤ j
    · simp only [hj2, ↓reduceIte, map_smul]
      have hj0 : j ≠ 0 := by omega
      have hXm_mem : mode.Xm.1 ∈ harmSubspace M (j - 1) := by
        change (if j = 0 then (0 : SmoothScalarSubmodule M ν) else smProjHarmonic M hne hν_chart (j - 1) _).1 ∈ _
        simp only [hj0, ↓reduceIte]
        exact projHarmonic_mem M (j - 1) _
      change ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (smGradV M hne hν_chart mode.Xm).1 = _
      rw [smGradV_eq_gradVHarmOp M hne hν_chart hXm_mem,
        smoothHarmonicMode_Xm_val M hne hν_chart u hu]
    · simp only [hj2, ↓reduceIte, map_zero]; rfl
  rw [hgp, hphi]
  unfold vecHodgeDiv0
  by_cases hj2 : 2 ≤ j
  · simp only [hj2, ↓reduceIte]
    change vecGradPerp M (smGradX M u) -
        (((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) • gradVHarmOp M hne hν_chart (j + 1) (vecXp M j (smGradX M u)) -
          ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • gradVHarmOp M hne hν_chart (j - 1) (vecXm M j (smGradX M u))) =
      (vecGradPerp M (smGradX M u) -
        ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) • gradVHarmOp M hne hν_chart (j + 1) (vecXp M j (smGradX M u))) +
        ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • gradVHarmOp M hne hν_chart (j - 1) (vecXm M j (smGradX M u))
    abel
  · simp only [hj2, ↓reduceIte, sub_zero, add_zero]
    rfl

/-! ### Exported All-Dimension Smooth Mode Pestov Identities directly on `Lp` -/

/-- **Smooth Mode Identity `(P1)` (all `d ≥ 2`, all `j ≥ 0`):**
    `‖∇^⊥ u‖² = (2j + d - 1) ‖X_+ u‖² - (2j + d - 3) ‖X_- u‖²`. -/
theorem smooth_mode_P1 {j : ℕ} (u : SmoothScalarSubmodule M ν) (hu : u.1 ∈ harmSubspace M j) :
    ‖vecGradPerp M (smGradX M u)‖ ^ 2 =
      (2 * (j : ℝ) + (d : ℝ) - 1) * ‖vecXp M j (smGradX M u)‖ ^ 2 -
        (2 * (j : ℝ) + (d : ℝ) - 3) * ‖vecXm M j (smGradX M u)‖ ^ 2 := by
  have h1 := pestov_mode_P1_eq39 (by omega : 1 ≤ d) (mfdPestovSystem M hne hν_chart)
    (smoothHarmonicMode M hne hν_chart u hu)
  have hgp : ‖(mfdPestovSystem M hne hν_chart).gradPerp (smoothHarmonicMode M hne hν_chart u hu).u‖ =
      ‖vecGradPerp M (smGradX M u)‖ := by
    change ‖((smGradPerp M hne hν_chart u).1)‖ = _
    rw [vecGradPerp_smGradX M hne hν_chart u]
  have hxp : ‖(smoothHarmonicMode M hne hν_chart u hu).Xp‖ = ‖vecXp M j (smGradX M u)‖ := by
    change ‖(smoothHarmonicMode M hne hν_chart u hu).Xp.1‖ = _
    rw [smoothHarmonicMode_Xp_val M hne hν_chart u hu]
  have hxm : ‖(smoothHarmonicMode M hne hν_chart u hu).Xm‖ = ‖vecXm M j (smGradX M u)‖ := by
    change ‖(smoothHarmonicMode M hne hν_chart u hu).Xm.1‖ = _
    rw [smoothHarmonicMode_Xm_val M hne hν_chart u hu]
  rw [hgp, hxp, hxm] at h1
  exact h1

/-- **Smooth Mode Identity `(P2)` (`d ≥ 3`, `j ≥ 1`):**
    `‖vecHodgeDiv0 j (smGradX u)‖² = (j(2j+d)/(j+1)) ‖X_+ u‖² - ((j+d-2)(2j+d-4)/(j+d-3)) ‖X_- u‖²`. -/
theorem smooth_mode_P2 (hd3 : 3 ≤ d) {j : ℕ} (hj : 1 ≤ j)
    (u : SmoothScalarSubmodule M ν) (hu : u.1 ∈ harmSubspace M j) :
    ‖vecHodgeDiv0 M hne hν_chart j (smGradX M u)‖ ^ 2 =
      ((j : ℝ) * (2 * j + d) / ((j : ℝ) + 1)) * ‖vecXp M j (smGradX M u)‖ ^ 2 -
        (((j : ℝ) + d - 2) * (2 * j + d - 4) / ((j : ℝ) + d - 3)) * ‖vecXm M j (smGradX M u)‖ ^ 2 := by
  have h2 := pestov_mode_P2_eq311 hd3 hj (mfdPestovSystem M hne hν_chart)
    (smoothHarmonicMode M hne hν_chart u hu)
  have hdiv : ‖hodgeDiv0 (mfdPestovSystem M hne hν_chart) (smoothHarmonicMode M hne hν_chart u hu)‖ =
      ‖vecHodgeDiv0 M hne hν_chart j (smGradX M u)‖ := by
    change ‖(hodgeDiv0 (mfdPestovSystem M hne hν_chart) (smoothHarmonicMode M hne hν_chart u hu)).1‖ = _
    rw [smoothHarmonicMode_hodgeDiv0_val M hne hν_chart hj hd3 u hu]
  have hxp : ‖(smoothHarmonicMode M hne hν_chart u hu).Xp‖ = ‖vecXp M j (smGradX M u)‖ := by
    change ‖(smoothHarmonicMode M hne hν_chart u hu).Xp.1‖ = _
    rw [smoothHarmonicMode_Xp_val M hne hν_chart u hu]
  have hxm : ‖(smoothHarmonicMode M hne hν_chart u hu).Xm‖ = ‖vecXm M j (smGradX M u)‖ := by
    change ‖(smoothHarmonicMode M hne hν_chart u hu).Xm.1‖ = _
    rw [smoothHarmonicMode_Xm_val M hne hν_chart u hu]
  rw [hdiv, hxp, hxm] at h2
  exact h2

/-- **Smooth Mode Identity `(P3)` (`d ≥ 3`, `j ≥ 1`).** -/
theorem smooth_mode_P3 (hd3 : 3 ≤ d) {j : ℕ} (hj : 1 ≤ j)
    (u : SmoothScalarSubmodule M ν) (hu : u.1 ∈ harmSubspace M j) :
    (1 - ((d : ℝ) - 4) * ((d : ℝ) - 2) /
          (((j : ℝ) + 1) * ((j : ℝ) + d - 2) * (2 * j + d - 4))) * ‖vecXp M j (smGradX M u)‖ ^ 2 -
        ‖vecXm M j (smGradX M u)‖ ^ 2 =
      (((j : ℝ) + d - 3) / (((j : ℝ) + d - 2) * (2 * j + d - 4))) *
        ‖vecHodgeDiv0 M hne hν_chart j (smGradX M u)‖ ^ 2 :=
  pestov_P2_to_P3 d j hd3 hj _ _ _ (smooth_mode_P2 M hne hν_chart hd3 hj u hu)

omit [IsProbabilityMeasure ν] hne hν_chart in
/-- **Smooth Mode Identity `(P3-d3)` (`d = 3`, `j ≥ 1`).** -/
theorem smooth_mode_P3_d3 {M3 : FlatConeMfd 3 (by norm_num)}
    {ν3 : Measure (UnitTangent M3)} [IsProbabilityMeasure ν3]
    (hne3 : FlatBounds M3)
    (hν3_chart : ∀ (c : FlatChart M3.core.Carrier M3.core.Sigma 3) (hc : c ∈ M3.charts)
      (A : Set (EuclideanVec 3 × Metric.sphere (0 : EuclideanVec 3) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν3 { z | ∃ (hz : (utProj M3 z).1 ∈ c.source),
            (c.toFun (utProj M3 z).1, (utChartEquiv M3 c hc ⟨z, hz⟩).2) ∈ A } =
        (M3.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure 3)) A))
    {j : ℕ} (hj : 1 ≤ j)
    (u : SmoothScalarSubmodule M3 ν3) (hu : u.1 ∈ harmSubspace M3 j) :
    (1 + 1 / (2 * (j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2 - 1)) * ‖vecXp M3 j (smGradX M3 u)‖ ^ 2 -
        ‖vecXm M3 j (smGradX M3 u)‖ ^ 2 =
      ((j : ℝ) / (((j : ℝ) + 1) * (2 * j - 1))) *
        ‖vecHodgeDiv0 M3 hne3 hν3_chart j (smGradX M3 u)‖ ^ 2 := by
  have h2 := smooth_mode_P2 M3 hne3 hν3_chart (le_refl 3) hj u hu
  refine pestov_P3_d3 j hj _ _ _ ?_
  convert h2 using 1
  push_cast; ring_nf

/-- **Smooth Mode Pairwise Adjointness `(X_+)^* = -X_-`:**
    For smooth degree-`m` mode `u` and smooth degree-`(m+1)` mode `v`,
    `ip v.1 (vecXp M m (smGradX M u)) = -ip (vecXm M (m + 1) (smGradX M v)) u.1`! -/
theorem smooth_mode_pairwise_adj {m : ℕ}
    (u v : SmoothScalarSubmodule M ν)
    (hu : u.1 ∈ harmSubspace M m) (hv : v.1 ∈ harmSubspace M (m + 1)) :
    ip v.1 (vecXp M m (smGradX M u)) = -ip (vecXm M (m + 1) (smGradX M v)) u.1 := by
  set mode_u := smoothHarmonicMode M hne hν_chart u hu
  set mode_v := smoothHarmonicMode M hne hν_chart v hv
  have hskew := smX_skew M hne hν_chart v u
  have hXv := mode_v.X_split
  have hXu := mode_u.X_split
  have hv_m2 : ip mode_v.Xp u = 0 :=
    harmSubspace_orthogonal M hne hν_chart (j := m) (k := m + 1 + 1) (by omega) hu (projHarmonic_mem M (m + 1 + 1) _)
  have hu_m1 : ip v mode_u.Xm = 0 := by
    change ip v.1 mode_u.Xm.1 = 0
    rw [smoothHarmonicMode_Xm_val M hne hν_chart u hu]
    unfold vecXm
    split_ifs with hm0
    · simp [ip]
    · exact harmSubspace_orthogonal M hne hν_chart (j := m - 1) (k := m + 1) (by omega) (projHarmonic_mem M (m - 1) _) hv
  have hL : ip (smX M hne hν_chart v) u = ip mode_v.Xm u := by
    change ip ((mfdPestovSystem M hne hν_chart).X mode_v.u) u = _
    rw [hXv, ip_add_left, hv_m2, zero_add]
  have hR : ip v (smX M hne hν_chart u) = ip v mode_u.Xp := by
    change ip v ((mfdPestovSystem M hne hν_chart).X mode_u.u) = _
    rw [hXu, ip_add_right, hu_m1, add_zero]
  rw [hL, hR] at hskew
  change ip v.1 (vecXp M m (smGradX M u)) = -ip (vecXm M (m + 1) (smGradX M v)) u.1
  rw [← smoothHarmonicMode_Xp_val M hne hν_chart u hu,
    ← smoothHarmonicMode_Xm_val M hne hν_chart v hv]
  have h1 : ip mode_v.Xm.1 u.1 = -ip v.1 mode_u.Xp.1 := hskew
  rw [h1, neg_neg]

end WithMeasure

end SmoothHarmonicProjection

end SmoothPestovHarmonic

end PolyhedralBilliards

end
