-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.AnnularCutoff

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

include hne hν_chart in
lemma mollify_smooth_rep (u : SmoothScalarSubmodule M ν) {ε : ℝ} (hε : 0 < ε) :
    (mollifyOp M hne hν_chart ε hε u.1 : UnitTangent M → ℂ) =ᵐ[ν]
      rawMollify M hne hε (smRep M u) :=
  (mollifyOp_coeFn M hne hν_chart hε u.1).trans
    (rawMollify_ae_congr M hne hν_chart hε (measurable_lpMeasRep M u.1)
      (continuous_of_isSmoothCompactScalar M (smRep_smooth M u)).measurable
      (memLp_lpMeasRep M u.1) ((Lp.memLp u.1).ae_eq (smRep_ae_eq M u))
      ((lpMeasRep_ae_eq M u.1).symm.trans (smRep_ae_eq M u)))

set_option maxHeartbeats 1800000 in
include hne hν_chart in
/-- **Geodesic Flow Commutation for `mollifyOp` (Lemma 2.5(d) / §4.1):**
    If `g, F : Lp ℂ 2 ν` both vanish a.e. off `mollA M hne (2 * ε)` and
    `h⁻¹ (e^{-iλh} Φ.koopmanOp h g - g) → F` in `L²(ν)` as `h → 0` (`h ≠ 0`),
    then `vecGeodesicX M (mollifyGradOp ε g) - (I * lam) • mollifyOp ε g = mollifyOp ε F`! -/
theorem mollifyOp_geodesicX_comm
    (Φ : MeasurePreservingFlow (UnitTangent M) ν)
    (hflow_reg : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀))
    {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (g F : Lp ℂ 2 ν)
    (hg_far : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne (2 * ε) → g z = 0)
    (hF_far : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne (2 * ε) → F z = 0)
    (hdiff : Tendsto (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) •
        (Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) • Φ.koopmanOp h g - g))
      (𝓝[≠] 0) (𝓝 F)) :
    vecGeodesicX M (mollifyGradOp M hne hν_chart ε hε g) -
        (Complex.I * (lam : ℂ)) • mollifyOp M hne hν_chart ε hε g =
      mollifyOp M hne hν_chart ε hε F := by
  haveI : NeZero d := neZero_of_two_le hd
  have hk_ge : (10 : ℝ) ≤ (mollK M hne : ℝ) := by exact_mod_cast mollK_ge_ten M hne
  have hL_eq : (mollL M hne : ℝ) = (mollK M hne : ℝ) + 2 := by unfold mollL; push_cast; rfl
  have hincl : mollA M hne (2 * ε) ⊆ mollA M hne ε := by
    intro x hx
    change (mollL M hne : ℝ) * (2 * ε) ≤ distToSigma M x at hx
    exact (mul_le_mul_of_nonneg_left (by linarith : ε ≤ 2 * ε) (by positivity : 0 ≤ (mollL M hne : ℝ))).trans hx
  have hg_supp : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → g z = 0 := by
    filter_upwards [hg_far] with z hz h; exact hz (mt (@hincl _) h)
  have hF_supp : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → F z = 0 := by
    filter_upwards [hF_far] with z hz h; exact hz (mt (@hincl _) h)
  have hχval (c : FlatChart M.core.Carrier M.core.Sigma d) (χ : MReg M → ℝ)
      (x : MReg M) (hx : x.1 ∈ c.source) : chartScalarR M c χ (c.toFun x.1) = χ x := by
    unfold chartScalarR
    rw [dite_eq_left (c.mapsTo hx)]
    exact congrArg χ (Subtype.ext (c.left_inv _ hx))
  -- The wider exclusion zone lets us differentiate the mollified test globally.
  obtain ⟨χ, hχ_sm, hχ_one, hχ_zero⟩ := exists_smooth_cutoff_annulus M hne
    (δ₁ := ((mollK M hne : ℝ) + 2) * ε) (δ₂ := ((mollK M hne : ℝ) + 3) * ε) (by nlinarith) (by nlinarith)
  -- Helper: test equality against any smooth harmonic generator `chartTensorLp c hc φ p`!
  have htest_gen : ∀ (j : ℕ) (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (φ : EuclideanVec d → ℂ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
      (hφ_sub : tsupport φ ⊆ c.target) (p : MvPolynomial (Fin d) ℂ) (hp : p ∈ homogHarmonicPoly d j),
      ⟪chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub p,
        vecGeodesicX M (mollifyGradOp M hne hν_chart ε hε g) -
          (Complex.I * (lam : ℂ)) • mollifyOp M hne hν_chart ε hε g⟫_ℂ =
      ⟪chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub p,
        mollifyOp M hne hν_chart ε hε F⟫_ℂ := by
    intro j c hc φ hφ_cd hφ_supp hφ_sub p hp
    let τ : SmoothScalarSubmodule M ν :=
      ⟨chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub p,
       chartTensorLp_mem_smoothScalarSubmodule M hne c hc hφ_cd hφ_supp hφ_sub p⟩
    -- Cut off `τ` by `χ`: `τ_χ := (χ ∘ utProj) * τ` is STILL a smooth `chartTensorLp` of degree `j`!
    let φ_χ : EuclideanVec d → ℂ := fun y => (chartScalarR M c χ y : ℂ) * φ y
    have hφχ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_χ := by
      rw [← contDiffOn_univ]
      rw [IsOpen.contDiffOn_iff isOpen_univ]
      intro y _
      by_cases hyt : y ∈ c.target
      · exact ((Complex.ofRealCLM.contDiff.contDiffOn.comp (hχ_sm.2 c hc) (Set.mapsTo_univ _ _)).contDiffAt
          (c.isOpen_target.mem_nhds hyt)).mul hφ_cd.contDiffAt
      · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun hm => hyt (hφ_sub hm))] with z hz
        dsimp only [φ_χ]; rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have hφχ_supp : HasCompactSupport φ_χ := hφ_supp.mul_left
    have hφχ_sub : tsupport φ_χ ⊆ c.target :=
      (closure_minimal (fun y hy => subset_tsupport φ fun h0 => Function.mem_support.mp hy (by simp [φ_χ, h0]))
        (isClosed_tsupport φ)).trans hφ_sub
    let τ_χ : SmoothScalarSubmodule M ν :=
      ⟨chartTensorLp M c hc hφχ_cd.continuous hφχ_supp hφχ_sub p,
       chartTensorLp_mem_smoothScalarSubmodule M hne c hc hφχ_cd hφχ_supp hφχ_sub p⟩
    have hτχ_harm : τ_χ.1 ∈ harmSubspace M j :=
      subset_closure (Submodule.subset_span ⟨c, hc, φ_χ, hφχ_cd, hφχ_supp, hφχ_sub, p, hp, rfl⟩)
    have hτχ_supp : ∀ᵐ z ∂ν, distToSigma M (utProj M z) < ((mollK M hne : ℝ) + 2) * ε → τ_χ.1 z = 0 := by
      filter_upwards [MemLp.coeFn_toLp (chartTensorFn_memLp M c hc hφχ_cd.continuous hφχ_supp hφχ_sub p)] with z hz hlt
      refine hz.trans ?_
      change chartTensorFn M c hc φ_χ p z = 0
      unfold chartTensorFn
      split_ifs with hsrc
      · dsimp only [φ_χ]
        rw [hχval c χ (utProj M z) hsrc, hχ_zero (utProj M z) hlt.le]
        simp
      · rfl
    have hτχ_A : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → τ_χ.1 z = 0 := by
      filter_upwards [hτχ_supp] with z hz h
      apply hz
      rw [← hL_eq]; exact lt_of_not_ge h
    have hψ_mem : mollifyOp M hne hν_chart ε hε τ_χ.1 ∈ SmoothScalarSubmodule M ν := by
      have hP : projHarmonic M j τ_χ.1 = τ_χ.1 := projHarmonic_eq_self_of_mem M hτχ_harm
      rw [← hP, ← projHarmonic_mollifyOp_comm M hne hν_chart hε j τ_χ.1]
      apply projHarmonic_mollifyOp_mem_smooth M hne hν_chart hε j τ_χ.1
      filter_upwards [hτχ_supp] with z hz h; apply hz; linarith
    let ψ : SmoothScalarSubmodule M ν := ⟨mollifyOp M hne hν_chart ε hε τ_χ.1, hψ_mem⟩
    have hraw_eq_on_mollA : ∀ (f₁ f₂ : UnitTangent M → ℂ),
        (∀ z : UnitTangent M, ((mollK M hne : ℝ) + 4) * ε ≤ distToSigma M (utProj M z) → f₁ z = f₂ z) →
        ∀ z : UnitTangent M, utProj M z ∈ mollA M hne (2 * ε) → rawMollify M hne hε f₁ z = rawMollify M hne hε f₂ z := by
      intro f₁ f₂ heq z hzA
      have hzD : utProj M z ∈ mollD M hne ε := by
        show ((mollK M hne : ℝ) - 2) * ε < distToSigma M (utProj M z)
        have hzA' : ((mollK M hne : ℝ) + 2) * (2 * ε) ≤ distToSigma M (utProj M z) := by rw [← hL_eq]; exact hzA
        nlinarith
      unfold rawMollify; rw [dite_eq_left hzD, dite_eq_left hzD]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; split_ifs with hξ4
      · by_cases hξ1 : ‖ξ‖ < ε
        · have hd : dist (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 < ε := by
            have h1 := ballIso_symm_dist M (ballAtD M hne hε hzD) ⟨0, Metric.mem_ball_self (by positivity)⟩ ⟨ξ, hξ4⟩
            have h0 : ((ballIso M (ballAtD M hne hε hzD)).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = (utProj M z).1 := by
              rw [← ballIso_center M (ballAtD M hne hε hzD), Equiv.symm_apply_apply]
            rw [h0] at h1; change dist (utProj M z).1 ((ballIso M _).symm ⟨ξ, hξ4⟩).1 < ε
            rw [h1]; simpa [dist_zero_left] using hξ1
          have hlip := regularScale_le_regularScale_add_dist (x := (utProj M z).1)
            (y := (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1) (s := M.core.Sigma)
          have hzA' : ((mollK M hne : ℝ) + 2) * (2 * ε) ≤ regularScale (utProj M z).1 M.core.Sigma := by rw [← hL_eq]; exact hzA
          have hge : ((mollK M hne : ℝ) + 4) * ε ≤ distToSigma M (utProj M (ballTrivMk M (ballAtD M hne hε hzD) ξ hξ4
              (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2)) := by
            show ((mollK M hne : ℝ) + 4) * ε ≤ regularScale (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 M.core.Sigma
            nlinarith
          rw [heq _ hge]
        · rw [scaledBump_eq_zero_of_ge d hε (not_lt.mp hξ1)]; simp
      · rfl
    have heqS (u v : SmoothScalarSubmodule M ν)
        (h : ∀ z, ((mollK M hne : ℝ) + 4) * ε ≤ distToSigma M (utProj M z) → smRep M u z = smRep M v z) :
        ∀ᵐ z ∂ν, utProj M z ∈ mollA M hne (2 * ε) →
          (mollifyOp M hne hν_chart ε hε u.1) z = (mollifyOp M hne hν_chart ε hε v.1) z := by
      filter_upwards [mollify_smooth_rep M hne hν_chart u hε,
        mollify_smooth_rep M hne hν_chart v hε] with z hu hv hz
      rw [hu,hv]; exact hraw_eq_on_mollA _ _ h z hz
    have hrep_τχ : smRep M τ_χ = chartTensorFn M c hc φ_χ p :=
      eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M τ_χ)
        (isSmoothCompactScalar_chartTensorFn M hne c hc hφχ_cd hφχ_supp hφχ_sub p)
        ((smRep_ae_eq M τ_χ).symm.trans (MemLp.coeFn_toLp (chartTensorFn_memLp M c hc hφχ_cd.continuous hφχ_supp hφχ_sub p)))
    have hrep_τ : smRep M τ = chartTensorFn M c hc φ p :=
      eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M τ)
        (isSmoothCompactScalar_chartTensorFn M hne c hc hφ_cd hφ_supp hφ_sub p)
        ((smRep_ae_eq M τ).symm.trans (MemLp.coeFn_toLp (chartTensorFn_memLp M c hc hφ_cd.continuous hφ_supp hφ_sub p)))
    have htest : ∀ w, ((mollK M hne : ℝ) + 4) * ε ≤ distToSigma M (utProj M w) →
        smRep M τ_χ w = smRep M τ w := by
      intro w hw
      rw [hrep_τχ, hrep_τ]
      unfold chartTensorFn
      split_ifs with hsrc
      · dsimp only [φ_χ]
        rw [hχval c χ (utProj M w) hsrc, hχ_one (utProj M w) (by linarith)]; simp
      · rfl
    have hψ_eq_on_A := heqS τ_χ τ htest
    have hXψ : (smX M hne hν_chart ψ).1 =
        mollifyOp M hne hν_chart ε hε (smX M hne hν_chart τ_χ).1 := by
      have hgr : smGradX M ψ = mollifyGradOp M hne hν_chart ε hε τ_χ.1 :=
        hasWeakGrad_unique M hne hν_chart (hasWeakGrad_smoothScalar M hne hν_chart ψ)
          (hasWeakGrad_mollifyOp M hne hν_chart hε τ_χ.1 hτχ_A)
      rw [← vecGeodesicX_smGradX M hne hν_chart ψ, hgr,
        mollifyGradOp_eq_mollifyVecOp_of_hasWeakGrad M hne hν_chart hε (hasWeakGrad_smoothScalar M hne hν_chart τ_χ),
        vecGeodesicX_mollifyVecOp M hne hν_chart hε (smGradX M τ_χ), vecGeodesicX_smGradX M hne hν_chart τ_χ]
    have hXψ_eq_on_A : ∀ᵐ z ∂ν, utProj M z ∈ mollA M hne (2 * ε) →
        (smX M hne hν_chart ψ).1 z = (mollifyOp M hne hν_chart ε hε (smX M hne hν_chart τ).1) z := by
      rw [hXψ]
      apply heqS (smX M hne hν_chart τ_χ) (smX M hne hν_chart τ)
      intro w hw
      have hrepX (v : SmoothScalarSubmodule M ν) :
          smRep M (smX M hne hν_chart v) = rawX M (smRep M v) :=
        smRep_mkSmoothScalar M hne hν_chart _ (isSmoothCompactScalar_rawX M (smRep_smooth M v))
      rw [hrepX, hrepX]
      have hw' : ((mollK M hne : ℝ) + 3) * ε < distToSigma M (utProj M w) := by linarith
      set c₁ := frameChart M (utProj M w); have hc₁ := frameChart_mem M (utProj M w); have hx₁ := mem_frameChart_source M (utProj M w)
      have hop : IsOpen (c₁.target ∩ c₁.invFun ⁻¹' { q : M.core.Carrier | ((mollK M hne : ℝ) + 3) * ε < regularScale q M.core.Sigma }) :=
        c₁.continuousOn_invFun.isOpen_inter_preimage c₁.isOpen_target (isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma))
      have hmem : c₁.toFun (utProj M w).1 ∈ c₁.target ∩ c₁.invFun ⁻¹' { q : M.core.Carrier | ((mollK M hne : ℝ) + 3) * ε < regularScale q M.core.Sigma } :=
        ⟨c₁.mapsTo hx₁, by rw [Set.mem_preimage, c₁.left_inv _ hx₁]; exact hw'⟩
      have hev : (fun y' => chartExtScalar M c₁ hc₁ (smRep M τ_χ) y' (frameVel M w).1) =ᶠ[𝓝 (c₁.toFun (utProj M w).1)]
          fun y' => chartExtScalar M c₁ hc₁ (smRep M τ) y' (frameVel M w).1 := by
        filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt', hygt⟩
        rw [chartExtScalar_unit M c₁ hc₁ _ hyt' (frameVel M w), chartExtScalar_unit M c₁ hc₁ _ hyt' (frameVel M w)]
        rw [hrep_τχ, hrep_τ]
        unfold chartTensorFn
        split_ifs with hsrc0
        · dsimp only [φ_χ]
          rw [hχval c χ _ hsrc0]
          have hy' : ((mollK M hne : ℝ) + 3) * ε < regularScale (c₁.invFun y') M.core.Sigma := hygt
          rw [hχ_one _ (by change _ ≤ regularScale (c₁.invFun y') M.core.Sigma; linarith)]
          simp
        · rfl
      unfold rawX geodesicX gradX dX
      refine Finset.sum_congr rfl fun a _ => by rw [hev.fderiv_eq]
    -- 3. Pair `ψ` with `hdiff` using `koopman_diff_quot_smooth` + adjointness of `Φ.koopmanOp h`!
    have hpair_eq : ⟪ψ.1, F⟫_ℂ = ⟪(Complex.I * (lam : ℂ)) • ψ.1 - (smX M hne hν_chart ψ).1, g⟫_ℂ := by
      have h1 : Tendsto (fun h : ℝ => ⟪ψ.1, ((h⁻¹ : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) • Φ.koopmanOp h g - g)⟫_ℂ) (𝓝[≠] 0) (𝓝 ⟪ψ.1, F⟫_ℂ) :=
        ((innerSL ℂ ψ.1).continuous.tendsto F).comp hdiff
      have h2 : Tendsto (fun h : ℝ => ⟪((h⁻¹ : ℝ) : ℂ) •
          (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ)) • Φ.koopmanOp (-h) ψ.1 - ψ.1), g⟫_ℂ)
          (𝓝[≠] 0) (𝓝 ⟪(Complex.I * (lam : ℂ)) • ψ.1 - (smX M hne hν_chart ψ).1, g⟫_ℂ) :=
        ((Continuous.inner continuous_id continuous_const).tendsto _).comp
          (koopman_diff_quot_smooth M hne hν_chart Φ hflow_reg lam ψ)
      refine tendsto_nhds_unique (h1.congr fun h => ?_) h2
      rw [inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left]
      simp only [Complex.conj_ofReal]
      have hexp_conj : conj (Complex.exp (Complex.I * (lam : ℂ) * (h : ℂ))) =
          Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) := by
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
      have hkoop_adj : ⟪ψ.1, Φ.koopmanOp h g⟫_ℂ = ⟪Φ.koopmanOp (-h) ψ.1, g⟫_ℂ := by
        have hiso : ⟪Φ.koopmanOp (-h) ψ.1, Φ.koopmanOp (-h) (Φ.koopmanOp h g)⟫_ℂ = ⟪ψ.1, Φ.koopmanOp h g⟫_ℂ :=
          (Φ.koopmanIsometry (-h)).inner_map_map _ _
        rw [koopmanOp_add, neg_add_cancel, koopmanOp_zero] at hiso
        exact hiso.symm
      rw [hexp_conj, hkoop_adj]
    -- 4. Replace `ψ.1` by `mollifyOp ε τ.1` and `(smX ψ).1` by `mollifyOp ε (smX τ).1` against `g` and `F` (supported on `mollA ε`)!
    have hinner_F : ⟪ψ.1, F⟫_ℂ = ⟪τ.1, mollifyOp M hne hν_chart ε hε F⟫_ℂ := by
      have heq1 : ⟪ψ.1, F⟫_ℂ = ⟪mollifyOp M hne hν_chart ε hε τ.1, F⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_eq_on_A, hF_far] with z hz1 hz2
        by_cases hzA : utProj M z ∈ mollA M hne (2 * ε)
        · rw [hz1 hzA]
        · rw [hz2 hzA, inner_zero_right, inner_zero_right]
      rw [heq1, ← mollifyOp_symm_of_support M hne hν_chart hε τ.1 F hF_supp]
    have hinner_g1 : ⟪ψ.1, g⟫_ℂ = ⟪τ.1, mollifyOp M hne hν_chart ε hε g⟫_ℂ := by
      have heq1 : ⟪ψ.1, g⟫_ℂ = ⟪mollifyOp M hne hν_chart ε hε τ.1, g⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_eq_on_A, hg_far] with z hz1 hz2
        by_cases hzA : utProj M z ∈ mollA M hne (2 * ε)
        · rw [hz1 hzA]
        · rw [hz2 hzA, inner_zero_right, inner_zero_right]
      rw [heq1, ← mollifyOp_symm_of_support M hne hν_chart hε τ.1 g hg_supp]
    have hinner_g2 : ⟪(smX M hne hν_chart ψ).1, g⟫_ℂ = ⟪(smX M hne hν_chart τ).1, mollifyOp M hne hν_chart ε hε g⟫_ℂ := by
      have heq1 : ⟪(smX M hne hν_chart ψ).1, g⟫_ℂ = ⟪mollifyOp M hne hν_chart ε hε (smX M hne hν_chart τ).1, g⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hXψ_eq_on_A, hg_far] with z hz1 hz2
        by_cases hzA : utProj M z ∈ mollA M hne (2 * ε)
        · rw [hz1 hzA]
        · rw [hz2 hzA, inner_zero_right, inner_zero_right]
      rw [heq1, ← mollifyOp_symm_of_support M hne hν_chart hε (smX M hne hν_chart τ).1 g hg_supp]
    -- 5. Combine with `weakGrad_ibp_geodesicX`!
    rw [inner_sub_right, inner_smul_right,
      weakGrad_ibp_geodesicX M hne hν_chart (hasWeakGrad_mollifyOp M hne hν_chart hε g hg_supp) τ,
      ← hinner_F, hpair_eq, inner_sub_left, inner_smul_left, hinner_g1, hinner_g2]
    have hconj_I : conj (Complex.I * (lam : ℂ)) = -(Complex.I * (lam : ℂ)) := by simp [Complex.conj_I]
    rw [hconj_I]; ring
  -- Apply `dense_chartHarmTensorSpan`.
  set D := vecGeodesicX M (mollifyGradOp M hne hν_chart ε hε g) -
      (Complex.I * (lam : ℂ)) • mollifyOp M hne hν_chart ε hε g -
      mollifyOp M hne hν_chart ε hε F
  have hD_orth : ∀ u ∈ (⨆ j : ℕ, chartHarmSpan (ν := ν) M j).topologicalClosure, ⟪u, D⟫_ℂ = 0 := by
    intro u hu
    have hclosed : IsClosed { x : Lp ℂ 2 ν | ⟪x, D⟫_ℂ = 0 } :=
      isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
    let orthSub : Submodule ℂ (Lp ℂ 2 ν) :=
      { carrier := { x : Lp ℂ 2 ν | ⟪x, D⟫_ℂ = 0 }
        add_mem' := fun hx hy => by simp only [Set.mem_setOf_eq] at *; rw [inner_add_left, hx, hy, add_zero]
        zero_mem' := by simp [Set.mem_setOf_eq]
        smul_mem' := fun α _ hx => by simp only [Set.mem_setOf_eq] at *; rw [inner_smul_left, hx, mul_zero] }
    have hle : (⨆ j : ℕ, chartHarmSpan (ν := ν) M j) ≤ orthSub := by
      refine iSup_le fun j => ?_
      unfold chartHarmSpan; rw [Submodule.span_le]
      rintro _ ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, hp, rfl⟩
      change ⟪chartTensorLp M c hc hφ_cd.continuous hφ_supp hφ_sub p, D⟫_ℂ = 0
      dsimp only [D]; rw [inner_sub_right, sub_eq_zero]
      exact htest_gen j c hc φ hφ_cd hφ_supp hφ_sub p hp
    exact closure_minimal hle hclosed hu
  rw [dense_chartHarmTensorSpan M hne hν_chart] at hD_orth
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (hD_orth D trivial))


end
end PolyhedralBilliards
end

