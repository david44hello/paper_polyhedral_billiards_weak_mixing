-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ConeGeometry
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Distributional Spatial Gradient to Local Plane-Wave Representation (§1.1, §4, §5.1)

Proves the clean Euclidean bridge connecting the two equivalent halves of Theorem 1.2(a)
and feeding directly into Theorem 1.2(b):
On any connected open set `U ⊆ ℝ^d` (`d ≥ 1`), if `f ∈ L²(U × S^{d-1}, vol|_U × σ)` satisfies
`∇_x f = i λ v f` in the sense of distributions on `U × S^{d-1}` (paired against `C_c^∞(U) ⊗ L²(S^{d-1})`),
then there exists `c ∈ L²(S^{d-1}, σ)` such that
`f(x, v) = c(v) * exp(i λ ⟪x, v⟫)` for `(vol|_U × σ)`-a.e. `(x, v) ∈ U × S^{d-1}`!
Also proves the converse direction (`f(x, v) = c(v) e^{iλ x·v}` implies `∇_x f = iλ v f` distributionally)
and the scalar distributional constancy lemma (`∇_x H = 0` distributionally on connected open `U ⊆ ℝ^d`
implies `H` is a.e. constant on `U`).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ComplexConjugate Topology Convolution ENNReal
open MeasureTheory Set Metric Filter

section LocalPlaneWave

variable {d : ℕ}

/-! ### Auxiliary measure & calculus helpers -/

private lemma isProbabilityMeasure_sphereProbMeasure_of_le (hd : 1 ≤ d) :
    IsProbabilityMeasure (sphereProbMeasure d) := by
  have : Nontrivial (EuclideanVec d) := by
    refine ⟨⟨stdBasisVec ⟨0, hd⟩, 0, fun h => ?_⟩⟩
    have h1 : (stdBasisVec ⟨0, hd⟩ : EuclideanVec d) ⟨0, hd⟩ = 1 := by simp [stdBasisVec]
    rw [h] at h1
    simp at h1
  refine ⟨?_⟩
  rw [sphereProbMeasure, smul_apply, smul_eq_mul]
  have hne0 : (volume : Measure (EuclideanVec d)).toSphere Set.univ ≠ 0 := by
    rw [Measure.measure_univ_ne_zero]
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanVec d)))
  have hnetop : (volume : Measure (EuclideanVec d)).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hne0 hnetop

private lemma norm_exp_neg_I_mul_real (t : ℝ) :
    ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
  have h : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_mul_real (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  have h : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma memLp_of_norm_eq {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}
    (hf : MemLp f 2 μ) (hg_meas : AEStronglyMeasurable g μ)
    (hnorm : ∀ x, ‖g x‖ = ‖f x‖) : MemLp g 2 μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hg_meas]
  have heq : (fun x => ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun x => ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal := by
    ext x; simp [← ofReal_norm, hnorm x]
  rw [heq]
  exact (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hf.aestronglyMeasurable).mp hf

private lemma memLp_conj_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : MemLp g 2 μ) : MemLp (fun v => conj (g v)) 2 μ :=
  memLp_of_norm_eq hg
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (fun v => by simp)

private lemma memLp_bdd_mul_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q g : α → ℂ} (hq_meas : AEStronglyMeasurable q μ) (hg : MemLp g 2 μ)
    {C : ℝ} (hC : ∀ v, ‖q v‖ ≤ C) : MemLp (fun v => q v * g v) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun v => q v * g v) μ :=
    hq_meas.mul hg.aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat]
  have hg_lt : ∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    simpa using (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hg.aestronglyMeasurable).mp hg
  have hpt : ∀ v, ‖q v * g v‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal (max C 0) ^ (2 : ℝ)) * ‖g v‖ₑ ^ (2 : ℝ) := by
    intro v
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hC v).trans (le_max_left _ _))
  calc ∫⁻ v, ‖q v * g v‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ v, (ENNReal.ofReal (max C 0) ^ (2 : ℝ)) * ‖g v‖ₑ ^ (2 : ℝ) ∂μ := lintegral_mono hpt
    _ = (ENNReal.ofReal (max C 0) ^ (2 : ℝ)) * ∫⁻ v, ‖g v‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_const_mul'' _ (hg.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)) hg_lt

private lemma contDiff_one_of_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 1 f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

/-! ### Part 1: Scalar distributional constancy lemma -/

/-- Scalar function `H : ℝ^d → ℂ` has vanishing distributional gradient on an open set `U ⊆ ℝ^d`:
    for every `φ ∈ C_c^∞(ℝ^d, ℂ)` with `tsupport φ ⊆ U` and every coordinate `a : Fin d`,
    `∫ x in U, H x * fderiv ℝ φ x (EuclideanSpace.single a 1) = 0`. -/
def HasZeroDistGrad (U : Set (EuclideanVec d)) (H : EuclideanVec d → ℂ) : Prop :=
  ∀ (φ : EuclideanVec d → ℂ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ a : Fin d,
      ∫ x in U, H x * fderiv ℝ φ x (EuclideanSpace.single a (1 : ℝ)) = 0

/-- Key analytic step: convolving `1_K * H` with a bump function `ρ` supported in `ball 0 r`
    produces a function with vanishing Fréchet derivative on `ball x₀ r` when
    `K = closedBall x₀ (2 * r) ⊆ U` and `HasZeroDistGrad U H`. -/
private lemma fderiv_bump_convolution_eq_zero {U : Set (EuclideanVec d)}
    (hU_open : IsOpen U)
    {H : EuclideanVec d → ℂ} (hgrad : HasZeroDistGrad U H)
    {x₀ : EuclideanVec d} {r : ℝ} (hball : Metric.closedBall x₀ (2 * r) ⊆ U)
    {H₀ : EuclideanVec d → ℂ}
    (hH₀_eq : H₀ = (Metric.closedBall x₀ (2 * r)).indicator H)
    (hH₀_int : Integrable H₀ volume)
    (φ₀ : ContDiffBump (0 : EuclideanVec d)) (hφ₀_le : φ₀.rOut ≤ r)
    {x : EuclideanVec d} (hx : x ∈ Metric.ball x₀ r) :
    fderiv ℝ ((φ₀.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H₀) x = 0 := by
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  set ρ : EuclideanVec d → ℝ := φ₀.normed volume
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := φ₀.contDiff_normed
  have hρ_cd1 : ContDiff ℝ 1 ρ := contDiff_one_of_top hρ_cd
  have hρ_supp : HasCompactSupport ρ := φ₀.hasCompactSupport_normed
  have hfd := hρ_supp.hasFDerivAt_convolution_left L hρ_cd1 hH₀_int.locallyIntegrable x
  rw [hfd.fderiv]
  have hcont_fd : Continuous (fderiv ℝ ρ) := hρ_cd1.continuous_fderiv one_ne_zero
  have hconv_ex : Integrable
      (fun t => L.precompL (EuclideanVec d) (fderiv ℝ ρ t) (H₀ (x - t))) volume :=
    (hρ_supp.fderiv ℝ).convolutionExists_left (L.precompL (EuclideanVec d)) hcont_fd
      hH₀_int.locallyIntegrable x
  have hint_clm : Integrable
      (fun y => L.precompL (EuclideanVec d) (fderiv ℝ ρ (x - y)) (H₀ y)) volume := by
    have h := ((Measure.measurePreserving_sub_left volume x).integrable_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hconv_ex
    simpa [Function.comp_def, MeasurableEquiv.subLeft, sub_sub_cancel] using h
  -- Test on every basis vector `e_a`.
  have hbasis : ∀ a : Fin d,
      ((fderiv ℝ ρ ⋆[L.precompL (EuclideanVec d), volume] H₀) x)
        (EuclideanSpace.single a (1 : ℝ)) = 0 := by
    intro a
    set e : EuclideanVec d := EuclideanSpace.single a (1 : ℝ)
    rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hint_clm e]
    let ψ : EuclideanVec d → ℂ := fun y => ((ρ (x - y) : ℝ) : ℂ)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      Complex.ofRealCLM.contDiff.comp (hρ_cd.comp (contDiff_const.sub contDiff_id))
    have hψ_tsupp : tsupport ψ ⊆ Metric.closedBall x φ₀.rOut := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      have hmem : x - y ∈ Function.support ρ := by simpa [Function.mem_support, ψ] using hy
      rw [φ₀.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm_sub']
      exact hmem.le
    have hball_sub_K : Metric.closedBall x φ₀.rOut ⊆ Metric.closedBall x₀ (2 * r) := by
      intro y hy
      rw [Metric.mem_closedBall] at hy ⊢
      have hx_lt : dist x x₀ < r := by simpa [Metric.mem_ball] using hx
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ ≤ φ₀.rOut + r := add_le_add hy hx_lt.le
        _ ≤ r + r := add_le_add hφ₀_le le_rfl
        _ = 2 * r := by ring
    have hψ_supp : HasCompactSupport ψ :=
      (isCompact_closedBall x φ₀.rOut).of_isClosed_subset isClosed_closure hψ_tsupp
    have hψ_sub_U : tsupport ψ ⊆ U := hψ_tsupp.trans (hball_sub_K.trans hball)
    have hψ_fderiv : ∀ y : EuclideanVec d, fderiv ℝ ψ y e = -(((fderiv ℝ ρ (x - y) e : ℝ) : ℂ)) := by
      intro y
      have hsub : HasFDerivAt (fun z : EuclideanVec d => x - z)
          (-ContinuousLinearMap.id ℝ (EuclideanVec d)) y := by
        have h := (hasFDerivAt_const (𝕜 := ℝ) x y).fun_sub (hasFDerivAt_id (𝕜 := ℝ) y)
        rwa [zero_sub] at h
      have hρ_at : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
        (hρ_cd1.differentiable one_ne_zero (x - y)).hasFDerivAt
      have hcomp := Complex.ofRealCLM.hasFDerivAt.comp y (hρ_at.comp y hsub)
      have hψ_eq : ψ = ⇑Complex.ofRealCLM ∘ ρ ∘ HSub.hSub x := rfl
      rw [hψ_eq, hcomp.fderiv]
      simp [Complex.ofRealCLM_apply]
    have hpt : ∀ y : EuclideanVec d,
        L.precompL (EuclideanVec d) (fderiv ℝ ρ (x - y)) (H₀ y) e =
          -(U.indicator (fun y => H y * fderiv ℝ ψ y e) y) := by
      intro y
      simp only [ContinuousLinearMap.precompL_apply, L, ContinuousLinearMap.lsmul_apply,
        Complex.real_smul, hH₀_eq]
      by_cases hyK : y ∈ Metric.closedBall x₀ (2 * r)
      · have hyU : y ∈ U := hball hyK
        simp only [Set.indicator_of_mem hyK, Set.indicator_of_mem hyU, hψ_fderiv y]
        ring
      · have hy_not_tsupp : y ∉ tsupport ψ := fun h => hyK (hball_sub_K (hψ_tsupp h))
        have hfd_zero : fderiv ℝ ψ y = 0 := by
          have hzero_nhds : ψ =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) :=
            notMem_tsupport_iff_eventuallyEq.mp hy_not_tsupp
          rw [hzero_nhds.fderiv_eq, fderiv_const_apply]
        simp only [Set.indicator_of_notMem hyK, mul_zero]
        by_cases hyU : y ∈ U
        · simp [Set.indicator_of_mem hyU, hfd_zero]
        · simp [Set.indicator_of_notMem hyU]
    simp_rw [hpt]
    rw [integral_neg, integral_indicator hU_open.measurableSet,
      hgrad ψ hψ_cd hψ_supp hψ_sub_U a, neg_zero]
  ext v
  have hv : v = ∑ a : Fin d, v a • EuclideanSpace.single a (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [map_smul, hbasis]

/-- Local version of `ae_const_of_hasZeroDistGrad`: on any ball `B(x₀, r)` with
    `closedBall x₀ (2 * r) ⊆ U`, `H` is a.e. constant on `B(x₀, r)`. -/
private lemma ae_const_on_ball_of_hasZeroDistGrad {U : Set (EuclideanVec d)}
    (hU_open : IsOpen U)
    {H : EuclideanVec d → ℂ} (hH_loc : LocallyIntegrableOn H U volume)
    (hgrad : HasZeroDistGrad U H)
    {x₀ : EuclideanVec d} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ (2 * r) ⊆ U) :
    ∃ a : ℂ, ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)), H x = a := by
  let H₀ : EuclideanVec d → ℂ := (Metric.closedBall x₀ (2 * r)).indicator H
  have hH_intK : IntegrableOn H (Metric.closedBall x₀ (2 * r)) volume :=
    (hH_loc.mono_set hball).integrableOn_isCompact (isCompact_closedBall x₀ (2 * r))
  have hH₀_int : Integrable H₀ volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hH_intK
  let φ : ℕ → ContDiffBump (0 : EuclideanVec d) := fun n =>
    { rIn := r / (2 * ((n : ℝ) + 2))
      rOut := r / ((n : ℝ) + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]
        nlinarith }
  let G : ℕ → EuclideanVec d → ℂ := fun n =>
    ((φ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H₀
  -- Step 1: Lebesgue differentiation gives `G n x → H₀ x` for volume-a.e. `x`.
  have hφ_tendsto : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [φ, div_eq_mul_inv] using h1.const_mul r
  have hφ_ratio : ∀ᶠ n in atTop, (φ n).rOut ≤ (2 : ℝ) * (φ n).rIn := by
    refine Eventually.of_forall fun n => ?_
    simp only [φ]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [show (2 : ℝ) * (r / (2 * ((n : ℝ) + 2))) = r / ((n : ℝ) + 2) by field_simp]
  have hae_tendsto : ∀ᵐ x ∂(volume : Measure (EuclideanVec d)),
      Tendsto (fun n => G n x) atTop (𝓝 (H₀ x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hφ_tendsto hφ_ratio hH₀_int.locallyIntegrable
  -- Step 2: Each `G n` is constant on `ball x₀ r` because `fderiv (G n) = 0` there.
  have hG_const : ∀ n : ℕ, ∀ x ∈ Metric.ball x₀ r, G n x = G n x₀ := by
    intro n
    have hφ_le : (φ n).rOut ≤ r := div_le_self hr.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
    have hG_diff : DifferentiableOn ℝ (G n) (Metric.ball x₀ r) := fun x _ =>
      ((φ n).hasCompactSupport_normed.hasFDerivAt_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_one_of_top (φ n).contDiff_normed)
        hH₀_int.locallyIntegrable x).differentiableAt.differentiableWithinAt
    intro x hx
    exact (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero hG_diff
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        exact fderiv_bump_convolution_eq_zero hU_open hgrad hball rfl hH₀_int (φ n) hφ_le hz)
      hx (Metric.mem_ball_self hr)
  -- Step 3: Pick one convergence point `x₁ ∈ ball x₀ r`; uniqueness of limits gives `H =ᵐ H x₁`.
  have hae_ball : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r)),
      Tendsto (fun n => G n x) atTop (𝓝 (H x)) := by
    have h1 := ae_restrict_of_ae (s := Metric.ball x₀ r) hae_tendsto
    filter_upwards [h1, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hmem
    have hxK : x ∈ Metric.closedBall x₀ (2 * r) := by
      rw [Metric.mem_closedBall]
      rw [Metric.mem_ball] at hmem
      linarith
    simpa [H₀, Set.indicator_of_mem hxK] using hx
  have hne_ae : (ae (volume.restrict (Metric.ball x₀ r))).NeBot := by
    rw [Filter.neBot_iff, ne_eq, ae_eq_bot]
    simpa using (Metric.measure_ball_pos volume x₀ hr).ne'
  obtain ⟨x₁, hx₁_lim, hx₁_mem⟩ :=
    (hae_ball.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
  refine ⟨H x₁, ?_⟩
  have hc_lim : Tendsto (fun n => G n x₀) atTop (𝓝 (H x₁)) :=
    hx₁_lim.congr fun n => hG_const n x₁ hx₁_mem
  filter_upwards [hae_ball, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx_lim hx_mem
  exact tendsto_nhds_unique (hx_lim.congr fun n => hG_const n x hx_mem) hc_lim

/-- **Distributional constancy lemma on a connected open set `U ⊆ ℝ^d`:**
    If `U` is open and connected, `H` is locally integrable on `U`, and `HasZeroDistGrad U H`,
    then `H` is a.e. constant on `U`! -/
theorem ae_const_of_hasZeroDistGrad {U : Set (EuclideanVec d)}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {H : EuclideanVec d → ℂ} (hH_loc : LocallyIntegrableOn H U volume)
    (hgrad : HasZeroDistGrad U H) :
    ∃ a : ℂ, ∀ᵐ x ∂(volume.restrict U), H x = a := by
  obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  have hclosed₀ : Metric.closedBall x₀ (2 * (R₀ / 4)) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hR₀_sub
  obtain ⟨a, ha₀⟩ := ae_const_on_ball_of_hasZeroDistGrad hU_open hH_loc hgrad
    (by positivity : 0 < R₀ / 4) hclosed₀
  refine ⟨a, ?_⟩
  let S : Set (EuclideanVec d) :=
    { x ∈ U | ∃ r > 0, Metric.ball x r ⊆ U ∧ ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), H y = a }
  let T : Set (EuclideanVec d) :=
    { x ∈ U | ∃ r > 0, ∃ b : ℂ, b ≠ a ∧ Metric.ball x r ⊆ U ∧
        ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), H y = b }
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, r, hr, hsub, hae⟩
    refine ⟨r, hr, fun z hz => ?_⟩
    have hz_lt : dist z x < r := by simpa [Metric.mem_ball] using hz
    refine ⟨hsub hz, r - dist z x, by linarith, ?_, ?_⟩
    · exact (Metric.ball_subset_ball' (by linarith)).trans hsub
    · exact ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball' (by linarith)) hae
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, r, hr, b, hba, hsub, hae⟩
    refine ⟨r, hr, fun z hz => ?_⟩
    have hz_lt : dist z x < r := by simpa [Metric.mem_ball] using hz
    refine ⟨hsub hz, r - dist z x, by linarith, b, hba, ?_, ?_⟩
    · exact (Metric.ball_subset_ball' (by linarith)).trans hsub
    · exact ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball' (by linarith)) hae
  have hU_sub : U ⊆ S ∪ T := by
    intro x hx
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
    have hcl : Metric.closedBall x (2 * (R / 4)) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hR_sub
    obtain ⟨b, hb⟩ := ae_const_on_ball_of_hasZeroDistGrad hU_open hH_loc hgrad
      (by positivity : 0 < R / 4) hcl
    have hball_sub : Metric.ball x (R / 4) ⊆ U :=
      (Metric.ball_subset_ball (by linarith)).trans hR_sub
    by_cases hba : b = a
    · subst hba
      exact Or.inl ⟨hx, R / 4, by positivity, hball_sub, hb⟩
    · exact Or.inr ⟨hx, R / 4, by positivity, b, hba, hball_sub, hb⟩
  have hST_disj : U ∩ (S ∩ T) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨_, r₁, hr₁, _, hae₁⟩ ⟨_, r₂, hr₂, b, hba, _, hae₂⟩
    let ρ := min r₁ r₂
    have hρ : 0 < ρ := lt_min hr₁ hr₂
    have h1 : ∀ᵐ y ∂(volume.restrict (Metric.ball x ρ)), H y = a :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_left _ _)) hae₁
    have h2 : ∀ᵐ y ∂(volume.restrict (Metric.ball x ρ)), H y = b :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_right _ _)) hae₂
    have hne : (ae (volume.restrict (Metric.ball x ρ))).NeBot := by
      rw [Filter.neBot_iff, ne_eq, ae_eq_bot]
      simpa using (Metric.measure_ball_pos volume x hρ).ne'
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    exact hba (hy2.symm.trans hy1)
  have hx₀_S : x₀ ∈ U ∩ S := by
    refine ⟨hx₀, hx₀, R₀ / 4, by positivity, ?_, ha₀⟩
    exact (Metric.ball_subset_ball (by linarith)).trans hR₀_sub
  have hU_sub_S : U ⊆ S := by
    intro y hy
    rcases hU_sub hy with hyS | hyT
    · exact hyS
    · exfalso
      obtain ⟨z, hz⟩ := hU_conn.isPreconnected S T hS_open hT_open hU_sub
        ⟨x₀, hx₀_S⟩ ⟨y, hy, hyT⟩
      rw [hST_disj] at hz
      exact hz
  have hcover : ∀ x : U, ∃ r > 0, Metric.ball x.1 r ⊆ U ∧
      ∀ᵐ y ∂(volume.restrict (Metric.ball x.1 r)), H y = a := fun x =>
    let ⟨_, r, hr, hsub, hae⟩ := hU_sub_S x.2
    ⟨r, hr, hsub, hae⟩
  choose rad hrad_pos hrad_sub hrad_ae using hcover
  have hU_eq : (⋃ x : U, Metric.ball x.1 (rad x)) = U := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx⟩; exact hrad_sub x hx
    · intro hy; exact ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
  obtain ⟨C, hC_count, hC_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun x : U => Metric.ball x.1 (rad x)) (fun _ => Metric.isOpen_ball)
  rw [hU_eq] at hC_eq
  have hnull : volume.restrict U {y | H y ≠ a} = 0 := by
    rw [Measure.restrict_apply' hU_open.measurableSet, ← hC_eq]
    have hsub_union : {y | H y ≠ a} ∩ (⋃ x ∈ C, Metric.ball x.1 (rad x)) ⊆
        ⋃ x ∈ C, ({y | H y ≠ a} ∩ Metric.ball x.1 (rad x)) := by
      intro y ⟨hy1, hy2⟩
      simp only [Set.mem_iUnion] at hy2 ⊢
      rcases hy2 with ⟨x, hxC, hxb⟩
      exact ⟨x, hxC, hy1, hxb⟩
    refine measure_mono_null hsub_union ?_
    refine (measure_biUnion_null_iff hC_count).mpr fun x _ => ?_
    have hzero : volume.restrict (Metric.ball x.1 (rad x)) {y | H y ≠ a} = 0 := by
      simpa [ae_iff] using hrad_ae x
    rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hzero
  simpa [ae_iff] using hnull

/-! ### Part 2: Forward direction (`HasDistGradPlaneWave` → local plane wave) -/

/-- Distributional equation `∇_x f = i λ v f` on `U × S^{d-1}` for `f : ℝ^d × S^{d-1} → ℂ`. -/
def HasDistGradPlaneWave (U : Set (EuclideanVec d)) (lam : ℝ)
    (f : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ) : Prop :=
  ∀ (φ : EuclideanVec d → ℂ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ (g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ),
      MemLp g 2 (sphereProbMeasure d) →
      ∀ a : Fin d,
        - ∫ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
            f p * fderiv ℝ φ p.1 (EuclideanSpace.single a (1 : ℝ)) * conj (g p.2)
            ∂((volume.restrict U).prod (sphereProbMeasure d)) =
          ∫ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
            (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * φ p.1 * conj (g p.2)
            ∂((volume.restrict U).prod (sphereProbMeasure d))

/-- Finite sums of smooth-in-`x` times continuous-in-`v` separated functions on `ℝ^d × S^{d-1}`. -/
private inductive IsFinSep {d : ℕ} :
    (EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ) → Prop
  | zero : IsFinSep (fun _ _ => 0)
  | prod (ψ : EuclideanVec d → ℂ) (q : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hq : Continuous q) :
      IsFinSep (fun x v => ψ x * q v)
  | add {F₁ F₂} (h₁ : IsFinSep F₁) (h₂ : IsFinSep F₂) :
      IsFinSep (fun x v => F₁ x v + F₂ x v)

private lemma IsFinSep.const_mul {F : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (c : ℂ) (hF : IsFinSep F) : IsFinSep (fun x v => c * F x v) := by
  induction hF with
  | zero =>
    simpa using (IsFinSep.zero (d := d))
  | prod ψ q hψ hq =>
    have : (fun x v => c * (ψ x * q v)) = fun x v => (c * ψ x) * q v := by
      ext x v; ring
    rw [this]
    exact IsFinSep.prod _ _ (contDiff_const.mul hψ) hq
  | @add F₁ F₂ _ _ ih₁ ih₂ =>
    have : (fun x v => c * (F₁ x v + F₂ x v)) = fun x v => c * F₁ x v + c * F₂ x v := by
      ext x v; ring
    rw [this]
    exact IsFinSep.add ih₁ ih₂

private lemma IsFinSep.mul {F₁ F₂ : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (h₁ : IsFinSep F₁) (h₂ : IsFinSep F₂) : IsFinSep (fun x v => F₁ x v * F₂ x v) := by
  induction h₁ with
  | zero =>
    simpa using (IsFinSep.zero (d := d))
  | prod ψ₁ q₁ hψ₁ hq₁ =>
    induction h₂ with
    | zero =>
      simpa using (IsFinSep.zero (d := d))
    | prod ψ₂ q₂ hψ₂ hq₂ =>
      have : (fun x v => (ψ₁ x * q₁ v) * (ψ₂ x * q₂ v)) =
          fun x v => (ψ₁ x * ψ₂ x) * (q₁ v * q₂ v) := by
        ext x v; ring
      rw [this]
      exact IsFinSep.prod _ _ (hψ₁.mul hψ₂) (hq₁.mul hq₂)
    | @add G₁ G₂ _ _ ih₁ ih₂ =>
      have : (fun x v => (ψ₁ x * q₁ v) * (G₁ x v + G₂ x v)) =
          fun x v => (ψ₁ x * q₁ v) * G₁ x v + (ψ₁ x * q₁ v) * G₂ x v := by
        ext x v; ring
      rw [this]
      exact IsFinSep.add ih₁ ih₂
  | @add G₁ G₂ _ _ ih₁ ih₂ =>
    have : (fun x v => (G₁ x v + G₂ x v) * F₂ x v) =
        fun x v => G₁ x v * F₂ x v + G₂ x v * F₂ x v := by
      ext x v; ring
    rw [this]
    exact IsFinSep.add ih₁ ih₂

private lemma IsFinSep.one :
    IsFinSep (d := d) (fun _ _ => (1 : ℂ)) := by
  simpa using IsFinSep.prod (d := d) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
    contDiff_const continuous_const

private lemma IsFinSep.pow {F : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hF : IsFinSep F) : ∀ n : ℕ, IsFinSep (fun x v => F x v ^ n)
  | 0 => by simpa using IsFinSep.one (d := d)
  | n + 1 => by
    have : (fun x v => F x v ^ (n + 1)) = fun x v => F x v ^ n * F x v := by
      ext x v; rw [pow_succ]
    rw [this]
    exact (hF.pow n).mul hF

private lemma IsFinSep.finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
    (hF : ∀ i ∈ s, IsFinSep (F i)) :
    IsFinSep (fun x v => ∑ i ∈ s, F i x v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsFinSep.zero (d := d))
  | @insert i s hi ih =>
    have : (fun x v => ∑ j ∈ insert i s, F j x v) =
        fun x v => F i x v + ∑ j ∈ s, F j x v := by
      ext x v; rw [Finset.sum_insert hi]
    rw [this]
    exact IsFinSep.add (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private lemma IsFinSep.contDiff_x {F : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hF : IsFinSep F) (v : Metric.sphere (0 : EuclideanVec d) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => F x v) := by
  induction hF with
  | zero => exact contDiff_const
  | prod ψ q hψ _ => exact hψ.mul contDiff_const
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

private lemma IsFinSep.continuous_uncurry
    {F : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hF : IsFinSep F) :
    Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => F p.1 p.2) := by
  induction hF with
  | zero => exact continuous_const
  | prod ψ q hψ hq => exact (hψ.continuous.comp continuous_fst).mul (hq.comp continuous_snd)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

private lemma IsFinSep.continuous_fderiv_single
    {F : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hF : IsFinSep F) (a : Fin d) :
    Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      fderiv ℝ (fun x => F x p.2) p.1 (EuclideanSpace.single a (1 : ℝ))) := by
  induction hF with
  | zero =>
    simpa [fderiv_const_apply] using
      (continuous_const : Continuous
        (fun _ : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => (0 : ℂ)))
  | prod ψ q hψ hq =>
    have hfd : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        fderiv ℝ (fun x => ψ x * q p.2) p.1 (EuclideanSpace.single a (1 : ℝ)) =
          fderiv ℝ ψ p.1 (EuclideanSpace.single a (1 : ℝ)) * q p.2 := by
      intro p
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ p.1) p.1 :=
        (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 := h1.mul_const (q p.2)
      rw [h2.fderiv]
      simp [mul_comm]
    simp_rw [hfd]
    have hψ_fd : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ))) :=
      ((contDiff_one_of_top hψ).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hψ_fd.comp continuous_fst).mul (hq.comp continuous_snd)
  | @add F₁ F₂ h₁ h₂ ih₁ ih₂ =>
    have hfd : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        fderiv ℝ (fun x => F₁ x p.2 + F₂ x p.2) p.1 (EuclideanSpace.single a (1 : ℝ)) =
          fderiv ℝ (fun x => F₁ x p.2) p.1 (EuclideanSpace.single a (1 : ℝ)) +
            fderiv ℝ (fun x => F₂ x p.2) p.1 (EuclideanSpace.single a (1 : ℝ)) := by
      intro p
      have hd1 : DifferentiableAt ℝ (fun x => F₁ x p.2) p.1 :=
        (h₁.contDiff_x p.2).differentiable (by simp) p.1
      have hd2 : DifferentiableAt ℝ (fun x => F₂ x p.2) p.1 :=
        (h₂.contDiff_x p.2).differentiable (by simp) p.1
      rw [fderiv_fun_add hd1 hd2]
      rfl
    simp_rw [hfd]
    exact ih₁.add ih₂

/-- Helper: if `H` is continuous on `ℝ^d × S^{d-1}` and vanishes outside compact `K × S^{d-1}`,
    then `p ↦ f p * H p * conj (g p.2)` is integrable on `μU × σ`. -/
private lemma integrable_prod_mul_of_memLp (hd : 1 ≤ d)
    {U : Set (EuclideanVec d)} (hU_fin : volume U < ⊤)
    {f : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hf : MemLp f 2 ((volume.restrict U).prod (sphereProbMeasure d)))
    {g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hg : MemLp g 2 (sphereProbMeasure d))
    {H : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hH_cont : Continuous H)
    {K : Set (EuclideanVec d)} (hK_comp : IsCompact K)
    (hH_supp : ∀ p, p.1 ∉ K → H p = 0) :
    Integrable (fun p => f p * H p * conj (g p.2))
      ((volume.restrict U).prod (sphereProbMeasure d)) := by
  have : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure_of_le hd
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU_fin]⟩
  have hg_prod : MemLp (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      conj (g p.2)) 2 ((volume.restrict U).prod (sphereProbMeasure d)) :=
    (memLp_conj_two hg).comp_snd (volume.restrict U)
  have hfg_int : Integrable (fun p => f p * conj (g p.2))
      ((volume.restrict U).prod (sphereProbMeasure d)) :=
    hf.integrable_mul hg_prod
  have hKS_comp : IsCompact (K ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
    hK_comp.prod isCompact_univ
  obtain ⟨C, hC⟩ := hKS_comp.exists_bound_of_continuousOn hH_cont.continuousOn
  have hH_bdd : ∀ p, ‖H p‖ ≤ max C 0 := by
    intro p
    by_cases hp : p.1 ∈ K
    · exact (hC p ⟨hp, Set.mem_univ _⟩).trans (le_max_left _ _)
    · rw [hH_supp p hp, norm_zero]
      exact le_max_right _ _
  have hmeas : AEStronglyMeasurable (fun p => f p * H p * conj (g p.2))
      ((volume.restrict U).prod (sphereProbMeasure d)) :=
    (hf.aestronglyMeasurable.mul hH_cont.aestronglyMeasurable).mul hg_prod.aestronglyMeasurable
  refine (hfg_int.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards with p
  calc ‖f p * H p * conj (g p.2)‖
      = ‖H p‖ * ‖f p * conj (g p.2)‖ := by rw [norm_mul, norm_mul, norm_mul]; ring
    _ ≤ max C 0 * ‖f p * conj (g p.2)‖ :=
        mul_le_mul_of_nonneg_right (hH_bdd p) (norm_nonneg _)

/-- Extend `HasDistGradPlaneWave` from single separated products to any `IsFinSep` multiplier `P`. -/
private lemma hasDistGradPlaneWave_of_isFinSep (hd : 1 ≤ d)
    {U : Set (EuclideanVec d)} (hU_fin : volume U < ⊤)
    {lam : ℝ} {f : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hf : MemLp f 2 ((volume.restrict U).prod (sphereProbMeasure d)))
    (hdist : HasDistGradPlaneWave U lam f)
    {φ : EuclideanVec d → ℂ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U)
    {g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ} (hg : MemLp g 2 (sphereProbMeasure d))
    (a : Fin d)
    {P : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ} (hP : IsFinSep P) :
    - ∫ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        f p * fderiv ℝ (fun x => P x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) * conj (g p.2)
        ∂((volume.restrict U).prod (sphereProbMeasure d)) =
      ∫ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * (P p.1 p.2 * φ p.1) * conj (g p.2)
        ∂((volume.restrict U).prod (sphereProbMeasure d)) := by
  have : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure_of_le hd
  have hK_comp : IsCompact (tsupport φ) := hφ_supp
  have hφ_fd_cont : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single a (1 : ℝ))) :=
    ((contDiff_one_of_top hφ_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_lhs : ∀ {Q : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ},
      IsFinSep Q →
      Integrable (fun p =>
        f p * fderiv ℝ (fun x => Q x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) * conj (g p.2))
        ((volume.restrict U).prod (sphereProbMeasure d)) := by
    intro Q hQ
    have hcont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        fderiv ℝ (fun x => Q x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ))) := by
      have heq : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          fderiv ℝ (fun x => Q x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ))) =
          fun p => fderiv ℝ (fun x => Q x p.2) p.1 (EuclideanSpace.single a (1 : ℝ)) * φ p.1 +
            Q p.1 p.2 * fderiv ℝ φ p.1 (EuclideanSpace.single a (1 : ℝ)) := by
        ext p
        have hd1 : DifferentiableAt ℝ (fun x => Q x p.2) p.1 :=
          (hQ.contDiff_x p.2).differentiable (by simp) p.1
        have hd2 : DifferentiableAt ℝ φ p.1 := hφ_cd.differentiable (by simp) p.1
        rw [(hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt).fderiv]
        simp [mul_comm, add_comm]
      rw [heq]
      exact ((hQ.continuous_fderiv_single a).mul (hφ_cd.continuous.comp continuous_fst)).add
        (hQ.continuous_uncurry.mul (hφ_fd_cont.comp continuous_fst))
    have hsupp : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        p.1 ∉ tsupport φ →
        fderiv ℝ (fun x => Q x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) = 0 := by
      intro p hp
      have hzero : (fun x => Q x p.2 * φ x) =ᶠ[𝓝 p.1] (fun _ => (0 : ℂ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with x hx
        simp [hx]
      rw [hzero.fderiv_eq, fderiv_const_apply]
      rfl
    exact integrable_prod_mul_of_memLp hd hU_fin hf hg hcont hK_comp hsupp
  have hint_rhs : ∀ {Q : EuclideanVec d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ},
      IsFinSep Q →
      Integrable (fun p =>
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * (Q p.1 p.2 * φ p.1) * conj (g p.2))
        ((volume.restrict U).prod (sphereProbMeasure d)) := by
    intro Q hQ
    have hcont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * (Q p.1 p.2 * φ p.1)) := by
      have hv_cont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (p.2.1 a : ℂ)) :=
        Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ a).comp
          (continuous_subtypeVal.comp continuous_snd))
      exact ((continuous_const.mul hv_cont).mul (hQ.continuous_uncurry.mul
        (hφ_cd.continuous.comp continuous_fst)))
    have hsupp : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        p.1 ∉ tsupport φ →
        Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * (Q p.1 p.2 * φ p.1) = 0 := by
      intro p hp
      rw [image_eq_zero_of_notMem_tsupport hp]
      ring
    have hint := integrable_prod_mul_of_memLp hd hU_fin hf hg hcont hK_comp hsupp
    refine hint.congr (Eventually.of_forall fun p => by ring)
  induction hP with
  | zero =>
    simp [fderiv_const_apply]
  | prod ψ q hψ hq =>
    have hψφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ x * φ x) := hψ.mul hφ_cd
    have hψφ_supp : HasCompactSupport (fun x => ψ x * φ x) := hφ_supp.mul_left
    have hψφ_sub : tsupport (fun x => ψ x * φ x) ⊆ U :=
      (tsupport_mul_subset_right (f := ψ) (g := φ)).trans hφ_sub
    have hqg_memLp : MemLp (fun v => conj (q v) * g v) 2 (sphereProbMeasure d) := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (Complex.conjCLE.continuous.comp hq).continuousOn
      exact memLp_bdd_mul_two (Complex.conjCLE.continuous.comp hq).aestronglyMeasurable hg
        (fun v => hC v (Set.mem_univ v))
    have h := hdist (fun x => ψ x * φ x) hψφ_cd hψφ_supp hψφ_sub
      (fun v => conj (q v) * g v) hqg_memLp a
    have hlhs : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        f p * fderiv ℝ (fun x => (ψ x * q p.2) * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) *
          conj (g p.2)) =
        fun p => f p * fderiv ℝ (fun x => ψ x * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) *
          conj (conj (q p.2) * g p.2) := by
      ext p
      have hfn : (fun x => (ψ x * q p.2) * φ x) = fun x => q p.2 * (ψ x * φ x) := by
        ext x; ring
      rw [hfn]
      have hd_prod : DifferentiableAt ℝ (fun x => ψ x * φ x) p.1 :=
        hψφ_cd.differentiable (by simp) p.1
      have hfd := (hd_prod.hasFDerivAt.const_mul (q p.2)).fderiv
      rw [hfd]
      simp only [map_mul, Complex.conj_conj]
      change f p * (q p.2 * fderiv ℝ (fun x => ψ x * φ x) p.1 (EuclideanSpace.single a (1 : ℝ))) *
          conj (g p.2) = _
      ring
    have hrhs : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * ((ψ p.1 * q p.2) * φ p.1) * conj (g p.2)) =
        fun p => (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * (ψ p.1 * φ p.1) *
          conj (conj (q p.2) * g p.2) := by
      ext p
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [hlhs, hrhs]
    exact h
  | @add F₁ F₂ h₁ h₂ ih₁ ih₂ =>
    have hlhs_eq : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        f p * fderiv ℝ (fun x => (F₁ x p.2 + F₂ x p.2) * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) *
          conj (g p.2)) =
        fun p =>
          f p * fderiv ℝ (fun x => F₁ x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) * conj (g p.2) +
          f p * fderiv ℝ (fun x => F₂ x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) * conj (g p.2) := by
      ext p
      have hfn : (fun x => (F₁ x p.2 + F₂ x p.2) * φ x) =
          fun x => F₁ x p.2 * φ x + F₂ x p.2 * φ x := by
        ext x; ring
      rw [hfn]
      have hd1 : DifferentiableAt ℝ (fun x => F₁ x p.2 * φ x) p.1 :=
        ((h₁.contDiff_x p.2).mul hφ_cd).differentiable (by simp) p.1
      have hd2 : DifferentiableAt ℝ (fun x => F₂ x p.2 * φ x) p.1 :=
        ((h₂.contDiff_x p.2).mul hφ_cd).differentiable (by simp) p.1
      rw [fderiv_fun_add hd1 hd2]
      change f p * (fderiv ℝ (fun x => F₁ x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ)) +
          fderiv ℝ (fun x => F₂ x p.2 * φ x) p.1 (EuclideanSpace.single a (1 : ℝ))) * conj (g p.2) = _
      ring
    have hrhs_eq : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * ((F₁ p.1 p.2 + F₂ p.1 p.2) * φ p.1) *
          conj (g p.2)) =
        fun p =>
          (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * (F₁ p.1 p.2 * φ p.1) * conj (g p.2) +
          (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * (F₂ p.1 p.2 * φ p.1) * conj (g p.2) := by
      ext p; ring
    rw [hlhs_eq, hrhs_eq, integral_add (hint_lhs h₁) (hint_lhs h₂),
      integral_add (hint_rhs h₁) (hint_rhs h₂), neg_add, ih₁, ih₂]

/-- Partial sum `P_N(x, v) = ∑_{n < N} (-i λ ⟪x, v⟫)^n / n!` of `exp(-i λ ⟪x, v⟫)`. -/
private noncomputable def expPartialSum (lam : ℝ) (N : ℕ)
    (x : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1) : ℂ :=
  ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n

private lemma isFinSep_expPartialSum (lam : ℝ) (N : ℕ) :
    IsFinSep (expPartialSum (d := d) lam N) := by
  have hinner : IsFinSep (fun (x : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1) =>
      (⟪x, v.1⟫_ℝ : ℂ)) := by
    have heq : (fun (x : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1) =>
        (⟪x, v.1⟫_ℝ : ℂ)) =
        fun x v => ∑ j : Fin d, (x j : ℂ) * (v.1 j : ℂ) := by
      ext x v
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [heq]
    refine IsFinSep.finset_sum Finset.univ _ fun j _ => ?_
    have hx_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanVec d => (x j : ℂ)) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EuclideanVec d →L[ℝ] ℝ)).contDiff
    have hv_cont : Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 => (v.1 j : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal)
    exact IsFinSep.prod _ _ hx_cd hv_cont
  have hz : IsFinSep (fun (x : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1) =>
      -(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) := by
    have heq : (fun (x : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1) =>
        -(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) =
        fun x v => (-(Complex.I * (lam : ℂ))) * (⟪x, v.1⟫_ℝ : ℂ) := by
      ext x v; ring
    rw [heq]
    exact hinner.const_mul _
  exact IsFinSep.finset_sum (Finset.range N) _ fun n _ => (hz.pow n).const_mul _

private lemma fderiv_expPartialSum_succ_single (lam : ℝ) (N : ℕ)
    (x : EuclideanVec d) (v : Metric.sphere (0 : EuclideanVec d) 1) (a : Fin d) :
    fderiv ℝ (fun y => expPartialSum lam (N + 1) y v) x (EuclideanSpace.single a (1 : ℝ)) =
      -(Complex.I * (lam : ℂ) * (v.1 a : ℂ)) * expPartialSum lam N x v := by
  let L_v : EuclideanVec d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (innerSL ℝ v.1)
  have hL_v_apply : ∀ y : EuclideanVec d, L_v y = (⟪y, v.1⟫_ℝ : ℂ) := by
    intro y
    simp only [L_v, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
    rw [real_inner_comm]
  have hL_v_single : L_v (EuclideanSpace.single a (1 : ℝ)) = (v.1 a : ℂ) := by
    rw [hL_v_apply, EuclideanSpace.inner_single_left]
    simp
  have hz_fd : HasFDerivAt
      (fun y : EuclideanVec d => -(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ)))
      ((-(Complex.I * (lam : ℂ))) • L_v) x := by
    have heq : (fun y : EuclideanVec d => -(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))) =
        fun y => (-(Complex.I * (lam : ℂ))) * L_v y := by
      ext y; rw [hL_v_apply]; ring
    rw [heq]
    exact L_v.hasFDerivAt.const_mul (-(Complex.I * (lam : ℂ)))
  have hterm : ∀ n : ℕ,
      HasFDerivAt
        (fun y : EuclideanVec d =>
          (((n + 1).factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))) ^ (n + 1))
        ((((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) •
          ((-(Complex.I * (lam : ℂ))) • L_v)) x := by
    intro n
    have hpow : HasFDerivAt
        (fun y : EuclideanVec d => (-(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))) ^ (n + 1))
        ((((n + 1 : ℕ) : ℂ) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) •
          ((-(Complex.I * (lam : ℂ))) • L_v)) x := by
      simpa [nsmul_eq_mul, Nat.add_sub_cancel] using hz_fd.pow (n + 1)
    have hmul := hpow.const_mul (((n + 1).factorial : ℂ)⁻¹)
    rw [smul_smul] at hmul
    have hcoeff : (((n + 1).factorial : ℂ)⁻¹) *
        (((n + 1 : ℕ) : ℂ) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) =
        ((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n := by
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      field_simp [hne]
    rwa [hcoeff] at hmul
  have hsum_eq : (fun y : EuclideanVec d => expPartialSum lam (N + 1) y v) =
      fun y => (1 : ℂ) + ∑ n ∈ Finset.range N,
        (((n + 1).factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))) ^ (n + 1) := by
    ext y
    simp only [expPartialSum, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, mul_one, add_comm]
  rw [hsum_eq]
  have hsum_tail : HasFDerivAt
      (fun y : EuclideanVec d => ∑ n ∈ Finset.range N,
        (((n + 1).factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))) ^ (n + 1))
      (∑ n ∈ Finset.range N,
        ((((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) •
          ((-(Complex.I * (lam : ℂ))) • L_v))) x :=
    HasFDerivAt.fun_sum (u := Finset.range N) fun n _ => hterm n
  have hsum_fd : HasFDerivAt
      (fun y : EuclideanVec d => (1 : ℂ) + ∑ n ∈ Finset.range N,
        (((n + 1).factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))) ^ (n + 1))
      (∑ n ∈ Finset.range N,
        ((((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) •
          ((-(Complex.I * (lam : ℂ))) • L_v))) x := by
    have h1 := (hasFDerivAt_const (1 : ℂ) x).fun_add hsum_tail
    rwa [zero_add] at h1
  rw [hsum_fd.fderiv]
  simp only [expPartialSum, Finset.mul_sum]
  rw [show (∑ n ∈ Finset.range N,
        ((((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) •
          ((-(Complex.I * (lam : ℂ))) • L_v))) (EuclideanSpace.single a (1 : ℝ)) =
      ∑ n ∈ Finset.range N,
        ((((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) ^ n) *
          ((-(Complex.I * (lam : ℂ))) * L_v (EuclideanSpace.single a (1 : ℝ)))) by
    simp]
  rw [hL_v_single]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- **Equivalence of distributional `∇_x f = i λ v f` and local plane-wave representation
    `f(x, v) = c(v) exp(i λ ⟪x, v⟫)` on any connected open set `U ⊆ ℝ^d` (`d ≥ 1`):**
    (Forward direction needed for Theorem 1.2(a) & (b).) -/
theorem exists_plane_wave_of_hasDistGradPlaneWave (hd : 1 ≤ d)
    {U : Set (EuclideanVec d)} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_fin : volume U < ⊤)
    {lam : ℝ} {f : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hf : MemLp f 2 ((volume.restrict U).prod (sphereProbMeasure d)))
    (hdist : HasDistGradPlaneWave U lam f) :
    ∃ c : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
      MemLp c 2 (sphereProbMeasure d) ∧
      ∀ᵐ p ∂((volume.restrict U).prod (sphereProbMeasure d)),
        f p = c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)) := by
  have : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure_of_le hd
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU_fin]⟩
  set μU : Measure (EuclideanVec d) := volume.restrict U
  set σ : Measure (Metric.sphere (0 : EuclideanVec d) 1) := sphereProbMeasure d
  set μ : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := μU.prod σ
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_conn.nonempty
  have hU_toReal_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hU_pos.ne' hU_fin.ne
  -- Step 1: Demodulate `h(x, v) = exp(-i λ ⟪x, v⟫) * f(x, v) ∈ L²(U × S^{d-1})`.
  let phase : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
    fun p => Complex.exp (-(Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))
  have hphase_cont : Continuous phase := by
    refine Complex.continuous_exp.comp ?_
    refine Continuous.neg ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd)))
  have hphase_norm : ∀ p, ‖phase p‖ = 1 := fun p => by
    have h := norm_exp_neg_I_mul_real (lam * ⟪p.1, p.2.1⟫_ℝ)
    simpa [phase, Complex.ofReal_mul, mul_assoc] using h
  let h : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun p => phase p * f p
  have hh : MemLp h 2 μ :=
    memLp_of_norm_eq hf (hphase_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (fun p => by simp [h, hphase_norm p])
  -- Step 2: For every `g ∈ L²(S^{d-1}, σ)`, `H_g(x) = ∫ v, h (x, v) * conj (g v) ∂σ`
  -- satisfies `HasZeroDistGrad U H_g`.
  have hHg_zero : ∀ (g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) (hg : MemLp g 2 σ),
      IntegrableOn (fun x => ∫ v, h (x, v) * conj (g v) ∂σ) U volume ∧
      HasZeroDistGrad U (fun x => ∫ v, h (x, v) * conj (g v) ∂σ) := by
    intro g hg
    have hg_conj : MemLp (fun v => conj (g v)) 2 σ := memLp_conj_two hg
    have hhg_int : Integrable (fun p => h p * conj (g p.2)) μ :=
      hh.integrable_mul (hg_conj.comp_snd μU)
    refine ⟨hhg_int.integral_prod_left, ?_⟩
    intro φ hφ_cd hφ_supp hφ_sub a
    set e : EuclideanVec d := EuclideanSpace.single a (1 : ℝ)
    have hφ_fd_cont : Continuous (fun x => fderiv ℝ φ x e) :=
      ((contDiff_one_of_top hφ_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint_target : Integrable (fun p => h p * fderiv ℝ φ p.1 e * conj (g p.2)) μ := by
      refine integrable_prod_mul_of_memLp hd hU_fin hh hg (hφ_fd_cont.comp continuous_fst) hφ_supp
        fun p hp => ?_
      have hzero : φ =ᶠ[𝓝 p.1] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hp
      rw [hzero.fderiv_eq, fderiv_const_apply]; rfl
    have hfubini : ∫ x in U, (∫ v, h (x, v) * conj (g v) ∂σ) * fderiv ℝ φ x e =
        ∫ p, h p * fderiv ℝ φ p.1 e * conj (g p.2) ∂μ := by
      have h1 : (fun x => (∫ v, h (x, v) * conj (g v) ∂σ) * fderiv ℝ φ x e) =
          fun x => ∫ v, h (x, v) * fderiv ℝ φ x e * conj (g v) ∂σ := by
        ext x
        rw [← integral_mul_const]
        congr 1; ext v; ring
      rw [h1]
      exact (integral_prod _ hint_target).symm
    rw [hfubini]
    have hstep : ∀ N : ℕ,
        ∫ p, f p * expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e * conj (g p.2) ∂μ =
          ∫ p, (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
            ((expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2) * φ p.1) *
            conj (g p.2) ∂μ := by
      intro N
      have hsep := hasDistGradPlaneWave_of_isFinSep hd hU_fin hf hdist hφ_cd hφ_supp hφ_sub hg a
        (isFinSep_expPartialSum lam (N + 1))
      have hprod_fd : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          fderiv ℝ (fun x => expPartialSum lam (N + 1) x p.2 * φ x) p.1 e =
            (-(Complex.I * (lam : ℂ) * (p.2.1 a : ℂ)) * expPartialSum lam N p.1 p.2) * φ p.1 +
              expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e := by
        intro p
        have hd1 : DifferentiableAt ℝ (fun x => expPartialSum lam (N + 1) x p.2) p.1 :=
          ((isFinSep_expPartialSum lam (N + 1)).contDiff_x p.2).differentiable (by simp) p.1
        have hd2 : DifferentiableAt ℝ φ p.1 := hφ_cd.differentiable (by simp) p.1
        rw [(hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt).fderiv]
        change expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e +
            φ p.1 * fderiv ℝ (fun x => expPartialSum lam (N + 1) x p.2) p.1 e = _
        rw [fderiv_expPartialSum_succ_single lam N p.1 p.2 a]
        ring
      have hI1 : Integrable (fun p =>
          (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
            (expPartialSum lam N p.1 p.2 * φ p.1) * conj (g p.2)) μ := by
        have hcont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * (expPartialSum lam N p.1 p.2 * φ p.1)) := by
          have hv : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
              (p.2.1 a : ℂ)) :=
            Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ a).comp
              (continuous_subtypeVal.comp continuous_snd))
          exact (continuous_const.mul hv).mul
            ((isFinSep_expPartialSum lam N).continuous_uncurry.mul
              (hφ_cd.continuous.comp continuous_fst))
        refine (integrable_prod_mul_of_memLp hd hU_fin hf hg hcont hφ_supp fun p hp => ?_).congr
          (Eventually.of_forall fun p => by ring)
        rw [image_eq_zero_of_notMem_tsupport hp]; ring
      have hI2 : Integrable (fun p =>
          f p * expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e * conj (g p.2)) μ := by
        have hcont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e) :=
          (isFinSep_expPartialSum lam (N + 1)).continuous_uncurry.mul
            (hφ_fd_cont.comp continuous_fst)
        refine (integrable_prod_mul_of_memLp hd hU_fin hf hg hcont hφ_supp fun p hp => ?_).congr
          (Eventually.of_forall fun p => by ring)
        have hzero : φ =ᶠ[𝓝 p.1] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hp
        rw [hzero.fderiv_eq, fderiv_const_apply]; simp
      have hI3 : Integrable (fun p =>
          (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
            (expPartialSum lam (N + 1) p.1 p.2 * φ p.1) * conj (g p.2)) μ := by
        have hcont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * (expPartialSum lam (N + 1) p.1 p.2 * φ p.1)) := by
          have hv : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
              (p.2.1 a : ℂ)) :=
            Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ a).comp
              (continuous_subtypeVal.comp continuous_snd))
          exact (continuous_const.mul hv).mul
            ((isFinSep_expPartialSum lam (N + 1)).continuous_uncurry.mul
              (hφ_cd.continuous.comp continuous_fst))
        refine (integrable_prod_mul_of_memLp hd hU_fin hf hg hcont hφ_supp fun p hp => ?_).congr
          (Eventually.of_forall fun p => by ring)
        rw [image_eq_zero_of_notMem_tsupport hp]; ring
      have hsplit : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          f p * fderiv ℝ (fun x => expPartialSum lam (N + 1) x p.2 * φ x) p.1 e * conj (g p.2)) =
          fun p =>
            f p * expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e * conj (g p.2) -
              (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
                (expPartialSum lam N p.1 p.2 * φ p.1) * conj (g p.2) := by
        ext p; rw [hprod_fd p]; ring
      rw [hsplit, integral_sub hI2 hI1, neg_sub] at hsep
      have hdiff : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
            ((expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2) * φ p.1) *
            conj (g p.2)) =
          fun p =>
            (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
              (expPartialSum lam N p.1 p.2 * φ p.1) * conj (g p.2) -
            (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
              (expPartialSum lam (N + 1) p.1 p.2 * φ p.1) * conj (g p.2) := by
        ext p; ring
      rw [hdiff, integral_sub hI1 hI3]
      linear_combination -hsep
    -- Bound `‖z(x, v)‖ ≤ M` on `tsupport φ × S^{d-1}`.
    obtain ⟨R, hR⟩ := hφ_supp.exists_bound_of_continuousOn continuousOn_id
    set M : ℝ := |lam| * max R 0
    have hM_nn : 0 ≤ M := by positivity
    have hz_le : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        p.1 ∈ tsupport φ →
        ‖-(Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))‖ ≤ M := by
      intro p hp
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hv1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
      have hinner_le : |⟪p.1, p.2.1⟫_ℝ| ≤ max R 0 := by
        calc |⟪p.1, p.2.1⟫_ℝ| ≤ ‖p.1‖ * ‖p.2.1‖ := abs_real_inner_le_norm p.1 p.2.1
          _ = ‖p.1‖ := by rw [hv1, mul_one]
          _ ≤ max R 0 := (hR p.1 hp).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hinner_le (abs_nonneg lam)
    have hP_le : ∀ (N : ℕ) (p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1),
        p.1 ∈ tsupport φ → ‖expPartialSum lam N p.1 p.2‖ ≤ Real.exp M := by
      intro N p hp
      calc ‖expPartialSum lam N p.1 p.2‖
          ≤ ∑ n ∈ Finset.range N,
              ‖((n.factorial : ℂ)⁻¹) * (-(Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) ^ n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, M ^ n / (n.factorial : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz_le p hp) n)
              (Nat.cast_nonneg _)
        _ ≤ Real.exp M := Real.sum_le_exp_of_nonneg hM_nn N
    have hP_tendsto : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        Tendsto (fun N => expPartialSum lam (N + 1) p.1 p.2) atTop (𝓝 (phase p)) := by
      intro p
      have hsum := NormedSpace.expSeries_div_hasSum_exp
        (-(Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))
      rw [← Complex.exp_eq_exp_ℂ] at hsum
      have ht := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun N => ?_
      simp only [Function.comp_apply, expPartialSum]
      refine Finset.sum_congr rfl fun n _ => by ring
    -- Apply DCT to the LHS as `N → ∞`.
    have hlhs_lim : Tendsto
        (fun N => ∫ p, f p * expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e * conj (g p.2) ∂μ)
        atTop
        (𝓝 (∫ p, h p * fderiv ℝ φ p.1 e * conj (g p.2) ∂μ)) := by
      have hbound_int : Integrable (fun p => Real.exp M * ‖f p * fderiv ℝ φ p.1 e * conj (g p.2)‖) μ := by
        have hint0 := integrable_prod_mul_of_memLp hd hU_fin hf hg (hφ_fd_cont.comp continuous_fst)
          hφ_supp fun p hp => by
            dsimp only [Function.comp_apply]
            have hzero : φ =ᶠ[𝓝 p.1] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hp
            rw [hzero.fderiv_eq, fderiv_const_apply]; rfl
        exact hint0.norm.const_mul (Real.exp M)
      refine tendsto_integral_of_dominated_convergence
        (fun p => Real.exp M * ‖f p * fderiv ℝ φ p.1 e * conj (g p.2)‖) ?_ hbound_int ?_ ?_
      · intro N
        have hcont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e) :=
          (isFinSep_expPartialSum lam (N + 1)).continuous_uncurry.mul
            (hφ_fd_cont.comp continuous_fst)
        exact ((hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable).mul
          (hg_conj.comp_snd μU).aestronglyMeasurable).congr
          (Eventually.of_forall fun p => by simp only [Pi.mul_apply]; ring)
      · intro N
        refine Eventually.of_forall fun p => ?_
        by_cases hp : p.1 ∈ tsupport φ
        · calc ‖f p * expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e * conj (g p.2)‖
              = ‖expPartialSum lam (N + 1) p.1 p.2‖ * ‖f p * fderiv ℝ φ p.1 e * conj (g p.2)‖ := by
                simp only [norm_mul]; ring
            _ ≤ Real.exp M * ‖f p * fderiv ℝ φ p.1 e * conj (g p.2)‖ :=
                mul_le_mul_of_nonneg_right (hP_le (N + 1) p hp) (norm_nonneg _)
        · have hzero : φ =ᶠ[𝓝 p.1] (fun _ => (0 : ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hp
          rw [hzero.fderiv_eq, fderiv_const_apply]
          simp
      · refine Eventually.of_forall fun p => ?_
        have h1 := ((hP_tendsto p).const_mul (f p)).mul_const (fderiv ℝ φ p.1 e)
          |>.mul_const (conj (g p.2))
        simpa [h, mul_assoc, mul_left_comm, mul_comm] using h1
    -- Apply DCT to the RHS as `N → ∞` (limit is `0`).
    have hrhs_lim : Tendsto
        (fun N => ∫ p, (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
          ((expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2) * φ p.1) *
          conj (g p.2) ∂μ)
        atTop (𝓝 0) := by
      have hbound_int : Integrable (fun p =>
          (2 * Real.exp M) * ‖(Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * φ p.1 * conj (g p.2)‖) μ := by
        have hv : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * φ p.1) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((PiLp.continuous_apply 2 _ a).comp (continuous_subtypeVal.comp continuous_snd)))).mul
            (hφ_cd.continuous.comp continuous_fst)
        have hint0 : Integrable
            (fun p => (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * φ p.1 * conj (g p.2)) μ :=
          (integrable_prod_mul_of_memLp hd hU_fin hf hg hv hφ_supp fun p hp => by
            rw [image_eq_zero_of_notMem_tsupport hp]; ring).congr
            (Eventually.of_forall fun p => by ring)
        exact hint0.norm.const_mul (2 * Real.exp M)
      have h0 : (0 : ℂ) = ∫ _p, (0 : ℂ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence _ ?_ hbound_int ?_ ?_
      · intro N
        have hv : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) *
              ((expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2) * φ p.1)) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((PiLp.continuous_apply 2 _ a).comp (continuous_subtypeVal.comp continuous_snd)))).mul
            (((isFinSep_expPartialSum lam N).continuous_uncurry.sub
              (isFinSep_expPartialSum lam (N + 1)).continuous_uncurry).mul
              (hφ_cd.continuous.comp continuous_fst))
        exact ((hf.aestronglyMeasurable.mul hv.aestronglyMeasurable).mul
          (hg_conj.comp_snd μU).aestronglyMeasurable).congr
          (Eventually.of_forall fun p => by simp only [Pi.mul_apply]; ring)
      · intro N
        refine Eventually.of_forall fun p => ?_
        by_cases hp : p.1 ∈ tsupport φ
        · have hsub_le : ‖expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2‖ ≤
              2 * Real.exp M := by
            calc ‖expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2‖
                ≤ ‖expPartialSum lam N p.1 p.2‖ + ‖expPartialSum lam (N + 1) p.1 p.2‖ :=
                  norm_sub_le _ _
              _ ≤ Real.exp M + Real.exp M := add_le_add (hP_le N p hp) (hP_le (N + 1) p hp)
              _ = 2 * Real.exp M := by ring
          calc ‖(Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) *
                ((expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2) * φ p.1) *
                conj (g p.2)‖
              = ‖expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2‖ *
                  ‖(Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * φ p.1 * conj (g p.2)‖ := by
                simp only [norm_mul]; ring
            _ ≤ (2 * Real.exp M) *
                  ‖(Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * φ p.1 * conj (g p.2)‖ :=
                mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hp]
          simp
      · refine Eventually.of_forall fun p => ?_
        have hP0 : Tendsto (fun N => expPartialSum lam N p.1 p.2) atTop (𝓝 (phase p)) := by
          have hsum := NormedSpace.expSeries_div_hasSum_exp
            (-(Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))
          rw [← Complex.exp_eq_exp_ℂ] at hsum
          refine hsum.tendsto_sum_nat.congr fun N => ?_
          simp only [expPartialSum]
          refine Finset.sum_congr rfl fun n _ => by ring
        have hdiff0 : Tendsto
            (fun N => expPartialSum lam N p.1 p.2 - expPartialSum lam (N + 1) p.1 p.2)
            atTop (𝓝 0) := by
          simpa using hP0.sub (hP_tendsto p)
        have h1 := ((hdiff0.mul_const (φ p.1)).const_mul
          (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p)).mul_const (conj (g p.2))
        simpa using h1
    have hlhs_eq_rhs : Tendsto
        (fun N => ∫ p, f p * expPartialSum lam (N + 1) p.1 p.2 * fderiv ℝ φ p.1 e * conj (g p.2) ∂μ)
        atTop (𝓝 0) := hrhs_lim.congr fun N => (hstep N).symm
    exact tendsto_nhds_unique hlhs_lim hlhs_eq_rhs
  -- Step 3: Define `c(v) = (vol U)⁻¹ ∫_U h(x, v) dx` and prove `c ∈ L²(S^{d-1}, σ)`.
  let c : Metric.sphere (0 : EuclideanVec d) 1 → ℂ :=
    fun v => ((volume U).toReal)⁻¹ • ∫ x in U, h (x, v)
  have hc_memLp : MemLp c 2 σ := by
    have hh_int : Integrable h μ := hh.integrable one_le_two
    have hmeas_int : AEStronglyMeasurable (fun v => ∫ x in U, h (x, v)) σ :=
      hh_int.integral_prod_right.aestronglyMeasurable
    have hc_meas : AEStronglyMeasurable c σ :=
      hmeas_int.const_smul (((volume U).toReal)⁻¹ : ℝ)
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hc_meas]
    simp only [ENNReal.toReal_ofNat]
    have hpt_ae : ∀ᵐ v ∂σ,
        ‖c v‖ₑ ^ (2 : ℝ) ≤
          (‖((volume U).toReal)⁻¹‖ₑ ^ (2 : ℝ) * volume U) * (∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ)) := by
      filter_upwards [hh.aestronglyMeasurable.prodMk_right] with v hmv
      have h1 : ‖c v‖ₑ ≤ ‖((volume U).toReal)⁻¹‖ₑ * ∫⁻ x in U, ‖h (x, v)‖ₑ := by
        simp only [c, eNorm_smul]
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
      have hcs : ∫⁻ x in U, ‖h (x, v)‖ₑ ≤
          (volume U) ^ (1 / 2 : ℝ) * (∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μU Real.HolderConjugate.two_two
          (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const (g := fun x => ‖h (x, v)‖ₑ) hmv.eNorm
        simpa [μU, Measure.restrict_apply_univ] using hH
      have h2 : ‖c v‖ₑ ≤ ‖((volume U).toReal)⁻¹‖ₑ *
          ((volume U) ^ (1 / 2 : ℝ) * (∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        h1.trans (by gcongr)
      calc ‖c v‖ₑ ^ (2 : ℝ)
          ≤ (‖((volume U).toReal)⁻¹‖ₑ *
              ((volume U) ^ (1 / 2 : ℝ) * (∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow h2 (by norm_num)
        _ = (‖((volume U).toReal)⁻¹‖ₑ ^ (2 : ℝ) * volume U) *
              ∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
            ring
    have hprod_fin : ∫⁻ p, ‖h p‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
      have hlt := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hh.aestronglyMeasurable).mp hh
      simpa using hlt
    have hbound : ∫⁻ v, ‖c v‖ₑ ^ (2 : ℝ) ∂σ ≤
        (‖((volume U).toReal)⁻¹‖ₑ ^ (2 : ℝ) * volume U) * ∫⁻ p, ‖h p‖ₑ ^ (2 : ℝ) ∂μ := by
      calc ∫⁻ v, ‖c v‖ₑ ^ (2 : ℝ) ∂σ
          ≤ ∫⁻ v, ((‖((volume U).toReal)⁻¹‖ₑ ^ (2 : ℝ) * volume U) *
              (∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ))) ∂σ := lintegral_mono_ae hpt_ae
        _ = (‖((volume U).toReal)⁻¹‖ₑ ^ (2 : ℝ) * volume U) *
              ∫⁻ v, (∫⁻ x in U, ‖h (x, v)‖ₑ ^ (2 : ℝ)) ∂σ :=
            lintegral_const_mul'' _ (hh.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
              |>.lintegral_prod_left')
        _ = (‖((volume U).toReal)⁻¹‖ₑ ^ (2 : ℝ) * volume U) *
              ∫⁻ p, ‖h p‖ₑ ^ (2 : ℝ) ∂μ := by
            congr 1
            exact (lintegral_prod_symm _ (hh.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))).symm
    refine lt_of_le_of_lt hbound ?_
    refine ENNReal.mul_lt_top ?_ hprod_fin
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)) hU_fin
  -- Step 4: For every `g ∈ L²(σ)`, `∀ᵐ x ∂μU, ∫ v, (h (x, v) - c v) * conj (g v) ∂σ = 0`.
  have horth : ∀ (g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) (hg : MemLp g 2 σ),
      ∀ᵐ x ∂μU, ∫ v, (h (x, v) - c v) * conj (g v) ∂σ = 0 := by
    intro g hg
    obtain ⟨hHg_int, hHg_grad⟩ := hHg_zero g hg
    obtain ⟨a_g, ha_g⟩ := ae_const_of_hasZeroDistGrad hU_open hU_conn
      hHg_int.locallyIntegrableOn hHg_grad
    have hg_conj : MemLp (fun v => conj (g v)) 2 σ := memLp_conj_two hg
    have hhg_int : Integrable (fun p => h p * conj (g p.2)) μ :=
      hh.integrable_mul (hg_conj.comp_snd μU)
    have ha_eq : a_g = ∫ v, c v * conj (g v) ∂σ := by
      have hint_eq : ∫ x in U, (∫ v, h (x, v) * conj (g v) ∂σ) = ∫ _x in U, a_g :=
        integral_congr_ae ha_g
      rw [setIntegral_const, Measure.real_def] at hint_eq
      rw [integral_integral_swap hhg_int] at hint_eq
      have hswap : ∫ v, (∫ x in U, h (x, v) * conj (g v)) ∂σ =
          (volume U).toReal • ∫ v, c v * conj (g v) ∂σ := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [integral_mul_const]
        simp only [c, Complex.real_smul, Complex.ofReal_inv]
        have hne : ((volume U).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU_toReal_pos.ne'
        field_simp [hne]
      rw [hswap] at hint_eq
      have hsmul : ((volume U).toReal : ℂ) * (∫ v, c v * conj (g v) ∂σ) =
          ((volume U).toReal : ℂ) * a_g := by
        simpa [Complex.real_smul] using hint_eq
      exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hU_toReal_pos.ne') hsmul).symm
    have hcg_int : Integrable (fun v => c v * conj (g v)) σ := hc_memLp.integrable_mul hg_conj
    filter_upwards [ha_g, hhg_int.prod_right_ae] with x hx hxv_int
    have hsub_eq : (fun v => (h (x, v) - c v) * conj (g v)) =
        fun v => h (x, v) * conj (g v) - c v * conj (g v) := by
      ext v; ring
    rw [hsub_eq, integral_sub hxv_int hcg_int, hx, ha_eq, sub_self]
  -- Step 5: Use separability of `L²(S^{d-1}, σ)` to deduce `h (x, ·) =ᵐ[σ] c` for a.e. `x ∈ U`,
  -- then Tonelli to get `h =ᵐ[μ] c ∘ snd`, then multiply by `exp(i λ ⟪x, v⟫)`.
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 σ) := inferInstance
  obtain ⟨gSeq, hgSeq_dense⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 σ)
  let diff : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun p => h p - c p.2
  have hdiff_memLp : MemLp diff 2 μ := hh.sub (hc_memLp.comp_snd μU)
  have hdiff_ae_memLp : ∀ᵐ x ∂μU, MemLp (fun v => diff (x, v)) 2 σ := by
    have hmeas_ae : ∀ᵐ x ∂μU, AEStronglyMeasurable (fun v => diff (x, v)) σ :=
      hdiff_memLp.aestronglyMeasurable.prodMk_left
    have hfin_ae : ∀ᵐ x ∂μU, ∫⁻ v, ‖diff (x, v)‖ₑ ^ (2 : ℝ) ∂σ < ⊤ := by
      have hlt : ∫⁻ x, ∫⁻ v, ‖diff (x, v)‖ₑ ^ (2 : ℝ) ∂σ ∂μU < ⊤ := by
        rw [← lintegral_prod _ (hdiff_memLp.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
        have hlt' := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
          hdiff_memLp.aestronglyMeasurable).mp hdiff_memLp
        simpa using hlt'
      exact ae_lt_top' (hdiff_memLp.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)
        |>.lintegral_prod_right') hlt.ne
    filter_upwards [hmeas_ae, hfin_ae] with x hmx hfx
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmx]
    simpa using hfx
  have horth_all : ∀ᵐ x ∂μU, ∀ n : ℕ,
      ∫ v, diff (x, v) * conj ((gSeq n : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v) ∂σ = 0 :=
    ae_all_iff.mpr fun n => horth (gSeq n) (Lp.memLp (gSeq n))
  have hae_x_zero : ∀ᵐ x ∂μU, ∀ᵐ v ∂σ, diff (x, v) = 0 := by
    filter_upwards [hdiff_ae_memLp, horth_all] with x hx_memLp hx_orth
    set dLp : Lp ℂ 2 σ := hx_memLp.toLp (fun v => diff (x, v))
    have hd_ae : (dLp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[σ] fun v => diff (x, v) :=
      hx_memLp.coeFn_toLp
    have hinner_zero : ∀ n : ℕ, ⟪gSeq n, dLp⟫_ℂ = 0 := by
      intro n
      rw [L2.inner_def]
      have hae_eq : (fun v => ⟪(gSeq n : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v,
          (dLp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v⟫_ℂ) =ᵐ[σ]
          fun v => diff (x, v) * conj ((gSeq n : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v) := by
        filter_upwards [hd_ae] with v hv
        simp only [RCLike.inner_apply, hv]
      rw [integral_congr_ae hae_eq, hx_orth n]
    have hinner_all : ∀ y : Lp ℂ 2 σ, ⟪y, dLp⟫_ℂ = 0 := by
      have hcont : Continuous (fun y : Lp ℂ 2 σ => ⟪y, dLp⟫_ℂ) :=
        continuous_id.inner continuous_const
      intro y
      exact congrFun (hgSeq_dense.equalizer hcont continuous_const (funext hinner_zero)) y
    have hdLp_zero : dLp = 0 := inner_self_eq_zero.mp (hinner_all dLp)
    filter_upwards [hd_ae, Lp.coeFn_zero ℂ 2 σ] with v hv1 hv2
    rw [← hv1, hdLp_zero]
    exact hv2
  have hdiff_zero_ae : ∀ᵐ p ∂μ, diff p = 0 := by
    have hlint : ∫⁻ p, ‖diff p‖ₑ ∂μ = 0 := by
      rw [lintegral_prod _ hdiff_memLp.aestronglyMeasurable.eNorm]
      refine (lintegral_eq_zero_iff'
        hdiff_memLp.aestronglyMeasurable.eNorm.lintegral_prod_right').mpr ?_
      filter_upwards [hae_x_zero] with x hx
      have h0 : (fun v => ‖diff (x, v)‖ₑ) =ᵐ[σ] fun _ => (0 : ℝ≥0∞) := by
        filter_upwards [hx] with v hv; simp [hv]
      rw [lintegral_congr_ae h0, lintegral_zero]; rfl
    have hae := (lintegral_eq_zero_iff' hdiff_memLp.aestronglyMeasurable.eNorm).mp hlint
    filter_upwards [hae] with p hp
    exact eNorm_eq_zero.mp hp
  refine ⟨c, hc_memLp, ?_⟩
  filter_upwards [hdiff_zero_ae] with p hp
  have hh_eq : h p = c p.2 := sub_eq_zero.mp hp
  have hcancel : Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)) * h p = f p := by
    simp only [h, phase, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [← hcancel, hh_eq, mul_comm]

/-! ### Part 3: Converse direction (local plane wave → `HasDistGradPlaneWave`) -/

/-- For any `C¹` compactly supported function `ψ : ℝ^d → ℂ` and any coordinate `a : Fin d`,
    `∫ x : ℝ^d, ∂_a ψ(x) = 0`. -/
private lemma integral_fderiv_single_eq_zero {ψ : EuclideanVec d → ℂ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) (a : Fin d) :
    ∫ x : EuclideanVec d, fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ)) = 0 := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ n =>
    obtain ⟨R₀, hR₀⟩ := hψ_supp.isBounded.subset_ball 0
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htsupp_sub : tsupport ψ ⊆ Metric.ball 0 R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
    let e_toLp := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    let e_split := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) a).symm
    let e_all := e_split.trans e_toLp
    have hmp1 : MeasurePreserving e_toLp volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
    have hmp2 : MeasurePreserving e_split (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) a).symm
    have hmp : MeasurePreserving e_all (volume.prod volume) volume := hmp1.comp hmp2
    rw [← hmp.integral_comp' (g := fun x => fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ)))]
    have hfd_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ))) :=
      (hψ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hfd_int : Integrable (fun x => fderiv ℝ ψ x (EuclideanSpace.single a (1 : ℝ))) volume :=
      hfd_cont.integrable_of_hasCompactSupport
        ((hψ_supp.fderiv ℝ).comp_left
          (g := fun A : EuclideanVec (n + 1) →L[ℝ] ℂ => A (EuclideanSpace.single a (1 : ℝ)))
          (by simp))
    have hcomp_int : Integrable
        (fun p : ℝ × (Fin n → ℝ) =>
          fderiv ℝ ψ (e_all p) (EuclideanSpace.single a (1 : ℝ)))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb e_all.measurableEmbedding).mpr hfd_int
    rw [integral_prod_symm _ hcomp_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    let γ : ℝ → EuclideanVec (n + 1) := fun t => e_all (t, y)
    have hγ_line : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single a (1 : ℝ) := by
      intro t
      ext j
      change a.insertNth (α := fun _ => ℝ) t y j =
        a.insertNth (α := fun _ => ℝ) 0 y j + t * EuclideanSpace.single a (1 : ℝ) j
      by_cases hj : j = a
      · subst hj
        simp [Fin.insertNth_apply_same, EuclideanSpace.single]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.insertNth_apply_succAbove, EuclideanSpace.single, hj]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single a (1 : ℝ)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => γ 0 + s • EuclideanSpace.single a (1 : ℝ))
          (EuclideanSpace.single a (1 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add (γ 0)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_line)
    have hcomp_deriv : ∀ t : ℝ,
        HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (EuclideanSpace.single a (1 : ℝ))) t := by
      intro t
      exact ((hψ_cd.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    have hout : ∀ t : ℝ, R ≤ |t| → γ t ∉ tsupport ψ := by
      intro t ht hmem
      have hlt : ‖γ t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using htsupp_sub hmem
      have hcoord : |t| ≤ ‖γ t‖ := by
        have h1 := PiLp.norm_apply_le (γ t) a
        have h2 : (γ t) a = t := by change a.insertNth (α := fun _ => ℝ) t y a = t; simp
        simpa [h2, Real.norm_eq_abs] using h1
      linarith
    have hfd_vanish : ∀ t : ℝ, t ∉ Set.Ioc (-R) R →
        fderiv ℝ ψ (γ t) (EuclideanSpace.single a (1 : ℝ)) = 0 := by
      intro t ht
      have hge : R ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h.le
      have hzero : ψ =ᶠ[𝓝 (γ t)] (fun _ => (0 : ℂ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (hout t hge)
      rw [hzero.fderiv_eq, fderiv_const_apply]; rfl
    have hint_eq : ∫ t : ℝ, fderiv ℝ ψ (γ t) (EuclideanSpace.single a (1 : ℝ)) =
        ∫ t in (-R)..R, fderiv ℝ ψ (γ t) (EuclideanSpace.single a (1 : ℝ)) := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc (-R) R
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht, hfd_vanish t ht]
    dsimp only
    rw [hint_eq]
    have hcont_t : Continuous (fun t => fderiv ℝ ψ (γ t) (EuclideanSpace.single a (1 : ℝ))) :=
      hfd_cont.comp (by
        have : γ = fun t => γ 0 + t • EuclideanSpace.single a (1 : ℝ) := funext hγ_line
        rw [this]
        exact continuous_const.add (continuous_id.smul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp_deriv t)
      (hcont_t.intervalIntegrable (-R) R)]
    have hR1 : ψ (γ R) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout R (by rw [abs_of_pos hR_pos]))
    have hR2 : ψ (γ (-R)) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout (-R) (by rw [abs_neg, abs_of_pos hR_pos]))
    rw [hR1, hR2, sub_self]; rfl

/-- **Converse direction:** any local plane wave `f(x, v) = c(v) exp(i λ ⟪x, v⟫)` with
    `c ∈ L²(S^{d-1}, σ)` satisfies `HasDistGradPlaneWave U lam f`. -/
theorem hasDistGradPlaneWave_of_plane_wave (hd : 1 ≤ d)
    {U : Set (EuclideanVec d)} (hU_open : IsOpen U)
    {lam : ℝ} {c : Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hc : MemLp c 2 (sphereProbMeasure d))
    {f : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ}
    (hf_eq : ∀ᵐ p ∂((volume.restrict U).prod (sphereProbMeasure d)),
      f p = c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) :
    HasDistGradPlaneWave U lam f := by
  have : IsProbabilityMeasure (sphereProbMeasure d) :=
    isProbabilityMeasure_sphereProbMeasure_of_le hd
  set μU : Measure (EuclideanVec d) := volume.restrict U
  set σ : Measure (Metric.sphere (0 : EuclideanVec d) 1) := sphereProbMeasure d
  set μ : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := μU.prod σ
  intro φ hφ_cd hφ_supp hφ_sub g hg a
  set e : EuclideanVec d := EuclideanSpace.single a (1 : ℝ)
  have hlhs_ae : (fun p => f p * fderiv ℝ φ p.1 e * conj (g p.2)) =ᵐ[μ]
      fun p => (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) *
        fderiv ℝ φ p.1 e * conj (g p.2) := by
    filter_upwards [hf_eq] with p hp; rw [hp]
  have hrhs_ae : (fun p => (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) * f p) * φ p.1 * conj (g p.2)) =ᵐ[μ]
      fun p => (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) *
        (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))) * φ p.1 * conj (g p.2) := by
    filter_upwards [hf_eq] with p hp; rw [hp]
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]
  have hg_conj : MemLp (fun v => conj (g v)) 2 σ := memLp_conj_two hg
  have hcg_int : Integrable (fun v => c v * conj (g v)) σ := hc.integrable_mul hg_conj
  have hφ_fd_cont : Continuous (fun x => fderiv ℝ φ x e) :=
    ((contDiff_one_of_top hφ_cd).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ_int : Integrable φ μU :=
    (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_supp).integrableOn
  have hφ_fd_int : Integrable (fun x => fderiv ℝ φ x e) μU :=
    (hφ_fd_cont.integrable_of_hasCompactSupport
      ((hφ_supp.fderiv ℝ).comp_left
        (g := fun A : EuclideanVec d →L[ℝ] ℂ => A e) (by simp))).integrableOn
  have hexp_cont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))))
  have hexp_norm : ∀ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
      ‖Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))‖ = 1 := fun p => by
    have h := norm_exp_I_mul_real (lam * ⟪p.1, p.2.1⟫_ℝ)
    simpa [Complex.ofReal_mul, mul_assoc] using h
  have hI_lhs : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) *
        fderiv ℝ φ p.1 e * conj (g p.2)) μ := by
    have hdom : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        ‖fderiv ℝ φ p.1 e‖ * ‖c p.2 * conj (g p.2)‖) μ :=
      hφ_fd_int.norm.mul_prod hcg_int.norm
    have hmeas : AEStronglyMeasurable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) *
          fderiv ℝ φ p.1 e * conj (g p.2)) μ :=
      ((hc.aestronglyMeasurable.comp_snd.mul hexp_cont.aestronglyMeasurable).mul
        hφ_fd_cont.aestronglyMeasurable.comp_fst).mul hg_conj.aestronglyMeasurable.comp_snd
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp_norm p]
    ring_nf; exact le_rfl
  have hI_rhs : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) *
        (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))) *
        φ p.1 * conj (g p.2)) μ := by
    have hdom : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        |lam| * (‖φ p.1‖ * ‖c p.2 * conj (g p.2)‖)) μ :=
      (hφ_int.norm.mul_prod hcg_int.norm).const_mul |lam|
    have hv_cont : Continuous (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (p.2.1 a : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ a).comp
        (continuous_subtypeVal.comp continuous_snd))
    have hmeas : AEStronglyMeasurable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) *
          (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))) *
          φ p.1 * conj (g p.2)) μ :=
      (((continuous_const.aestronglyMeasurable.mul hv_cont.aestronglyMeasurable).mul
        (hc.aestronglyMeasurable.comp_snd.mul hexp_cont.aestronglyMeasurable)).mul
        hφ_cd.continuous.aestronglyMeasurable.comp_fst).mul hg_conj.aestronglyMeasurable.comp_snd
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    have hv_le : ‖(p.2.1 a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |p.2.1 a| ≤ ‖p.2.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.2.1 a
        _ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm p,
      mul_one]
    calc |lam| * |p.2.1 a| * ‖c p.2‖ * ‖φ p.1‖ * ‖conj (g p.2)‖
        = |p.2.1 a| * (|lam| * (‖φ p.1‖ * (‖c p.2‖ * ‖conj (g p.2)‖))) := by ring
      _ ≤ 1 * (|lam| * (‖φ p.1‖ * (‖c p.2‖ * ‖conj (g p.2)‖))) := by
          gcongr
          simpa [Complex.norm_real, Real.norm_eq_abs] using hv_le
      _ = |lam| * (‖φ p.1‖ * (‖c p.2‖ * ‖conj (g p.2)‖)) := one_mul _
  suffices hsum : ∫ p,
      ((c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) *
          fderiv ℝ φ p.1 e * conj (g p.2) +
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) *
          (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))) *
          φ p.1 * conj (g p.2)) ∂μ = 0 by
    rw [integral_add hI_lhs hI_rhs] at hsum
    linear_combination -hsum
  have hI_sum : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ))) *
          fderiv ℝ φ p.1 e * conj (g p.2) +
        (Complex.I * (lam : ℂ) * (p.2.1 a : ℂ) *
          (c p.2 * Complex.exp (Complex.I * (lam : ℂ) * (⟪p.1, p.2.1⟫_ℝ : ℂ)))) *
          φ p.1 * conj (g p.2)) μ := hI_lhs.add hI_rhs
  rw [integral_prod_symm _ hI_sum]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  let ψ : EuclideanVec d → ℂ := fun x =>
    Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) * φ x
  have hψ_cd : ContDiff ℝ 1 ψ := by
    have hexp_cd : ContDiff ℝ 1 (fun x : EuclideanVec d =>
        Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) := by
      have hlin : ContDiff ℝ 1 (fun x : EuclideanVec d =>
          Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) := by
        have h1 : ContDiff ℝ 1 (fun x : EuclideanVec d => (⟪x, v.1⟫_ℝ : ℂ)) := by
          have : (fun x : EuclideanVec d => (⟪x, v.1⟫_ℝ : ℂ)) =
              fun x => Complex.ofRealCLM (innerSL ℝ v.1 x) := by
            ext x; simp [innerSL_apply_apply, real_inner_comm]
          rw [this]
          exact Complex.ofRealCLM.contDiff.comp (innerSL ℝ v.1).contDiff
        exact contDiff_const.mul h1
      exact Complex.contDiff_exp.comp hlin
    exact hexp_cd.mul (contDiff_one_of_top hφ_cd)
  have hψ_supp : HasCompactSupport ψ := hφ_supp.mul_left
  have hψ_sub : tsupport ψ ⊆ U := (tsupport_mul_subset_right (g := φ)).trans hφ_sub
  have hψ_fd : ∀ x : EuclideanVec d,
      fderiv ℝ ψ x e =
        Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) * fderiv ℝ φ x e +
          Complex.I * (lam : ℂ) * (v.1 a : ℂ) *
            Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) * φ x := by
    intro x
    let L_v : EuclideanVec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ v.1)
    have hL_v_apply : ∀ y : EuclideanVec d, L_v y = (⟪y, v.1⟫_ℝ : ℂ) := by
      intro y; simp [L_v, innerSL_apply_apply, real_inner_comm]
    have hL_v_e : L_v e = (v.1 a : ℂ) := by
      rw [hL_v_apply, EuclideanSpace.inner_single_left]; simp
    have hexp_fd : HasFDerivAt
        (fun y => Complex.exp (Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ)))
        (Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) •
          ((Complex.I * (lam : ℂ)) • L_v)) x := by
      have heq : (fun y => Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ)) =
          fun y => (Complex.I * (lam : ℂ)) * L_v y := by ext y; rw [hL_v_apply]
      have harg : HasFDerivAt (fun y => Complex.I * (lam : ℂ) * (⟪y, v.1⟫_ℝ : ℂ))
          ((Complex.I * (lam : ℂ)) • L_v) x := by
        rw [heq]; exact L_v.hasFDerivAt.const_mul _
      exact harg.cexp
    have hφ_fd : HasFDerivAt φ (fderiv ℝ φ x) x :=
      (hφ_cd.differentiable (by simp) x).hasFDerivAt
    rw [(hexp_fd.fun_mul hφ_fd).fderiv]
    change Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) * fderiv ℝ φ x e +
        φ x * (Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)) *
          ((Complex.I * (lam : ℂ)) * L_v e)) = _
    rw [hL_v_e]
    ring
  have hfactor : (fun x : EuclideanVec d =>
      (c v * Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ))) *
          fderiv ℝ φ x e * conj (g v) +
        (Complex.I * (lam : ℂ) * (v.1 a : ℂ) *
          (c v * Complex.exp (Complex.I * (lam : ℂ) * (⟪x, v.1⟫_ℝ : ℂ)))) *
          φ x * conj (g v)) =
      fun x => (c v * conj (g v)) * fderiv ℝ ψ x e := by
    ext x; rw [hψ_fd x]; ring
  dsimp only
  rw [hfactor, integral_const_mul]
  have hU_eq : ∫ x in U, fderiv ℝ ψ x e = ∫ x, fderiv ℝ ψ x e := by
    rw [← integral_indicator hU_open.measurableSet]
    congr 1; ext x
    by_cases hx : x ∈ U
    · simp [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]
      have hzero : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hψ_sub h))
      rw [hzero.fderiv_eq, fderiv_const_apply]; rfl
  rw [hU_eq, integral_fderiv_single_eq_zero hψ_cd hψ_supp a, mul_zero]; rfl

end LocalPlaneWave

end PolyhedralBilliards

end
