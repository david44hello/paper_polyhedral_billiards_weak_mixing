-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.GlobalBallTriv
public import PolyhedralBilliards.WeakGradHarmonic

/-!
# Radial Spatial Mollifier Core (§2.3): Scaled Kernel, Disintegration, and Local Convolution

Provides the geometric and analytic core for Lemma 2.5:
1. Rescaled radial bump `scaledBump d ε`, explicit radial norm formulas `stdRadialBumpRad` and
   `stdRadialBumpGradRad`, and exact `L¹` integrals `∫ scaledBump d ε = 1` and
   `∫ ‖fderiv ℝ (scaledBump d ε)‖ = mollCrho d * ε⁻¹`.
2. General parametric smoothness & differentiation under the integral sign on Euclidean balls
   (`hasFDerivAt_integral_ball_kernel`, `contDiff_integral_ball_kernel`).
3. Disintegration of the Liouville measure `ν` into `(Vol M)⁻¹ • M.core.vol × σ`
   (`lintegral_nu_eq_vol_fiber`) and measure preservation of `ballIso` on `M.core.vol`
   (`lintegral_vol_ballIso`, `lintegral_ballTriv`).
4. Safe domains `mollD ε = {r > (K - 2) ε}`, `mollA ε = {r ≥ L ε}`, global `4ε`-balls `ballAtD`,
   raw mollifier `rawMollify`, raw gradient `rawMollifyGrad`, their exact Euclidean convolution
   formulas on every global Euclidean `4ε`-ball, and joint measurability.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter

/-! ### Part 1: Scaled Radial Bump & Explicit Radial Formulas -/

section ScaledRadialBump

variable (d : ℕ)

/-- Underlying 1D smooth bump `b₁` on `ℝ` (`≡ 1` on `[-1/4, 1/4]`, supported in `(-3/4, 3/4)`). -/
noncomputable def radBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

lemma rawRadialBump_eq_radBump1D (x : EuclideanVec d) :
    rawRadialBump d x = radBump1D (‖x‖ ^ 2) := rfl

/-- Normalization constant `Z_d = ∫ rawRadialBump d > 0`. -/
noncomputable def stdRadialBumpNorm : ℝ :=
  ∫ y : EuclideanVec d, rawRadialBump d y

lemma stdRadialBumpNorm_pos : 0 < stdRadialBumpNorm d :=
  integral_rawRadialBump_pos d

/-- Radial profile `r ↦ Z_d⁻¹ * b₁(r²)` so `stdRadialBump d x = stdRadialBumpRad d ‖x‖`. -/
noncomputable def stdRadialBumpRad (r : ℝ) : ℝ :=
  (stdRadialBumpNorm d)⁻¹ * radBump1D (r ^ 2)

/-- Radial profile of `‖fderiv ℝ (stdRadialBump d) x‖`:
    `r ↦ Z_d⁻¹ * |deriv b₁ (r²)| * (2 * |r|)`. -/
noncomputable def stdRadialBumpGradRad (r : ℝ) : ℝ :=
  (stdRadialBumpNorm d)⁻¹ * |deriv radBump1D (r ^ 2)| * (2 * |r|)

lemma stdRadialBump_eq_rad (x : EuclideanVec d) :
    stdRadialBump d x = stdRadialBumpRad d ‖x‖ := rfl

lemma continuous_stdRadialBumpRad : Continuous (stdRadialBumpRad d) :=
  continuous_const.mul (radBump1D.continuous.comp (continuous_pow 2))

lemma continuous_stdRadialBumpGradRad : Continuous (stdRadialBumpGradRad d) := by
  have hd : Continuous (deriv radBump1D) :=
    (radBump1D.contDiff.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) (radBump1D : ℝ → ℝ)).continuous_deriv (by norm_num)
  exact (continuous_const.mul ((hd.comp (continuous_pow 2)).abs)).mul (continuous_const.mul continuous_abs)

lemma stdRadialBumpRad_nonneg (r : ℝ) : 0 ≤ stdRadialBumpRad d r :=
  mul_nonneg (inv_nonneg.mpr (stdRadialBumpNorm_pos d).le) radBump1D.nonneg

lemma stdRadialBumpGradRad_nonneg (r : ℝ) : 0 ≤ stdRadialBumpGradRad d r := by
  unfold stdRadialBumpGradRad
  have h1 : 0 ≤ (stdRadialBumpNorm d)⁻¹ := inv_nonneg.mpr (stdRadialBumpNorm_pos d).le
  positivity

lemma stdRadialBumpRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ |r|) :
    stdRadialBumpRad d r = 0 := by
  unfold stdRadialBumpRad
  have hdist : (3 / 4 : ℝ) ≤ dist (r ^ 2) (0 : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg r)]
    have hsq : 1 ≤ r ^ 2 := by nlinarith [sq_abs r]
    linarith
  rw [radBump1D.zero_of_le_dist hdist, mul_zero]

lemma stdRadialBumpGradRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ |r|) :
    stdRadialBumpGradRad d r = 0 := by
  unfold stdRadialBumpGradRad
  have hsq : 1 ≤ r ^ 2 := by nlinarith [sq_abs r]
  have hlt : (3 / 4 : ℝ) < r ^ 2 := by linarith
  have hev : (radBump1D : ℝ → ℝ) =ᶠ[𝓝 (r ^ 2)] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hlt] with t ht
    have ht_pos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) ht
    have hd : (3 / 4 : ℝ) ≤ dist t 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact le_of_lt ht
    exact radBump1D.zero_of_le_dist hd
  rw [hev.deriv_eq, deriv_const, abs_zero, mul_zero, zero_mul]

lemma fderiv_stdRadialBump_eq (x : EuclideanVec d) :
    fderiv ℝ (stdRadialBump d) x =
      ((stdRadialBumpNorm d)⁻¹ * deriv radBump1D (‖x‖ ^ 2) * 2) • innerSL ℝ x := by
  have hsq : HasFDerivAt (fun y : EuclideanVec d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : (fun y : EuclideanVec d => ⟪id y, id y⟫_ℝ) = fun y => ‖y‖ ^ 2 :=
      funext fun y => real_inner_self_eq_norm_sq y
    rw [heq] at h1
    convert h1 using 1
    ext v; simp [two_smul, real_inner_comm]
  have hb_cd : ContDiff ℝ (1 : ℕ∞) (radBump1D : ℝ → ℝ) := radBump1D.contDiff
  have hb : HasDerivAt (radBump1D : ℝ → ℝ) (deriv (radBump1D : ℝ → ℝ) (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    (hb_cd.differentiable (by norm_num) _).hasDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanVec d => (radBump1D : ℝ → ℝ) (‖y‖ ^ 2))
      (deriv (radBump1D : ℝ → ℝ) (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun y : EuclideanVec d => ‖y‖ ^ 2) (h₂ := (radBump1D : ℝ → ℝ)) x hb hsq
  have hsm := hcomp.const_mul (stdRadialBumpNorm d)⁻¹
  have hfun : stdRadialBump d = fun y => (stdRadialBumpNorm d)⁻¹ * (radBump1D : ℝ → ℝ) (‖y‖ ^ 2) := rfl
  rw [hfun, hsm.fderiv]
  ext v
  change (stdRadialBumpNorm d)⁻¹ * (deriv radBump1D (‖x‖ ^ 2) * (2 * ⟪x, v⟫_ℝ)) =
    ((stdRadialBumpNorm d)⁻¹ * deriv radBump1D (‖x‖ ^ 2) * 2) * ⟪x, v⟫_ℝ
  ring

lemma norm_fderiv_stdRadialBump_eq_rad (x : EuclideanVec d) :
    ‖fderiv ℝ (stdRadialBump d) x‖ = stdRadialBumpGradRad d ‖x‖ := by
  rw [fderiv_stdRadialBump_eq d x, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
  unfold stdRadialBumpGradRad
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (stdRadialBumpNorm_pos d)),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (norm_nonneg x)]
  ring

/-- `L¹` norm of `∇ ρ` for the standard radial bump `ρ = stdRadialBump d`. -/
noncomputable def mollCrho : ℝ :=
  ∫ z : EuclideanVec d, ‖fderiv ℝ (stdRadialBump d) z‖

lemma mollCrho_nonneg : 0 ≤ mollCrho d :=
  integral_nonneg fun _ => norm_nonneg _

lemma hasCompactSupport_stdRadialBump : HasCompactSupport (stdRadialBump d) :=
  (hasCompactSupport_rawRadialBump d).mul_left

lemma integrable_norm_fderiv_stdRadialBump :
    Integrable (fun z : EuclideanVec d => ‖fderiv ℝ (stdRadialBump d) z‖) volume := by
  have hcont : Continuous (fun z : EuclideanVec d => ‖fderiv ℝ (stdRadialBump d) z‖) :=
    ((contDiff_stdRadialBump d).of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero |>.norm
  have hsupp : HasCompactSupport (fun z : EuclideanVec d => ‖fderiv ℝ (stdRadialBump d) z‖) :=
    ((hasCompactSupport_stdRadialBump d).fderiv ℝ).norm
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Rescaled radial mollifier kernel `ρ_ε(x) = ε^{-d} ρ(x / ε)` (`ε > 0`). -/
noncomputable def scaledBump (ε : ℝ) (x : EuclideanVec d) : ℝ :=
  ε ^ (-(d : ℤ)) * stdRadialBump d (ε⁻¹ • x)

lemma scaledBump_eq_rad {ε : ℝ} (hε : 0 < ε) (x : EuclideanVec d) :
    scaledBump d ε x = ε ^ (-(d : ℤ)) * stdRadialBumpRad d (‖x‖ / ε) := by
  unfold scaledBump
  rw [stdRadialBump_eq_rad, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_eq_div]

lemma contDiff_scaledBump (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledBump d ε) :=
  contDiff_const.mul ((contDiff_stdRadialBump d).comp
    ((contDiff_const (c := ε⁻¹)).smul contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanVec d => ε⁻¹ • x)))

lemma scaledBump_nonneg {ε : ℝ} (hε : 0 < ε) (x : EuclideanVec d) : 0 ≤ scaledBump d ε x :=
  mul_nonneg (zpow_nonneg hε.le _) (stdRadialBump_nonneg d _)

lemma scaledBump_orth (ε : ℝ) (R : OrthGroup (EuclideanVec d)) (x : EuclideanVec d) :
    scaledBump d ε (orthApply R x) = scaledBump d ε x := by
  unfold scaledBump
  rw [← orthApply_smul, stdRadialBump_orth]

lemma scaledBump_neg (ε : ℝ) (x : EuclideanVec d) :
    scaledBump d ε (-x) = scaledBump d ε x := by
  unfold scaledBump
  rw [smul_neg, stdRadialBump_neg]

lemma scaledBump_support {ε : ℝ} (hε : 0 < ε) :
    Function.support (scaledBump d ε) ⊆ Metric.ball (0 : EuclideanVec d) ε := by
  intro x hx
  rw [Function.mem_support] at hx
  have h1 : ε⁻¹ • x ∈ Function.support (stdRadialBump d) := by
    rw [Function.mem_support]
    intro h0; exact hx (by simp [scaledBump, h0])
  have h2 := stdRadialBump_support d h1
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le] at h2
  rw [Metric.mem_ball, dist_zero_right]
  have h3 := mul_lt_mul_of_pos_left h2 hε
  rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at h3

lemma scaledBump_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {x : EuclideanVec d} (hx : ε ≤ ‖x‖) :
    scaledBump d ε x = 0 := by
  by_contra hne
  have hm := scaledBump_support d hε (Function.mem_support.mpr hne)
  rw [Metric.mem_ball, dist_zero_right] at hm
  linarith

lemma hasCompactSupport_scaledBump {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (scaledBump d ε) :=
  (isCompact_closedBall (0 : EuclideanVec d) ε).of_isClosed_subset isClosed_closure
    (closure_minimal ((scaledBump_support d hε).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)

/-- Change of variables `∫ x, f (c • x) = |c|^{-d} ∫ y, f y` on `EuclideanVec d`. -/
lemma integral_comp_smul_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (f : EuclideanVec d → E) :
    ∫ x : EuclideanVec d, f (c • x) = (c ^ (-(d : ℤ))) • ∫ y : EuclideanVec d, f y := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanVec d))) f c
  have hfin : Module.finrank ℝ (EuclideanVec d) = d := finrank_euclideanSpace_fin
  rw [h1, hfin, abs_of_pos (inv_pos.mpr (pow_pos hc d)), zpow_neg, zpow_natCast]

lemma integral_scaledBump {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanVec d, scaledBump d ε x = 1 := by
  unfold scaledBump
  rw [integral_const_mul, integral_comp_smul_euclidean d (inv_pos.mpr hε) (stdRadialBump d), smul_eq_mul,
    integral_stdRadialBump, mul_one, inv_zpow, zpow_neg, inv_inv,
    inv_mul_cancel₀ (zpow_ne_zero _ hε.ne')]

lemma fderiv_scaledBump {ε : ℝ} (hε : 0 < ε) (x v : EuclideanVec d) :
    fderiv ℝ (scaledBump d ε) x v =
      ε ^ (-(d : ℤ) - 1) * fderiv ℝ (stdRadialBump d) (ε⁻¹ • x) v := by
  have h1 : HasFDerivAt (fun y : EuclideanVec d => ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanVec d)) x :=
    (hasFDerivAt_id x).const_smul ε⁻¹
  have h2 : HasFDerivAt (stdRadialBump d) (fderiv ℝ (stdRadialBump d) (ε⁻¹ • x)) (ε⁻¹ • x) :=
    ((contDiff_stdRadialBump d).differentiable (WithTop.coe_ne_zero.mpr (by simp)) _).hasFDerivAt
  have h3 := (h2.comp x h1).const_mul (ε ^ (-(d : ℤ)))
  have h4 : fderiv ℝ (scaledBump d ε) x =
      ε ^ (-(d : ℤ)) • ((fderiv ℝ (stdRadialBump d) (ε⁻¹ • x)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanVec d))) :=
    h3.fderiv
  rw [h4]
  change ε ^ (-(d : ℤ)) * fderiv ℝ (stdRadialBump d) (ε⁻¹ • x) (ε⁻¹ • v) = _
  rw [map_smul, smul_eq_mul, sub_eq_add_neg, zpow_add₀ hε.ne', zpow_neg_one]; ring

lemma norm_fderiv_scaledBump_eq_rad {ε : ℝ} (hε : 0 < ε) (x : EuclideanVec d) :
    ‖fderiv ℝ (scaledBump d ε) x‖ = ε ^ (-(d : ℤ) - 1) * stdRadialBumpGradRad d (‖x‖ / ε) := by
  have hclm : fderiv ℝ (scaledBump d ε) x =
      (ε ^ (-(d : ℤ) - 1)) • fderiv ℝ (stdRadialBump d) (ε⁻¹ • x) := by
    ext v; rw [fderiv_scaledBump d hε x v]; simp [smul_eq_mul]
  rw [hclm, norm_smul, Real.norm_of_nonneg (zpow_nonneg hε.le _), norm_fderiv_stdRadialBump_eq_rad,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_eq_div]

lemma integral_norm_fderiv_scaledBump {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanVec d, ‖fderiv ℝ (scaledBump d ε) x‖ = mollCrho d * ε⁻¹ := by
  have hpt : (fun x : EuclideanVec d => ‖fderiv ℝ (scaledBump d ε) x‖) =
      fun x => ε ^ (-(d : ℤ) - 1) * ‖fderiv ℝ (stdRadialBump d) (ε⁻¹ • x)‖ := by
    ext x
    rw [norm_fderiv_scaledBump_eq_rad d hε x, norm_fderiv_stdRadialBump_eq_rad,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_eq_div]
  rw [hpt, integral_const_mul,
    integral_comp_smul_euclidean d (inv_pos.mpr hε) (fun y => ‖fderiv ℝ (stdRadialBump d) y‖), smul_eq_mul]
  unfold mollCrho
  rw [inv_zpow, zpow_neg, inv_inv, ← mul_assoc, ← zpow_add₀ hε.ne']
  have hexp : (-(d : ℤ) - 1) + (d : ℤ) = -1 := by omega
  rw [hexp, zpow_neg_one, mul_comm]

lemma fderiv_scaledBump_neg {ε : ℝ} (hε : 0 < ε) (x v : EuclideanVec d) :
    fderiv ℝ (scaledBump d ε) (-x) v = - fderiv ℝ (scaledBump d ε) x v := by
  have hcomp : HasFDerivAt (fun y : EuclideanVec d => scaledBump d ε (-y))
      ((fderiv ℝ (scaledBump d ε) (-x)).comp (-ContinuousLinearMap.id ℝ (EuclideanVec d))) x :=
    (((contDiff_scaledBump d ε).contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp x
      (hasFDerivAt_id x).neg
  have heq : (fun y : EuclideanVec d => scaledBump d ε (-y)) = scaledBump d ε :=
    funext (scaledBump_neg d ε)
  rw [heq] at hcomp
  have h1 := congrArg (fun L : EuclideanVec d →L[ℝ] ℝ => L v) hcomp.fderiv
  simp at h1
  linarith

lemma fderiv_scaledBump_orth {ε : ℝ} (_hε : 0 < ε) (R : OrthGroup (EuclideanVec d)) (x v : EuclideanVec d) :
    fderiv ℝ (scaledBump d ε) (orthApply R x) (orthApply R v) = fderiv ℝ (scaledBump d ε) x v := by
  have hcomp : HasFDerivAt (fun y : EuclideanVec d => scaledBump d ε (orthApply R y))
      ((fderiv ℝ (scaledBump d ε) (orthApply R x)).comp R.1.val) x :=
    (((contDiff_scaledBump d ε).contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp x
      R.1.val.hasFDerivAt
  have heq : (fun y : EuclideanVec d => scaledBump d ε (orthApply R y)) = scaledBump d ε :=
    funext (scaledBump_orth d ε R)
  rw [heq] at hcomp
  exact (congrArg (fun L : EuclideanVec d →L[ℝ] ℝ => L v) hcomp.fderiv).symm

lemma fderiv_scaledBump_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {x : EuclideanVec d} (hx : ε ≤ ‖x‖) :
    fderiv ℝ (scaledBump d ε) x = 0 := by
  have hn : ‖fderiv ℝ (scaledBump d ε) x‖ = 0 := by
    rw [norm_fderiv_scaledBump_eq_rad d hε x]
    have hge : 1 ≤ |‖x‖ / ε| := by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg x) hε.le), one_le_div hε]; exact hx
    rw [stdRadialBumpGradRad_eq_zero_of_ge d hge, mul_zero]
  exact norm_eq_zero.mp hn

end ScaledRadialBump

/-! ### Part 2: Smoothness & Differentiation of Parametric Ball Convolution -/

section ParametricBallConv

variable {d : ℕ}

/-- Differentiation under the integral sign for `y ↦ ∫ ξ in ball 0 R, F ξ • K (y - ξ)`. -/
theorem hasFDerivAt_integral_ball_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
    {R : ℝ} {K : EuclideanVec d → E} (hK_cd : ContDiff ℝ (⊤ : ℕ∞) K) (hK_supp : HasCompactSupport K)
    {F : EuclideanVec d → ℂ} (hF_int : IntegrableOn F (Metric.ball (0 : EuclideanVec d) R) volume)
    (y : EuclideanVec d) :
    HasFDerivAt (fun y' : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • K (y' - ξ))
      (∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • fderiv ℝ K (y - ξ)) y := by
  have hK_cd1 : ContDiff ℝ (1 : ℕ∞) K := hK_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfd_cont : Continuous (fderiv ℝ K) := hK_cd1.continuous_fderiv one_ne_zero
  have hfd_supp : HasCompactSupport (fderiv ℝ K) := hK_supp.fderiv ℝ
  obtain ⟨B, hB⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  obtain ⟨B₀, hB₀⟩ := hK_supp.exists_bound_of_continuous hK_cd.continuous
  have hF_meas : ∀ y' : EuclideanVec d,
      AEStronglyMeasurable (fun ξ => F ξ • K (y' - ξ)) (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) := fun y' =>
    hF_int.aestronglyMeasurable.smul (hK_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int_y : Integrable (fun ξ => F ξ • K (y - ξ)) (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    (hF_int.norm.const_mul B₀).mono' (hF_meas y) (Eventually.of_forall fun ξ => by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB₀ (y - ξ)) (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable (fun ξ => F ξ • fderiv ℝ K (y - ξ))
      (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    hF_int.aestronglyMeasurable.smul (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : EuclideanVec d) R)),
      ∀ y' ∈ Metric.ball y 1, ‖F ξ • fderiv ℝ K (y' - ξ)‖ ≤ B * ‖F ξ‖ :=
    Eventually.of_forall fun ξ y' _ => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB (y' - ξ)) (norm_nonneg _)
  have hdiff : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : EuclideanVec d) R)),
      ∀ y' ∈ Metric.ball y 1,
        HasFDerivAt (fun z => F ξ • K (z - ξ)) (F ξ • fderiv ℝ K (y' - ξ)) y' :=
    Eventually.of_forall fun ξ y' _ => by
      have h1 := ((hK_cd.differentiable (WithTop.coe_ne_zero.mpr (by simp)) _).hasFDerivAt).comp y'
        ((hasFDerivAt_id y').sub_const ξ)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1.const_smul (F ξ)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y one_pos)
    (Eventually.of_forall hF_meas) hF_int_y hF'_meas hbound (hF_int.norm.const_mul B) hdiff

theorem contDiff_integral_ball_kernel_nat (n : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
      {R : ℝ} {K : EuclideanVec d → E} (_hK_cd : ContDiff ℝ (⊤ : ℕ∞) K) (_hK_supp : HasCompactSupport K)
      {F : EuclideanVec d → ℂ} (_hF_int : IntegrableOn F (Metric.ball (0 : EuclideanVec d) R) volume),
      ContDiff ℝ (n : ℕ∞) (fun y : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • K (y - ξ)) := by
  induction n with
  | zero =>
    intro E _ _ _ _ R K hK_cd hK_supp F hF_int
    rw [Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y =>
      (hasFDerivAt_integral_ball_kernel hK_cd hK_supp hF_int y).continuousAt
  | succ n ih =>
    intro E _ _ _ _ R K hK_cd hK_supp F hF_int
    rw [Nat.cast_succ, WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hasFDerivAt_integral_ball_kernel hK_cd hK_supp hF_int y).differentiableAt,
      fun h => by simp at h, ?_⟩
    have hfd_eq : fderiv ℝ (fun y : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • K (y - ξ)) =
        fun y => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • fderiv ℝ K (y - ξ) :=
      funext fun y => (hasFDerivAt_integral_ball_kernel hK_cd hK_supp hF_int y).fderiv
    rw [hfd_eq]
    have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := by
      rw [contDiff_infty]
      intro m
      exact (contDiff_succ_iff_fderiv.mp
        (hK_cd.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) K)).2.2
    exact ih hfd_cd (hK_supp.fderiv ℝ) hF_int

theorem contDiff_integral_ball_kernel {R : ℝ} {K : EuclideanVec d → ℝ}
    (hK_cd : ContDiff ℝ (⊤ : ℕ∞) K) (hK_supp : HasCompactSupport K)
    {F : EuclideanVec d → ℂ} (hF_int : IntegrableOn F (Metric.ball (0 : EuclideanVec d) R) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, (K (y - ξ) : ℂ) * F ξ) := by
  have heq : (fun y : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, (K (y - ξ) : ℂ) * F ξ) =
      fun y => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • ((K (y - ξ) : ℝ) : ℂ) := by
    ext y; refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [heq, contDiff_infty]
  intro n
  exact contDiff_integral_ball_kernel_nat n (Complex.ofRealCLM.contDiff.comp hK_cd)
    (hK_supp.comp_left Complex.ofReal_zero) hF_int

theorem fderiv_integral_ball_kernel_apply {R : ℝ} {K : EuclideanVec d → ℝ}
    (hK_cd : ContDiff ℝ (⊤ : ℕ∞) K) (hK_supp : HasCompactSupport K)
    {F : EuclideanVec d → ℂ} (hF_int : IntegrableOn F (Metric.ball (0 : EuclideanVec d) R) volume)
    (y v : EuclideanVec d) :
    fderiv ℝ (fun y' : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, (K (y' - ξ) : ℂ) * F ξ) y v =
      ∫ ξ in Metric.ball (0 : EuclideanVec d) R, (fderiv ℝ K (y - ξ) v : ℂ) * F ξ := by
  let K_C : EuclideanVec d → ℂ := fun x => (K x : ℂ)
  have hKC_cd : ContDiff ℝ (⊤ : ℕ∞) K_C := Complex.ofRealCLM.contDiff.comp hK_cd
  have hKC_supp : HasCompactSupport K_C := hK_supp.comp_left Complex.ofReal_zero
  have heq : (fun y' : EuclideanVec d => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, (K (y' - ξ) : ℂ) * F ξ) =
      fun y' => ∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • K_C (y' - ξ) := by
    ext y'; refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only [K_C]; rw [smul_eq_mul, mul_comm])
  rw [heq, (hasFDerivAt_integral_ball_kernel hKC_cd hKC_supp hF_int y).fderiv]
  have hcont : Continuous (fderiv ℝ K_C) :=
    (hKC_cd.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) K_C).continuous_fderiv (by norm_num)
  obtain ⟨B', hB'⟩ := (hKC_supp.fderiv ℝ).exists_bound_of_continuous hcont
  have hint_clm : Integrable (fun ξ => F ξ • fderiv ℝ K_C (y - ξ))
      (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    (hF_int.norm.const_mul B').mono'
      (hF_int.aestronglyMeasurable.smul (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB' (y - ξ)) (norm_nonneg _))
  change (ContinuousLinearMap.apply ℝ ℂ v)
      (∫ ξ in Metric.ball (0 : EuclideanVec d) R, F ξ • fderiv ℝ K_C (y - ξ)) = _
  rw [← (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hint_clm]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h1 : fderiv ℝ K_C (y - ξ) v = (fderiv ℝ K (y - ξ) v : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp (y - ξ)
      ((hK_cd.differentiable (WithTop.coe_ne_zero.mpr (by simp)) _).hasFDerivAt)).fderiv
    exact congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L v) hcomp
  change F ξ * fderiv ℝ K_C (y - ξ) v = _
  rw [h1]; ring

end ParametricBallConv

/-! ### Part 3: Disintegration of `ν` & Measure Preservation of `ballIso` on `M.core.vol` -/

section Disintegration

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-- Fiber `lintegral` of a nonnegative function `F : UnitTangent M → ℝ≥0∞` over `S_x M°`. -/
noncomputable def fiberLinteg (F : UnitTangent M → ℝ≥0∞) (x : M.core.Carrier) : ℝ≥0∞ :=
  if hx : x ∉ M.core.Sigma then
    let p : MReg M := ⟨x, hx⟩
    ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1,
      F (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w) ∂(sphereProbMeasure d)
  else 0

lemma fiberLinteg_eq_chart (F : UnitTangent M → ℝ≥0∞)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {x : MReg M} (hx : x.1 ∈ c.source) :
    fiberLinteg M F x.1 =
      ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, F (utMk M c hc x hx w) ∂(sphereProbMeasure d) := by
  haveI : NeZero d := neZero_of_two_le hd
  unfold fiberLinteg
  rw [dite_eq_left x.2]
  set R := chartRot M c (frameChart M x) x.1
  let eR : Metric.sphere (0 : EuclideanVec d) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec d) 1 :=
    { toFun := orthSphereMap R
      invFun := orthSphereMap R⁻¹
      left_inv := fun v => Subtype.ext (by change (R⁻¹.1 * R.1).val v.1 = v.1; simp)
      right_inv := fun v => Subtype.ext (by change (R.1 * R⁻¹.1).val v.1 = v.1; simp)
      measurable_toFun := ((R.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
      measurable_invFun := ((R⁻¹.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable }
  have hmp : MeasurePreserving eR (sphereProbMeasure d) (sphereProbMeasure d) :=
    haar_measurePreserving_orthSphereMap R
  rw [← hmp.lintegral_comp_emb eR.measurableEmbedding]
  refine lintegral_congr fun w => ?_
  congr 1; symm; apply Quotient.sound; exact ⟨rfl, rfl⟩

lemma fiberLinteg_eq_ball (F : UnitTangent M → ℝ≥0∞)
    {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {y : EuclideanVec d} (hy : y ∈ Metric.ball (0 : EuclideanVec d) R) :
    fiberLinteg M F (ballPt M hb y hy).1 =
      ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, F (ballTrivMk M hb y hy w) ∂(sphereProbMeasure d) := by
  haveI : NeZero d := neZero_of_two_le hd
  set p := ballPt M hb y hy
  set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
  rw [fiberLinteg_eq_chart M F hc hsrc]
  set Q := ballChartRot M hb y hy c hc hsrc
  let eQ : Metric.sphere (0 : EuclideanVec d) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec d) 1 :=
    { toFun := orthSphereMap Q
      invFun := orthSphereMap Q⁻¹
      left_inv := fun v => Subtype.ext (by change (Q⁻¹.1 * Q.1).val v.1 = v.1; simp)
      right_inv := fun v => Subtype.ext (by change (Q.1 * Q⁻¹.1).val v.1 = v.1; simp)
      measurable_toFun := ((Q.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
      measurable_invFun := ((Q⁻¹.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable }
  have hmp : MeasurePreserving eQ (sphereProbMeasure d) (sphereProbMeasure d) :=
    haar_measurePreserving_orthSphereMap Q
  rw [← hmp.lintegral_comp_emb eQ.measurableEmbedding]
  refine lintegral_congr fun w => ?_
  rw [ballTrivMk_eq_utMk M hb hy hc hsrc w]; rfl

/-- `c.source ≃ₜ c.target` homeomorphism for any flat chart `c`. -/
noncomputable def flatChartHomeomorph (c : FlatChart M.core.Carrier M.core.Sigma d) :
    c.source ≃ₜ c.target where
  toFun x := ⟨c.toFun x.1, c.mapsTo x.2⟩
  invFun y := ⟨c.invFun y.1, c.invMapsTo y.2⟩
  left_inv x := Subtype.ext (c.left_inv x.1 x.2)
  right_inv y := Subtype.ext (c.right_inv y.1 y.2)
  continuous_toFun := (c.continuousOn_toFun.domRestrict).subtype_mk _
  continuous_invFun := (c.continuousOn_invFun.domRestrict).subtype_mk _

lemma lintegral_vol_chart (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (g : M.core.Carrier → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in c.source, g x ∂M.core.vol = ∫⁻ y in c.target, g (c.invFun y) ∂volume := by
  let e := flatChartHomeomorph M c
  have hmap : Measure.map e (Measure.comap Subtype.val M.core.vol) =
      Measure.comap Subtype.val (volume : Measure (EuclideanVec d)) := by
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => (MeasurableEmbedding.subtypeVal c.isOpen_source.measurableSet).measurableSet_image.mpr hs)
        _ (e.continuous.measurable hA),
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).measurableSet_image.mpr hs)
        _ hA]
    have hmeas_pre : MeasurableSet (Subtype.val '' (e ⁻¹' A)) :=
      (MeasurableEmbedding.subtypeVal c.isOpen_source.measurableSet).measurableSet_image.mpr
        (e.continuous.measurable hA)
    have hsub_pre : Subtype.val '' (e ⁻¹' A) ⊆ c.source := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    rw [M.vol_chart c hc _ hmeas_pre hsub_pre]
    congr 1
    ext y; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, hx, hA', rfl⟩, rfl⟩
      exact ⟨c.toFun x, c.mapsTo hx, hA', rfl⟩
    · rintro ⟨y', hy', hA', rfl⟩
      refine ⟨c.invFun y', ⟨c.invFun y', c.invMapsTo hy', ?_, rfl⟩, c.right_inv y' hy'⟩
      have heq : e ⟨c.invFun y', c.invMapsTo hy'⟩ = ⟨y', hy'⟩ := Subtype.ext (c.right_inv y' hy')
      rwa [heq]
  have hL : ∫⁻ x in c.source, g x ∂M.core.vol =
      ∫⁻ x : c.source, g x.1 ∂(Measure.comap Subtype.val M.core.vol) :=
    (lintegral_subtype_comap c.isOpen_source.measurableSet g).symm
  have hR : ∫⁻ y in c.target, g (c.invFun y) ∂volume =
      ∫⁻ y : c.target, (g ∘ Subtype.val ∘ e.symm) y ∂(Measure.comap Subtype.val volume) :=
    (lintegral_subtype_comap c.isOpen_target.measurableSet (fun y => g (c.invFun y))).symm
  rw [hL, hR, ← hmap, lintegral_map (hg.comp (continuous_subtypeVal.comp e.symm.continuous).measurable) e.continuous.measurable]
  refine lintegral_congr fun x => ?_
  change g x.1 = g (c.invFun (c.toFun x.1))
  rw [c.left_inv x.1 x.2]

lemma measurable_fiberLinteg (F : UnitTangent M → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fiberLinteg M F) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  -- Measurable on each open `c.source` (`c = atlasSeq M n`), and `0` on closed `Σ`!
  let pieceX : ℕ → Set M.core.Carrier := fun n =>
    (atlasSeq M n).source \ ⋃ k < n, (atlasSeq M k).source
  have hpiece_meas : ∀ n : ℕ, MeasurableSet (pieceX n) := fun n =>
    (atlasSeq M n).isOpen_source.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ => (atlasSeq M k).isOpen_source.measurableSet)
  have hpiece_on : ∀ n : ℕ, Measurable ((pieceX n).indicator (fiberLinteg M F)) := fun n => by
    set c := atlasSeq M n; have hc := atlasSeq_mem M n
    have hsub : pieceX n ⊆ c.source := fun _ hx => hx.1
    -- Express on `c.source` via `y ↦ ∫⁻ w, F (utChartInv c y w) ∂σ`!
    let g_c : EuclideanVec d → ℝ≥0∞ := fun y =>
      if hy : y ∈ c.target then
        ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, F (utChartInv M c hc y hy w) ∂(sphereProbMeasure d)
      else 0
    have hgc_meas : Measurable g_c := by
      have hsub_m : Measurable (fun p : c.target × Metric.sphere (0 : EuclideanVec d) 1 =>
          F (utChartInv M c hc p.1.1 p.1.2 p.2)) :=
        hF.comp ((continuous_subtypeVal.comp (utChartHomeomorph M c hc).symm.continuous).measurable)
      have hint_m : Measurable (fun y : c.target =>
          ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, F (utChartInv M c hc y.1 y.2 w) ∂(sphereProbMeasure d)) :=
        hsub_m.lintegral_prod_right'
      intro s hs
      have heq : g_c ⁻¹' s = (Subtype.val '' ((fun y : c.target =>
          ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, F (utChartInv M c hc y.1 y.2 w) ∂(sphereProbMeasure d)) ⁻¹' s)) ∪
          (if (0 : ℝ≥0∞) ∈ s then c.targetᶜ else ∅) := by
        ext y; by_cases hy : y ∈ c.target
        · simp [g_c, hy]
        · simp [g_c, hy]
      rw [heq]
      refine ((MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).measurableSet_image.mpr (hint_m hs)).union ?_
      split_ifs
      · exact c.isOpen_target.measurableSet.compl
      · exact MeasurableSet.empty
    have heq_ind : (pieceX n).indicator (fiberLinteg M F) =
        (pieceX n).indicator (fun x => g_c (c.toFun x)) := by
      ext x; by_cases hx : x ∈ pieceX n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hsrc : x ∈ c.source := hsub hx
        have hxreg : x ∉ M.core.Sigma := Set.disjoint_left.mp c.disjoint_sigma hsrc
        rw [fiberLinteg_eq_chart M F hc (x := ⟨x, hxreg⟩) hsrc]
        simp only [g_c, c.mapsTo hsrc, ↓reduceDIte]
        refine lintegral_congr fun w => ?_
        have hmk_eq : utMk M c hc ⟨x, hxreg⟩ hsrc w = utChartInv M c hc (c.toFun x) (c.mapsTo hsrc) w :=
          Quotient.sound ⟨Subtype.ext (c.left_inv x hsrc).symm, by
            rw [chartRot_self M hc hsrc]; exact Subtype.ext rfl⟩
        rw [hmk_eq]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rw [heq_ind]
    -- Show `(pieceX n).indicator (g_c ∘ c.toFun)` is measurable since `c.toFun` is continuous on `c.source`!
    have hm_sub : Measurable (fun x : c.source => g_c (c.toFun x.1)) :=
      hgc_meas.comp (continuous_subtypeVal.comp (flatChartHomeomorph M c).continuous).measurable
    intro s hs
    have hpre : ((pieceX n).indicator (fun x => g_c (c.toFun x))) ⁻¹' s =
        (pieceX n ∩ Subtype.val '' ((fun x : c.source => g_c (c.toFun x.1)) ⁻¹' s)) ∪
        (if (0 : ℝ≥0∞) ∈ s then (pieceX n)ᶜ else ∅) := by
      ext x; by_cases hx : x ∈ pieceX n
      · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_inter_iff,
          Set.mem_image, Subtype.exists, hx, true_and]
        constructor
        · intro h1; left; exact ⟨x, hsub hx, h1, rfl⟩
        · rintro (⟨_, _, h1, rfl⟩ | h2)
          · exact h1
          · split_ifs at h2 with h0
            · exact absurd hx h2
            · exact False.elim h2
      · simp [hx]
    rw [hpre]
    refine ((hpiece_meas n).inter
      ((MeasurableEmbedding.subtypeVal c.isOpen_source.measurableSet).measurableSet_image.mpr (hm_sub hs))).union ?_
    split_ifs
    · exact (hpiece_meas n).compl
    · exact MeasurableSet.empty
  have hsum_eq : fiberLinteg M F = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, (pieceX n).indicator (fiberLinteg M F) x := by
    ext x
    by_cases hx : x ∈ M.core.Sigma
    · have h0 : fiberLinteg M F x = 0 := by unfold fiberLinteg; rw [dite_eq_right (not_not.mpr hx)]
      rw [h0]; symm
      refine iSup_eq_bot.mpr fun N => Finset.sum_eq_zero fun n _ => ?_
      exact Set.indicator_of_notMem (fun (hm : x ∈ pieceX n) =>
        Set.disjoint_left.mp (atlasSeq M n).disjoint_sigma hm.1 hx) _
    · set n₀ := frameIdx M ⟨x, hx⟩
      have hmem : x ∈ pieceX n₀ := by
        refine ⟨Nat.find_spec (atlasSeq_cover M ⟨x, hx⟩), ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        exact fun k hk => Nat.find_min (atlasSeq_cover M ⟨x, hx⟩) hk
      have hother : ∀ m : ℕ, m ≠ n₀ → (pieceX m).indicator (fiberLinteg M F) x = 0 := fun m hm =>
        Set.indicator_of_notMem (fun (hmx : x ∈ pieceX m) => by
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · exact hmem.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hmx.1⟩)
          · exact hmx.2 (Set.mem_iUnion₂.mpr ⟨n₀, hgt, hmem.1⟩)) _
      apply le_antisymm
      · refine le_iSup_of_le (n₀ + 1) ?_
        rw [Finset.sum_eq_single n₀ (fun m _ hm => hother m hm) (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self n₀)) h),
          Set.indicator_of_mem hmem]
      · refine iSup_le fun N => ?_
        by_cases hN : n₀ < N
        · rw [Finset.sum_eq_single n₀ (fun m _ hm => hother m hm) (fun h => absurd (Finset.mem_range.mpr hN) h),
            Set.indicator_of_mem hmem]
        · rw [Finset.sum_eq_zero fun m hm => hother m (fun heq => hN (heq ▸ Finset.mem_range.mp hm))]
          exact bot_le
  rw [hsum_eq]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hpiece_on n

include hne hν_chart in
/-- **Disintegration of `ν`:** for every measurable `F : UnitTangent M → ℝ≥0∞`,
    `∫⁻ z, F z ∂ν = (M.core.vol Set.univ)⁻¹ * ∫⁻ x, fiberLinteg M F x ∂M.core.vol`! -/
theorem lintegral_nu_eq_vol_fiber (F : UnitTangent M → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z : UnitTangent M, F z ∂ν =
      (M.core.vol Set.univ)⁻¹ * ∫⁻ x : M.core.Carrier, fiberLinteg M F x ∂M.core.vol := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  let pieceX : ℕ → Set M.core.Carrier := fun n =>
    (atlasSeq M n).source \ ⋃ k < n, (atlasSeq M k).source
  have hpieceX_meas : ∀ n : ℕ, MeasurableSet (pieceX n) := fun n =>
    (atlasSeq M n).isOpen_source.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ => (atlasSeq M k).isOpen_source.measurableSet)
  have hpieceX_disj : Pairwise (Function.onFun Disjoint pieceX) := fun m n hmn => by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hxn.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hxm.1⟩)
    · exact hxm.2 (Set.mem_iUnion₂.mpr ⟨n, hgt, hxn.1⟩)
  have hpieceX_union : ⋃ n : ℕ, pieceX n = M.core.Sigmaᶜ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨n, hsrc, _⟩; exact Set.disjoint_left.mp (atlasSeq M n).disjoint_sigma hsrc
    · intro hx
      exact ⟨frameIdx M ⟨x, hx⟩, Nat.find_spec (atlasSeq_cover M ⟨x, hx⟩),
        by simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min (atlasSeq_cover M ⟨x, hx⟩) hk⟩
  let pieceZ : ℕ → Set (UnitTangent M) := fun n => { z | (utProj M z).1 ∈ pieceX n }
  have hpieceZ_meas : ∀ n : ℕ, MeasurableSet (pieceZ n) := fun n =>
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable (hpieceX_meas n)
  have hpieceZ_disj : Pairwise (Function.onFun Disjoint pieceZ) := fun m n hmn => by
    rw [Function.onFun, Set.disjoint_left]
    intro z hzm hzn; exact Set.disjoint_left.mp (hpieceX_disj hmn) hzm hzn
  have hpieceZ_union : ⋃ n : ℕ, pieceZ n = Set.univ := by
    ext z; simp only [Set.mem_iUnion, pieceZ, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨frameIdx M (utProj M z), Nat.find_spec (atlasSeq_cover M (utProj M z)),
      by simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min (atlasSeq_cover M (utProj M z)) hk⟩
  have hpiece_eq : ∀ n : ℕ,
      ∫⁻ z in pieceZ n, F z ∂ν =
        (M.core.vol Set.univ)⁻¹ * ∫⁻ x in pieceX n, fiberLinteg M F x ∂M.core.vol := by
    intro n
    set c := atlasSeq M n; have hc := atlasSeq_mem M n
    have hsub_src : pieceX n ⊆ c.source := fun _ hx => hx.1
    set Y := c.toFun '' pieceX n
    have hY_meas : MeasurableSet Y := by
      have heq : Y = Subtype.val '' ((flatChartHomeomorph M c).symm ⁻¹' ((Subtype.val : c.source → M.core.Carrier) ⁻¹' pieceX n)) := by
        ext y; simp only [Y, Set.mem_image, Set.mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨c.toFun x, c.mapsTo (hsub_src hx), ?_, rfl⟩
          change c.invFun (c.toFun x) ∈ pieceX n; rwa [c.left_inv x (hsub_src hx)]
        · rintro ⟨y', hy', hmem, rfl⟩
          exact ⟨c.invFun y', hmem, c.right_inv y' hy'⟩
      rw [heq]
      exact (MeasurableEmbedding.subtypeVal c.isOpen_target.measurableSet).measurableSet_image.mpr
        ((flatChartHomeomorph M c).symm.continuous.measurable (continuous_subtypeVal.measurable (hpieceX_meas n)))
    -- Define `G(y, w) := if hy : y ∈ c.target ∧ y ∈ Y then F (utChartInv c y w) else 0`!
    let G : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℝ≥0∞ := fun p =>
      if h : p.1 ∈ c.target ∧ p.1 ∈ Y then F (utChartInv M c hc p.1 h.1 p.2) else 0
    have hG_meas : Measurable G := by
      have hsub_m : Measurable (fun p : c.target × Metric.sphere (0 : EuclideanVec d) 1 =>
          F (utChartInv M c hc p.1.1 p.1.2 p.2)) :=
        hF.comp (continuous_subtypeVal.comp (utChartHomeomorph M c hc).symm.continuous).measurable
      let eprod : (c.target ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) ≃ₜ
          c.target × Metric.sphere (0 : EuclideanVec d) 1 :=
        { toFun := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
          invFun := fun q => ⟨(q.1.1, q.2), ⟨q.1.2, trivial⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtypeVal)
          continuous_invFun := (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _) }
      have hG0 : Measurable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          if h : p.1 ∈ c.target then F (utChartInv M c hc p.1 h p.2) else 0) := by
        intro s hs
        have hopen : IsOpen (c.target ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
          c.isOpen_target.prod isOpen_univ
        have hpre : (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            if h : p.1 ∈ c.target then F (utChartInv M c hc p.1 h p.2) else 0) ⁻¹' s =
            (Subtype.val '' (eprod ⁻¹' ((fun q : c.target × Metric.sphere (0 : EuclideanVec d) 1 =>
              F (utChartInv M c hc q.1.1 q.1.2 q.2)) ⁻¹' s))) ∪
            (if (0 : ℝ≥0∞) ∈ s then (c.target ×ˢ Set.univ)ᶜ else ∅) := by
          ext ⟨y, w⟩; by_cases hy : y ∈ c.target
          · simp [eprod, hy]
          · simp [hy]
        rw [hpre]
        refine ((MeasurableEmbedding.subtypeVal hopen.measurableSet).measurableSet_image.mpr
          (eprod.continuous.measurable (hsub_m hs))).union ?_
        split_ifs
        · exact hopen.measurableSet.compl
        · exact MeasurableSet.empty
      have hG_ind : G = (Y ×ˢ Set.univ).indicator (fun p =>
          if h : p.1 ∈ c.target then F (utChartInv M c hc p.1 h p.2) else 0) := by
        ext ⟨y, w⟩
        by_cases h1 : y ∈ Y
        · by_cases h2 : y ∈ c.target
          · simp [G, h1, h2]
          · simp [G, h1, h2]
        · simp [G, h1]
      rw [hG_ind]; exact hG0.indicator (hY_meas.prod MeasurableSet.univ)
    -- Apply `lintegral_chart_domain` to `G`!
    have hL1 : ∫⁻ z in pieceZ n, F z ∂ν =
        ∫⁻ z in utChartDomain M c,
          (if hz : (utProj M z).1 ∈ c.source then G (utChartFwd M c hc z hz) else 0) ∂ν := by
      have hsubZ : pieceZ n ⊆ utChartDomain M c := fun z hz => hsub_src hz
      rw [← lintegral_indicator (hpieceZ_meas n), ← lintegral_indicator (isOpen_utChartDomain M c).measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ pieceZ n
      · have hsrc : (utProj M z).1 ∈ c.source := hsubZ hz
        have hdom : z ∈ utChartDomain M c := hsrc
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hdom, dite_eq_left hsrc]
        have hmemY : c.toFun (utProj M z).1 ∈ Y := ⟨(utProj M z).1, hz, rfl⟩
        simp only [G, utChartFwd, c.mapsTo hsrc, hmemY, and_self, ↓reduceDIte]
        exact congrArg F (utChartInv_utChartFwd M c hc z hsrc).symm
      · rw [Set.indicator_of_notMem hz]
        by_cases hsrc : (utProj M z).1 ∈ c.source
        · have hdom : z ∈ utChartDomain M c := hsrc
          rw [Set.indicator_of_mem hdom, dite_eq_left hsrc]
          have hnotY : c.toFun (utProj M z).1 ∉ Y := by
            rintro ⟨x', hx', heq⟩
            have hxeq : x' = (utProj M z).1 := by rw [← c.left_inv x' (hsub_src hx'), heq, c.left_inv _ hsrc]
            exact hz (show (utProj M z).1 ∈ pieceX n from hxeq ▸ hx')
          simp [G, utChartFwd, hnotY]
        · have hndom : z ∉ utChartDomain M c := hsrc
          rw [Set.indicator_of_notMem hndom]
    rw [hL1, lintegral_chart_domain M hν_chart c hc G hG_meas]
    congr 1
    rw [lintegral_prod G hG_meas.aemeasurable]
    -- Rewrite RHS `∫⁻ x in pieceX n, fiberLinteg M F x ∂M.core.vol` via `lintegral_vol_chart`!
    rw [← lintegral_indicator (hpieceX_meas n)]
    have hR1 : ∫⁻ x, (pieceX n).indicator (fiberLinteg M F) x ∂M.core.vol =
        ∫⁻ x in c.source, (pieceX n).indicator (fiberLinteg M F) x ∂M.core.vol := by
      rw [← lintegral_indicator c.isOpen_source.measurableSet]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ pieceX n
      · rw [Set.indicator_of_mem (hsub_src hx), Set.indicator_of_mem hx]
      · by_cases hsrc : x ∈ c.source
        · rw [Set.indicator_of_mem hsrc, Set.indicator_of_notMem hx]
        · rw [Set.indicator_of_notMem hsrc, Set.indicator_of_notMem hx]
    rw [hR1, lintegral_vol_chart M c hc _ ((measurable_fiberLinteg M F hF).indicator (hpieceX_meas n))]
    refine setLIntegral_congr_fun c.isOpen_target.measurableSet fun y hy => ?_
    by_cases hyY : y ∈ Y
    · have hinv_mem : c.invFun y ∈ pieceX n := by
        rcases hyY with ⟨x, hx, rfl⟩; rwa [c.left_inv x (hsub_src hx)]
      rw [Set.indicator_of_mem hinv_mem]
      have hxreg : c.invFun y ∉ M.core.Sigma := Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)
      rw [fiberLinteg_eq_chart M F hc (x := ⟨c.invFun y, hxreg⟩) (c.invMapsTo hy)]
      refine lintegral_congr fun w => ?_
      dsimp only [G]; rw [dite_eq_left ⟨hy, hyY⟩]; rfl
    · have hinv_not : c.invFun y ∉ pieceX n := fun hm => hyY ⟨c.invFun y, hm, c.right_inv y hy⟩
      rw [Set.indicator_of_notMem hinv_not]
      simp [G, hyY]
  -- Sum `hpiece_eq` over `n : ℕ`!
  have hL_sum : ∫⁻ z : UnitTangent M, F z ∂ν = ∑' n : ℕ, ∫⁻ z in pieceZ n, F z ∂ν := by
    rw [← lintegral_iUnion hpieceZ_meas hpieceZ_disj F, hpieceZ_union, Measure.restrict_univ]
  have hR_sum : ∫⁻ x : M.core.Carrier, fiberLinteg M F x ∂M.core.vol =
      ∑' n : ℕ, ∫⁻ x in pieceX n, fiberLinteg M F x ∂M.core.vol := by
    rw [← lintegral_iUnion hpieceX_meas hpieceX_disj (fiberLinteg M F), hpieceX_union]
    have hcomp_ae : Measure.restrict M.core.vol M.core.Sigmaᶜ = M.core.vol :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using M.core.vol_sigma_zero)
    rw [hcomp_ae]
  rw [hL_sum, hR_sum, ← ENNReal.tsum_mul_left]
  exact tsum_congr hpiece_eq

include hne hν_chart in
/-- **Measure preservation of `ballIso` on `M.core.vol`:** for any global Euclidean ball
    `hb : HasGlobalEuclideanBall d Σ x.1 R hR` and measurable `g : M.core.Carrier → ℝ≥0∞`,
    `∫⁻ y in ball x.1 R, g y ∂M.core.vol = ∫⁻ ξ in ball 0 R, g (ballPt ξ).1 ∂volume`! -/
theorem lintegral_vol_ballIso {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (g : M.core.Carrier → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y in Metric.ball x.1 R, g y ∂M.core.vol =
      ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
        (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then g (ballPt M hb ξ hξ).1 else 0) ∂volume := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  have hsph_univ : sphereProbMeasure d Set.univ = 1 := measure_univ
  let isoH : Metric.ball x.1 R ≃ₜ Metric.ball (0 : EuclideanVec d) R :=
    { toEquiv := ballIso M hb
      continuous_toFun := Isometry.continuous fun a b => by
        change edist (ballIso M hb a).1 (ballIso M hb b).1 = edist a.1 b.1
        rw [edist_dist, edist_dist, ballIso_dist M hb]
      continuous_invFun := Isometry.continuous fun a b => by
        change edist ((ballIso M hb).symm a).1 ((ballIso M hb).symm b).1 = edist a.1 b.1
        rw [edist_dist, edist_dist, ballIso_symm_dist M hb] }
  have hmap : Measure.map isoH (Measure.comap Subtype.val M.core.vol) =
      Measure.comap Subtype.val (volume : Measure (EuclideanVec d)) := by
    ext A hA
    rw [Measure.map_apply isoH.continuous.measurable hA,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => (MeasurableEmbedding.subtypeVal Metric.isOpen_ball.measurableSet).measurableSet_image.mpr hs)
        _ (isoH.continuous.measurable hA),
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => (MeasurableEmbedding.subtypeVal Metric.isOpen_ball.measurableSet).measurableSet_image.mpr hs)
        _ hA]
    set S : Set (EuclideanVec d) := Subtype.val '' A
    have hS_meas : MeasurableSet S :=
      (MeasurableEmbedding.subtypeVal Metric.isOpen_ball.measurableSet).measurableSet_image.mpr hA
    have hS_sub : S ⊆ Metric.ball (0 : EuclideanVec d) R := by rintro _ ⟨a, _, rfl⟩; exact a.2
    set T : Set M.core.Carrier := Subtype.val '' (isoH ⁻¹' A)
    have hT_meas : MeasurableSet T :=
      (MeasurableEmbedding.subtypeVal Metric.isOpen_ball.measurableSet).measurableSet_image.mpr
        (isoH.continuous.measurable hA)
    have hnu1 := nu_ballTriv M hν_chart hb (S ×ˢ Set.univ) (hS_meas.prod MeasurableSet.univ)
      (Set.prod_mono hS_sub Subset.rfl)
    rw [Measure.prod_prod, hsph_univ, mul_one] at hnu1
    have hset_eq : { z : UnitTangent M | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R),
        ballTrivInv M hb z hz ∈ S ×ˢ Set.univ } = { z : UnitTangent M | (utProj M z).1 ∈ T } := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, S, T, Set.mem_image,
        Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨hz, y, hy, hyA, hyeq⟩
        refine ⟨(utProj M z).1, hz, ?_, rfl⟩
        have heq : isoH ⟨(utProj M z).1, hz⟩ = ⟨y, hy⟩ := Subtype.ext hyeq.symm
        rwa [heq]
      · rintro ⟨p, hp, hpA, hpeq⟩
        have hz : (utProj M z).1 ∈ Metric.ball x.1 R := hpeq ▸ hp
        refine ⟨hz, (isoH ⟨(utProj M z).1, hz⟩).1, (isoH ⟨(utProj M z).1, hz⟩).2, ?_, rfl⟩
        have hsub_eq : (⟨(utProj M z).1, hz⟩ : Metric.ball x.1 R) = ⟨p, hp⟩ := Subtype.ext hpeq.symm
        rwa [hsub_eq]
    rw [hset_eq] at hnu1
    have hnu2 : ν { z : UnitTangent M | (utProj M z).1 ∈ T } = (M.core.vol Set.univ)⁻¹ * M.core.vol T := by
      have hZ_meas : MeasurableSet { z : UnitTangent M | (utProj M z).1 ∈ T } :=
        (continuous_subtypeVal.comp (continuous_utProj M)).measurable hT_meas
      have h1 := lintegral_nu_eq_vol_fiber M hne hν_chart
        ({ z : UnitTangent M | (utProj M z).1 ∈ T }.indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator hZ_meas)
      rw [lintegral_indicator hZ_meas, setLIntegral_one] at h1
      rw [h1]; congr 1
      have hfib : fiberLinteg M ({ z : UnitTangent M | (utProj M z).1 ∈ T }.indicator (fun _ => (1 : ℝ≥0∞))) =ᵐ[M.core.vol]
          T.indicator (fun _ => (1 : ℝ≥0∞)) := by
        filter_upwards [ae_iff.mpr (by simpa using M.core.vol_sigma_zero : M.core.vol { p | ¬ p ∉ M.core.Sigma } = 0)] with p hp
        unfold fiberLinteg; rw [dite_eq_left hp]; dsimp only
        by_cases hpT : p ∈ T
        · rw [Set.indicator_of_mem hpT]
          have h1s : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              ({ z : UnitTangent M | (utProj M z).1 ∈ T }.indicator (fun _ => (1 : ℝ≥0∞)))
                (utMk M (frameChart M ⟨p, hp⟩) (frameChart_mem M ⟨p, hp⟩) ⟨p, hp⟩ (mem_frameChart_source M ⟨p, hp⟩) w)) =
              fun _ => 1 := funext fun w =>
            Set.indicator_of_mem (show utMk M (frameChart M ⟨p, hp⟩) (frameChart_mem M ⟨p, hp⟩) ⟨p, hp⟩
              (mem_frameChart_source M ⟨p, hp⟩) w ∈ { z : UnitTangent M | (utProj M z).1 ∈ T } from hpT) (fun _ => (1 : ℝ≥0∞))
          rw [h1s, lintegral_one, hsph_univ]
        · rw [Set.indicator_of_notMem hpT]
          have h0s : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              ({ z : UnitTangent M | (utProj M z).1 ∈ T }.indicator (fun _ => (1 : ℝ≥0∞)))
                (utMk M (frameChart M ⟨p, hp⟩) (frameChart_mem M ⟨p, hp⟩) ⟨p, hp⟩ (mem_frameChart_source M ⟨p, hp⟩) w)) =
              fun _ => 0 := funext fun w =>
            Set.indicator_of_notMem (show utMk M (frameChart M ⟨p, hp⟩) (frameChart_mem M ⟨p, hp⟩) ⟨p, hp⟩
              (mem_frameChart_source M ⟨p, hp⟩) w ∉ { z : UnitTangent M | (utProj M z).1 ∈ T } from hpT) (fun _ => (1 : ℝ≥0∞))
          rw [h0s, lintegral_zero]
      rw [lintegral_congr_ae hfib, lintegral_indicator hT_meas, setLIntegral_one]
    have hmul_eq : (M.core.vol Set.univ)⁻¹ * M.core.vol T = (M.core.vol Set.univ)⁻¹ * volume S :=
      hnu2.symm.trans hnu1
    have hinv_ne0 : (M.core.vol Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (vol_univ_ne_top M hne)
    have hinv_ne_top : (M.core.vol Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (vol_univ_ne_zero M)
    exact (ENNReal.mul_right_inj hinv_ne0 hinv_ne_top).mp hmul_eq
  -- Now transport `lintegral` via `hmap`!
  rw [← lintegral_subtype_comap Metric.isOpen_ball.measurableSet g]
  have hR_eq : ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
        (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then g (ballPt M hb ξ hξ).1 else 0) ∂volume =
      ∫⁻ ξ : Metric.ball (0 : EuclideanVec d) R, (g ∘ Subtype.val ∘ isoH.symm) ξ ∂(Measure.comap Subtype.val volume) := by
    rw [← lintegral_subtype_comap Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun ξ => by simp [ξ.2, ballPt, isoH]
  rw [hR_eq, ← hmap, lintegral_map (hg.comp (continuous_subtypeVal.comp isoH.symm.continuous).measurable)
    isoH.continuous.measurable]
  refine lintegral_congr fun p => ?_
  change g p.1 = g ((ballIso M hb).symm (ballIso M hb p)).1
  rw [Equiv.symm_apply_apply]

include hne hν_chart in
/-- Exact `lintegral` formula on a global Euclidean ball `B_M(x, R)` in `UnitTangent M`! -/
theorem lintegral_ballTriv {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (F : UnitTangent M → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }, F z ∂ν =
      (M.core.vol Set.univ)⁻¹ *
        ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
          (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
            ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, F (ballTrivMk M hb ξ hξ w) ∂(sphereProbMeasure d)
          else 0) ∂volume := by
  have hB_meas : MeasurableSet { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R } :=
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator hB_meas, lintegral_nu_eq_vol_fiber M hne hν_chart _ (hF.indicator hB_meas)]
  congr 1
  have hfib_eq : fiberLinteg M ({ z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }.indicator F) =
      (Metric.ball x.1 R).indicator (fiberLinteg M F) := by
    ext p
    by_cases hp : p ∈ Metric.ball x.1 R
    · rw [Set.indicator_of_mem hp]
      have hreg : p ∉ M.core.Sigma := hb.1 hp
      unfold fiberLinteg; rw [dite_eq_left hreg, dite_eq_left hreg]
      refine lintegral_congr fun w => ?_
      exact Set.indicator_of_mem (show utMk M (frameChart M ⟨p, hreg⟩) (frameChart_mem M ⟨p, hreg⟩) ⟨p, hreg⟩
        (mem_frameChart_source M ⟨p, hreg⟩) w ∈ { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R } from hp) F
    · rw [Set.indicator_of_notMem hp]
      unfold fiberLinteg
      by_cases hreg : p ∉ M.core.Sigma
      · rw [dite_eq_left hreg]
        have hzero : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
            ({ z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }.indicator F)
              (utMk M (frameChart M ⟨p, hreg⟩) (frameChart_mem M ⟨p, hreg⟩) ⟨p, hreg⟩
                (mem_frameChart_source M ⟨p, hreg⟩) w) = 0 := fun w =>
          Set.indicator_of_notMem (show utMk M (frameChart M ⟨p, hreg⟩) (frameChart_mem M ⟨p, hreg⟩) ⟨p, hreg⟩
            (mem_frameChart_source M ⟨p, hreg⟩) w ∉ { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R } from hp) F
        simp only [hzero, lintegral_zero]
      · rw [dite_eq_right hreg]
  rw [hfib_eq, lintegral_indicator Metric.isOpen_ball.measurableSet,
    lintegral_vol_ballIso M hne hν_chart hb _ (measurable_fiberLinteg M F hF)]
  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
  rw [dite_eq_left hξ, dite_eq_left hξ, fiberLinteg_eq_ball M F hb hξ]

end Disintegration

/-! ### Part 4: Safe Domains `D_ε`, `A_ε`, Raw Mollifier `rawMollify`, and Local Euclidean Formula -/

section RawMollifier

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd) (hne : FlatBounds M)

/-- Global Euclidean ball constant `c₀ ∈ (0, 1/2]` from `lemma_2_2_flat`. -/
noncomputable def mollC0 : ℝ :=
  Classical.choose (hne).2.2

lemma mollC0_pos : 0 < mollC0 M hne :=
  Classical.choose (Classical.choose_spec (hne).2.2)

lemma mollC0_le_half : mollC0 M hne ≤ 1 / 2 :=
  (Classical.choose_spec (Classical.choose_spec (hne).2.2)).1

lemma mollC0_globalBall (x : MReg M) :
    HasGlobalEuclideanBall d M.core.Sigma x.1 (mollC0 M hne * distToSigma M x)
      (mul_pos (mollC0_pos M hne) (distToSigma_pos M hne x)) :=
  (Classical.choose_spec (Classical.choose_spec (hne).2.2)).2 x.1 x.2

/-- Integer collar constant `K = ⌈4 / c₀⌉ + 2` so `c₀ (K - 2) ≥ 4`. -/
noncomputable def mollK : ℕ :=
  Nat.ceil (4 / mollC0 M hne) + 2

/-- Support collar constant `L = K + 2`. -/
noncomputable def mollL : ℕ :=
  mollK M hne + 2

lemma mollK_ge_ten : 10 ≤ mollK M hne := by
  have hc0_pos := mollC0_pos M hne
  have hc0_half := mollC0_le_half M hne
  have h8 : (8 : ℝ) ≤ 4 / mollC0 M hne := by
    rw [le_div_iff₀ hc0_pos]; linarith
  have hceil : 8 ≤ Nat.ceil (4 / mollC0 M hne) := Nat.le_ceil _ |> fun h => by
    exact_mod_cast h8.trans h
  unfold mollK; omega

lemma mollC0_mul_K_sub_two : 4 ≤ mollC0 M hne * ((mollK M hne : ℝ) - 2) := by
  have hc0_pos := mollC0_pos M hne
  have h1 : 4 / mollC0 M hne ≤ (Nat.ceil (4 / mollC0 M hne) : ℝ) := Nat.le_ceil _
  have h2 : ((mollK M hne : ℝ) - 2) = (Nat.ceil (4 / mollC0 M hne) : ℝ) := by
    unfold mollK; push_cast; ring
  rw [h2]
  exact (div_le_iff₀' hc0_pos).mp h1

/-- Safe domain `D_ε = {x ∈ M° | distToSigma x > (K - 2) ε}`. -/
def mollD (ε : ℝ) : Set (MReg M) :=
  { x : MReg M | ((mollK M hne : ℝ) - 2) * ε < distToSigma M x }

/-- Inner support domain `A_ε = {x ∈ M° | distToSigma x ≥ L ε}`. -/
def mollA (ε : ℝ) : Set (MReg M) :=
  { x : MReg M | (mollL M hne : ℝ) * ε ≤ distToSigma M x }

lemma isOpen_mollD (ε : ℝ) : IsOpen (mollD M hne ε) :=
  isOpen_lt continuous_const (continuous_distToSigma M)

lemma measurableSet_mollA_ut (ε : ℝ) :
    MeasurableSet { z : UnitTangent M | utProj M z ∈ mollA M hne ε } :=
  (isClosed_le continuous_const ((continuous_distToSigma M).comp (continuous_utProj M))).measurableSet

lemma measurableSet_mollD_ut (ε : ℝ) :
    MeasurableSet { z : UnitTangent M | utProj M z ∈ mollD M hne ε } :=
  (isOpen_lt continuous_const ((continuous_distToSigma M).comp (continuous_utProj M))).measurableSet

/-- Restrict a global Euclidean ball `B_M(x, R)` to any smaller positive radius `0 < r ≤ R`. -/
lemma restrict_globalEuclideanBall {x : M.core.Carrier} {R r : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x R hR) (hr : 0 < r) (hrR : r ≤ R) :
    HasGlobalEuclideanBall d M.core.Sigma x r hr := by
  refine ⟨(Metric.ball_subset_ball hrR).trans hb.1, ?_⟩
  let φ := Classical.choose hb.2
  have hφ0 := (Classical.choose_spec hb.2).1
  have hφd := (Classical.choose_spec hb.2).2
  have hto : ∀ a : Metric.ball x r, (φ ⟨a.1, Metric.ball_subset_ball hrR a.2⟩).1 ∈ Metric.ball (0 : EuclideanVec d) r := by
    intro a
    have h1 := hφd ⟨a.1, Metric.ball_subset_ball hrR a.2⟩ ⟨x, Metric.mem_ball_self hR⟩
    rw [hφ0] at h1
    rw [Metric.mem_ball, ← h1]
    exact Metric.mem_ball.mp a.2
  have hinv : ∀ b : Metric.ball (0 : EuclideanVec d) r,
      (φ.symm ⟨b.1, Metric.ball_subset_ball hrR b.2⟩).1 ∈ Metric.ball x r := by
    intro b
    rw [Metric.mem_ball]
    have hd := hφd (φ.symm ⟨b.1, Metric.ball_subset_ball hrR b.2⟩) ⟨x, Metric.mem_ball_self hR⟩
    rw [Equiv.apply_symm_apply, hφ0] at hd
    rw [hd]; exact Metric.mem_ball.mp b.2
  refine ⟨{ toFun := fun a => ⟨(φ ⟨a.1, Metric.ball_subset_ball hrR a.2⟩).1, hto a⟩
            invFun := fun b => ⟨(φ.symm ⟨b.1, Metric.ball_subset_ball hrR b.2⟩).1, hinv b⟩
            left_inv := fun a => Subtype.ext (by
              change (φ.symm (φ ⟨a.1, Metric.ball_subset_ball hrR a.2⟩)).1 = a.1
              rw [Equiv.symm_apply_apply])
            right_inv := fun b => Subtype.ext (by
              change (φ (φ.symm ⟨b.1, Metric.ball_subset_ball hrR b.2⟩)).1 = b.1
              rw [Equiv.apply_symm_apply]) }, ?_, ?_⟩
  · exact Subtype.ext (congrArg (Subtype.val : Metric.ball (0 : EuclideanVec d) R → EuclideanVec d) hφ0)
  · intro a b; exact hφd ⟨a.1, Metric.ball_subset_ball hrR a.2⟩ ⟨b.1, Metric.ball_subset_ball hrR b.2⟩

/-- Every `x ∈ mollD ε` has a global Euclidean ball of radius `4 * ε`! -/
lemma ballAtD {ε : ℝ} (hε : 0 < ε) {x : MReg M} (hx : x ∈ mollD M hne ε) :
    HasGlobalEuclideanBall d M.core.Sigma x.1 (4 * ε) (by positivity) := by
  have h4le : 4 * ε ≤ mollC0 M hne * distToSigma M x := by
    have h1 := mollC0_mul_K_sub_two M hne
    have h2 : ((mollK M hne : ℝ) - 2) * ε < distToSigma M x := hx
    have h3 : mollC0 M hne * (((mollK M hne : ℝ) - 2) * ε) < mollC0 M hne * distToSigma M x :=
      mul_lt_mul_of_pos_left h2 (mollC0_pos M hne)
    nlinarith
  exact restrict_globalEuclideanBall M (mollC0_globalBall M hne x) (by positivity) h4le

/-- Any point `y ∈ M` within distance `< ε` of some `x ∈ mollD ε` lies in `M°` and has a
    global Euclidean ball of radius `ε`! (Used in the sharp Tonelli Schur's test.) -/
lemma ballAtNearby {ε : ℝ} (hε : 0 < ε) {x : MReg M} (hx : x ∈ mollD M hne ε)
    {y : M.core.Carrier} (hxy : dist x.1 y < ε) :
    ∃ (hy : y ∉ M.core.Sigma), HasGlobalEuclideanBall d M.core.Sigma y ε hε := by
  have hK10 : (10 : ℝ) ≤ (mollK M hne : ℝ) := Nat.ofNat_le_cast.mpr (mollK_ge_ten M hne)
  have hrx : 8 * ε < regularScale x.1 M.core.Sigma := by
    have hx' : ((mollK M hne : ℝ) - 2) * ε < regularScale x.1 M.core.Sigma := hx
    nlinarith
  have hlip : regularScale x.1 M.core.Sigma ≤ regularScale y M.core.Sigma + dist x.1 y :=
    regularScale_le_regularScale_add_dist
  have hry_pos : 0 < regularScale y M.core.Sigma := by linarith
  have hy : y ∉ M.core.Sigma := fun hm => by rw [regularScale_zero_of_mem hm] at hry_pos; linarith
  refine ⟨hy, ?_⟩
  have hle : ε ≤ mollC0 M hne * distToSigma M ⟨y, hy⟩ := by
    have hc0_pos := mollC0_pos M hne
    have hc0_half := mollC0_le_half M hne
    have h4 : 4 * ε ≤ mollC0 M hne * regularScale x.1 M.core.Sigma := by
      have h1 := mollC0_mul_K_sub_two M hne
      have hx' : ((mollK M hne : ℝ) - 2) * ε < regularScale x.1 M.core.Sigma := hx
      have h3 := mul_lt_mul_of_pos_left hx' hc0_pos
      nlinarith
    have h5 : mollC0 M hne * dist x.1 y ≤ (1 / 2 : ℝ) * ε := by nlinarith
    change ε ≤ mollC0 M hne * regularScale y M.core.Sigma
    nlinarith
  exact restrict_globalEuclideanBall M (mollC0_globalBall M hne ⟨y, hy⟩) hε hle

/-- Raw pointwise radial spatial mollifier `(S_ε u)(z)` on `UnitTangent M` (set to `0` off `D_ε`). -/
noncomputable def rawMollify {ε : ℝ} (hε : 0 < ε) (u : UnitTangent M → ℂ) (z : UnitTangent M) : ℂ :=
  if hx : utProj M z ∈ mollD M hne ε then
    let hb := ballAtD M hne hε hx
    let w := (ballTrivInv M hb z (Metric.mem_ball_self (by positivity))).2
    ∫ ξ : EuclideanVec d,
      if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
        ((scaledBump d ε ξ : ℝ) : ℂ) * u (ballTrivMk M hb ξ hξ w)
      else 0
  else 0

/-- Raw pointwise spatial gradient `(∇_x S_ε u)(z)` in `frameChart M (utProj M z)` coordinates
    (set to `0` off `D_ε`). -/
noncomputable def rawMollifyGrad {ε : ℝ} (hε : 0 < ε) (u : UnitTangent M → ℂ) (z : UnitTangent M) :
    EuclideanSpace ℂ (Fin d) :=
  if hx : utProj M z ∈ mollD M hne ε then
    let hb := ballAtD M hne hε hx
    let w := (ballTrivInv M hb z (Metric.mem_ball_self (by positivity))).2
    let p := utProj M z
    have h0 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
    have hpt0 : ballPt M hb 0 h0 = p := by
      apply Subtype.ext
      have h1 := ballIso_center M hb
      change ((ballIso M hb).symm ⟨0, h0⟩).1 = p.1
      rw [← h1, Equiv.symm_apply_apply]
    let Q := ballChartRot M hb 0 h0 (frameChart M p) (frameChart_mem M p)
      (hpt0.symm ▸ mem_frameChart_source M p)
    orthApplyC Q (WithLp.toLp 2 fun a : Fin d =>
      - ∫ ξ : EuclideanVec d,
        if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u (ballTrivMk M hb ξ hξ w)
        else 0)
  else 0

/-- **Local Euclidean convolution identity for `rawMollify`:**
    On ANY global Euclidean `4ε`-ball `hb` centered at `x₀`, for every `y ∈ B(0, 2ε)` with
    `ballPt M hb y ∈ mollD ε`, `rawMollify u (ballTrivMk hb y w)` equals the exact Euclidean
    convolution `∫ ξ in B(0, 3ε), ρ_ε(y - ξ) * u (ballTrivMk hb ξ w) dξ`! -/
lemma rawMollify_ballTrivMk {ε : ℝ} (hε : 0 < ε) (u : UnitTangent M → ℂ)
    {x₀ : MReg M} (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 (4 * ε) (by positivity))
    {y : EuclideanVec d} (hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε))
    (hD : ballPt M hb y (Metric.ball_subset_ball (by linarith) hy2) ∈ mollD M hne ε)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    rawMollify M hne hε u (ballTrivMk M hb y (Metric.ball_subset_ball (by linarith) hy2) w) =
      ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
        ((scaledBump d ε (y - ξ) : ℝ) : ℂ) *
          (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u (ballTrivMk M hb ξ hξ w) else 0) := by
  have hy4 : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hy2
  set z := ballTrivMk M hb y hy4 w
  have hz_proj : utProj M z = ballPt M hb y hy4 := rfl
  have hz_D : utProj M z ∈ mollD M hne ε := hz_proj ▸ hD
  unfold rawMollify
  rw [dite_eq_left hz_D]
  set hb_z := ballAtD M hne hε hz_D
  set w_z := (ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))).2
  -- Relate `hb_z` (centered at `ballPt y`) to `hb` (centered at `x₀`) on `ball 0 (2 * ε)`!
  have hsub_z : ∀ η (hη : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)),
      (ballPt M hb_z η (Metric.ball_subset_ball (by linarith) hη)).1 ∈ Metric.ball x₀.1 (4 * ε) := by
    intro η hη
    have hη4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hη
    have hd1 : dist (ballPt M hb_z η hη4).1 (utProj M z).1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb_z ⟨η, hη4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
      have h0 : ((ballIso M hb_z).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = (utProj M z).1 := by
        rw [← ballIso_center M hb_z, Equiv.symm_apply_apply]
      rw [h0] at h1
      simpa [ballPt, dist_zero_right, Metric.mem_ball] using h1.trans_lt (Metric.mem_ball.mp hη)
    have hd2 : dist (utProj M z).1 x₀.1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb ⟨y, hy4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
      have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
        rw [← ballIso_center M hb, Equiv.symm_apply_apply]
      rw [h0] at h1
      simpa [hz_proj, ballPt, dist_zero_right, Metric.mem_ball] using h1.trans_lt (Metric.mem_ball.mp hy2)
    rw [Metric.mem_ball]
    calc dist (ballPt M hb_z η hη4).1 x₀.1
        ≤ dist (ballPt M hb_z η hη4).1 (utProj M z).1 + dist (utProj M z).1 x₀.1 := dist_triangle _ _ _
      _ < 2 * ε + 2 * ε := add_lt_add hd1 hd2
      _ = 4 * ε := by ring
  obtain ⟨G, t, hGt⟩ := ballTrivMk_overlap_affine M hb_z hb (by positivity : 0 < 2 * ε)
    (Metric.ball_subset_ball (by linarith)) hsub_z
  -- At `η = 0`, `t = y` and `orthSphereMap G w_z = w`!
  have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := Metric.mem_ball_self (by positivity)
  obtain ⟨ht_mem, ht_pt, ht_triv⟩ := hGt 0 h0_mem
  have ht_eq : t = y := by
    have hpt0 : ballPt M hb_z 0 (Metric.ball_subset_ball (by linarith) h0_mem) = utProj M z := by
      apply Subtype.ext
      change ((ballIso M hb_z).symm ⟨0, _⟩).1 = (utProj M z).1
      rw [← ballIso_center M hb_z, Equiv.symm_apply_apply]
    have h0t : orthApply G 0 + t = t := by rw [orthApply_zero, zero_add]
    have ht_mem' : t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := h0t ▸ ht_mem
    have hcongr_pt : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
        a₁ = a₂ → ballPt M hb a₁ h₁ = ballPt M hb a₂ h₂ := by rintro a₁ _ h₁ h₂ rfl; rfl
    have ht_pt' : ballPt M hb t ht_mem' = ballPt M hb y hy4 :=
      (hcongr_pt _ _ _ _ h0t.symm).trans (ht_pt.trans (hpt0.trans hz_proj))
    have h1 : (ballIso M hb).symm ⟨t, ht_mem'⟩ = (ballIso M hb).symm ⟨y, hy4⟩ :=
      Subtype.ext (show ((ballIso M hb).symm ⟨t, ht_mem'⟩).1 = ((ballIso M hb).symm ⟨y, hy4⟩).1 from
        congrArg (Subtype.val : MReg M → M.core.Carrier) ht_pt')
    exact congrArg (Subtype.val : Metric.ball (0 : EuclideanVec d) (4 * ε) → EuclideanVec d) ((ballIso M hb).symm.injective h1)
  subst ht_eq
  have hGw : orthSphereMap G w_z = w := by
    have hmk_z : ballTrivMk M hb_z 0 (Metric.ball_subset_ball (by linarith) h0_mem) w_z = z := by
      have h1 := ballTrivMk_ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))
      have hy0 : (ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))).1 = 0 :=
        congrArg Subtype.val (ballIso_center M hb_z)
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
          a₁ = a₂ → ballTrivMk M hb_z a₁ h₁ w_z = ballTrivMk M hb_z a₂ h₂ w_z := by rintro a₁ _ h₁ h₂ rfl; rfl
      exact (hcongr _ _ _ _ hy0.symm).trans h1
    have h1 := ht_triv w_z
    rw [hmk_z] at h1
    have h2 : ballTrivMk M hb t hy4 (orthSphereMap G w_z) = ballTrivMk M hb t hy4 w := by
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
          a₁ = a₂ → ballTrivMk M hb a₁ h₁ (orthSphereMap G w_z) = ballTrivMk M hb a₂ h₂ (orthSphereMap G w_z) := by
        rintro a₁ _ h₁ h₂ rfl; rfl
      have h0t : orthApply G 0 + t = t := by rw [orthApply_zero, zero_add]
      exact (hcongr _ _ _ _ h0t.symm).trans h1
    set c := frameChart M (ballPt M hb t hy4)
    have hc := frameChart_mem M (ballPt M hb t hy4)
    have hsrc := mem_frameChart_source M (ballPt M hb t hy4)
    have h3 : (utChartEquiv M c hc ⟨ballTrivMk M hb t hy4 (orthSphereMap G w_z), hsrc⟩).2 =
        (utChartEquiv M c hc ⟨ballTrivMk M hb t hy4 w, hsrc⟩).2 :=
      congrArg (fun u : { u : UnitTangent M // (utProj M u).1 ∈ c.source } => (utChartEquiv M c hc u).2) (Subtype.ext h2)
    rw [utChartEquiv_ballTrivMk M hb hy4 hc hsrc, utChartEquiv_ballTrivMk M hb hy4 hc hsrc] at h3
    apply Subtype.ext
    have h4 := congrArg Subtype.val h3
    change orthApply (ballChartRot M hb t hy4 c hc hsrc) (orthSphereMap G w_z).1 =
      orthApply (ballChartRot M hb t hy4 c hc hsrc) w.1 at h4
    exact (orthToLinearIsometryEquiv (ballChartRot M hb t hy4 c hc hsrc)).injective h4
  -- Rewrite the integral using `G` + translation `ξ = t + orthApply G η` (and `ρ_ε(-ζ) = ρ_ε(ζ)`)!
  have hstep1 : ∫ η : EuclideanVec d,
      (if hη : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
        ((scaledBump d ε η : ℝ) : ℂ) * u (ballTrivMk M hb_z η hη w_z)
      else 0) =
      ∫ η : EuclideanVec d,
        ((scaledBump d ε (orthApply G η) : ℝ) : ℂ) *
          (if hξ : orthApply G η + t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            u (ballTrivMk M hb (orthApply G η + t) hξ w)
          else 0) := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    by_cases hη1 : η ∈ Metric.ball (0 : EuclideanVec d) ε
    · have hη2 : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := Metric.ball_subset_ball (by linarith) hη1
      have hη4 : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hη1
      obtain ⟨hξ_mem, _, htriv_η⟩ := hGt η hη2
      rw [dite_eq_left hη4, dite_eq_left hξ_mem, scaledBump_orth, ← hGw, htriv_η w_z]
    · have hge : ε ≤ ‖η‖ := by simpa [Metric.mem_ball, dist_zero_right] using hη1
      have h0a : scaledBump d ε η = 0 := scaledBump_eq_zero_of_ge d hε hge
      have h0b : scaledBump d ε (orthApply G η) = 0 := by rw [scaledBump_orth, h0a]
      rw [h0b]; split_ifs <;> simp [h0a]
  rw [hstep1]
  have hmpG : MeasurePreserving (orthToLinearIsometryEquiv G) volume volume :=
    (orthToLinearIsometryEquiv G).measurePreserving
  have hstep2 : ∫ η : EuclideanVec d,
      ((scaledBump d ε (orthApply G η) : ℝ) : ℂ) *
        (if hξ : orthApply G η + t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          u (ballTrivMk M hb (orthApply G η + t) hξ w)
        else 0) =
      ∫ ζ : EuclideanVec d,
        ((scaledBump d ε ζ : ℝ) : ℂ) *
          (if hξ : ζ + t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            u (ballTrivMk M hb (ζ + t) hξ w)
          else 0) :=
    hmpG.integral_comp' (f := (orthToLinearIsometryEquiv G).toHomeomorph.toMeasurableEquiv)
      (g := fun ζ => ((scaledBump d ε ζ : ℝ) : ℂ) *
        (if hξ : ζ + t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          u (ballTrivMk M hb (ζ + t) hξ w)
        else 0))
  have hadd := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (EuclideanVec d)))
      (f := fun ξ => ((scaledBump d ε (ξ - t) : ℝ) : ℂ) *
        (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          u (ballTrivMk M hb ξ hξ w)
        else 0)) t
  simp only [add_sub_cancel_right] at hadd
  rw [hstep2, hadd, ← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hneg : scaledBump d ε (ξ - t) = scaledBump d ε (t - ξ) := by
    rw [← neg_sub t ξ, scaledBump_neg]
  rw [hneg]
  by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
  · rw [Set.indicator_of_mem hξ3]
  · rw [Set.indicator_of_notMem hξ3]
    have hge : ε ≤ ‖t - ξ‖ := by
      have h1 : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
      have h2 : ‖t‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hy2
      have htri : ‖ξ‖ ≤ ‖t‖ + ‖t - ξ‖ := by
        calc ‖ξ‖ = ‖t - (t - ξ)‖ := by abel_nf
          _ ≤ ‖t‖ + ‖t - ξ‖ := norm_sub_le _ _
      linarith
    rw [scaledBump_eq_zero_of_ge d hε hge]; simp

/-- **Local Euclidean gradient-convolution identity for `rawMollifyGrad`:**
    On ANY global Euclidean `4ε`-ball `hb` centered at `x₀`, for every `y ∈ B(0, 2ε)` with
    `ballPt M hb y ∈ mollD ε` and any `w` for which `ξ ↦ u (ballTrivMk hb ξ w)` is integrable
    on `B(0, 3ε)`, `rawMollifyGrad u z` equals the rotated Euclidean gradient-convolution! -/
lemma rawMollifyGrad_ballTrivMk {ε : ℝ} (hε : 0 < ε) (u : UnitTangent M → ℂ)
    {x₀ : MReg M} (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 (4 * ε) (by positivity))
    {y : EuclideanVec d} (hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε))
    (hD : ballPt M hb y (Metric.ball_subset_ball (by linarith) hy2) ∈ mollD M hne ε)
    (w : Metric.sphere (0 : EuclideanVec d) 1)
    (hu_int : IntegrableOn (fun ξ : EuclideanVec d =>
      if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u (ballTrivMk M hb ξ hξ w) else 0)
      (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume) :
    let hy4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2
    let z := ballTrivMk M hb y hy4 w
    let p := ballPt M hb y hy4
    let Q := ballChartRot M hb y hy4 (frameChart M p) (frameChart_mem M p) (mem_frameChart_source M p)
    rawMollifyGrad M hne hε u z =
      orthApplyC Q (WithLp.toLp 2 fun a : Fin d =>
        ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
          ((fderiv ℝ (scaledBump d ε) (y - ξ) (eVec d a) : ℝ) : ℂ) *
            (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u (ballTrivMk M hb ξ hξ w) else 0)) := by
  intro hy4 z p Q
  have hz_proj : utProj M z = p := rfl
  have hz_D : utProj M z ∈ mollD M hne ε := hz_proj ▸ hD
  unfold rawMollifyGrad
  rw [dite_eq_left hz_D]
  set hb_z := ballAtD M hne hε hz_D
  set w_z := (ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))).2
  have hsub_z : ∀ η (hη : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)),
      (ballPt M hb_z η (Metric.ball_subset_ball (by linarith) hη)).1 ∈ Metric.ball x₀.1 (4 * ε) := by
    intro η hη
    have hη4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hη
    have hd1 : dist (ballPt M hb_z η hη4).1 (utProj M z).1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb_z ⟨η, hη4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
      have h0 : ((ballIso M hb_z).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = (utProj M z).1 := by
        rw [← ballIso_center M hb_z, Equiv.symm_apply_apply]
      rw [h0] at h1
      simpa [ballPt, dist_zero_right, Metric.mem_ball] using h1.trans_lt (Metric.mem_ball.mp hη)
    have hd2 : dist (utProj M z).1 x₀.1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb ⟨y, hy4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
      have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
        rw [← ballIso_center M hb, Equiv.symm_apply_apply]
      rw [h0] at h1
      change dist ((ballIso M hb).symm ⟨y, hy4⟩).1 x₀.1 < 2 * ε
      rw [h1]; exact Metric.mem_ball.mp hy2
    rw [Metric.mem_ball]
    calc dist (ballPt M hb_z η hη4).1 x₀.1
        ≤ dist (ballPt M hb_z η hη4).1 (utProj M z).1 + dist (utProj M z).1 x₀.1 := dist_triangle _ _ _
      _ < 2 * ε + 2 * ε := add_lt_add hd1 hd2
      _ = 4 * ε := by ring
  obtain ⟨G, t, hGt⟩ := ballTrivMk_overlap_affine M hb_z hb (by positivity : 0 < 2 * ε)
    (Metric.ball_subset_ball (by linarith)) hsub_z
  have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := Metric.mem_ball_self (by positivity)
  have h0_4 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
  obtain ⟨ht_mem, ht_pt, ht_triv⟩ := hGt 0 h0_mem
  have hpt0 : ballPt M hb_z 0 h0_4 = p := by
    apply Subtype.ext
    change ((ballIso M hb_z).symm ⟨0, h0_4⟩).1 = p.1
    rw [← ballIso_center M hb_z, Equiv.symm_apply_apply]; rfl
  have ht_eq : t = y := by
    have h0t : orthApply G 0 + t = t := by rw [orthApply_zero, zero_add]
    have ht_mem' : t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := h0t ▸ ht_mem
    have hcongr_pt : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
        a₁ = a₂ → ballPt M hb a₁ h₁ = ballPt M hb a₂ h₂ := by rintro a₁ _ h₁ h₂ rfl; rfl
    have ht_pt' : ballPt M hb t ht_mem' = ballPt M hb y hy4 :=
      (hcongr_pt _ _ _ _ h0t.symm).trans (ht_pt.trans hpt0)
    have h1 : (ballIso M hb).symm ⟨t, ht_mem'⟩ = (ballIso M hb).symm ⟨y, hy4⟩ :=
      Subtype.ext (show ((ballIso M hb).symm ⟨t, ht_mem'⟩).1 = ((ballIso M hb).symm ⟨y, hy4⟩).1 from
        congrArg (Subtype.val : MReg M → M.core.Carrier) ht_pt')
    exact congrArg (Subtype.val : Metric.ball (0 : EuclideanVec d) (4 * ε) → EuclideanVec d) ((ballIso M hb).symm.injective h1)
  subst ht_eq
  have hGw : orthSphereMap G w_z = w := by
    have hmk_z : ballTrivMk M hb_z 0 h0_4 w_z = z := by
      have h1 := ballTrivMk_ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))
      have hy0 : (ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))).1 = 0 :=
        congrArg Subtype.val (ballIso_center M hb_z)
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
          a₁ = a₂ → ballTrivMk M hb_z a₁ h₁ w_z = ballTrivMk M hb_z a₂ h₂ w_z := by rintro a₁ _ h₁ h₂ rfl; rfl
      exact (hcongr _ _ _ _ hy0.symm).trans h1
    have h1 := ht_triv w_z; rw [hmk_z] at h1
    have h2 : ballTrivMk M hb t hy4 (orthSphereMap G w_z) = ballTrivMk M hb t hy4 w := by
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
          a₁ = a₂ → ballTrivMk M hb a₁ h₁ (orthSphereMap G w_z) = ballTrivMk M hb a₂ h₂ (orthSphereMap G w_z) := by
        rintro a₁ _ h₁ h₂ rfl; rfl
      exact (hcongr _ _ _ _ (by rw [orthApply_zero, zero_add] : orthApply G 0 + t = t).symm).trans h1
    set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
    have h3 : (utChartEquiv M c hc ⟨ballTrivMk M hb t hy4 (orthSphereMap G w_z), hsrc⟩).2 =
        (utChartEquiv M c hc ⟨ballTrivMk M hb t hy4 w, hsrc⟩).2 :=
      congrArg (fun u : { u : UnitTangent M // (utProj M u).1 ∈ c.source } => (utChartEquiv M c hc u).2) (Subtype.ext h2)
    rw [utChartEquiv_ballTrivMk M hb hy4 hc hsrc, utChartEquiv_ballTrivMk M hb hy4 hc hsrc] at h3
    exact Subtype.ext ((orthToLinearIsometryEquiv Q).injective (congrArg Subtype.val h3))
  set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
  have hrot_rel : ballChartRot M hb_z 0 h0_4 c hc (hpt0.symm ▸ hsrc) = Q * G := by
    obtain ⟨δ₂, b₂, hδ₂, hsub_δ₂, haff₂⟩ :=
      Classical.choose_spec (ballChart_local_affine M hb hy4 hc hsrc).exists
    set δ := min (2 * ε) δ₂
    have hδ : 0 < δ := lt_min (by positivity) hδ₂
    have hδ_2 : Metric.ball (0 : EuclideanVec d) δ ⊆ Metric.ball (0 : EuclideanVec d) (2 * ε) :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hδ_4 : Metric.ball (0 : EuclideanVec d) δ ⊆ Metric.ball (0 : EuclideanVec d) (4 * ε) :=
      hδ_2.trans (Metric.ball_subset_ball (by linarith))
    refine (ballChart_local_affine M hb_z h0_4 hc (hpt0.symm ▸ hsrc)).unique
      (Classical.choose_spec (ballChart_local_affine M hb_z h0_4 hc (hpt0.symm ▸ hsrc)).exists) ?_
    refine ⟨δ, orthApply Q t + b₂, hδ, hδ_4, fun η hη => ?_⟩
    have hη2 := hδ_2 hη
    obtain ⟨hξ_mem, hpt_η, _⟩ := hGt η hη2
    have hGη_mem : orthApply G η + t ∈ Metric.ball t δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, haar_orthApply_norm]
      have hη_lt : ‖η‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hη
      exact lt_of_lt_of_le hη_lt (min_le_right _ _)
    have hpt_eq : ballPt M hb (orthApply G η + t) (hsub_δ₂ hGη_mem) = ballPt M hb_z η (hδ_4 hη) := hpt_η
    refine ⟨hpt_eq ▸ (haff₂ _ hGη_mem).1, ?_⟩
    rw [← hpt_eq, (haff₂ _ hGη_mem).2]
    change orthApply Q (orthApply G η + t) + b₂ = orthApply (Q * G) η + (orthApply Q t + b₂)
    rw [orthApply_add, add_assoc]; rfl
  have hQ_eq : ballChartRot M hb_z 0 h0_4 c hc (hpt0.symm ▸ hsrc) = Q * G := hrot_rel
  change orthApplyC (ballChartRot M hb_z 0 h0_4 c hc (hpt0.symm ▸ hsrc)) _ = _
  rw [hQ_eq]
  have hcomp : ∀ v : EuclideanSpace ℂ (Fin d), orthApplyC (Q * G) v = orthApplyC Q (orthApplyC G v) := fun v => by
    ext a
    change ∑ b : Fin d, ((orthApply (Q * G) (eVec d b) a : ℝ) : ℂ) * v.ofLp b =
      ∑ k : Fin d, ((orthApply Q (eVec d k) a : ℝ) : ℂ) *
        (∑ b : Fin d, ((orthApply G (eVec d b) k : ℝ) : ℂ) * v.ofLp b)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hsum_R : orthApply (Q * G) (eVec d b) a = ∑ k : Fin d, orthApply Q (eVec d k) a * orthApply G (eVec d b) k := by
      change orthApply Q (orthApply G (eVec d b)) a = _
      conv_lhs => rw [← sum_coord_smul_eVec (orthApply G (eVec d b))]
      have hlin : orthApply Q (∑ k : Fin d, (orthApply G (eVec d b) k) • eVec d k) =
          ∑ k : Fin d, (orthApply G (eVec d b) k) • orthApply Q (eVec d k) := by
        change Q.1.val (∑ k, _) = _; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => Q.1.val.map_smul _ _
      rw [hlin]
      have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) a)
        (fun k : Fin d => (orthApply G (eVec d b) k) • orthApply Q (eVec d k)) Finset.univ
      change (EuclideanSpace.proj (𝕜 := ℝ) a) (∑ k : Fin d, (orthApply G (eVec d b) k) • orthApply Q (eVec d k)) = _
      rw [hproj]; refine Finset.sum_congr rfl fun k _ => by
        change ((orthApply G (eVec d b) k) • orthApply Q (eVec d k)).ofLp a = _
        rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hsum_R, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [hcomp]; congr 1
  -- Rewrite each `b`-integral via `ξ = orthApply G η + t` (which maps `B(0, ε) ⊆ B(0, 3ε)`)!
  let u_ball : EuclideanVec d → ℂ := fun ξ =>
    if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u (ballTrivMk M hb ξ hξ w) else 0
  have hterm_b : ∀ b : Fin d,
      - ∫ η : EuclideanVec d,
          (if hη : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((fderiv ℝ (scaledBump d ε) η (eVec d b) : ℝ) : ℂ) * u (ballTrivMk M hb_z η hη w_z)
          else 0) =
      ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
        ((fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball ξ := by
    intro b
    have hstep1 : ∫ η : EuclideanVec d,
        (if hη : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          ((fderiv ℝ (scaledBump d ε) η (eVec d b) : ℝ) : ℂ) * u (ballTrivMk M hb_z η hη w_z)
        else 0) =
        ∫ η : EuclideanVec d,
          ((fderiv ℝ (scaledBump d ε) (orthApply G η) (orthApply G (eVec d b)) : ℝ) : ℂ) *
            u_ball (orthApply G η + t) := by
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only
      by_cases hη1 : η ∈ Metric.ball (0 : EuclideanVec d) ε
      · have hη2 : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := Metric.ball_subset_ball (by linarith) hη1
        have hη4 : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hη1
        obtain ⟨hξ_mem, _, htriv_η⟩ := hGt η hη2
        simp only [u_ball, dite_eq_left hη4, dite_eq_left hξ_mem]
        rw [fderiv_scaledBump_orth d hε G η (eVec d b), ← hGw, htriv_η w_z]
      · have hge : ε ≤ ‖η‖ := by simpa [Metric.mem_ball, dist_zero_right] using hη1
        have h0a : fderiv ℝ (scaledBump d ε) η = 0 := fderiv_scaledBump_eq_zero_of_ge d hε hge
        have h0b : fderiv ℝ (scaledBump d ε) (orthApply G η) = 0 :=
          fderiv_scaledBump_eq_zero_of_ge d hε (by rwa [haar_orthApply_norm])
        rw [h0a, h0b]; split_ifs <;> simp
    rw [hstep1]
    have hmpG : MeasurePreserving (orthToLinearIsometryEquiv G) volume volume :=
      (orthToLinearIsometryEquiv G).measurePreserving
    have hstep2 : ∫ η : EuclideanVec d,
        ((fderiv ℝ (scaledBump d ε) (orthApply G η) (orthApply G (eVec d b)) : ℝ) : ℂ) *
          u_ball (orthApply G η + t) =
        ∫ ζ : EuclideanVec d,
          ((fderiv ℝ (scaledBump d ε) ζ (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball (ζ + t) :=
      hmpG.integral_comp' (f := (orthToLinearIsometryEquiv G).toHomeomorph.toMeasurableEquiv)
        (g := fun ζ => ((fderiv ℝ (scaledBump d ε) ζ (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball (ζ + t))
    have hadd := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (EuclideanVec d)))
        (f := fun ξ => ((fderiv ℝ (scaledBump d ε) (ξ - t) (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball ξ) t
    simp only [add_sub_cancel_right] at hadd
    rw [hstep2, hadd, ← integral_neg, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hneg : - fderiv ℝ (scaledBump d ε) (ξ - t) (orthApply G (eVec d b)) =
        fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) := by
      have h1 := fderiv_scaledBump_neg d hε (t - ξ) (orthApply G (eVec d b))
      rw [neg_sub] at h1; linarith
    by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
    · rw [Set.indicator_of_mem hξ3, ← neg_mul, ← Complex.ofReal_neg, hneg]
    · rw [Set.indicator_of_notMem hξ3]
      have hge : ε ≤ ‖ξ - t‖ := by
        have h1 : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
        have h2 : ‖t‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hy2
        have htri : ‖ξ‖ ≤ ‖t‖ + ‖ξ - t‖ := by
          calc ‖ξ‖ = ‖t + (ξ - t)‖ := by abel_nf
            _ ≤ ‖t‖ + ‖ξ - t‖ := norm_add_le _ _
        linarith
      rw [fderiv_scaledBump_eq_zero_of_ge d hε hge]; simp
  ext a
  rw [orthApplyC_apply]
  change ∑ b : Fin d, ((orthApply G (eVec d b) a : ℝ) : ℂ) *
      (- ∫ η : EuclideanVec d,
        if hη : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          ((fderiv ℝ (scaledBump d ε) η (eVec d b) : ℝ) : ℂ) * u (ballTrivMk M hb_z η hη w_z)
        else 0) = _
  simp_rw [hterm_b]
  have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ξ => ((orthApply G (eVec d b) a : ℝ) : ℂ) *
        (((fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball ξ))
        (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) := fun b _ => by
    have hcont : Continuous (fun ξ : EuclideanVec d =>
        ((fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (orthApply G (eVec d b))).continuous.comp
        (((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num) |>.comp
          (continuous_const.sub continuous_id)))
    obtain ⟨B, hB⟩ := ((hasCompactSupport_scaledBump d hε).fderiv ℝ).exists_bound_of_continuous
      (((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num))
    have hm1 : Integrable (fun ξ => ((fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball ξ)
        (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) :=
      (hu_int.norm.const_mul (max B 0)).mono' (hcont.aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_real]
          have h1 : ‖fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b))‖ ≤ ‖fderiv ℝ (scaledBump d ε) (t - ξ)‖ * ‖orthApply G (eVec d b)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖orthApply G (eVec d b)‖ = 1 := by rw [haar_orthApply_norm]; simp [eVec]
          rw [h2, mul_one] at h1
          exact mul_le_mul_of_nonneg_right (h1.trans ((hB (t - ξ)).trans (le_max_left _ _))) (norm_nonneg _))
    exact hm1.const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_sum_finset _ _ hint_b]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hsum_v : ∑ b : Fin d, (orthApply G (eVec d b) a) • orthApply G (eVec d b) = eVec d a := by
    have h1 : ∑ b : Fin d, (orthApply G (eVec d b) a) • eVec d b = orthApply G⁻¹ (eVec d a) := by
      ext k
      have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) k)
        (fun b : Fin d => (orthApply G (eVec d b) a) • eVec d b) Finset.univ
      change (EuclideanSpace.proj (𝕜 := ℝ) k) (∑ b : Fin d, (orthApply G (eVec d b) a) • eVec d b) = _
      rw [hproj, Finset.sum_eq_single k]
      · change ((orthApply G (eVec d k) a) • eVec d k).ofLp k = orthApply G⁻¹ (eVec d a) k
        rw [PiLp.smul_apply, smul_eq_mul, eVec_apply, if_pos rfl, mul_one]
        have hin : orthApply G (eVec d k) a = ⟪orthApply G (eVec d k), eVec d a⟫_ℝ := (inner_eVec_right _ _).symm
        have hin2 : orthApply G⁻¹ (eVec d a) k = ⟪eVec d k, orthApply G⁻¹ (eVec d a)⟫_ℝ := by
          rw [real_inner_comm, inner_eVec_right]
        rw [hin, hin2]
        have hisom : ⟪orthApply G (eVec d k), orthApply G (orthApply G⁻¹ (eVec d a))⟫_ℝ =
            ⟪eVec d k, orthApply G⁻¹ (eVec d a)⟫_ℝ :=
          (orthToLinearIsometryEquiv G).inner_map_map _ _
        have hcan : orthApply G (orthApply G⁻¹ (eVec d a)) = eVec d a := by
          change (G.1 * G⁻¹.1).val (eVec d a) = eVec d a; simp
        rwa [hcan] at hisom
      · intro b _ hbk
        change ((orthApply G (eVec d b) a) • eVec d b).ofLp k = 0
        rw [PiLp.smul_apply, smul_eq_mul, eVec_apply, if_neg (Ne.symm hbk), mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    calc ∑ b : Fin d, (orthApply G (eVec d b) a) • orthApply G (eVec d b)
        = orthApply G (∑ b : Fin d, (orthApply G (eVec d b) a) • eVec d b) := by
            change _ = G.1.val (∑ b, _); rw [map_sum]
            exact Finset.sum_congr rfl fun b _ => (G.1.val.map_smul _ _).symm
      _ = orthApply G (orthApply G⁻¹ (eVec d a)) := by rw [h1]
      _ = eVec d a := by change (G.1 * G⁻¹.1).val (eVec d a) = eVec d a; simp
  have hsum_fd : ∑ b : Fin d, orthApply G (eVec d b) a * fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) =
      fderiv ℝ (scaledBump d ε) (t - ξ) (eVec d a) := by
    rw [← hsum_v, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  calc ∑ b : Fin d, ((orthApply G (eVec d b) a : ℝ) : ℂ) *
        (((fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball ξ)
      = ((∑ b : Fin d, orthApply G (eVec d b) a * fderiv ℝ (scaledBump d ε) (t - ξ) (orthApply G (eVec d b)) : ℝ) : ℂ) * u_ball ξ := by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    _ = ((fderiv ℝ (scaledBump d ε) (t - ξ) (eVec d a) : ℝ) : ℂ) * u_ball ξ := by rw [hsum_fd]

end RawMollifier

end PolyhedralBilliards

end
