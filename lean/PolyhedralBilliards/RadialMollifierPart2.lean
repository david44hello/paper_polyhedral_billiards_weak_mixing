-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.RadialMollifierPart1

/-!
# Radial Spatial Mollifier `S_ε` on `SM°` — Part 2: Symmetry, Weak Gradient, Harmonic Commutation & Smoothness

Builds on `RadialMollifierPart1` to establish the remaining properties of Lemma 2.5 on any
compact oriented flat polyhedral cone `d`-manifold `M : FlatConeMfd d hd` (`d ≥ 2`):
1. `integral_ballTriv`: Bochner integral formula on any global Euclidean ball `hb`.
2. `exists_finite_ball_partition_of_mollA`: finite Borel partition of `mollA M hne ε` into
   `ε / 2`-balls centered in `{ distToSigma ≥ (L - 1) ε }`.
3. `mollifyOp_symm_of_support` (Lemma 2.5(b)): `⟪u, mollifyOp ε g⟫_ℂ = ⟪mollifyOp ε u, g⟫_ℂ`
   whenever `g` vanishes a.e. off `mollA ε`.
4. `hasWeakGrad_mollifyOp`: `HasWeakGrad M (mollifyOp ε g) (mollifyGradOp ε g)` whenever `g`
   vanishes a.e. off `mollA ε`.
5. `projHarmonic_mollifyOp_comm`: `projHarmonic M j (mollifyOp ε u) = mollifyOp ε (projHarmonic M j u)`
   for all `u : Lp ℂ 2 ν` and all `j : ℕ`.
6. `projHarmonic_mollifyOp_mem_smooth`: `projHarmonic M j (mollifyOp ε g) ∈ SmoothScalarSubmodule M ν`
   whenever `g` vanishes a.e. off `mollA ε`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section RadialMollifierPart2

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-! ### Part 1: Bochner Integral on a Global Euclidean Ball & Partition of `mollA` -/

lemma moll_orthApply_inv_apply {d : ℕ} (Q : OrthGroup (EuclideanVec d)) (v : EuclideanVec d) :
    orthApply Q⁻¹ (orthApply Q v) = v := by
  unfold orthApply
  change (Q⁻¹.1 * Q.1).val v = v
  simp

lemma moll_orthApply_apply_inv {d : ℕ} (Q : OrthGroup (EuclideanVec d)) (v : EuclideanVec d) :
    orthApply Q (orthApply Q⁻¹ v) = v := by
  unfold orthApply
  change (Q.1 * Q⁻¹.1).val v = v
  simp

lemma moll_orthApply_norm {d : ℕ} (Q : OrthGroup (EuclideanVec d)) (v : EuclideanVec d) :
    ‖orthApply Q v‖ = ‖v‖ :=
  (orthToLinearIsometryEquiv Q).norm_map v

include hne hν_chart in
/-- Bochner integral on a global Euclidean ball `B_M(x, R)` for measurable `f : UnitTangent M → ℝ`
    with `f ≥ 0` and `Integrable f ν`. -/
lemma integral_ballTriv_real_nonneg {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    {f : UnitTangent M → ℝ} (hf_m : Measurable f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf_int : Integrable f ν) :
    ∫ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }, f z ∂ν =
      (M.core.vol Set.univ).toReal⁻¹ *
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f (ballTrivMk M hb q.1 hξ q.2) else 0)
          ∂((volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set μB := (volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)
  set F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℝ := fun q =>
    if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f (ballTrivMk M hb q.1 hξ q.2) else 0
  have hF_m : Measurable F := by
    let fC : UnitTangent M → ℂ := fun z => ((f z : ℝ) : ℂ)
    have hfC_m : Measurable fC := Complex.continuous_ofReal.measurable.comp hf_m
    have h1 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then fC (ballTrivMk M hb q.1 hξ q.2) else 0) :=
      measurable_ballTrivPullback M hb hfC_m
    have h2 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then fC (ballTrivMk M hb q.1 hξ q.2) else 0).re) :=
      Complex.continuous_re.measurable.comp h1
    convert h2 using 1
    funext q; dsimp only [F, fC]; split_ifs <;> simp
  have hF_nn : ∀ q, 0 ≤ F q := fun q => by dsimp only [F]; split_ifs; exact hf_nn _; exact le_rfl
  have hlint : ∫⁻ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R },
        ENNReal.ofReal (f z) ∂ν =
      (M.core.vol Set.univ)⁻¹ * ∫⁻ q, ENNReal.ofReal (F q) ∂μB := by
    rw [lintegral_ballTriv M hne hν_chart hb (fun z => ENNReal.ofReal (f z)) (ENNReal.measurable_ofReal.comp hf_m)]
    congr 1
    dsimp only [μB]
    rw [lintegral_prod (fun q => ENNReal.ofReal (F q)) (ENNReal.measurable_ofReal.comp hF_m).aemeasurable]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
    rw [dite_eq_left hξ]
    exact lintegral_congr fun w => by dsimp only [F]; rw [dite_eq_left hξ]
  have hL : ∫ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }, f z ∂ν =
      (∫⁻ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }, ENNReal.ofReal (f z) ∂ν).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_m.aestronglyMeasurable]
  have hR_eq : ∫ q, F q ∂μB = (∫⁻ q, ENNReal.ofReal (F q) ∂μB).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn) hF_m.aestronglyMeasurable
  rw [hL, hlint, ENNReal.toReal_mul, ENNReal.toReal_inv, ← hR_eq]

include hne hν_chart in
/-- Exact Bochner integral formula on a global Euclidean ball `B_M(x, R)` for `ℂ`-valued functions! -/
theorem integral_ballTriv {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    {f : UnitTangent M → ℂ} (hf_int : Integrable f ν)
    (hsupp : ∀ᵐ z ∂ν, (utProj M z).1 ∉ Metric.ball x.1 R → f z = 0) :
    ∫ z, f z ∂ν =
      ((M.core.vol Set.univ).toReal⁻¹ : ℂ) *
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f (ballTrivMk M hb q.1 hξ q.2) else 0)
          ∂((volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set μB := (volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)
  set B_ut : Set (UnitTangent M) := { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x.1 R }
  have hB_meas : MeasurableSet B_ut :=
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
  -- Pass to a measurable representative `f₀ =ᵐ f`
  set f₀ : UnitTangent M → ℂ := hf_int.aestronglyMeasurable.mk f
  have hf₀_m : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : f =ᵐ[ν] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ ν := hf_int.congr hf_ae
  -- Pullback in a ball trivialization preserves almost-everywhere equality on `μB`.
  have hpb_ae : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f (ballTrivMk M hb q.1 hξ q.2) else 0) =ᵐ[μB]
      fun q => if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f₀ (ballTrivMk M hb q.1 hξ q.2) else 0 := by
    have hnull_set : ν { z | f z ≠ f₀ z } = 0 := by simpa [Filter.EventuallyEq, ae_iff] using hf_ae
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_set
    have hvol_pos := vol_univ_pos M
    have hvol_ne_top := vol_univ_ne_top M hne
    have hlint := lintegral_ballTriv M hne hν_chart hb (N.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hN_meas)
    have hL0 : ∫⁻ z in B_ut, N.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ z in B_ut, N.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν
          ≤ ∫⁻ z, N.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ν N := by rw [lintegral_indicator hN_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
        _ = 0 := hN_zero
    rw [hL0] at hlint
    have hm_ind : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then
          N.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb q.1 hξ q.2) else 0) := by
      let indC : UnitTangent M → ℂ := N.indicator (fun _ => (1 : ℂ))
      have h1 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then indC (ballTrivMk M hb q.1 hξ q.2) else 0) :=
        measurable_ballTrivPullback M hb (measurable_const.indicator hN_meas)
      convert h1.eNorm using 1
      funext q; dsimp only [indC]; split_ifs with hξ
      · by_cases hm : ballTrivMk M hb q.1 hξ q.2 ∈ N <;> simp [Set.indicator, hm]
      · simp
    have hprod_0 : ∫⁻ q, (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then
        N.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb q.1 hξ q.2) else 0) ∂μB = 0 := by
      dsimp only [μB]
      rw [lintegral_prod _ hm_ind.aemeasurable]
      have h2 : (M.core.vol Set.univ)⁻¹ * ∫⁻ ξ in Metric.ball 0 R,
          ∫⁻ w, (if hξ : ξ ∈ Metric.ball 0 R then
            N.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb ξ hξ w) else 0) ∂(sphereProbMeasure d) ∂volume = 0 := by
        have hswap : ∫⁻ ξ in Metric.ball 0 R,
            ∫⁻ w, (if hξ : ξ ∈ Metric.ball 0 R then
              N.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb ξ hξ w) else 0) ∂(sphereProbMeasure d) ∂volume =
            ∫⁻ ξ in Metric.ball 0 R,
              (if hξ : ξ ∈ Metric.ball 0 R then
                ∫⁻ w, N.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb ξ hξ w) ∂(sphereProbMeasure d) else 0) ∂volume := by
          refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
          rw [dite_eq_left hξ]; exact lintegral_congr fun w => by rw [dite_eq_left hξ]
        rw [hswap]; exact hlint.symm
      rcases mul_eq_zero.mp h2 with hinv | hzero
      · exact absurd hinv (ENNReal.inv_ne_zero.mpr hvol_ne_top)
      · exact hzero
    have hae0 := (lintegral_eq_zero_iff hm_ind).mp hprod_0
    filter_upwards [hae0] with q hq
    split_ifs with hξ
    · rw [dite_eq_left hξ] at hq
      by_contra hne_q
      have hmem : ballTrivMk M hb q.1 hξ q.2 ∈ N := hN_sub hne_q
      rw [Set.indicator_of_mem hmem] at hq
      exact one_ne_zero hq
    · rfl
  -- Prove for `g : UnitTangent M → ℝ` measurable and integrable
  have hreal : ∀ (g : UnitTangent M → ℝ), Measurable g → Integrable g ν →
      ∫ z in B_ut, g z ∂ν =
        (M.core.vol Set.univ).toReal⁻¹ *
          ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then g (ballTrivMk M hb q.1 hξ q.2) else 0) ∂μB := by
    intro g hg_m hg_int
    let gp : UnitTangent M → ℝ := fun z => max (g z) 0
    let gm : UnitTangent M → ℝ := fun z => max (-g z) 0
    have hgp_m : Measurable gp := hg_m.max measurable_const
    have hgm_m : Measurable gm := hg_m.neg.max measurable_const
    have hgp_int : Integrable gp ν := hg_int.pos_part
    have hgm_int : Integrable gm ν := hg_int.neg.pos_part
    have hg_split : g = fun z => gp z - gm z := by
      funext z; dsimp only [gp, gm]; rcases le_total 0 (g z) with h | h <;> simp [max_eq_left, max_eq_right, h, neg_nonpos.mpr, neg_nonneg.mpr]
    have hG_int : ∀ (h : UnitTangent M → ℝ), Measurable h → (∀ z, 0 ≤ h z) → Integrable h ν →
        Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then h (ballTrivMk M hb q.1 hξ q.2) else 0) μB := by
      intro h hh_m hh_nn hh_int
      have hm_h : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then h (ballTrivMk M hb q.1 hξ q.2) else 0) := by
        let hC : UnitTangent M → ℂ := fun z => ((h z : ℝ) : ℂ)
        have hhC_m : Measurable hC := Complex.continuous_ofReal.measurable.comp hh_m
        have h1 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then hC (ballTrivMk M hb q.1 hξ q.2) else 0) :=
          measurable_ballTrivPullback M hb hhC_m
        have h2 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then hC (ballTrivMk M hb q.1 hξ q.2) else 0).re) :=
          Complex.continuous_re.measurable.comp h1
        convert h2 using 1
        funext q; dsimp only [hC]; split_ifs <;> simp
      refine ⟨hm_h.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hlint := lintegral_ballTriv M hne hν_chart hb (fun z => ENNReal.ofReal (h z)) (ENNReal.measurable_ofReal.comp hh_m)
      have hfin : ∫⁻ z in B_ut, ENNReal.ofReal (h z) ∂ν < ⊤ := by
        calc ∫⁻ z in B_ut, ENNReal.ofReal (h z) ∂ν
            ≤ ∫⁻ z, ‖h z‖ₑ ∂ν := by
              refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun z => ?_)
              rw [Real.eNorm_eq_ofReal (hh_nn z)]
          _ < ⊤ := hh_int.2
      rw [hlint] at hfin
      have hprod_lt : ∫⁻ q, ENNReal.ofReal (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then h (ballTrivMk M hb q.1 hξ q.2) else 0) ∂μB < ⊤ := by
        dsimp only [μB]
        rw [lintegral_prod (fun q => ENNReal.ofReal (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then h (ballTrivMk M hb q.1 hξ q.2) else 0))
          (ENNReal.measurable_ofReal.comp hm_h).aemeasurable]
        have heq_l : ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
            ∫⁻ w, ENNReal.ofReal (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then h (ballTrivMk M hb ξ hξ w) else 0)
              ∂(sphereProbMeasure d) ∂volume =
            ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
              (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
                ∫⁻ w, ENNReal.ofReal (h (ballTrivMk M hb ξ hξ w)) ∂(sphereProbMeasure d) else 0) ∂volume := by
          refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
          rw [dite_eq_left hξ]; exact lintegral_congr fun w => by rw [dite_eq_left hξ]
        rw [heq_l]
        by_contra hge; rw [not_lt, top_le_iff] at hge
        rw [hge, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (vol_univ_ne_top M hne))] at hfin
        exact lt_irrefl ⊤ hfin
      refine lt_of_le_of_lt (lintegral_mono fun q => ?_) hprod_lt
      dsimp only; split_ifs with hξ
      · rw [Real.eNorm_eq_ofReal (hh_nn _)]
      · simp
    have h1 := integral_ballTriv_real_nonneg M hne hν_chart hb hgp_m (fun z => le_max_right _ _) hgp_int
    have h2 := integral_ballTriv_real_nonneg M hne hν_chart hb hgm_m (fun z => le_max_right _ _) hgm_int
    have hL : ∫ z in B_ut, g z ∂ν = (∫ z in B_ut, gp z ∂ν) - (∫ z in B_ut, gm z ∂ν) := by
      conv_lhs => rw [hg_split]
      exact integral_sub hgp_int.integrableOn hgm_int.integrableOn
    have hR : ∫ q, (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then g (ballTrivMk M hb q.1 hξ q.2) else 0) ∂μB =
        (∫ q, (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then gp (ballTrivMk M hb q.1 hξ q.2) else 0) ∂μB) -
        (∫ q, (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then gm (ballTrivMk M hb q.1 hξ q.2) else 0) ∂μB) := by
      have heq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then g (ballTrivMk M hb q.1 hξ q.2) else 0) =
          fun (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) =>
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then gp (ballTrivMk M hb q.1 hξ q.2) else 0) -
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then gm (ballTrivMk M hb q.1 hξ q.2) else 0) := by
        funext q; split_ifs with hξ
        · exact congrFun hg_split _
        · simp
      rw [heq, integral_sub (hG_int gp hgp_m (fun _ => le_max_right _ _) hgp_int)
        (hG_int gm hgm_m (fun _ => le_max_right _ _) hgm_int)]
    rw [hL, h1, h2, hR, mul_sub]
  -- Combine real and imaginary parts of `f₀`
  have hf_eq_B : ∫ z, f z ∂ν = ∫ z in B_ut, f₀ z ∂ν := by
    rw [integral_congr_ae hf_ae, ← integral_indicator hB_meas]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hsupp] with z h1 h2
    by_cases hz : z ∈ B_ut
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, ← h1, h2 hz]
  rw [hf_eq_B, integral_congr_ae hpb_ae]
  have hF_int : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f₀ (ballTrivMk M hb q.1 hξ q.2) else 0) μB := by
    let fB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then f₀ (ballTrivMk M hb q.1 hξ q.2) else 0
    have hfB_m : Measurable fB := measurable_ballTrivPullback M hb hf₀_m
    refine ⟨hfB_m.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hlint := lintegral_ballTriv M hne hν_chart hb (fun z => ‖f₀ z‖ₑ) hf₀_m.eNorm
    have hfin : ∫⁻ z in B_ut, ‖f₀ z‖ₑ ∂ν < ⊤ := lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hf₀_int.2
    rw [hlint] at hfin
    dsimp only [μB]
    rw [lintegral_prod (fun q => ‖fB q‖ₑ) hfB_m.eNorm.aemeasurable]
    have heq_l : ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
        ∫⁻ w, ‖fB (ξ, w)‖ₑ ∂(sphereProbMeasure d) ∂volume =
        ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
          (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
            ∫⁻ w, ‖f₀ (ballTrivMk M hb ξ hξ w)‖ₑ ∂(sphereProbMeasure d) else 0) ∂volume := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
      rw [dite_eq_left hξ]; exact lintegral_congr fun w => by dsimp only [fB]; rw [dite_eq_left hξ]
    rw [heq_l]
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (vol_univ_ne_top M hne))] at hfin
    exact lt_irrefl ⊤ hfin
  apply Complex.ext
  · rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf₀_int.integrableOn,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hF_int]
    have hre := hreal (fun z => (f₀ z).re) (Complex.continuous_re.measurable.comp hf₀_m) (Complex.reCLM.integrable_comp hf₀_int)
    refine hre.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun q => by
      dsimp only [Complex.reCLM_apply]; split_ifs <;> simp)))
  · rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hf₀_int.integrableOn,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hF_int]
    have him := hreal (fun z => (f₀ z).im) (Complex.continuous_im.measurable.comp hf₀_m) (Complex.imCLM.integrable_comp hf₀_int)
    refine him.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun q => by
      dsimp only [Complex.imCLM_apply]; split_ifs <;> simp)))

/-- Finite disjoint Borel partition of `mollA M hne ε` into `ε / 2`-balls centered in
    `{ x : MReg M | ((mollL M hne : ℝ) - 1) * ε ≤ distToSigma M x }`. -/
lemma exists_finite_ball_partition_of_mollA {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (x : Fin N → MReg M) (E : Fin N → Set (UnitTangent M)),
      (∀ i, ((mollL M hne : ℝ) - 1) * ε ≤ distToSigma M (x i)) ∧
      (∀ i, MeasurableSet (E i)) ∧
      (∀ i, E i ⊆ { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 2) }) ∧
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (⋃ i, E i = { z : UnitTangent M | utProj M z ∈ mollA M hne ε }) := by
  let K : Set M.core.Carrier := { p | ((mollL M hne : ℝ) - 1) * ε ≤ regularScale p M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (((mollL M hne : ℝ) - 1) * ε)
  have hK_reg : ∀ p ∈ K, p ∉ M.core.Sigma := fun p hp hmem => by
    have hL : (12 : ℝ) ≤ (mollL M hne : ℝ) := by
      have hk := mollK_ge_ten M hne; unfold mollL; exact_mod_cast (by omega : 12 ≤ mollK M hne + 2)
    have h0 : ((mollL M hne : ℝ) - 1) * ε ≤ 0 := by
      have hp' : ((mollL M hne : ℝ) - 1) * ε ≤ regularScale p M.core.Sigma := hp
      rwa [regularScale_zero_of_mem hmem] at hp'
    nlinarith
  have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (ε / 2) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨S, hS⟩ := hK_comp.elim_finite_subcover (fun p : K => Metric.ball p.1 (ε / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let e := S.equivFin
  let N := S.card
  let x : Fin N → MReg M := fun i => ⟨(e.symm i).1.1, hK_reg (e.symm i).1.1 (e.symm i).1.2⟩
  let E : Fin N → Set (UnitTangent M) := fun i =>
    { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 2) ∧
      (∀ j : Fin N, j < i → (utProj M z).1 ∉ Metric.ball (x j).1 (ε / 2)) ∧
      utProj M z ∈ mollA M hne ε }
  refine ⟨N, x, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (e.symm i).1.2
  · intro i
    have h1 : MeasurableSet { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 2) } :=
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
    have h2 : MeasurableSet { z : UnitTangent M | ∀ j : Fin N, j < i → (utProj M z).1 ∉ Metric.ball (x j).1 (ε / 2) } := by
      have heq : { z : UnitTangent M | ∀ j : Fin N, j < i → (utProj M z).1 ∉ Metric.ball (x j).1 (ε / 2) } =
          ⋂ j : Fin N, ⋂ (_ : j < i), { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x j).1 (ε / 2) }ᶜ := by
        ext z; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        ((continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet).compl
    exact h1.inter (h2.inter (measurableSet_mollA_ut M hne ε))
  · intro i z hz; exact hz.1
  · intro i j hij
    rw [Set.disjoint_left]; intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2.1 i hlt hzi.1
    · exact hzi.2.1 j hgt hzj.1
  · ext z; simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi⟩; exact hi.2.2
    · intro hzA
      have hzK : (utProj M z).1 ∈ K := by
        show ((mollL M hne : ℝ) - 1) * ε ≤ regularScale (utProj M z).1 M.core.Sigma
        have hzA' : (mollL M hne : ℝ) * ε ≤ regularScale (utProj M z).1 M.core.Sigma := hzA
        linarith
      have hex : ∃ i : Fin N, (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 2) := by
        have hm := hS hzK
        simp only [Set.mem_iUnion] at hm
        obtain ⟨p, hpS, hball⟩ := hm
        refine ⟨e ⟨p, hpS⟩, ?_⟩
        simpa [x, e] using hball
      let P : ℕ → Prop := fun k => ∃ hk : k < N, (utProj M z).1 ∈ Metric.ball (x ⟨k, hk⟩).1 (ε / 2)
      have hP : ∃ k, P k := by obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩
      let k₀ := Nat.find hP
      have hk₀ := Nat.find_spec hP
      refine ⟨⟨k₀, hk₀.1⟩, hk₀.2, ?_, hzA⟩
      intro j hj hmem
      exact Nat.find_min hP hj ⟨j.2, hmem⟩

/-- Decompose any `g : Lp ℂ 2 ν` supported on `mollA M hne ε` into a finite sum of ball-supported pieces. -/
lemma lp_eq_sum_ball_partition {ε : ℝ} (hε : 0 < ε) (g : Lp ℂ 2 ν)
    (hg : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → g z = 0)
    {N : ℕ} {E : Fin N → Set (UnitTangent M)}
    (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hE_union : ⋃ i, E i = { z : UnitTangent M | utProj M z ∈ mollA M hne ε }) :
    g = ∑ i : Fin N, lpIndicator g (hE_meas i) := by
  apply Lp.ext
  have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin N)) (fun i => lpIndicator g (hE_meas i))
  have hall := ae_all_iff.mpr fun i : Fin N => lpIndicator_coeFn g (hE_meas i)
  filter_upwards [hg, hsum_ae, hall] with z hzg hsum hind
  rw [hsum]
  by_cases hzA : utProj M z ∈ mollA M hne ε
  · have hmem : z ∈ ⋃ i, E i := by rw [hE_union]; exact hzA
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
    rw [Finset.sum_eq_single i₀]
    · rw [hind i₀, Set.indicator_of_mem hi₀]
    · intro j _ hji
      rw [hind j, Set.indicator_of_notMem (Set.disjoint_left.mp (hE_disj i₀ j hji.symm) hi₀)]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rw [hzg hzA]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    have hnot : z ∉ E i := fun hm => by
      have hmem : z ∈ { w : UnitTangent M | utProj M w ∈ mollA M hne ε } := by
        rw [← hE_union]; exact Set.mem_iUnion.mpr ⟨i, hm⟩
      exact hzA hmem
    rw [hind i, Set.indicator_of_notMem hnot]

/-- Distance helper: any point within `2 * ε` of `x₀` with `distToSigma x₀ ≥ (L - 1) ε` lies in `mollD ε`! -/
lemma ballPt_mem_mollD_of_dist_ge {ε : ℝ} (hε : 0 < ε) {x₀ : MReg M}
    (hx₀ : ((mollL M hne : ℝ) - 1) * ε ≤ distToSigma M x₀)
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 (4 * ε) (by positivity))
    {y : EuclideanVec d} (hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)) :
    ballPt M hb y (Metric.ball_subset_ball (by linarith) hy2) ∈ mollD M hne ε := by
  have hy4 : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hy2
  have hd : dist (ballPt M hb y hy4).1 x₀.1 < 2 * ε := by
    have h1 := ballIso_symm_dist M hb ⟨y, hy4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
    have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
      rw [← ballIso_center M hb, Equiv.symm_apply_apply]
    rw [h0] at h1
    simpa [ballPt, dist_zero_right, Metric.mem_ball] using h1.trans_lt (Metric.mem_ball.mp hy2)
  have hlip := regularScale_le_regularScale_add_dist (x := x₀.1) (y := (ballPt M hb y hy4).1) (s := M.core.Sigma)
  have hL_eq : (mollL M hne : ℝ) = (mollK M hne : ℝ) + 2 := by unfold mollL; push_cast; rfl
  show ((mollK M hne : ℝ) - 2) * ε < regularScale (ballPt M hb y hy4).1 M.core.Sigma
  have hx₀' : ((mollK M hne : ℝ) + 2 - 1) * ε ≤ regularScale x₀.1 M.core.Sigma := by
    rw [← hL_eq]; exact hx₀
  rw [dist_comm] at hd
  linarith

lemma mem_mollD_of_dist_ge {ε : ℝ} (hε : 0 < ε) {x₀ : MReg M}
    (hx₀ : ((mollL M hne : ℝ) - 1) * ε ≤ distToSigma M x₀) :
    x₀ ∈ mollD M hne ε := by
  have hL_eq : (mollL M hne : ℝ) = (mollK M hne : ℝ) + 2 := by unfold mollL; push_cast; rfl
  show ((mollK M hne : ℝ) - 2) * ε < distToSigma M x₀
  rw [hL_eq] at hx₀; linarith

/-! ### Part 2: Symmetry of `mollifyOp` on `mollA ε` (Lemma 2.5(b)) -/

include hne hν_chart in
/-- Single-ball symmetry of `mollifyOp`: if `g` vanishes a.e. outside `Metric.ball x₀.1 (ε / 2)`
    where `distToSigma M x₀ ≥ (L - 1) ε`, then `⟪u, mollifyOp ε g⟫_ℂ = ⟪mollifyOp ε u, g⟫_ℂ`! -/
private lemma mollifyOp_symm_of_ball {ε : ℝ} (hε : 0 < ε) {x₀ : MReg M}
    (hx₀ : ((mollL M hne : ℝ) - 1) * ε ≤ distToSigma M x₀)
    (u g : Lp ℂ 2 ν)
    (hg_supp : ∀ᵐ z ∂ν, (utProj M z).1 ∉ Metric.ball x₀.1 (ε / 2) → g z = 0) :
    ⟪u, mollifyOp M hne hν_chart ε hε g⟫_ℂ = ⟪mollifyOp M hne hν_chart ε hε u, g⟫_ℂ := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (2 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hx₀D : x₀ ∈ mollD M hne ε := mem_mollD_of_dist_ge M hne hε hx₀
  set hb := ballAtD M hne hε hx₀D
  -- Replace `g` by a measurable representative `g₀` that vanishes EVERYWHERE outside `ball x₀.1 (ε / 2)`!
  let B_half_ut : Set (UnitTangent M) := { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀.1 (ε / 2) }
  have hB_half_m : MeasurableSet B_half_ut :=
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
  set u₀ : UnitTangent M → ℂ := lpMeasRep M u
  let g₀ : UnitTangent M → ℂ := B_half_ut.indicator (lpMeasRep M g)
  have hu₀_m : Measurable u₀ := measurable_lpMeasRep M u
  have hg₀_m : Measurable g₀ := (measurable_lpMeasRep M g).indicator hB_half_m
  have hg₀_ae : g₀ =ᵐ[ν] lpMeasRep M g := by
    filter_upwards [hg_supp, lpMeasRep_ae_eq M g] with z hz1 hz2
    dsimp only [g₀]
    by_cases hm : z ∈ B_half_ut
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, ← hz2, hz1 hm]
  have hSg_ae : (mollifyOp M hne hν_chart ε hε g : UnitTangent M → ℂ) =ᵐ[ν] rawMollify M hne hε g₀ :=
    (mollifyOp_coeFn M hne hν_chart hε g).trans
      (rawMollify_ae_congr M hne hν_chart hε hg₀_m (measurable_lpMeasRep M g)
        ((memLp_lpMeasRep M g).ae_eq hg₀_ae.symm) (memLp_lpMeasRep M g) hg₀_ae).symm
  have hSu_ae : (mollifyOp M hne hν_chart ε hε u : UnitTangent M → ℂ) =ᵐ[ν] rawMollify M hne hε u₀ :=
    mollifyOp_coeFn M hne hν_chart hε u
  -- Note: `rawMollify ε g₀` vanishes EVERYWHERE outside `ball x₀.1 (2 * ε)`!
  have hSg_supp : ∀ z : UnitTangent M, (utProj M z).1 ∉ Metric.ball x₀.1 (2 * ε) → rawMollify M hne hε g₀ z = 0 := by
    intro z hz
    unfold rawMollify
    split_ifs with hzD
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [Pi.zero_apply]
      split_ifs with hξ4
      · by_cases hξ1 : ‖ξ‖ < ε
        · have hd1 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 (utProj M z).1 < ε := by
            have h1 := ballIso_symm_dist M (ballAtD M hne hε hzD) ⟨ξ, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
            have h0 : ((ballIso M (ballAtD M hne hε hzD)).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = (utProj M z).1 := by
              rw [← ballIso_center M (ballAtD M hne hε hzD), Equiv.symm_apply_apply]
            rw [h0] at h1
            change dist ((ballIso M (ballAtD M hne hε hzD)).symm ⟨ξ, hξ4⟩).1 (utProj M z).1 < ε
            rw [h1]; simpa [dist_zero_right] using hξ1
          have hnot : ballTrivMk M (ballAtD M hne hε hzD) ξ hξ4
              (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2 ∉ B_half_ut := by
            intro hmem
            have h2 : 2 * ε ≤ dist (utProj M z).1 x₀.1 := by simpa [Metric.mem_ball] using hz
            have h3 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1 < ε / 2 := Metric.mem_ball.mp hmem
            have htri := dist_triangle (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1
            rw [dist_comm (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1] at htri
            linarith
          have hg0_zero : g₀ (ballTrivMk M (ballAtD M hne hε hzD) ξ hξ4
              (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2) = 0 :=
            Set.indicator_of_notMem hnot _
          rw [hg0_zero, mul_zero]
        · rw [scaledBump_eq_zero_of_ge d hε (not_lt.mp hξ1)]; simp
      · rfl
    · rfl
  -- Restrict `hb` to radius `2 * ε` for `integral_ballTriv`!
  have hb2 : HasGlobalEuclideanBall d M.core.Sigma x₀.1 (2 * ε) (by positivity) :=
    restrict_globalEuclideanBall M hb (by positivity) (by linarith)
  set μ2 := (volume.restrict (Metric.ball (0 : EuclideanVec d) (2 * ε))).prod (sphereProbMeasure d)
  -- Express both inner products as integrals on `ball 0 (4 * ε)` via `integral_ballTriv M hb`!
  set μ4 := (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hL_ball : ⟪u, mollifyOp M hne hν_chart ε hε g⟫_ℂ =
      ((M.core.vol Set.univ).toReal⁻¹ : ℂ) *
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (if hη : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) then
            rawMollify M hne hε g₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hη) q.2) *
              conj (u₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hη) q.2))
          else 0) ∂μ4 := by
    rw [L2.inner_def]
    have hae : (fun z => ⟪(u : UnitTangent M → ℂ) z, (mollifyOp M hne hν_chart ε hε g : UnitTangent M → ℂ) z⟫_ℂ) =ᵐ[ν]
        fun z => rawMollify M hne hε g₀ z * conj (u₀ z) := by
      filter_upwards [lpMeasRep_ae_eq M u, hSg_ae] with z h1 h2
      rw [RCLike.inner_apply, h1, h2]
    have hint : Integrable (fun z => rawMollify M hne hε g₀ z * conj (u₀ z)) ν :=
      (L2.integrable_inner (𝕜 := ℂ) u (mollifyOp M hne hν_chart ε hε g)).congr hae
    have hsupp4 : ∀ᵐ z ∂ν, (utProj M z).1 ∉ Metric.ball x₀.1 (4 * ε) → rawMollify M hne hε g₀ z * conj (u₀ z) = 0 :=
      Eventually.of_forall fun z hz => by
        rw [hSg_supp z (fun h2 => hz (Metric.ball_subset_ball (by linarith) h2)), zero_mul]
    rw [integral_congr_ae hae, integral_ballTriv M hne hν_chart hb hint hsupp4]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    by_cases hη2 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)
    · have hη4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hη2
      rw [dite_eq_left hη4, dite_eq_left hη2]
    · rw [dite_eq_right hη2]
      by_cases hη4 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
      · rw [dite_eq_left hη4]
        have hnot2 : (utProj M (ballTrivMk M hb q.1 hη4 q.2)).1 ∉ Metric.ball x₀.1 (2 * ε) := by
          intro hm
          have h1 := ballIso_symm_dist M hb ⟨q.1, hη4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
          have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
            rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          rw [h0] at h1
          have hlt : dist q.1 0 < 2 * ε := by
            rw [← h1]; exact Metric.mem_ball.mp hm
          exact hη2 (Metric.mem_ball.mpr hlt)
        rw [hSg_supp _ hnot2, zero_mul]
      · rw [dite_eq_right hη4]
  have hR_ball : ⟪mollifyOp M hne hν_chart ε hε u, g⟫_ℂ =
      ((M.core.vol Set.univ).toReal⁻¹ : ℂ) *
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) then
            g₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hξ) q.2) *
              conj (rawMollify M hne hε u₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hξ) q.2))
          else 0) ∂μ4 := by
    rw [L2.inner_def]
    have hae : (fun z => ⟪(mollifyOp M hne hν_chart ε hε u : UnitTangent M → ℂ) z, (g : UnitTangent M → ℂ) z⟫_ℂ) =ᵐ[ν]
        fun z => g₀ z * conj (rawMollify M hne hε u₀ z) := by
      filter_upwards [lpMeasRep_ae_eq M g, hg₀_ae, hSu_ae] with z h1 h2 h3
      rw [RCLike.inner_apply, h1, ← h2, h3]
    have hint : Integrable (fun z => g₀ z * conj (rawMollify M hne hε u₀ z)) ν :=
      (L2.integrable_inner (𝕜 := ℂ) (mollifyOp M hne hν_chart ε hε u) g).congr hae
    have hsupp4 : ∀ᵐ z ∂ν, (utProj M z).1 ∉ Metric.ball x₀.1 (4 * ε) → g₀ z * conj (rawMollify M hne hε u₀ z) = 0 :=
      Eventually.of_forall fun z hz => by
        have hnot : z ∉ B_half_ut := fun h => hz (Metric.ball_subset_ball (by linarith) h)
        dsimp only [g₀]; rw [Set.indicator_of_notMem hnot, zero_mul]
    rw [integral_congr_ae hae, integral_ballTriv M hne hν_chart hb hint hsupp4]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    by_cases hξ2 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)
    · have hξ4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hξ2
      rw [dite_eq_left hξ4, dite_eq_left hξ2]
    · rw [dite_eq_right hξ2]
      by_cases hξ4 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
      · rw [dite_eq_left hξ4]
        have hnot : ballTrivMk M hb q.1 hξ4 q.2 ∉ B_half_ut := by
          intro hm
          have h1 := ballIso_symm_dist M hb ⟨q.1, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
          have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
            rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          rw [h0] at h1
          have hlt : dist q.1 0 < 2 * ε := by
            rw [← h1]; exact (Metric.mem_ball.mp hm).trans (by linarith)
          exact hξ2 (Metric.mem_ball.mpr hlt)
        dsimp only [g₀]; rw [Set.indicator_of_notMem hnot, zero_mul]
      · rw [dite_eq_right hξ4]
  rw [hL_ball, hR_ball]; congr 1
  -- Set up Fubini on `(η, ξ, w) ∈ B(0, 3ε) × B(0, 3ε) × S^{d-1}`!
  let uB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
    if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0
  let gB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
    if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then g₀ (ballTrivMk M hb q.1 hξ q.2) else 0
  have huB_m : Measurable uB := measurable_ballTrivPullback M hb hu₀_m
  have hgB_m : Measurable gB := measurable_ballTrivPullback M hb hg₀_m
  have huB_mem := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hu₀_m (memLp_lpMeasRep M u)).1
  have hgB_mem := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hg₀_m ((memLp_lpMeasRep M g).ae_eq hg₀_ae.symm)).1
  have hgB_zero_ge : ∀ (ξ : EuclideanVec d) (w : Metric.sphere (0 : EuclideanVec d) 1),
      ε / 2 ≤ ‖ξ‖ → gB (ξ, w) = 0 := fun ξ w hge => by
    dsimp only [gB]; split_ifs with hξ4
    · have hnot : ballTrivMk M hb ξ hξ4 w ∉ B_half_ut := by
        intro hm
        have h1 := ballIso_symm_dist M hb ⟨ξ, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
        have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
          rw [← ballIso_center M hb, Equiv.symm_apply_apply]
        rw [h0] at h1
        have hlt : ‖ξ‖ < ε / 2 := by rw [← dist_zero_right, ← h1]; exact Metric.mem_ball.mp hm
        linarith
      exact Set.indicator_of_notMem hnot _
    · rfl
  -- Boundedness of `scaledBump d ε`
  obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
  -- Joint integrability of `(η, ξ) ↦ ρ_ε(η - ξ) * gB (ξ, w) * conj (uB (η, w))` for a.e. `w`!
  have hu_fib := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hu₀_m (memLp_lpMeasRep M u)).2
  have hg_fib := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hg₀_m ((memLp_lpMeasRep M g).ae_eq hg₀_ae.symm)).2
  -- Swap `μ4` to `∫ w, ∫ η` on both sides!
  have hL_int : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hη : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) then
        rawMollify M hne hε g₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hη) q.2) *
          conj (u₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hη) q.2))
      else 0) μ4 := by
    have hSg_mem := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb
      (measurable_rawMollify M hne hε hg₀_m)
      (memLp_rawMollify M hne hν_chart hε hg₀_m ((memLp_lpMeasRep M g).ae_eq hg₀_ae.symm)).1).1
    have hu_conj : MemLp (fun q => conj (uB q)) 2 μ4 :=
      huB_mem.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable huB_mem.aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp [uB])
    have hprod := hSg_mem.integrable_mul hu_conj
    refine hprod.congr (Eventually.of_forall fun q => ?_)
    change (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
        rawMollify M hne hε g₀ (ballTrivMk M hb q.1 hξ q.2) else 0) * conj (uB q) = _
    dsimp only [uB]
    by_cases hη2 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)
    · have hη4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hη2
      rw [dite_eq_left hη4, dite_eq_left hη4, dite_eq_left hη2]
    · rw [dite_eq_right hη2]
      by_cases hη4 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
      · rw [dite_eq_left hη4, dite_eq_left hη4]
        have hnot2 : (utProj M (ballTrivMk M hb q.1 hη4 q.2)).1 ∉ Metric.ball x₀.1 (2 * ε) := by
          intro hm
          have h1 := ballIso_symm_dist M hb ⟨q.1, hη4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
          have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
            rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          rw [h0] at h1
          exact hη2 (Metric.mem_ball.mpr (by rw [← h1]; exact Metric.mem_ball.mp hm))
        rw [hSg_supp _ hnot2, zero_mul]
      · rw [dite_eq_right hη4, zero_mul]
  have hR_int : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) then
        g₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hξ) q.2) *
          conj (rawMollify M hne hε u₀ (ballTrivMk M hb q.1 (Metric.ball_subset_ball (by linarith) hξ) q.2))
      else 0) μ4 := by
    have hSu_mem := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb
      (measurable_rawMollify M hne hε hu₀_m)
      (memLp_rawMollify M hne hν_chart hε hu₀_m (memLp_lpMeasRep M u)).1).1
    let SuB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
        rawMollify M hne hε u₀ (ballTrivMk M hb q.1 hξ q.2) else 0
    have hSu_conj : MemLp (fun q => conj (SuB q)) 2 μ4 :=
      hSu_mem.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable hSu_mem.aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp [SuB])
    have hprod := hgB_mem.integrable_mul hSu_conj
    refine hprod.congr (Eventually.of_forall fun q => ?_)
    change gB q * conj (SuB q) = _
    dsimp only [gB, SuB]
    by_cases hξ2 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)
    · have hξ4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hξ2
      rw [dite_eq_left hξ4, dite_eq_left hξ4, dite_eq_left hξ2]
    · rw [dite_eq_right hξ2]
      by_cases hξ4 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
      · rw [dite_eq_left hξ4, dite_eq_left hξ4]
        have hnot : ballTrivMk M hb q.1 hξ4 q.2 ∉ B_half_ut := by
          intro hm
          have h1 := ballIso_symm_dist M hb ⟨q.1, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
          have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
            rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          rw [h0] at h1
          exact hξ2 (Metric.mem_ball.mpr (by rw [← h1]; exact (Metric.mem_ball.mp hm).trans (by linarith)))
        dsimp only [g₀]; rw [Set.indicator_of_notMem hnot, zero_mul]
      · rw [dite_eq_right hξ4, zero_mul]
  rw [integral_prod_symm _ hL_int, integral_prod_symm _ hR_int]
  refine integral_congr_ae ?_
  filter_upwards [hu_fib, hg_fib] with w hwu hwg
  -- At fixed `w`, both sides are double integrals on `B(0, 3ε) × B(0, 3ε)`!
  set μ3 := volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))
  have hwu3 : Integrable (fun η => uB (η, w)) μ3 :=
    hwu.mono_set (Metric.ball_subset_ball (by linarith))
  have hwg3 : Integrable (fun ξ => gB (ξ, w)) μ3 :=
    hwg.mono_set (Metric.ball_subset_ball (by linarith))
  have hjoint : Integrable (fun p : EuclideanVec d × EuclideanVec d =>
      ((scaledBump d ε (p.1 - p.2) : ℝ) : ℂ) * gB (p.2, w) * conj (uB (p.1, w))) (μ3.prod μ3) := by
    have hmeas_j : Measurable (fun p : EuclideanVec d × EuclideanVec d =>
        ((scaledBump d ε (p.1 - p.2) : ℝ) : ℂ) * gB (p.2, w) * conj (uB (p.1, w))) :=
      ((Complex.continuous_ofReal.measurable.comp ((contDiff_scaledBump d ε).continuous.measurable.comp
        (continuous_fst.sub continuous_snd).measurable)).mul
        (hgB_m.comp (measurable_snd.prodMk measurable_const))).mul
        (Complex.continuous_conj.measurable.comp (huB_m.comp (measurable_fst.prodMk measurable_const)))
    have hprod_int : Integrable (fun p : EuclideanVec d × EuclideanVec d =>
        ‖uB (p.1, w)‖ * ‖gB (p.2, w)‖) (μ3.prod μ3) := hwu3.norm.mul_prod hwg3.norm
    refine (hprod_int.const_mul (max Bρ 0)).mono' hmeas_j.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj]
    have h1 : ‖scaledBump d ε (p.1 - p.2)‖ ≤ max Bρ 0 := (hBρ _).trans (le_max_left _ _)
    calc ‖scaledBump d ε (p.1 - p.2)‖ * ‖gB (p.2, w)‖ * ‖uB (p.1, w)‖
        ≤ max Bρ 0 * ‖gB (p.2, w)‖ * ‖uB (p.1, w)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
      _ = max Bρ 0 * (‖uB (p.1, w)‖ * ‖gB (p.2, w)‖) := by ring
  -- Rewrite LHS as `∫ p, ... ∂(μ3.prod μ3)`
  have hLHS : ∫ η in Metric.ball (0 : EuclideanVec d) (4 * ε),
      (if hη : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) then
        rawMollify M hne hε g₀ (ballTrivMk M hb η (Metric.ball_subset_ball (by linarith) hη) w) *
          conj (u₀ (ballTrivMk M hb η (Metric.ball_subset_ball (by linarith) hη) w))
      else 0) =
      ∫ p : EuclideanVec d × EuclideanVec d,
        ((scaledBump d ε (p.1 - p.2) : ℝ) : ℂ) * gB (p.2, w) * conj (uB (p.1, w)) ∂(μ3.prod μ3) := by
    rw [integral_prod _ hjoint, ← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    by_cases hη2 : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)
    · have hη3 : η ∈ Metric.ball (0 : EuclideanVec d) (3 * ε) := Metric.ball_subset_ball (by linarith) hη2
      have hη4 : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hη2
      rw [Set.indicator_of_mem hη4, Set.indicator_of_mem hη3, dite_eq_left hη2,
        rawMollify_ballTrivMk M hne hε g₀ hb hη2 (ballPt_mem_mollD_of_dist_ge M hne hε hx₀ hb hη2) w,
        ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [gB, uB]; rw [dite_eq_left hη4]
    · by_cases hη3 : η ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
      · have hη4 := Metric.ball_subset_ball (by linarith : 3 * ε ≤ 4 * ε) hη3
        rw [Set.indicator_of_mem hη4, Set.indicator_of_mem hη3, dite_eq_right hη2]
        refine (integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)).symm
        dsimp only [Pi.zero_apply]
        by_cases hξ_half : ‖ξ‖ < ε / 2
        · have hge : ε ≤ ‖η - ξ‖ := by
            have h1 : 2 * ε ≤ ‖η‖ := by simpa [Metric.mem_ball, dist_zero_right] using hη2
            have htri : ‖η‖ ≤ ‖η - ξ‖ + ‖ξ‖ := by
              calc ‖η‖ = ‖(η - ξ) + ξ‖ := by abel_nf
                _ ≤ ‖η - ξ‖ + ‖ξ‖ := norm_add_le _ _
            linarith
          rw [scaledBump_eq_zero_of_ge d hε hge]; simp
        · rw [hgB_zero_ge ξ w (not_lt.mp hξ_half)]; simp
      · rw [Set.indicator_of_notMem hη3]
        by_cases hη4 : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
        · rw [Set.indicator_of_mem hη4, dite_eq_right hη2]
        · rw [Set.indicator_of_notMem hη4]
  -- Rewrite RHS as `∫ p, ... ∂(μ3.prod μ3)` via `integral_prod_symm` + `scaledBump_neg`!
  have hRHS : ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
      (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) then
        g₀ (ballTrivMk M hb ξ (Metric.ball_subset_ball (by linarith) hξ) w) *
          conj (rawMollify M hne hε u₀ (ballTrivMk M hb ξ (Metric.ball_subset_ball (by linarith) hξ) w))
      else 0) =
      ∫ p : EuclideanVec d × EuclideanVec d,
        ((scaledBump d ε (p.1 - p.2) : ℝ) : ℂ) * gB (p.2, w) * conj (uB (p.1, w)) ∂(μ3.prod μ3) := by
    rw [integral_prod_symm _ hjoint, ← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    by_cases hξ2 : ξ ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)
    · have hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε) := Metric.ball_subset_ball (by linarith) hξ2
      have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hξ2
      rw [Set.indicator_of_mem hξ4, Set.indicator_of_mem hξ3, dite_eq_left hξ2,
        rawMollify_ballTrivMk M hne hε u₀ hb hξ2 (ballPt_mem_mollD_of_dist_ge M hne hε hx₀ hb hξ2) w,
        ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only [gB, uB]
      rw [dite_eq_left hξ4, map_mul, Complex.conj_ofReal,
        show scaledBump d ε (ξ - η) = scaledBump d ε (η - ξ) by rw [← neg_sub η ξ, scaledBump_neg]]
      ring
    · by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
      · have hξ4 := Metric.ball_subset_ball (by linarith : 3 * ε ≤ 4 * ε) hξ3
        rw [Set.indicator_of_mem hξ4, Set.indicator_of_mem hξ3, dite_eq_right hξ2]
        have hge : ε / 2 ≤ ‖ξ‖ := by
          have h1 : 2 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ2
          linarith
        refine (integral_eq_zero_of_ae (Eventually.of_forall fun η => ?_)).symm
        dsimp only [Pi.zero_apply]; rw [hgB_zero_ge ξ w hge]; simp
      · rw [Set.indicator_of_notMem hξ3]
        by_cases hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
        · rw [Set.indicator_of_mem hξ4, dite_eq_right hξ2]
        · rw [Set.indicator_of_notMem hξ4]
  exact hLHS.trans hRHS.symm

include hne hν_chart in
/-- **Lemma 2.5(b) (Symmetry on `mollA ε`):**
    If `g` vanishes a.e. off `mollA M hne ε`, then for every `u : Lp ℂ 2 ν`,
    `⟪u, mollifyOp ε g⟫_ℂ = ⟪mollifyOp ε u, g⟫_ℂ`! -/
theorem mollifyOp_symm_of_support {ε : ℝ} (hε : 0 < ε) (u g : Lp ℂ 2 ν)
    (hg : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → g z = 0) :
    ⟪u, mollifyOp M hne hν_chart ε hε g⟫_ℂ = ⟪mollifyOp M hne hν_chart ε hε u, g⟫_ℂ := by
  obtain ⟨N, x, E, hx, hE_meas, hE_ball, hE_disj, hE_union⟩ :=
    exists_finite_ball_partition_of_mollA M hne hε
  have hg_eq := lp_eq_sum_ball_partition M hne hε g hg hE_meas hE_disj hE_union
  conv_lhs => rw [hg_eq, map_sum, inner_sum]
  conv_rhs => rw [hg_eq, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine mollifyOp_symm_of_ball M hne hν_chart hε (hx i) u (lpIndicator g (hE_meas i)) ?_
  filter_upwards [lpIndicator_coeFn g (hE_meas i)] with z hz hnot
  rw [hz, Set.indicator_of_notMem (fun hm => hnot (hE_ball i hm))]

/-! ### Part 3: `HasWeakGrad M (mollifyOp ε g) (mollifyGradOp ε g)` for `g` supported on `mollA ε` -/

include hne hν_chart in
/-- Single-ball weak gradient theorem: if `g` vanishes a.e. outside `Metric.ball x₀.1 (ε / 2)`
    with `distToSigma M x₀ ≥ (L - 1) ε`, then `HasWeakGrad M (mollifyOp ε g) (mollifyGradOp ε g)`! -/
private lemma hasWeakGrad_mollifyOp_of_ball {ε : ℝ} (hε : 0 < ε) {x₀ : MReg M}
    (hx₀ : ((mollL M hne : ℝ) - 1) * ε ≤ distToSigma M x₀)
    (g : Lp ℂ 2 ν)
    (hg_supp : ∀ᵐ z ∂ν, (utProj M z).1 ∉ Metric.ball x₀.1 (ε / 2) → g z = 0) :
    HasWeakGrad M (mollifyOp M hne hν_chart ε hε g) (mollifyGradOp M hne hν_chart ε hε g) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  have hx₀D : x₀ ∈ mollD M hne ε := mem_mollD_of_dist_ge M hne hε hx₀
  set hb := ballAtD M hne hε hx₀D
  -- Clean representative `g₀` supported strictly in `ball x₀.1 (ε / 2)`
  let B_half_ut : Set (UnitTangent M) := { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀.1 (ε / 2) }
  have hB_half_m : MeasurableSet B_half_ut :=
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
  let g₀ : UnitTangent M → ℂ := B_half_ut.indicator (lpMeasRep M g)
  have hg₀_m : Measurable g₀ := (measurable_lpMeasRep M g).indicator hB_half_m
  have hg₀_ae : g₀ =ᵐ[ν] lpMeasRep M g := by
    filter_upwards [hg_supp, lpMeasRep_ae_eq M g] with z hz1 hz2
    dsimp only [g₀]
    by_cases hm : z ∈ B_half_ut
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, ← hz2, hz1 hm]
  have hg₀_mem : MemLp g₀ 2 ν := (memLp_lpMeasRep M g).ae_eq hg₀_ae.symm
  have hSg_ae : (mollifyOp M hne hν_chart ε hε g : UnitTangent M → ℂ) =ᵐ[ν] rawMollify M hne hε g₀ :=
    (mollifyOp_coeFn M hne hν_chart hε g).trans
      (rawMollify_ae_congr M hne hν_chart hε hg₀_m (measurable_lpMeasRep M g) hg₀_mem (memLp_lpMeasRep M g) hg₀_ae).symm
  have hGg_ae : (mollifyGradOp M hne hν_chart ε hε g : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      rawMollifyGrad M hne hε g₀ :=
    (mollifyGradOp_coeFn M hne hν_chart hε g).trans
      (rawMollifyGrad_ae_congr M hne hν_chart hε hg₀_m (measurable_lpMeasRep M g) hg₀_mem (memLp_lpMeasRep M g) hg₀_ae).symm
  -- Both `rawMollify g₀` and `rawMollifyGrad g₀` vanish everywhere outside `ball x₀.1 (7 / 4 * ε)`!
  have hS_supp : ∀ z : UnitTangent M, (utProj M z).1 ∉ Metric.ball x₀.1 (7 / 4 * ε) → rawMollify M hne hε g₀ z = 0 := by
    intro z hz
    unfold rawMollify; split_ifs with hzD
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [Pi.zero_apply]; split_ifs with hξ4
      · by_cases hξ1 : ‖ξ‖ < ε
        · have hd1 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 (utProj M z).1 < ε := by
            have h1 := ballIso_symm_dist M (ballAtD M hne hε hzD) ⟨ξ, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
            have h0 : ((ballIso M (ballAtD M hne hε hzD)).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = (utProj M z).1 := by
              rw [← ballIso_center M (ballAtD M hne hε hzD), Equiv.symm_apply_apply]
            rw [h0] at h1
            change dist ((ballIso M (ballAtD M hne hε hzD)).symm ⟨ξ, hξ4⟩).1 (utProj M z).1 < ε
            rw [h1]; simpa [dist_zero_right] using hξ1
          have hnot : ballTrivMk M (ballAtD M hne hε hzD) ξ hξ4
              (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2 ∉ B_half_ut := by
            intro hm
            have h2 : 7 / 4 * ε ≤ dist (utProj M z).1 x₀.1 := by simpa [Metric.mem_ball] using hz
            have h3 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1 < ε / 2 := Metric.mem_ball.mp hm
            have htri := dist_triangle (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1
            rw [dist_comm (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1] at htri; linarith
          rw [show g₀ _ = 0 from Set.indicator_of_notMem hnot _, mul_zero]
        · rw [scaledBump_eq_zero_of_ge d hε (not_lt.mp hξ1)]; simp
      · rfl
    · rfl
  have hG_supp : ∀ z : UnitTangent M, (utProj M z).1 ∉ Metric.ball x₀.1 (7 / 4 * ε) → rawMollifyGrad M hne hε g₀ z = 0 := by
    intro z hz
    unfold rawMollifyGrad; split_ifs with hzD
    · dsimp only
      have hvec0 : (WithLp.toLp 2 fun a : Fin d =>
          -∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball 0 (4 * ε) then
            ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) *
              g₀ (ballTrivMk M (ballAtD M hne hε hzD) ξ hξ
                (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2)
          else 0) = 0 := by
        ext a; simp only [PiLp.zero_apply, neg_eq_zero]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only [Pi.zero_apply]; split_ifs with hξ4
        · by_cases hξ1 : ‖ξ‖ < 5 / 4 * ε
          · have hd1 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 (utProj M z).1 < 5 / 4 * ε := by
              have h1 := ballIso_symm_dist M (ballAtD M hne hε hzD) ⟨ξ, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
              have h0 : ((ballIso M (ballAtD M hne hε hzD)).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = (utProj M z).1 := by
                rw [← ballIso_center M (ballAtD M hne hε hzD), Equiv.symm_apply_apply]
              rw [h0] at h1
              change dist ((ballIso M (ballAtD M hne hε hzD)).symm ⟨ξ, hξ4⟩).1 (utProj M z).1 < 5 / 4 * ε
              rw [h1]; simpa [dist_zero_right] using hξ1
            have hnot : ballTrivMk M (ballAtD M hne hε hzD) ξ hξ4
                (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2 ∉ B_half_ut := by
              intro hm
              have h2 : 7 / 4 * ε ≤ dist (utProj M z).1 x₀.1 := by simpa [Metric.mem_ball] using hz
              have h3 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1 < ε / 2 := Metric.mem_ball.mp hm
              have htri := dist_triangle (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1
              rw [dist_comm (utProj M z).1 (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1] at htri; linarith
            rw [show g₀ _ = 0 from Set.indicator_of_notMem hnot _, mul_zero]
          · have hgt : ε < ‖ξ‖ := by linarith [not_lt.mp hξ1]
            have h0 : fderiv ℝ (scaledBump d ε) ξ = 0 := by
              have hev : scaledBump d ε =ᶠ[𝓝 ξ] fun _ => 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
                exact scaledBump_eq_zero_of_ge d hε hy.le
              rw [hev.fderiv_eq]; simp
            rw [h0]; simp
        · rfl
      rw [hvec0]; exact map_zero _
    · rfl
  let gB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
    if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then g₀ (ballTrivMk M hb q.1 hξ q.2) else 0
  have hgB_m : Measurable gB := measurable_ballTrivPullback M hb hg₀_m
  have hg_fib := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hg₀_m hg₀_mem).2
  obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
  have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
    ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv one_ne_zero
  obtain ⟨Bρ', hBρ'⟩ := ((hasCompactSupport_scaledBump d hε).fderiv ℝ).exists_bound_of_continuous hfd_cont
  intro c hc φ hφ_cd hφ_supp hφ_sub h hh_mem a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  have hpiece_aff : ∀ (φ₀ : EuclideanVec d → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ₀ → HasCompactSupport φ₀ → tsupport φ₀ ⊆ c.target →
      ∀ (y₀ : EuclideanVec d) (r₀ : ℝ), 0 < r₀ → tsupport φ₀ ⊆ Metric.ball y₀ r₀ → Metric.ball y₀ r₀ ⊆ c.target →
      ∀ (Q : OrthGroup (EuclideanVec d)) (b : EuclideanVec d),
      (∀ y' ∈ Metric.ball y₀ r₀,
        ∃ (hη2 : orthApply Q⁻¹ (y' - b) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)),
          (ballPt M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη2)).1 = c.invFun y') →
      (∀ y' (hy' : y' ∈ Metric.ball y₀ r₀)
          (hη2 : orthApply Q⁻¹ (y' - b) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε))
          (hsrc : (ballPt M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη2)).1 ∈ c.source),
        ballChartRot M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη2) c hc hsrc = Q) →
      - ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ φ₀ q.1 (eVec d a) * conj (h q.2) ∂μc =
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ₀ q.1 * conj (h q.2) ∂μc := by
    intro φ₀ hφ₀_cd hφ₀_supp hφ₀_sub y₀ r₀ hr₀ hφ₀_b hb_t Q b hpt_eq hrot_eq
    -- Pull back `φ₀` via `η ↦ orthApply Q η + b`
    let ψ : EuclideanVec d → ℂ := fun η => φ₀ (orthApply Q η + b)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      hφ₀_cd.comp (((orthToLinearIsometryEquiv Q).toContinuousLinearMap.contDiff).add contDiff_const)
    have hψ_supp : HasCompactSupport ψ := by
      let hhe : Homeomorph (EuclideanVec d) (EuclideanVec d) :=
        (orthToLinearIsometryEquiv Q).toHomeomorph.trans (Homeomorph.addRight b)
      have hpre_eq : hhe ⁻¹' tsupport φ₀ = hhe.symm '' tsupport φ₀ := by
        ext η; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun h => ⟨hhe η, h, hhe.symm_apply_apply η⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
      have hcomp : IsCompact (hhe ⁻¹' tsupport φ₀) := by
        rw [hpre_eq]; exact hφ₀_supp.image hhe.symm.continuous
      refine hcomp.of_isClosed_subset (isClosed_tsupport ψ) ?_
      have hsub_s : Function.support ψ ⊆ hhe ⁻¹' tsupport φ₀ := fun η hη =>
        subset_tsupport φ₀ hη
      exact closure_minimal hsub_s hcomp.isClosed
    have hψ_in2 : ∀ η ∈ tsupport ψ, η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
      intro η hη
      let hhe : Homeomorph (EuclideanVec d) (EuclideanVec d) :=
        (orthToLinearIsometryEquiv Q).toHomeomorph.trans (Homeomorph.addRight b)
      have hmem : orthApply Q η + b ∈ tsupport φ₀ := by
        have hsub : tsupport ψ ⊆ hhe ⁻¹' tsupport φ₀ :=
          closure_minimal (fun ζ hζ => subset_tsupport φ₀ hζ) ((isClosed_tsupport φ₀).preimage hhe.continuous)
        exact hsub hη
      obtain ⟨hη2, _⟩ := hpt_eq (orthApply Q η + b) (hφ₀_b hmem)
      simpa [add_sub_cancel_right, moll_orthApply_inv_apply] using hη2
    -- Relation between `utChartInv c (Q η + b) (orthSphereMap Q w)` and `ballTrivMk hb η w`!
    have hut_eq : ∀ η (hη2 : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε))
        (hQ_in : orthApply Q η + b ∈ Metric.ball y₀ r₀)
        (w : Metric.sphere (0 : EuclideanVec d) 1),
        utChartInv M c hc (orthApply Q η + b) (hb_t hQ_in) (orthSphereMap Q w) =
          ballTrivMk M hb η (Metric.ball_subset_ball (by linarith) hη2) w := by
      intro η hη2 hQ_in w
      have hη4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hη2
      obtain ⟨hη2', hpt'⟩ := hpt_eq (orthApply Q η + b) hQ_in
      have hη_id : orthApply Q⁻¹ (orthApply Q η + b - b) = η := by
        rw [add_sub_cancel_right, moll_orthApply_inv_apply]
      have hpt_y : (ballPt M hb η hη4).1 = c.invFun (orthApply Q η + b) := by
        have hcongr : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : u₂ ∈ Metric.ball 0 (4 * ε)),
            u₁ = u₂ → (ballPt M hb u₁ h₁).1 = (ballPt M hb u₂ h₂).1 := by rintro u₁ _ h₁ h₂ rfl; rfl
        exact (hcongr _ _ _ _ hη_id.symm).trans hpt'
      have hsrc : (ballPt M hb η hη4).1 ∈ c.source := by rw [hpt_y]; exact c.invMapsTo (hb_t hQ_in)
      have hto : c.toFun (ballPt M hb η hη4).1 = orthApply Q η + b := by
        rw [hpt_y]; exact c.right_inv _ (hb_t hQ_in)
      have hrot_Q : ballChartRot M hb η hη4 c hc hsrc = Q := by
        have hcongr : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : u₂ ∈ Metric.ball 0 (4 * ε))
            (hs₁ : (ballPt M hb u₁ h₁).1 ∈ c.source) (hs₂ : (ballPt M hb u₂ h₂).1 ∈ c.source),
            u₁ = u₂ → ballChartRot M hb u₁ h₁ c hc hs₁ = ballChartRot M hb u₂ h₂ c hc hs₂ := by
          rintro u₁ _ h₁ h₂ hs₁ hs₂ rfl; rfl
        exact (hcongr _ _ _ _ hsrc (hpt'.symm ▸ c.invMapsTo (hb_t hQ_in)) hη_id.symm).trans
          (hrot_eq (orthApply Q η + b) hQ_in hη2' (hpt'.symm ▸ c.invMapsTo (hb_t hQ_in)))
      have hfwd := utChartEquiv_ballTrivMk M hb hη4 hc hsrc w
      rw [hrot_Q] at hfwd
      have hinv := utChartInv_utChartFwd M c hc (ballTrivMk M hb η hη4 w) hsrc
      have hcongr2 : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ c.target) (h₂ : u₂ ∈ c.target)
          (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1), u₁ = u₂ → v₁ = v₂ →
          utChartInv M c hc u₁ h₁ v₁ = utChartInv M c hc u₂ h₂ v₂ := by rintro u₁ _ h₁ h₂ v₁ _ rfl rfl; rfl
      exact (hcongr2 _ _ _ (c.mapsTo hsrc) _ _ hto.symm hfwd.symm).trans hinv
    -- Change of variables `(y', v) = (Q η + b, Q w)` in BOTH integrals on `μc`!
    have hL_ae : chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) =ᵐ[μc]
        chartPullbackFn M c hc (rawMollify M hne hε g₀) :=
      chartPullbackFn_ae_eq M hne hν_chart c hc hSg_ae
    have hR_ae : vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) =ᵐ[μc]
        vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) :=
      vecChartPullback_ae_eq M hne hν_chart c hc hGg_ae
    have hL_rew : ∫ q, chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ φ₀ q.1 (eVec d a) * conj (h q.2) ∂μc =
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          chartPullbackFn M c hc (rawMollify M hne hε g₀) q * fderiv ℝ φ₀ q.1 (eVec d a) * conj (h q.2) ∂(volume.prod (sphereProbMeasure d)) := by
      rw [integral_congr_ae (by filter_upwards [hL_ae] with q hq; rw [hq])]
      have hμc_eq : μc = (volume.prod (sphereProbMeasure d)).restrict (c.target ×ˢ Set.univ) := by
        dsimp only [μc]; rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict, Measure.restrict_univ]
      rw [hμc_eq, ← integral_indicator (c.isOpen_target.measurableSet.prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only; by_cases hq : q.1 ∈ c.target
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ _))]
      · rw [Set.indicator_of_notMem (show q ∉ c.target ×ˢ Set.univ from fun hm => hq hm.1)]; simp [chartPullbackFn, hq]
    have hR_rew : ∫ q, (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ₀ q.1 * conj (h q.2) ∂μc =
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) q).ofLp a * φ₀ q.1 * conj (h q.2) ∂(volume.prod (sphereProbMeasure d)) := by
      rw [integral_congr_ae (by filter_upwards [hR_ae] with q hq; rw [hq])]
      have hμc_eq : μc = (volume.prod (sphereProbMeasure d)).restrict (c.target ×ˢ Set.univ) := by
        dsimp only [μc]; rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict, Measure.restrict_univ]
      rw [hμc_eq, ← integral_indicator (c.isOpen_target.measurableSet.prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only; by_cases hq : q.1 ∈ c.target
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ _))]
      · rw [Set.indicator_of_notMem (show q ∉ c.target ×ˢ Set.univ from fun hm => hq hm.1)]; simp [vecChartPullback, hq]
    rw [hL_rew, hR_rew]
    -- Apply measure-preserving affine + rotation transform `(η, w) ↦ (Q η + b, Q w)`!
    let eAff : EuclideanVec d ≃ᵐ EuclideanVec d :=
      ((orthToLinearIsometryEquiv Q).toHomeomorph.trans (Homeomorph.addRight b)).toMeasurableEquiv
    have hmpAff : MeasurePreserving eAff volume volume :=
      (MeasureTheory.measurePreserving_add_right volume b).comp (orthToLinearIsometryEquiv Q).measurePreserving
    let eSph : Metric.sphere (0 : EuclideanVec d) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec d) 1 :=
      { toFun := orthSphereMap Q, invFun := orthSphereMap Q⁻¹
        left_inv := fun w => by ext; simp [orthSphereMap]
        right_inv := fun w => by ext; simp [orthSphereMap]
        measurable_toFun := (haar_continuous_orthSphereMap Q).measurable
        measurable_invFun := (haar_continuous_orthSphereMap Q⁻¹).measurable }
    have hmpSph : MeasurePreserving eSph (sphereProbMeasure d) (sphereProbMeasure d) :=
      haar_measurePreserving_orthSphereMap Q
    have hmpProd : MeasurePreserving (eAff.prodCongr eSph)
        (volume.prod (sphereProbMeasure d)) (volume.prod (sphereProbMeasure d)) := hmpAff.prod hmpSph
    conv_lhs => rw [← hmpProd.integral_comp']
    conv_rhs => rw [← hmpProd.integral_comp']
    -- Compute `fderiv ℝ ψ η (orthApply Q⁻¹ (eVec d a)) = fderiv ℝ φ₀ (Q η + b) (eVec d a)`
    have hfd_ψ : ∀ η : EuclideanVec d,
        fderiv ℝ φ₀ (orthApply Q η + b) (eVec d a) =
          ∑ k : Fin d, ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k) := fun η => by
      have h1 : HasFDerivAt ψ ((fderiv ℝ φ₀ (orthApply Q η + b)).comp (orthToLinearIsometryEquiv Q).toContinuousLinearMap) η := by
        have hT : HasFDerivAt (fun ζ : EuclideanVec d => orthApply Q ζ + b) (orthToLinearIsometryEquiv Q).toContinuousLinearMap η :=
          ((orthToLinearIsometryEquiv Q).toContinuousLinearMap.hasFDerivAt (x := η)).add_const b
        exact ((hφ₀_cd.differentiable (by simp) _).hasFDerivAt).comp η hT
      have h2 : fderiv ℝ ψ η (orthApply Q⁻¹ (eVec d a)) = fderiv ℝ φ₀ (orthApply Q η + b) (eVec d a) := by
        rw [h1.fderiv]; change fderiv ℝ φ₀ (orthApply Q η + b) (orthApply Q (orthApply Q⁻¹ (eVec d a))) = _
        rw [moll_orthApply_apply_inv]
      rw [← h2]
      have hsum : orthApply Q⁻¹ (eVec d a) = ∑ k : Fin d, (orthApply Q⁻¹ (eVec d a) k) • eVec d k :=
        (sum_coord_smul_eVec _).symm
      conv_lhs => rw [hsum, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Complex.real_smul]
    -- Apply Fubini (`integral_prod_symm`) on both sides to reduce to fixed `w`!
    have hL_int_p : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        chartPullbackFn M c hc (rawMollify M hne hε g₀) (eAff q.1, eSph q.2) *
          fderiv ℝ φ₀ (eAff q.1) (eVec d a) * conj (h (eSph q.2))) (volume.prod (sphereProbMeasure d)) := by
      have h1 : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q *
            fderiv ℝ φ₀ q.1 (eVec d a) * conj (h q.2)) μc :=
        integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc _)
          ((ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
            ((hφ₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero))
          ((hφ₀_supp.fderiv ℝ).comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) rfl) hh_mem
      have h2 : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          chartPullbackFn M c hc (rawMollify M hne hε g₀) q *
            fderiv ℝ φ₀ q.1 (eVec d a) * conj (h q.2)) (volume.prod (sphereProbMeasure d)) := by
        have hμc_eq : μc = (volume.prod (sphereProbMeasure d)).restrict (c.target ×ˢ Set.univ) := by
          dsimp only [μc]; rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict, Measure.restrict_univ]
        have h1' : IntegrableOn (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            chartPullbackFn M c hc (rawMollify M hne hε g₀) q *
              fderiv ℝ φ₀ q.1 (eVec d a) * conj (h q.2)) (c.target ×ˢ Set.univ) (volume.prod (sphereProbMeasure d)) := by
          change Integrable _ ((volume.prod (sphereProbMeasure d)).restrict (c.target ×ˢ Set.univ))
          rw [← hμc_eq]; exact h1.congr (by filter_upwards [hL_ae] with q hq; rw [hq])
        have h1'' := (integrable_indicator_iff (c.isOpen_target.measurableSet.prod MeasurableSet.univ)).mpr h1'
        refine h1''.congr (Eventually.of_forall fun q => ?_)
        dsimp only; by_cases hq : q.1 ∈ c.target
        · rw [Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ _))]
        · rw [Set.indicator_of_notMem (show q ∉ c.target ×ˢ Set.univ from fun hm => hq hm.1)]; simp [chartPullbackFn, hq]
      exact (hmpProd.integrable_comp_emb (eAff.prodCongr eSph).measurableEmbedding).mpr h2
    have hR_int_p : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        (vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) (eAff q.1, eSph q.2)).ofLp a *
          φ₀ (eAff q.1) * conj (h (eSph q.2))) (volume.prod (sphereProbMeasure d)) := by
      have h1 : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a *
            φ₀ q.1 * conj (h q.2)) μc :=
        integrable_mul_compact_mul_conj M
          ((vecChartPullback_memLp M hne hν_chart c hc _).of_le
            ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable
              (vecChartPullback_memLp M hne hν_chart c hc _).aestronglyMeasurable)
            (Eventually.of_forall fun q => PiLp.norm_apply_le _ a))
          hφ₀_cd.continuous hφ₀_supp hh_mem
      have h2 : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) q).ofLp a *
            φ₀ q.1 * conj (h q.2)) (volume.prod (sphereProbMeasure d)) := by
        have hμc_eq : μc = (volume.prod (sphereProbMeasure d)).restrict (c.target ×ˢ Set.univ) := by
          dsimp only [μc]; rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict, Measure.restrict_univ]
        have h1' : IntegrableOn (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            (vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) q).ofLp a *
              φ₀ q.1 * conj (h q.2)) (c.target ×ˢ Set.univ) (volume.prod (sphereProbMeasure d)) := by
          change Integrable _ ((volume.prod (sphereProbMeasure d)).restrict (c.target ×ˢ Set.univ))
          rw [← hμc_eq]; exact h1.congr (by filter_upwards [hR_ae] with q hq; rw [hq])
        have h1'' := (integrable_indicator_iff (c.isOpen_target.measurableSet.prod MeasurableSet.univ)).mpr h1'
        refine h1''.congr (Eventually.of_forall fun q => ?_)
        dsimp only; by_cases hq : q.1 ∈ c.target
        · rw [Set.indicator_of_mem (Set.mk_mem_prod hq (Set.mem_univ _))]
        · rw [Set.indicator_of_notMem (show q ∉ c.target ×ˢ Set.univ from fun hm => hq hm.1)]; simp [vecChartPullback, hq]
      exact (hmpProd.integrable_comp_emb (eAff.prodCongr eSph).measurableEmbedding).mpr h2
    change - ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        chartPullbackFn M c hc (rawMollify M hne hε g₀) (eAff q.1, eSph q.2) *
          fderiv ℝ φ₀ (eAff q.1) (eVec d a) * conj (h (eSph q.2)) ∂(volume.prod (sphereProbMeasure d)) =
      ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        (vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) (eAff q.1, eSph q.2)).ofLp a *
          φ₀ (eAff q.1) * conj (h (eSph q.2)) ∂(volume.prod (sphereProbMeasure d))
    rw [integral_prod_symm _ hL_int_p, integral_prod_symm _ hR_int_p, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hg_fib] with w hwg
    rw [integral_mul_const, integral_mul_const, ← neg_mul]
    congr 1
    -- Now at fixed `w`, prove:
    -- `- ∫ η, chartPullbackFn (rawMollify g₀) (Q η + b, Q w) * fderiv φ₀ (Q η + b) (e_a) = ∫ η, (vecChartPullback (rawMollifyGrad g₀) (Q η + b, Q w))_a * φ₀ (Q η + b)`!
    have hwg3 : IntegrableOn (fun ξ => gB (ξ, w)) (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume :=
      hwg.mono_set (Metric.ball_subset_ball (by linarith))
    have hL_pt : ∀ η : EuclideanVec d,
        chartPullbackFn M c hc (rawMollify M hne hε g₀) (eAff η, eSph w) * fderiv ℝ φ₀ (eAff η) (eVec d a) =
        (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (η - ξ) : ℝ) : ℂ) * gB (ξ, w)) *
          (∑ k : Fin d, ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k)) := fun η => by
      by_cases hη_supp : η ∈ tsupport ψ
      · have hη2 := hψ_in2 η hη_supp
        have hQ_in : eAff η ∈ Metric.ball y₀ r₀ := by
          let hhe : Homeomorph (EuclideanVec d) (EuclideanVec d) :=
            (orthToLinearIsometryEquiv Q).toHomeomorph.trans (Homeomorph.addRight b)
          have hsub : tsupport ψ ⊆ hhe ⁻¹' tsupport φ₀ :=
            closure_minimal (fun ζ hζ => subset_tsupport φ₀ hζ) ((isClosed_tsupport φ₀).preimage hhe.continuous)
          exact hφ₀_b (hsub hη_supp)
        have htarg : eAff η ∈ c.target := hb_t hQ_in
        unfold chartPullbackFn; dsimp only; rw [dite_eq_left htarg]
        change rawMollify M hne hε g₀ (utChartInv M c hc (orthApply Q η + b) htarg (orthSphereMap Q w)) *
          fderiv ℝ φ₀ (orthApply Q η + b) (eVec d a) = _
        rw [hut_eq η hη2 hQ_in w,
          rawMollify_ballTrivMk M hne hε g₀ hb hη2 (ballPt_mem_mollD_of_dist_ge M hne hε hx₀ hb hη2) w,
          hfd_ψ η]
      · have hfd0 : fderiv ℝ ψ η = 0 := by
          have hev : ψ =ᶠ[𝓝 η] fun _ => 0 :=
            Filter.mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hη_supp)
              (fun ζ hζ => image_eq_zero_of_notMem_tsupport hζ)
          rw [hev.fderiv_eq]; simp
        have hfdφ0 : fderiv ℝ φ₀ (eAff η) (eVec d a) = 0 := by
          change fderiv ℝ φ₀ (orthApply Q η + b) (eVec d a) = 0
          rw [hfd_ψ η]; exact Finset.sum_eq_zero fun k _ => by rw [hfd0]; simp
        rw [hfdφ0, mul_zero]
        exact (mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k _ => by rw [hfd0]; simp))).symm
    have hR_pt : ∀ η : EuclideanVec d,
        (vecChartPullback M c hc (rawMollifyGrad M hne hε g₀) (eAff η, eSph w)).ofLp a * φ₀ (eAff η) =
        (∑ k : Fin d, ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) *
          (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w))) * ψ η := fun η => by
      by_cases hη_supp : η ∈ tsupport ψ
      · have hη2 := hψ_in2 η hη_supp
        have hη4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hη2
        have hQ_in : eAff η ∈ Metric.ball y₀ r₀ := by
          let hhe : Homeomorph (EuclideanVec d) (EuclideanVec d) :=
            (orthToLinearIsometryEquiv Q).toHomeomorph.trans (Homeomorph.addRight b)
          have hsub : tsupport ψ ⊆ hhe ⁻¹' tsupport φ₀ :=
            closure_minimal (fun ζ hζ => subset_tsupport φ₀ hζ) ((isClosed_tsupport φ₀).preimage hhe.continuous)
          exact hφ₀_b (hsub hη_supp)
        have htarg : eAff η ∈ c.target := hb_t hQ_in
        unfold vecChartPullback; dsimp only; rw [dite_eq_left htarg]
        set z := utChartInv M c hc (orthApply Q η + b) htarg (orthSphereMap Q w)
        have hz_eq : z = ballTrivMk M hb η hη4 w := hut_eq η hη2 hQ_in w
        have hgrad := rawMollifyGrad_ballTrivMk M hne hε g₀ hb hη2
          (ballPt_mem_mollD_of_dist_ge M hne hε hx₀ hb hη2) w hwg3
        -- Compute `frameToChartRot M c z * ballChartRot M hb η (frameChart (ballPt hb η)) = ballChartRot M hb η c = Q`!
        have hrot_prod : frameToChartRot M c z *
            ballChartRot M hb η hη4 (frameChart M (ballPt M hb η hη4)) (frameChart_mem M (ballPt M hb η hη4))
              (mem_frameChart_source M (ballPt M hb η hη4)) = Q := by
          have hz_pt : utProj M z = ballPt M hb η hη4 := by rw [hz_eq]; rfl
          have hsrc_z : (utProj M z).1 ∈ c.source := c.invMapsTo htarg
          have hsrc_p : (ballPt M hb η hη4).1 ∈ c.source := hz_pt ▸ hsrc_z
          have hmul := ballChartRot_transition M hb hη4 (frameChart_mem M (ballPt M hb η hη4)) hc
            (mem_frameChart_source M (ballPt M hb η hη4)) hsrc_p
          have hfc_eq : frameToChartRot M c z =
              chartRot M (frameChart M (ballPt M hb η hη4)) c (ballPt M hb η hη4).1 := by
            have hcongr_r : ∀ (p₁ p₂ : MReg M) (hp : p₁ = p₂),
                chartRot M (frameChart M p₁) c p₁.1 = chartRot M (frameChart M p₂) c p₂.1 := by
              rintro p₁ _ rfl; rfl
            unfold frameToChartRot
            exact hcongr_r (utProj M z) (ballPt M hb η hη4) hz_pt
          rw [hfc_eq, ← hmul]
          obtain ⟨hη2', hpt'⟩ := hpt_eq (orthApply Q η + b) hQ_in
          have hη_id : orthApply Q⁻¹ (orthApply Q η + b - b) = η := by rw [add_sub_cancel_right, moll_orthApply_inv_apply]
          have hcongr_b : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : u₂ ∈ Metric.ball 0 (4 * ε))
              (hs₁ : (ballPt M hb u₁ h₁).1 ∈ c.source) (hs₂ : (ballPt M hb u₂ h₂).1 ∈ c.source),
              u₁ = u₂ → ballChartRot M hb u₁ h₁ c hc hs₁ = ballChartRot M hb u₂ h₂ c hc hs₂ := by
            rintro u₁ _ h₁ h₂ hs₁ hs₂ rfl; rfl
          exact (hcongr_b _ _ _ _ hsrc_p (hpt'.symm ▸ c.invMapsTo htarg) hη_id.symm).trans
            (hrot_eq (orthApply Q η + b) hQ_in hη2' (hpt'.symm ▸ c.invMapsTo htarg))
        have hvec_eq : orthApplyC (frameToChartRot M c z) (rawMollifyGrad M hne hε g₀ z) =
            orthApplyC Q (WithLp.toLp 2 fun k : Fin d =>
              ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
                ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w)) := by
          conv_lhs => arg 2; rw [hz_eq]
          rw [hgrad, ← orthApplyC_mul, hrot_prod]
        change (orthApplyC (frameToChartRot M c z) (rawMollifyGrad M hne hε g₀ z)).ofLp a * ψ η = _
        rw [hvec_eq]; congr 1
        -- Expand `(orthApplyC Q V).ofLp a = ∑ k, (orthApply Q⁻¹ (eVec d a) k : ℂ) * V.ofLp k`!
        let V : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k : Fin d =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w)
        change (orthApplyC Q V).ofLp a = ∑ k : Fin d, ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * V.ofLp k
        rw [orthApplyC_apply, orthApplyCLinear_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; congr 1
        have horth := (orthToLinearIsometryEquiv Q).inner_map_map (eVec d k) (orthApply Q⁻¹ (eVec d a))
        change ⟪orthApply Q (eVec d k), orthApply Q (orthApply Q⁻¹ (eVec d a))⟫_ℝ = ⟪eVec d k, orthApply Q⁻¹ (eVec d a)⟫_ℝ at horth
        rw [moll_orthApply_apply_inv, inner_eVec_right, real_inner_comm, inner_eVec_right] at horth
        exact horth
      · have hψ0 : ψ η = 0 := image_eq_zero_of_notMem_tsupport hη_supp
        have hφ0 : φ₀ (eAff η) = 0 := hψ0
        rw [hφ0, hψ0, mul_zero, mul_zero]
    simp_rw [hL_pt, hR_pt]
    -- Expand finite sums over `k : Fin d` and apply Fubini + `ibp_euclidean` to each `k`!
    have hL_sum_int : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun η : EuclideanVec d =>
          (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (η - ξ) : ℝ) : ℂ) * gB (ξ, w)) *
            (((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k))) volume := fun k _ => by
      have hconv_cont : Continuous (fun η : EuclideanVec d =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (η - ξ) : ℝ) : ℂ) * gB (ξ, w)) :=
        (contDiff_integral_ball_kernel (contDiff_scaledBump d ε) (hasCompactSupport_scaledBump d hε) hwg3).continuous
      have hfd_c : Continuous (fun η : EuclideanVec d =>
          ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k)) :=
        continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (eVec d k)).continuous.comp
          ((hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero))
      have hfd_s : HasCompactSupport (fun η : EuclideanVec d =>
          ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k)) :=
        ((hψ_supp.fderiv ℝ).comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d k)) rfl).mul_left
      exact (hconv_cont.mul hfd_c).integrable_of_hasCompactSupport hfd_s.mul_left
    have hR_sum_int : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        Integrable (fun η : EuclideanVec d =>
          (((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) *
            (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
              ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w))) * ψ η) volume := fun k _ => by
      have hconv_cd := contDiff_integral_ball_kernel (contDiff_scaledBump d ε) (hasCompactSupport_scaledBump d hε) hwg3
      have hconv_deriv : (fun η : EuclideanVec d =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w)) =
          fun η => fderiv ℝ (fun y' => ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((scaledBump d ε (y' - ξ) : ℝ) : ℂ) * gB (ξ, w)) η (eVec d k) :=
        funext fun η => (fderiv_integral_ball_kernel_apply (contDiff_scaledBump d ε) (hasCompactSupport_scaledBump d hε) hwg3 η (eVec d k)).symm
      have hconv_cont : Continuous (fun η : EuclideanVec d =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w)) := by
        rw [hconv_deriv]
        exact (ContinuousLinearMap.apply ℝ ℂ (eVec d k)).continuous.comp
          ((hconv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero)
      exact ((continuous_const.mul hconv_cont).mul hψ_cd.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [integral_sum_finset _ _ hL_sum_int, integral_sum_finset _ _ hR_sum_int, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    -- OH!! WE DON'T EVEN NEED FUBINI HERE!! `fderiv_integral_ball_kernel_apply` ALREADY COMPUTED THE DERIVATIVE OF THE CONVOLUTION, SO APPLY `ibp_euclidean` DIRECTLY TO `conv` AND `ψ`!!
    let F_conv : EuclideanVec d → ℂ := fun η =>
      ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (η - ξ) : ℝ) : ℂ) * gB (ξ, w)
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F_conv :=
      contDiff_integral_ball_kernel (contDiff_scaledBump d ε) (hasCompactSupport_scaledBump d hε) hwg3
    have hF_deriv : ∀ η : EuclideanVec d,
        ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
          ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w) =
        fderiv ℝ F_conv η (eVec d k) := fun η =>
      (fderiv_integral_ball_kernel_apply (contDiff_scaledBump d ε) (hasCompactSupport_scaledBump d hε) hwg3 η (eVec d k)).symm
    have hibp := ibp_euclidean (f := F_conv) (g := ψ)
      (hF_cd.of_le (by norm_num)) (hψ_cd.of_le (by norm_num)) hψ_supp.mul_left (eVec d k)
    have hL_c : - ∫ η : EuclideanVec d, F_conv η * (((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k)) =
        ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * (- ∫ η : EuclideanVec d, F_conv η * fderiv ℝ ψ η (eVec d k)) := by
      have heq : (fun η => F_conv η * (((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * fderiv ℝ ψ η (eVec d k))) =
          fun η => ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * (F_conv η * fderiv ℝ ψ η (eVec d k)) := by
        funext η; ring
      rw [heq, integral_const_mul]; ring
    have hR_c : ∫ η : EuclideanVec d, (((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) *
          (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w))) * ψ η =
        ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * ∫ η : EuclideanVec d, fderiv ℝ F_conv η (eVec d k) * ψ η := by
      have heq : (fun η => (((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) *
            (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
              ((fderiv ℝ (scaledBump d ε) (η - ξ) (eVec d k) : ℝ) : ℂ) * gB (ξ, w))) * ψ η) =
          fun η => ((orthApply Q⁻¹ (eVec d a) k : ℝ) : ℂ) * (fderiv ℝ F_conv η (eVec d k) * ψ η) := by
        funext η; rw [hF_deriv η]; ring
      rw [heq, integral_const_mul]
    rw [hL_c, hR_c]; congr 1
    exact hibp.symm
  -- Now partition `tsupport φ` by finitely many balls of Case A (disjoint from `ball x₀ (7/4 ε)`) or Case B (affine into `hb`)!
  have hloc : ∀ y ∈ tsupport φ, ∃ r > 0, Metric.closedBall y r ⊆ c.target ∧
      ((∀ y' ∈ Metric.ball y r, c.invFun y' ∉ Metric.ball x₀.1 (7 / 4 * ε)) ∨
       (∃ (Q : OrthGroup (EuclideanVec d)) (b : EuclideanVec d),
         (∀ y' ∈ Metric.ball y r,
           ∃ (hη2 : orthApply Q⁻¹ (y' - b) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)),
             (ballPt M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη2)).1 = c.invFun y') ∧
         (∀ y' (hy' : y' ∈ Metric.ball y r)
             (hη2 : orthApply Q⁻¹ (y' - b) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε))
             (hsrc : (ballPt M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη2)).1 ∈ c.source),
           ballChartRot M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη2) c hc hsrc = Q))) := by
    intro y hy
    have hyt : y ∈ c.target := hφ_sub hy
    obtain ⟨rt, hrt, hball_t⟩ := Metric.isOpen_iff.mp c.isOpen_target y hyt
    by_cases hmem : c.invFun y ∈ Metric.closedBall x₀.1 (7 / 4 * ε)
    · have hmem2 : c.invFun y ∈ Metric.ball x₀.1 (2 * ε) := by
        rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hmem).trans_lt (by linarith)
      have hmem4 : c.invFun y ∈ Metric.ball x₀.1 (4 * ε) := Metric.ball_subset_ball (by linarith) hmem2
      set η₀ := (ballIso M hb ⟨c.invFun y, hmem4⟩).1
      have hη₀4 : η₀ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hb ⟨c.invFun y, hmem4⟩).2
      have hη₀2 : η₀ ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        have h1 := ballIso_dist M hb ⟨c.invFun y, hmem4⟩ ⟨x₀.1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hb] at h1
        rw [Metric.mem_ball, ← h1]; exact Metric.mem_ball.mp hmem2
      have hpt0 : (ballPt M hb η₀ hη₀4).1 = c.invFun y := by
        change ((ballIso M hb).symm (ballIso M hb ⟨c.invFun y, hmem4⟩)).1 = c.invFun y
        rw [Equiv.symm_apply_apply]
      have hsrc0 : (ballPt M hb η₀ hη₀4).1 ∈ c.source := by rw [hpt0]; exact c.invMapsTo hyt
      obtain ⟨Q, hQ_spec⟩ := (ballChart_local_affine M hb hη₀4 hc hsrc0).exists
      obtain ⟨δ', b, hδ', hsub', haff'⟩ := hQ_spec
      have hQ_eq : orthApply Q η₀ + b = y := by
        have h1 := (haff' η₀ (Metric.mem_ball_self hδ')).2
        rw [hpt0, c.right_inv y hyt] at h1; exact h1.symm
      set r := min (rt / 2) (min (δ' / 2) ((2 * ε - ‖η₀‖) / 2))
      have hr : 0 < r := by
        have h1 : ‖η₀‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hη₀2
        positivity
      refine ⟨r, hr, (Metric.closedBall_subset_ball (by linarith [min_le_left (rt / 2) (min (δ' / 2) ((2 * ε - ‖η₀‖) / 2))])).trans hball_t,
        Or.inr ⟨Q, b, ?_, ?_⟩⟩
      · intro y' hy'
        have hdist_η : dist (orthApply Q⁻¹ (y' - b)) η₀ < r := by
          have h1 : y' - b - orthApply Q η₀ = y' - y := by rw [← hQ_eq]; abel
          have h2 : orthApply Q⁻¹ (y' - b) - η₀ = orthApply Q⁻¹ (y' - y) := by
            rw [← moll_orthApply_inv_apply Q η₀]
            change (orthToLinearIsometryEquiv Q⁻¹) (y' - b) - (orthToLinearIsometryEquiv Q⁻¹) (orthApply Q η₀) =
              (orthToLinearIsometryEquiv Q⁻¹) (y' - y)
            rw [← map_sub, h1]
          rw [dist_eq_norm, h2, moll_orthApply_norm]
          exact Metric.mem_ball.mp hy'
        have hη'_δ : orthApply Q⁻¹ (y' - b) ∈ Metric.ball η₀ δ' := by
          rw [Metric.mem_ball]
          exact hdist_η.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
        have hη'_2 : orthApply Q⁻¹ (y' - b) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
          rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖orthApply Q⁻¹ (y' - b)‖ ≤ ‖η₀‖ + dist (orthApply Q⁻¹ (y' - b)) η₀ := by
            rw [dist_eq_norm]; calc ‖orthApply Q⁻¹ (y' - b)‖ = ‖η₀ + (orthApply Q⁻¹ (y' - b) - η₀)‖ := by abel_nf
              _ ≤ ‖η₀‖ + ‖orthApply Q⁻¹ (y' - b) - η₀‖ := norm_add_le _ _
          have hr2 : r ≤ (2 * ε - ‖η₀‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have h1 : ‖η₀‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hη₀2
          linarith
        refine ⟨hη'_2, ?_⟩
        obtain ⟨hsrc', hto'⟩ := haff' (orthApply Q⁻¹ (y' - b)) hη'_δ
        have hto'' : c.toFun (ballPt M hb (orthApply Q⁻¹ (y' - b)) (Metric.ball_subset_ball (by linarith) hη'_2)).1 = y' := by
          rw [hto', moll_orthApply_apply_inv, sub_add_cancel]
        have hleft := c.left_inv _ hsrc'
        rw [hto''] at hleft; exact hleft.symm
      · intro y' hy' hη2 hsrc
        have hdist_η : dist (orthApply Q⁻¹ (y' - b)) η₀ < r := by
          have h1 : y' - b - orthApply Q η₀ = y' - y := by rw [← hQ_eq]; abel
          have h2 : orthApply Q⁻¹ (y' - b) - η₀ = orthApply Q⁻¹ (y' - y) := by
            rw [← moll_orthApply_inv_apply Q η₀]
            change (orthToLinearIsometryEquiv Q⁻¹) (y' - b) - (orthToLinearIsometryEquiv Q⁻¹) (orthApply Q η₀) =
              (orthToLinearIsometryEquiv Q⁻¹) (y' - y)
            rw [← map_sub, h1]
          rw [dist_eq_norm, h2, moll_orthApply_norm]; exact Metric.mem_ball.mp hy'
        have hη'_δ : orthApply Q⁻¹ (y' - b) ∈ Metric.ball η₀ δ' :=
          Metric.mem_ball.mpr (hdist_η.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))))
        refine (ballChart_local_affine M hb (Metric.ball_subset_ball (by linarith) hη2) hc hsrc).unique
          (Classical.choose_spec (ballChart_local_affine M hb (Metric.ball_subset_ball (by linarith) hη2) hc hsrc).exists) ?_
        obtain ⟨δ'', hδ'', hsub''⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (orthApply Q⁻¹ (y' - b)) hη'_δ
        exact ⟨δ'', b, hδ'', hsub''.trans hsub', fun z' hz' => haff' z' (hsub'' hz')⟩
    · have hop : IsOpen (c.target ∩ c.invFun ⁻¹' (Metric.closedBall x₀.1 (7 / 4 * ε))ᶜ) :=
        c.continuousOn_invFun.isOpen_inter_preimage c.isOpen_target Metric.isClosed_closedBall.isOpen_compl
      obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hop y ⟨hyt, hmem⟩
      refine ⟨min (rt / 2) (r₁ / 2), by positivity,
        (Metric.closedBall_subset_ball (by linarith [min_le_left (rt / 2) (r₁ / 2)])).trans hball_t,
        Or.inl fun y' hy' hm => (hsub₁ (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) hy')).2
          (Metric.ball_subset_closedBall hm)⟩
  -- Finite cover + `ContDiffBump` PoU on compact `tsupport φ`!
  choose r_of hr_of hcb_of hcase_of using hloc
  have hcov : tsupport φ ⊆ ⋃ p : tsupport φ, Metric.ball p.1 (r_of p.1 p.2 / 2) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (by have := hr_of y hy; positivity)⟩
  obtain ⟨S, hS⟩ := hφ_supp.elim_finite_subcover (fun p : tsupport φ => Metric.ball p.1 (r_of p.1 p.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let e := S.equivFin; let N := S.card
  let y_i : Fin N → EuclideanVec d := fun i => (e.symm i).1.1
  let r_i : Fin N → ℝ := fun i => r_of (e.symm i).1.1 (e.symm i).1.2
  have hr_i : ∀ i, 0 < r_i i := fun i => hr_of _ _
  have hcb_i : ∀ i, Metric.closedBall (y_i i) (r_i i) ⊆ c.target := fun i => hcb_of _ _
  let bump_i : (i : Fin N) → ContDiffBump (y_i i) := fun i =>
    { rIn := r_i i / 2, rOut := 3 / 4 * r_i i, rIn_pos := by have := hr_i i; positivity, rIn_lt_rOut := by linarith [hr_i i] }
  let χ_i : Fin N → EuclideanVec d → ℝ := fun i y =>
    bump_i i y * ∏ j : Fin N, if j < i then (1 - bump_i j y) else 1
  have hχ_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ_i i) := fun i => by
    refine (bump_i i).contDiff.mul ?_
    have hprod_cd : ∀ s : Finset (Fin N), ContDiff ℝ (⊤ : ℕ∞) (fun y => ∏ j ∈ s, if j < i then (1 - bump_i j y) else 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert a s ha ih =>
        have heq : (fun y => ∏ j ∈ insert a s, if j < i then (1 - bump_i j y) else 1) =
            fun y => (if a < i then (1 - bump_i a y) else 1) * ∏ j ∈ s, if j < i then (1 - bump_i j y) else 1 :=
          funext fun y => Finset.prod_insert ha
        rw [heq]
        refine ContDiff.mul ?_ ih
        by_cases hlt : a < i
        · simp only [hlt, ↓reduceIte]; exact contDiff_const.sub (bump_i a).contDiff
        · simp only [hlt, ↓reduceIte]; exact contDiff_const
    exact hprod_cd Finset.univ
  have hχ_supp : ∀ i, HasCompactSupport (χ_i i) := fun i => (bump_i i).hasCompactSupport.mul_right
  have hχ_sub : ∀ i, tsupport (χ_i i) ⊆ Metric.ball (y_i i) (r_i i) := fun i => by
    have hsub1 : Function.support (χ_i i) ⊆ Metric.closedBall (y_i i) (3 / 4 * r_i i) := fun y hy => by
      have hb0 : bump_i i y ≠ 0 := fun h0 => hy (by simp [χ_i, h0])
      exact Metric.ball_subset_closedBall ((bump_i i).support_eq ▸ Function.mem_support.mpr hb0)
    exact (closure_minimal hsub1 Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith [hr_i i]))
  have hχ_sum : ∀ y ∈ tsupport φ, ∑ i : Fin N, χ_i i y = 1 := fun y hy => by
    have hprod_tel : ∀ (k : ℕ) (hk : k ≤ N),
        ∑ i : Fin N, (if i.1 < k then χ_i i y else 0) =
        1 - ∏ j : Fin N, if j.1 < k then (1 - bump_i j y) else 1 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        let ik : Fin N := ⟨k, hkN⟩
        have hsum_step : ∑ i : Fin N, (if i.1 < k + 1 then χ_i i y else 0) =
            (∑ i : Fin N, (if i.1 < k then χ_i i y else 0)) + χ_i ik y := by
          have h1 : ∀ i : Fin N, (if i.1 < k + 1 then χ_i i y else 0) =
              (if i.1 < k then χ_i i y else 0) + (if i = ik then χ_i ik y else 0) := fun i => by
            by_cases hik : i = ik
            · subst hik; simp [ik]
            · have hne : i.1 ≠ k := fun h => hik (Fin.ext h)
              have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
              simp [hik, hiff]
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hprod_step : ∏ j : Fin N, (if j.1 < k + 1 then (1 - bump_i j y) else 1) =
            (∏ j : Fin N, (if j.1 < k then (1 - bump_i j y) else 1)) * (1 - bump_i ik y) := by
          have h1 : ∀ j : Fin N, (if j.1 < k + 1 then (1 - bump_i j y) else 1) =
              (if j.1 < k then (1 - bump_i j y) else 1) * (if j = ik then (1 - bump_i ik y) else 1) := fun j => by
            by_cases hjk : j = ik
            · subst hjk; simp [ik]
            · have hne : j.1 ≠ k := fun h => hjk (Fin.ext h)
              have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
              simp [hjk, hiff]
          simp only [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hχ_ik : χ_i ik y = bump_i ik y * ∏ j : Fin N, if j.1 < k then (1 - bump_i j y) else 1 := by
          unfold χ_i; rfl
        rw [hsum_step, ih (Nat.le_of_succ_le hk), hprod_step, hχ_ik]; ring
    have hN := hprod_tel N le_rfl
    have hsum_all : ∑ i : Fin N, (if i.1 < N then χ_i i y else 0) = ∑ i : Fin N, χ_i i y :=
      Finset.sum_congr rfl fun i _ => if_pos i.2
    have hprod_all : ∏ j : Fin N, (if j.1 < N then (1 - bump_i j y) else 1) = 0 := by
      have hm := hS hy; simp only [Set.mem_iUnion] at hm
      obtain ⟨p, hpS, hball⟩ := hm
      let i₀ : Fin N := e ⟨p, hpS⟩
      have h1 : bump_i i₀ y = 1 :=
        (bump_i i₀).one_of_mem_closedBall (Metric.ball_subset_closedBall (by simpa [bump_i, y_i, r_i, i₀, e] using hball))
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_pos i₀.2, h1, sub_self])
    rw [hsum_all, hprod_all, sub_zero] at hN; exact hN
  let φ_i : Fin N → EuclideanVec d → ℂ := fun i y => ((χ_i i y : ℝ) : ℂ) * φ y
  have hφi_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ_i i) := fun i =>
    (Complex.ofRealCLM.contDiff.comp (hχ_cd i)).mul hφ_cd
  have hφi_supp : ∀ i, HasCompactSupport (φ_i i) := fun i =>
    ((hχ_supp i).comp_left Complex.ofReal_zero).mul_right
  have hφi_b : ∀ i, tsupport (φ_i i) ⊆ Metric.ball (y_i i) (r_i i) := fun i =>
    (closure_minimal (fun y hy => subset_tsupport (χ_i i) (fun h0 => Function.mem_support.mp hy (by simp [φ_i, h0])))
      (isClosed_tsupport (χ_i i))).trans (hχ_sub i)
  have hφi_t : ∀ i, tsupport (φ_i i) ⊆ c.target := fun i =>
    (hφi_b i).trans (Metric.ball_subset_closedBall.trans (hcb_i i))
  have hφ_sum : ∀ y : EuclideanVec d, ∑ i : Fin N, φ_i i y = φ y := fun y => by
    by_cases hy : y ∈ tsupport φ
    · dsimp only [φ_i]; rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum y hy, Complex.ofReal_one, one_mul]
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [φ_i, h0]
  have hfd_sum : ∀ y : EuclideanVec d, ∑ i : Fin N, fderiv ℝ (φ_i i) y (eVec d a) = fderiv ℝ φ y (eVec d a) := fun y => by
    have h1 := fderiv_fun_sum (u := (Finset.univ : Finset (Fin N))) (fun i _ => (hφi_cd i).differentiable (by simp) y)
    have h2 : (fun z => ∑ i : Fin N, φ_i i z) = φ := funext hφ_sum
    rw [h2] at h1
    have h3 := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) h1
    have h4 := map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) (fun i : Fin N => fderiv ℝ (φ_i i) y) Finset.univ
    exact h4.symm.trans h3.symm
  -- Each piece `φ_i` satisfies the weak gradient identity!
  have hpiece : ∀ i : Fin N,
      - ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ (φ_i i) q.1 (eVec d a) * conj (h q.2) ∂μc =
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ_i i q.1 * conj (h q.2) ∂μc := by
    intro i
    rcases hcase_of (e.symm i).1.1 (e.symm i).1.2 with hdisj | ⟨Q, b, hpt_eq, hrot_eq⟩
    · -- Case A: disjoint from `ball x₀.1 (7 / 4 * ε)` → both integrals vanish!
      have hL_ae := chartPullbackFn_ae_eq M hne hν_chart c hc hSg_ae
      have hR_ae := vecChartPullback_ae_eq M hne hν_chart c hc hGg_ae
      have hL0 : ∫ q, chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ (φ_i i) q.1 (eVec d a) * conj (h q.2) ∂μc = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hL_ae] with q hq
        rw [hq]
        by_cases hqm : q.1 ∈ tsupport (φ_i i)
        · have hqb : q.1 ∈ Metric.ball (y_i i) (r_i i) := hφi_b i hqm
          have hqt : q.1 ∈ c.target := hφi_t i hqm
          unfold chartPullbackFn; rw [dite_eq_left hqt]
          have hnot : (utProj M (utChartInv M c hc q.1 hqt q.2)).1 ∉ Metric.ball x₀.1 (7 / 4 * ε) := by
            change c.invFun q.1 ∉ Metric.ball x₀.1 (7 / 4 * ε); exact hdisj q.1 hqb
          rw [hS_supp _ hnot]; simp
        · have hfd0 : fderiv ℝ (φ_i i) q.1 = 0 := by
            have hev : φ_i i =ᶠ[𝓝 q.1] fun _ => 0 :=
              Filter.mem_of_superset ((isClosed_tsupport (φ_i i)).isOpen_compl.mem_nhds hqm)
                (fun ζ hζ => image_eq_zero_of_notMem_tsupport hζ)
            rw [hev.fderiv_eq]; simp
          rw [hfd0]; simp
      have hR0 : ∫ q, (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ_i i q.1 * conj (h q.2) ∂μc = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hR_ae] with q hq
        rw [hq]
        by_cases hqm : q.1 ∈ tsupport (φ_i i)
        · have hqb : q.1 ∈ Metric.ball (y_i i) (r_i i) := hφi_b i hqm
          have hqt : q.1 ∈ c.target := hφi_t i hqm
          unfold vecChartPullback; rw [dite_eq_left hqt]
          have hnot : (utProj M (utChartInv M c hc q.1 hqt q.2)).1 ∉ Metric.ball x₀.1 (7 / 4 * ε) := by
            change c.invFun q.1 ∉ Metric.ball x₀.1 (7 / 4 * ε); exact hdisj q.1 hqb
          rw [hG_supp _ hnot, map_zero]; simp
        · rw [image_eq_zero_of_notMem_tsupport hqm]; simp
      rw [hL0, hR0, neg_zero]
    · -- Case B: affine overlap → `hpiece_aff`!
      exact hpiece_aff (φ_i i) (hφi_cd i) (hφi_supp i) (hφi_t i) (y_i i) (r_i i) (hr_i i) (hφi_b i)
        (Metric.ball_subset_closedBall.trans (hcb_i i)) Q b hpt_eq hrot_eq
  -- Sum `hpiece i` over `i : Fin N`!
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun i _ => hpiece i
  rw [Finset.sum_neg_distrib] at hsum
  have hint_Li : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ (φ_i i) q.1 (eVec d a) * conj (h q.2)) μc := fun i _ =>
    integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc _)
      ((ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
        (((hφi_cd i).of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero))
      (((hφi_supp i).fderiv ℝ).comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) rfl) hh_mem
  have hint_Ri : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ_i i q.1 * conj (h q.2)) μc := fun i _ =>
    integrable_mul_compact_mul_conj M
      ((vecChartPullback_memLp M hne hν_chart c hc _).of_le
        ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable
          (vecChartPullback_memLp M hne hν_chart c hc _).aestronglyMeasurable)
        (Eventually.of_forall fun q => PiLp.norm_apply_le _ a))
      (hφi_cd i).continuous (hφi_supp i) hh_mem
  rw [← integral_sum_finset _ _ hint_Li, ← integral_sum_finset _ _ hint_Ri] at hsum
  have hL_eq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      ∑ i : Fin N, chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ (φ_i i) q.1 (eVec d a) * conj (h q.2)) =
      fun q => chartPullbackFn M c hc (mollifyOp M hne hν_chart ε hε g) q * fderiv ℝ φ q.1 (eVec d a) * conj (h q.2) := by
    funext q; rw [← Finset.sum_mul, ← Finset.mul_sum, hfd_sum]
  have hR_eq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      ∑ i : Fin N, (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ_i i q.1 * conj (h q.2)) =
      fun q => (vecChartPullback M c hc (mollifyGradOp M hne hν_chart ε hε g) q).ofLp a * φ q.1 * conj (h q.2) := by
    funext q; rw [← Finset.sum_mul, ← Finset.mul_sum, hφ_sum]
  rw [hL_eq, hR_eq] at hsum
  exact hsum

include hne hν_chart in
/-- **Weak gradient of `mollifyOp ε g` for `g` supported on `mollA ε`:**
    Whenever `∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → g z = 0`, we have
    `HasWeakGrad M (mollifyOp ε g) (mollifyGradOp ε g)`! -/
theorem hasWeakGrad_mollifyOp {ε : ℝ} (hε : 0 < ε) (g : Lp ℂ 2 ν)
    (hg : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne ε → g z = 0) :
    HasWeakGrad M (mollifyOp M hne hν_chart ε hε g) (mollifyGradOp M hne hν_chart ε hε g) := by
  obtain ⟨N, x, E, hx, hE_meas, hE_ball, hE_disj, hE_union⟩ :=
    exists_finite_ball_partition_of_mollA M hne hε
  have hg_eq := lp_eq_sum_ball_partition M hne hε g hg hE_meas hE_disj hE_union
  rw [hg_eq, map_sum, map_sum]
  have hsum_wg : ∀ (s : Finset (Fin N)),
      HasWeakGrad M (∑ i ∈ s, mollifyOp M hne hν_chart ε hε (lpIndicator g (hE_meas i)))
        (∑ i ∈ s, mollifyGradOp M hne hν_chart ε hε (lpIndicator g (hE_meas i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasWeakGrad_zero M hne hν_chart (ν := ν)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine hasWeakGrad_add M hne hν_chart ?_ ih
      refine hasWeakGrad_mollifyOp_of_ball M hne hν_chart hε (hx i) (lpIndicator g (hE_meas i)) ?_
      filter_upwards [lpIndicator_coeFn g (hE_meas i)] with z hz hnot
      rw [hz, Set.indicator_of_notMem (fun hm => hnot (hE_ball i hm))]
  exact hsum_wg Finset.univ

end RadialMollifierPart2

end PolyhedralBilliards

end
