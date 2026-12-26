-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.FieldPair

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


theorem orbit_avg_supported {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (Φ : MeasurePreservingFlow X μ) (hSC : Φ.StronglyContinuousKoopman)
    {A U : Set X} (hA : MeasurableSet A) (hU : MeasurableSet U)
    (lam s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) (f : Lp ℂ 2 μ)
    (hgood : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 (s/ε), Φ.flow t x ∈ A) :
    (∀ᵐ z ∂μ, z ∉ A → (orbitAvg Φ lam s ε f hU) z = 0) ∧
    (∀ᵐ z ∂μ, z ∉ A → (orbitAvgDefect Φ lam s ε f hU) z = 0) := by
  let T := s / ε
  have hT : 0 < T := div_pos hs hε
  let g := lpIndicator f hU
  let φ := fun t : ℝ => Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ)) • Φ.koopmanOp (-t) g
  have supp (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ∀ᵐ z ∂μ, z ∉ A → (φ t) z = 0 := by
    filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * (lam:ℂ) * (t:ℂ))) (Φ.koopmanOp (-t) g),
      Lp.coeFn_compMeasurePreserving g (Φ.measurePreserving (-t)),
      (Φ.measurePreserving (-t)).quasiMeasurePreserving.ae (lpIndicator_coeFn f hU),
      Φ.flow_add t (-t)] with z ha hb hc hd' hz
    have hh : Φ.flow t (Φ.flow (-t) z) = z := by
      simpa only [add_neg_cancel, Φ.flow_zero] using hd'.symm
    have hneg : Φ.flow (-t) z ∉ U := fun h => hz (hh ▸ hgood _ h t ht)
    dsimp only [φ]
    rw [ha, Pi.smul_apply]
    have hg : (Φ.koopmanOp (-t) g) z = g (Φ.flow (-t) z) := hb
    rw [hg, show g (Φ.flow (-t) z) = U.indicator f (Φ.flow (-t) z) from hc,
      Set.indicator_of_notMem hneg, smul_zero]
  constructor
  · let u := orbitAvg Φ lam s ε f hU
    let w := lpIndicator u hA.compl
    let L := innerSL ℂ w
    have hw : (w : X → ℂ) =ᵐ[μ] Aᶜ.indicator u := lpIndicator_coeFn u hA.compl
    have hz : L u = 0 := by
      have hint : IntervalIntegrable φ volume 0 T :=
        (continuous_orbitAvg_integrand Φ hSC lam g).intervalIntegrable 0 T
      change L ((((T⁻¹:ℝ):ℂ)) • ∫ t in (0:ℝ)..T, φ t) = 0
      rw [map_smul, ← L.intervalIntegral_comp_comm hint]
      have he : (∫ t in (0:ℝ)..T, L (φ t)) = ∫ _t in (0:ℝ)..T, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hT.le] at ht
        change ⟪w, φ t⟫_ℂ = 0
        rw [L2.inner_def]
        apply integral_eq_zero_of_ae
        filter_upwards [hw, supp t ht] with z hwz hs'
        by_cases h : z ∈ A
        · rw [hwz, Set.indicator_of_notMem (not_not.mpr h), inner_zero_left]; rfl
        · rw [hs' h, inner_zero_right]; rfl
      rw [he]; simp
    have he : ⟪w, w⟫_ℂ = ⟪w, u⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw] with z hz'
      by_cases h : z ∈ Aᶜ
      · rw [hz', Set.indicator_of_mem h]
      · rw [hz', Set.indicator_of_notMem h, inner_zero_left, inner_zero_left]
    have hw0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (he.trans hz)
    rw [hw0] at hw
    filter_upwards [hw, Lp.coeFn_zero ℂ 2 μ] with z hz' hz₀ hn
    exact (Set.indicator_of_mem (show z ∈ Aᶜ from hn) (f := (u : X → ℂ))).symm.trans
      (hz'.symm.trans hz₀)
  · filter_upwards [Lp.coeFn_smul ((T⁻¹:ℝ):ℂ) (g - φ T), Lp.coeFn_sub g (φ T),
      lpIndicator_coeFn f hU, supp T ⟨hT.le,le_rfl⟩] with z h1 h2 h3 h4 hz
    have hn : z ∉ U := fun h => hz (by simpa only [Φ.flow_zero] using hgood z h 0 ⟨le_rfl,hT.le⟩)
    change (((T⁻¹:ℝ):ℂ) • (g - φ T) : Lp ℂ 2 μ) z = 0
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h4 hz,
      show g z = U.indicator f z from h3, Set.indicator_of_notMem hn, sub_zero, smul_zero]

set_option maxHeartbeats 1400000 in
include hne hν_chart in
theorem eigenfunction_approximation
    (Φ : MeasurePreservingFlow (UnitTangent M) ν) (hstrong : Φ.StronglyContinuousKoopman)
    (hflow_reg : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀) ∧
      (∃ C_bad : ℝ, 0 < C_bad ∧ ∀ T > 0, ∀ Λ > 0, ∀ ε > 0,
        ν { z | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * ε } ≤
          ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2))))
    (lam : ℝ) (f : Lp ℂ 2 ν) (hf : f ∈ Φ.eigenspace lam)
    (δ : ℝ) (hδ : 0 < δ) (W : ℕ → ℝ) (C : ℝ) (hW : ∀ k, |W k| ≤ C) :
    ∃ p : FieldPair M ν, IsApproximation M f (Complex.I * (lam:ℂ)) δ p ∧
      (ip (flowError M (Complex.I * (lam:ℂ)) p) (shiftVecOp M hne hν_chart 0 W C hW p.2)).re ≤ δ := by
  obtain ⟨ℛ, hℛ, hnull, hinv, hline, K, hK, hbad⟩ := hflow_reg
  have htr := lpTrunc_tendsto_L2 f
  rw [tendsto_iff_norm_sub_tendsto_zero] at htr
  obtain ⟨m, hm⟩ := (htr.eventually (gt_mem_nhds (show (0:ℝ) < δ/3 by positivity))).exists
  let u := lpTrunc f m
  let H : ℝ := m
  have hH : 0 ≤ H := by unfold H; positivity
  have hu : ‖u-f‖ < δ/3 := hm
  have hu_bd : ∀ᵐ z ∂ν, ‖u z‖ ≤ H := lpTrunc_ae_norm_le f m
  have hu_eig : u ∈ Φ.eigenspace lam := lpTrunc_mem_eigenspace Φ lam f m hf
  let Λ := 2 * (mollL M hne : ℝ)
  have hk : (10 : ℝ) ≤ (mollK M hne : ℝ) := by exact_mod_cast mollK_ge_ten M hne
  have hL : (mollL M hne : ℝ) = (mollK M hne : ℝ)+2 := by unfold mollL; push_cast; rfl
  have hΛ : 0 < Λ := by unfold Λ; linarith
  let C₃ := K * (Λ + 1)^2
  have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrpos : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have hlim : Tendsto (fun n => Real.sqrt C₃ * H * Real.sqrt (r n)) atTop (𝓝 0) := by
    simpa using hr.sqrt.const_mul (Real.sqrt C₃ * H)
  obtain ⟨n₀, hs₀⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < δ/3 by positivity))).exists
  let s := r n₀
  have hs : 0 < s := hrpos _
  let B := 2*H/s
  have hB : 0 ≤ B := by unfold B; positivity
  have hmoll := mollifyOp_tendsto_L2 M hne hν_chart hrpos hr u
  rw [tendsto_iff_norm_sub_tendsto_zero] at hmoll
  have herr : Tendsto (fun n => Real.sqrt C₃ * H * Real.sqrt (s + (r n)^2)) atTop
      (𝓝 (Real.sqrt C₃ * H * Real.sqrt s)) := by
    simpa using (((hr.pow 2).const_add s).sqrt.const_mul (Real.sqrt C₃ * H))
  have hdef : Tendsto (fun n => B * r n) atTop (𝓝 0) := by simpa using hr.const_mul B
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((herr.eventually (gt_mem_nhds hs₀)).and
    (hmoll.eventually (gt_mem_nhds (show (0:ℝ) < δ/3 by positivity)))).and
    (hdef.eventually (gt_mem_nhds hδ)))
  let ε := fun n => r (n + N)
  have hε : ∀ n, 0 < ε n := fun n => hrpos _
  have hε0 : Tendsto ε atTop (𝓝 0) := hr.comp (tendsto_add_atTop_nat N)
  have hex (n : ℕ) : ∃ (v : FieldPair M ν) (F : Lp ℂ 2 ν),
      ‖v.1‖ ≤ H ∧ ‖F‖ ≤ B * ε n ∧ ε n * ‖v.2‖ ≤ mollCrho d * H ∧
      (∀ᵐ z ∂ν, utProj M z ∉ mollA M hne (ε n) → F z = 0) ∧
      IsApproximation M f (Complex.I * (lam:ℂ)) δ v ∧
      flowError M (Complex.I * (lam:ℂ)) v = mollifyOp M hne hν_chart (ε n) (hε n) F := by
    let e := ε n
    have he : 0 < e := hε n
    have hh := hN (n+N) (by omega)
    have hT := div_pos hs he
    let bad := {z : UnitTangent M | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 (s/e),
      distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * e}
    let U := (toMeasurable ν bad)ᶜ
    have hU : MeasurableSet U := (measurableSet_toMeasurable ν bad).compl
    have hUm : (ν Uᶜ).toReal ≤ C₃ * (s + e^2) := by
      unfold U
      rw [compl_compl, measure_toMeasurable]
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      have hh' := hbad (s/e) hT Λ hΛ e he
      rw [div_mul_cancel₀ _ he.ne'] at hh'
      exact hh'
    have hgood : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 (s/e),
        utProj M (Φ.flow t x) ∈ mollA M hne (2 * e) := by
      intro x hx t ht
      have hn : x ∉ bad := fun h => hx (subset_toMeasurable ν bad h)
      have hl : Λ * e < distToSigma M (utProj M (Φ.flow t x)) :=
        lt_of_not_ge fun h => hn (Or.inr ⟨t, ht, h⟩)
      change (mollL M hne : ℝ) * (2 * e) ≤ _
      unfold Λ at hl; linarith
    let g := orbitAvg Φ lam s e u hU
    let F := orbitAvgDefect Φ lam s e u hU
    obtain ⟨hgfar,hFfar⟩ := orbit_avg_supported Φ hstrong (measurableSet_mollA_ut M hne (2 * e))
      hU lam s e hs he u hgood
    obtain ⟨hgbd, hgl, hdiff, hF⟩ :=
      lemma_4_1_orbit_avg Φ hstrong lam s e H C₃ hs he hH hC₃ u hu_bd hu_eig hU hUm
    have hincl : mollA M hne (2*e) ⊆ mollA M hne e := by
      intro x hx
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith : e ≤ 2*e)
        (by positivity : 0 ≤ (mollL M hne:ℝ))) hx
    have hgs : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne e → g z = 0 := by
      filter_upwards [hgfar] with z hz h; exact hz (mt (@hincl _) h)
    have hFs : ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne e → F z = 0 := by
      filter_upwards [hFfar] with z hz h; exact hz (mt (@hincl _) h)
    have hg : ‖g‖ ≤ H := by
      have hl : eLpNorm g 2 ν ≤ ν Set.univ ^ ((2:ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal H :=
        eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable g) hgbd
      rw [measure_univ, ENNReal.one_rpow, one_mul] at hl
      rw [Lp.norm_def]; exact ENNReal.toReal_le_of_le_ofReal hH hl
    let S := mollifyOp M hne hν_chart e he
    let G := mollifyGradOp M hne hν_chart e he g
    have hcomm := mollifyOp_geodesicX_comm M hne hν_chart Φ
      ⟨ℛ,hℛ,hnull,hinv,hline⟩ he lam g F hgfar hFfar hdiff
    refine ⟨(S g,G), F, (mollifyOp_norm_le M hne hν_chart he g).trans hg, hF,
      ?_, hFs, ⟨hasWeakGrad_mollifyOp M hne hν_chart he g hgs, ?_, ?_, ?_⟩, hcomm⟩
    · calc
        e * ‖G‖ ≤ e * (mollCrho d * e⁻¹ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (mollifyGradOp_norm_le M hne hν_chart he g) he.le
        _ = mollCrho d * ‖g‖ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (mollCrho_nonneg d)
    · intro j
      apply projHarmonic_mollifyOp_mem_smooth M hne hν_chart he j g
      filter_upwards [hgs] with z hz h
      apply hz; intro hm'
      change (mollL M hne : ℝ) * e ≤ _ at hm'
      rw [hL] at hm'; linarith
    · have h₁ : ‖S g - S u‖ ≤ δ/3 := by
        rw [← map_sub]
        exact (mollifyOp_norm_le M hne hν_chart he _).trans (hgl.trans hh.1.1.le)
      have h₂ : ‖S u - u‖ ≤ δ/3 := hh.1.2.le
      change ‖S g - f‖ ≤ δ
      have h₃ := dist_triangle (S g) (S u) f
      have h₄ := dist_triangle (S u) u f
      simp only [dist_eq_norm] at h₃ h₄
      linarith
    · change ‖vecGeodesicX M G - (Complex.I * (lam:ℂ)) • S g‖ ≤ δ
      rw [hcomm]
      exact (mollifyOp_norm_le M hne hν_chart he F).trans (hF.trans hh.2.le)
  choose v F hu' hF hG hFs hv he using hex
  exact small_error_pairing M hne hν_chart f _ δ hδ W C hW ε hε hε0 v F B H _
    hB hH hu' hF hG hFs hv he


end
end PolyhedralBilliards
end

