-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.RadialMollifierCore

/-!
# Radial Spatial Mollifier Operators `S_ε` and `∇_x S_ε` (§2.3, Lemma 2.5)

Constructs the bounded linear operators
- `mollifyOp M hne hν_chart ε hε : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν` (`‖S_ε‖ ≤ 1`),
- `mollifyGradOp M hne hν_chart ε hε : Lp ℂ 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν`
  (`‖∇_x S_ε‖ ≤ mollCrho d * ε⁻¹`),

using the sharp Tonelli Schur's test on `(M.core.vol, M.core.vol)`, and proves:
1. Pointwise `L^∞` contraction `mollifyOp_ae_norm_le`;
2. Symmetry `mollifyOp_symm_of_support` for `g` vanishing a.e. off `mollA ε` (Lemma 2.5(b));
3. Weak gradient identity `hasWeakGrad_mollifyOp` (`HasWeakGrad M (S_ε g) (∇_x S_ε g)`) for `g`
   vanishing a.e. off `mollA ε`;
4. Smoothness of every harmonic mode `projHarmonic_mollifyOp_mem_smooth`
   (`projHarmonic M j (S_ε g) ∈ SmoothScalarSubmodule M ν`) for `g` vanishing a.e. off `mollA ε`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter

section RadialMollifierOps

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-! ### Part 1: Joint Measurability on Global Euclidean Balls & a.e. Slice Integrability -/

/-- Joint measurability of `(ξ, w) ↦ if hξ : ξ ∈ ball 0 R then u₀ (ballTrivMk hb ξ hξ w) else 0`. -/
lemma measurable_ballTrivPullback {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {E : Type*} [MeasurableSpace E] [Zero E]
    {u₀ : UnitTangent M → E} (hu₀ : Measurable u₀) :
    Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) := by
  -- Cover `ball 0 R` by countably many open balls where `ballTrivMk` matches a single chart `c` with constant rotation `Q`!
  have hloc : ∀ y ∈ Metric.ball (0 : EuclideanVec d) R,
      ∃ (δ : ℝ), 0 < δ ∧ ∃ (hsub : Metric.ball y δ ⊆ Metric.ball (0 : EuclideanVec d) R),
        ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
          (Q : OrthGroup (EuclideanVec d)) (b : EuclideanVec d),
          ∀ z (hz : z ∈ Metric.ball y δ),
            ∃ (hsrc : (ballPt M hb z (hsub hz)).1 ∈ c.source),
              c.toFun (ballPt M hb z (hsub hz)).1 = orthApply Q z + b ∧
              ballChartRot M hb z (hsub hz) c hc hsrc = Q := by
    intro y hy
    set c := frameChart M (ballPt M hb y hy)
    have hc := frameChart_mem M (ballPt M hb y hy)
    have hsrc := mem_frameChart_source M (ballPt M hb y hy)
    obtain ⟨δ, b, hδ, hsub, haff⟩ := Classical.choose_spec (ballChart_local_affine M hb hy hc hsrc).exists
    set Q := ballChartRot M hb y hy c hc hsrc
    refine ⟨δ, hδ, hsub, c, hc, Q, b, fun z hz => ⟨(haff z hz).1, (haff z hz).2, ?_⟩⟩
    refine (ballChart_local_affine M hb (hsub hz) hc (haff z hz).1).unique
      (Classical.choose_spec (ballChart_local_affine M hb (hsub hz) hc (haff z hz).1).exists) ?_
    obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    exact ⟨δ', b, hδ', hsub'.trans hsub, fun z' hz' => haff z' (hsub' hz')⟩
  -- Continuity of `ballTrivMk` on `ball 0 R × S^{d-1}`!
  have hcont : Continuous (fun q : Metric.ball (0 : EuclideanVec d) R × Metric.sphere (0 : EuclideanVec d) 1 =>
      ballTrivMk M hb q.1.1 q.1.2 q.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨y, hy⟩, w⟩
    obtain ⟨δ, hδ, hsub, c, hc, Q, b, haff⟩ := hloc y hy
    have hopen : IsOpen (((Subtype.val : Metric.ball (0 : EuclideanVec d) R → EuclideanVec d) ⁻¹' Metric.ball y δ) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
      (Metric.isOpen_ball.preimage continuous_subtypeVal).prod isOpen_univ
    have hmem : (⟨y, hy⟩, w) ∈ ((Subtype.val : Metric.ball (0 : EuclideanVec d) R → EuclideanVec d) ⁻¹' Metric.ball y δ) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) :=
      Set.mk_mem_prod (Set.mem_preimage.mpr (Metric.mem_ball_self hδ)) (Set.mem_univ w)
    have hto_t : ∀ q : Metric.ball (0 : EuclideanVec d) R × Metric.sphere (0 : EuclideanVec d) 1,
        q.1.1 ∈ Metric.ball y δ → orthApply Q q.1.1 + b ∈ c.target := fun q hq => by
      obtain ⟨hsrc, heq, _⟩ := haff q.1.1 hq; rw [← heq]; exact c.mapsTo hsrc
    let U : Set (Metric.ball (0 : EuclideanVec d) R × Metric.sphere (0 : EuclideanVec d) 1) :=
      ((Subtype.val : Metric.ball (0 : EuclideanVec d) R → EuclideanVec d) ⁻¹' Metric.ball y δ) ×ˢ
        (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))
    have hcontOn : ContinuousOn (fun q : Metric.ball (0 : EuclideanVec d) R × Metric.sphere (0 : EuclideanVec d) 1 =>
        ballTrivMk M hb q.1.1 q.1.2 q.2) U := by
      let g1 : U → c.target := fun q => ⟨orthApply Q q.1.1.1 + b, hto_t q.1 q.2.1⟩
      let g2 : U → Metric.sphere (0 : EuclideanVec d) 1 := fun q => orthSphereMap Q q.1.2
      have hg1 : Continuous g1 :=
        ((Q.1.val.continuous.comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).add
          continuous_const).subtype_mk _
      have hg2 : Continuous g2 :=
        (Q.1.val.continuous.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
      let g : U → UnitTangent M := fun q => ((utChartHomeomorph M c hc).symm (g1 q, g2 q)).1
      have hg_cont : Continuous g :=
        continuous_subtypeVal.comp ((utChartHomeomorph M c hc).symm.continuous.comp (hg1.prodMk hg2))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg_cont.congr fun q => ?_
      obtain ⟨hsrc, heq, hrot⟩ := haff q.1.1.1 q.2.1
      change utChartInv M c hc (orthApply Q q.1.1.1 + b) (hto_t q.1 q.2.1) (orthSphereMap Q q.1.2) =
        ballTrivMk M hb q.1.1.1 q.1.1.2 q.1.2
      rw [ballTrivMk_eq_utMk M hb q.1.1.2 hc hsrc, hrot]
      apply Quotient.sound
      refine ⟨Subtype.ext ?_, by rw [chartRot_self M hc (c.invMapsTo (hto_t q.1 q.2.1))]; exact Subtype.ext rfl⟩
      change c.invFun (orthApply Q q.1.1.1 + b) = (ballPt M hb q.1.1.1 q.1.1.2).1
      rw [← heq, c.left_inv _ hsrc]
    exact hcontOn.continuousAt (hopen.mem_nhds hmem)
  -- Assemble global measurability on `EuclideanVec d × S^{d-1}` from continuity on open `ball 0 R × univ`!
  let eprod : (Metric.ball (0 : EuclideanVec d) R ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) ≃ₜ
      Metric.ball (0 : EuclideanVec d) R × Metric.sphere (0 : EuclideanVec d) 1 :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), ⟨q.1.2, trivial⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtypeVal)
      continuous_invFun := (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _) }
  have hopen_prod : IsOpen (Metric.ball (0 : EuclideanVec d) R ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
    Metric.isOpen_ball.prod isOpen_univ
  intro s hs
  have hpre : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) ⁻¹' s =
      (Subtype.val '' (eprod ⁻¹' ((fun q : Metric.ball (0 : EuclideanVec d) R × Metric.sphere (0 : EuclideanVec d) 1 =>
        u₀ (ballTrivMk M hb q.1.1 q.1.2 q.2)) ⁻¹' s))) ∪
      (if (0 : E) ∈ s then (Metric.ball (0 : EuclideanVec d) R ×ˢ Set.univ)ᶜ else ∅) := by
    ext ⟨ξ, w⟩; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R
    · rw [Set.mem_preimage, dite_eq_left hξ]
      constructor
      · intro h1; left; exact ⟨⟨(ξ, w), ⟨hξ, trivial⟩⟩, h1, rfl⟩
      · rintro (⟨⟨p, hp⟩, h1, h2⟩ | h3)
        · cases h2; exact h1
        · split_ifs at h3 with h0
          · exact absurd ⟨hξ, trivial⟩ h3
          · exact False.elim h3
    · rw [Set.mem_preimage, dite_eq_right hξ]
      constructor
      · intro h0; right; rw [if_pos h0]; exact fun hm => hξ hm.1
      · rintro (⟨⟨p, hp⟩, _, h2⟩ | h3)
        · cases h2; exact absurd hp.1 hξ
        · split_ifs at h3 with h0
          · exact h0
          · exact False.elim h3
  rw [hpre]
  refine ((MeasurableEmbedding.subtypeVal hopen_prod.measurableSet).measurableSet_image.mpr
    (eprod.continuous.measurable ((hu₀.comp hcont.measurable) hs))).union ?_
  split_ifs
  · exact hopen_prod.measurableSet.compl
  · exact MeasurableSet.empty

lemma measurable_ballTrivPullback_swap {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {E : Type*} [MeasurableSpace E] [Zero E] {u₀ : UnitTangent M → E} (hu₀ : Measurable u₀) :
    Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb p.2 hξ p.1) else 0) := by
  have heq : (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb p.2 hξ p.1) else 0) =
      (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) ∘
      (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d => (p.2, p.1)) :=
    funext fun _ => rfl
  rw [heq]
  exact (measurable_ballTrivPullback M hb hu₀).comp (measurable_snd.prodMk measurable_fst)

lemma measurable_ballTrivPullback_slice {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {E : Type*} [MeasurableSpace E] [Zero E] {u₀ : UnitTangent M → E} (hu₀ : Measurable u₀)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    Measurable (fun ξ : EuclideanVec d =>
      if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb ξ hξ w) else 0) := by
  have heq : (fun ξ : EuclideanVec d =>
      if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb ξ hξ w) else 0) =
      (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) ∘
      (fun ξ : EuclideanVec d => (ξ, w)) :=
    funext fun _ => rfl
  rw [heq]
  exact (measurable_ballTrivPullback M hb hu₀).comp (measurable_id.prodMk (measurable_const (a := w)))

lemma measurable_ballTrivPullback_joint_mul {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {u₀ : UnitTangent M → ℂ} (hu₀ : Measurable u₀)
    {K : EuclideanVec d → ℝ≥0∞} (hK : Measurable K) :
    Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then
        K p.2 * ‖u₀ (ballTrivMk M hb p.2 hξ p.1)‖ₑ ^ (2 : ℝ)
      else 0) := by
  have hmul : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      (K ∘ Prod.snd) p *
        ‖if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb p.2 hξ p.1) else 0‖ₑ ^ (2 : ℝ)) :=
    (hK.comp measurable_snd).mul ((measurable_ballTrivPullback_swap M hb hu₀).eNorm.pow_const (2 : ℝ))
  have heq : (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then
        K p.2 * ‖u₀ (ballTrivMk M hb p.2 hξ p.1)‖ₑ ^ (2 : ℝ)
      else 0) =
      fun p => (K ∘ Prod.snd) p *
        ‖if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb p.2 hξ p.1) else 0‖ₑ ^ (2 : ℝ) := by
    funext p; by_cases hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R
    · rw [dite_eq_left hξ, dite_eq_left hξ]; rfl
    · rw [dite_eq_right hξ, dite_eq_right hξ]; simp
  rw [heq]; exact hmul

lemma measurable_ballTrivPullback_fiber_eNorm_sq {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {u₀ : UnitTangent M → ℂ} (hu₀ : Measurable u₀)
    {ξ : EuclideanVec d} (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R) :
    Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
      ‖u₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)) := by
  have hm := ((measurable_ballTrivPullback M hb hu₀).comp (measurable_const (a := ξ) |>.prodMk measurable_id)).eNorm.pow_const (2 : ℝ)
  have heq : (fun w : Metric.sphere (0 : EuclideanVec d) 1 => ‖u₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)) =
      fun w => ‖if hξ' : ξ ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb ξ hξ' w) else 0‖ₑ ^ (2 : ℝ) :=
    funext fun w => by rw [dite_eq_left hξ]
  rw [heq]; exact hm

include hne hν_chart in
/-- Pullback of any measurable `L²(ν)` function `u₀` to a global Euclidean ball `B_M(x₀, R)` is
    `MemLp 2` on `B(0, R) × S^{d-1}`, and for `σ`-a.e. `w`, `ξ ↦ u₀(ballTrivMk ξ w)` is
    `IntegrableOn (ball 0 R)`! -/
lemma ballTrivPullback_memLp_and_ae_integrable {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {u₀ : UnitTangent M → ℂ} (hu₀_m : Measurable u₀) (hu₀_lp : MemLp u₀ 2 ν) :
    let F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0
    MemLp F 2 ((volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)) ∧
    ∀ᵐ w ∂(sphereProbMeasure d), IntegrableOn (fun ξ => F (ξ, w)) (Metric.ball (0 : EuclideanVec d) R) volume := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  intro F
  have hF_m : Measurable F := measurable_ballTrivPullback M hb hu₀_m
  set μB := (volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)
  have hlint : ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂μB =
      M.core.vol Set.univ * ∫⁻ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀.1 R }, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
    have h1 := lintegral_ballTriv M hne hν_chart hb (fun z => ‖u₀ z‖ₑ ^ (2 : ℝ))
      (hu₀_m.enorm.pow_const (2 : ℝ))
    rw [h1, ← mul_assoc, ENNReal.mul_inv_cancel (vol_univ_ne_zero M) (vol_univ_ne_top M hne), one_mul]
    rw [lintegral_prod _ (hF_m.enorm.pow_const (2 : ℝ)).aemeasurable]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
    rw [dite_eq_left hξ]
    refine lintegral_congr fun w => ?_
    dsimp only [F]; rw [dite_eq_left hξ]
  have hlt : ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂μB < ⊤ := by
    rw [hlint]
    have h2 : ∫⁻ z in { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀.1 R }, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν ≤
        ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := setLIntegral_le_lintegral _ _
    have hu_lt : ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      have h3 := hu₀_lp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hu₀_m.aestronglyMeasurable] at h3
      simp only [ENNReal.toReal_ofNat] at h3
      by_contra htop; push_neg at htop
      rw [top_le_iff.mp htop] at h3
      simp at h3
    exact ENNReal.mul_lt_top (vol_univ_lt_top M hne) (lt_of_le_of_lt h2 hu_lt)
  have hmem : MemLp F 2 μB := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hF_m.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  refine ⟨hmem, ?_⟩
  have hint_prod : Integrable F μB := hmem.integrable one_le_two
  exact hint_prod.prod_left_ae

/-! ### Part 2: Weighted Cauchy-Schwarz & Sharp Tonelli Schur's Test -/

/-- Weighted Cauchy-Schwarz inequality `(∫ w g)² ≤ (∫ w) * (∫ w g²)` for nonnegative `w, g`. -/
lemma cauchy_schwarz_weight_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w μ) (hwg_int : Integrable (fun x => w x * g x) μ)
    (hwg2_int : Integrable (fun x => w x * g x ^ 2) μ) :
    (∫ x, w x * g x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * (∫ x, w x * g x ^ 2 ∂μ) := by
  set C := ∫ x, w x ∂μ
  set I₁ := ∫ x, w x * g x ∂μ
  set I₂ := ∫ x, w x * g x ^ 2 ∂μ
  have hC_nn : 0 ≤ C := integral_nonneg hw_nn
  by_cases hC0 : C = 0
  · have hae0 : ∀ᵐ x ∂μ, w x = 0 := (integral_eq_zero_iff_of_nonneg hw_nn hw_int).mp hC0
    have hI1 : I₁ = 0 := integral_eq_zero_of_ae (by filter_upwards [hae0] with x hx; simp [hx])
    rw [hI1, hC0]; simp
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    have hq : 0 ≤ ∫ x, w x * (g x - I₁ / C) ^ 2 ∂μ :=
      integral_nonneg fun x => mul_nonneg (hw_nn x) (sq_nonneg _)
    have hexp : (fun x => w x * (g x - I₁ / C) ^ 2) =
        fun x => (w x * g x ^ 2 - (2 * (I₁ / C)) * (w x * g x)) + (I₁ / C) ^ 2 * w x := by
      ext x; ring
    have hint1 : Integrable (fun x => w x * g x ^ 2 - (2 * (I₁ / C)) * (w x * g x)) μ :=
      hwg2_int.sub (hwg_int.const_mul _)
    have hint2 : Integrable (fun x => (I₁ / C) ^ 2 * w x) μ := hw_int.const_mul _
    rw [hexp, integral_add hint1 hint2, integral_sub hwg2_int (hwg_int.const_mul _),
      integral_const_mul, integral_const_mul] at hq
    have hmul := mul_nonneg hC_pos.le hq
    have hsimp : C * (I₂ - 2 * (I₁ / C) * I₁ + (I₁ / C) ^ 2 * C) = C * I₂ - I₁ ^ 2 := by
      field_simp [hC0]; ring
    linarith

include hne hν_chart in
/-- **Sharp Tonelli Schur's Test (`L²` bound on `M.core.vol`):**
    For any continuous radial kernel `K : ℝ → ℝ` with `K ≥ 0`, `K r = 0` for `r ≥ ε`, and
    `∫ ξ : ℝ^d, K ‖ξ‖ = C_K`, the operator `U ↦ (x ∈ D_ε ↦ ∫_{ξ ∈ B(0, 4ε)} K ‖ξ‖ U(ballPt ξ))`
    has `L¹(M.core.vol)` norm `≤ C_K`! -/
lemma tonelli_schur_vol {ε C_K : ℝ} (hε : 0 < ε) (K : ℝ → ℝ)
    (hK_cont : Continuous K) (hK_nn : ∀ r, 0 ≤ K r) (hK_zero : ∀ r, ε ≤ r → K r = 0)
    (hK_int : ∫ ξ : EuclideanVec d, K ‖ξ‖ = C_K)
    (U : M.core.Carrier → ℝ≥0∞) (hU_m : Measurable U) :
    ∫⁻ x : M.core.Carrier,
      (if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
        ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
          (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ENNReal.ofReal (K ‖ξ‖) * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
          else 0) ∂volume
      else 0) ∂M.core.vol ≤
      ENNReal.ofReal C_K * ∫⁻ y : M.core.Carrier, U y ∂M.core.vol := by
  haveI : SigmaFinite M.core.vol :=
    haveI : IsFiniteMeasure M.core.vol := ⟨vol_univ_lt_top M hne⟩
    inferInstance
  -- Step 1: Rewrite the inner `ξ`-integral as `∫⁻ y, ENNReal.ofReal (K (dist x y)) * U y ∂M.core.vol`!
  set D_M : Set M.core.Carrier := { x : M.core.Carrier | ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε }
  have hD_meas : MeasurableSet D_M := by
    have heq : D_M = { x : M.core.Carrier | ((mollK M hne : ℝ) - 2) * ε < regularScale x M.core.Sigma } := by
      ext x; simp only [D_M, mollD, distToSigma, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hlt⟩; exact hlt
      · intro hlt
        have hK10 : (10 : ℝ) ≤ (mollK M hne : ℝ) := Nat.ofNat_le_cast.mpr (mollK_ge_ten M hne)
        have hpos : 0 < regularScale x M.core.Sigma := by nlinarith
        have hreg : x ∉ M.core.Sigma := fun hm => by rw [regularScale_zero_of_mem hm] at hpos; linarith
        exact ⟨hreg, hlt⟩
    rw [heq]; exact (isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma)).measurableSet
  have hinner_eq : ∀ x : M.core.Carrier,
      (if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
        ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
          (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ENNReal.ofReal (K ‖ξ‖) * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
          else 0) ∂volume
      else 0) =
      ∫⁻ y : M.core.Carrier, (if x ∈ D_M then ENNReal.ofReal (K (dist x y)) * U y else 0) ∂M.core.vol := by
    intro x
    by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
    · have hxD : x ∈ D_M := hx
      rw [dite_eq_left hx]
      simp_rw [if_pos hxD]
      set hb := ballAtD M hne hε hx.2
      have hmeas_y : Measurable (fun y : M.core.Carrier => ENNReal.ofReal (K (dist x y)) * U y) :=
        (ENNReal.continuous_ofReal.comp (hK_cont.comp (continuous_const.dist continuous_id))).measurable.mul hU_m
      have hsupp_ball : ∫⁻ y : M.core.Carrier, ENNReal.ofReal (K (dist x y)) * U y ∂M.core.vol =
          ∫⁻ y in Metric.ball x (4 * ε), ENNReal.ofReal (K (dist x y)) * U y ∂M.core.vol := by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ Metric.ball x (4 * ε)
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          have hge : ε ≤ dist x y := by
            have h4 : 4 * ε ≤ dist y x := by simpa [Metric.mem_ball] using hy
            rw [dist_comm]; linarith
          rw [hK_zero _ hge, ENNReal.ofReal_zero, zero_mul]
      rw [hsupp_ball, lintegral_vol_ballIso M hne hν_chart hb _ hmeas_y]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
      rw [dite_eq_left hξ, dite_eq_left hξ]
      have hdist : dist x (ballPt M hb ξ hξ).1 = ‖ξ‖ := by
        have h1 := ballIso_symm_dist M hb ⟨0, Metric.mem_ball_self (by positivity)⟩ ⟨ξ, hξ⟩
        have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x := by
          rw [← ballIso_center M hb, Equiv.symm_apply_apply]
        rw [h0] at h1
        simpa [ballPt, dist_zero_left] using h1
      rw [hdist]
    · have hxD : x ∉ D_M := hx
      rw [dite_eq_right hx]
      have h0 : (fun y : M.core.Carrier => if x ∈ D_M then ENNReal.ofReal (K (dist x y)) * U y else 0) = fun _ => 0 :=
        funext fun _ => if_neg hxD
      rw [h0, lintegral_zero]
  rw [lintegral_congr hinner_eq]
  -- Step 2: Apply Tonelli (`lintegral_lintegral_swap`) on `(M.core.vol, M.core.vol)`!
  have hjoint_m : Measurable (fun p : M.core.Carrier × M.core.Carrier =>
      if p.1 ∈ D_M then ENNReal.ofReal (K (dist p.1 p.2)) * U p.2 else 0) :=
    Measurable.ite (hD_meas.preimage measurable_fst)
      ((ENNReal.continuous_ofReal.comp (hK_cont.comp continuous_dist)).measurable.mul (hU_m.comp measurable_snd))
      measurable_const
  rw [lintegral_lintegral_swap hjoint_m.aemeasurable]
  rw [← lintegral_const_mul _ hU_m]
  refine lintegral_mono fun y => ?_
  have hpull : ∫⁻ x : M.core.Carrier, (if x ∈ D_M then ENNReal.ofReal (K (dist x y)) * U y else 0) ∂M.core.vol =
      (∫⁻ x : M.core.Carrier, (if x ∈ D_M then ENNReal.ofReal (K (dist x y)) else 0) ∂M.core.vol) * U y := by
    have hm_xy : Measurable (fun x : M.core.Carrier => if x ∈ D_M then ENNReal.ofReal (K (dist x y)) else 0) :=
      Measurable.ite hD_meas
        (ENNReal.continuous_ofReal.comp (hK_cont.comp (continuous_id.dist continuous_const))).measurable measurable_const
    rw [← lintegral_mul_const _ hm_xy]
    refine lintegral_congr fun x => by split_ifs <;> simp
  rw [hpull]
  refine mul_le_mul' ?_ le_rfl
  -- Step 3: Bound `∫⁻ x ∈ D_M, ENNReal.ofReal (K (dist x y)) ∂M.core.vol ≤ ENNReal.ofReal C_K` via `ballAtNearby`!
  by_cases hex : ∃ x₀ : M.core.Carrier, x₀ ∈ D_M ∧ dist x₀ y < ε
  · obtain ⟨x₀, hx₀, hdist₀⟩ := hex
    obtain ⟨hy_reg, hb_y⟩ := ballAtNearby M hne hε hx₀.2 hdist₀
    have hle_ball : ∫⁻ x : M.core.Carrier, (if x ∈ D_M then ENNReal.ofReal (K (dist x y)) else 0) ∂M.core.vol ≤
        ∫⁻ x in Metric.ball y ε, ENNReal.ofReal (K (dist y x)) ∂M.core.vol := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hxB : x ∈ Metric.ball y ε
      · rw [Set.indicator_of_mem hxB, dist_comm y x]
        split_ifs <;> [exact le_rfl; exact bot_le]
      · rw [Set.indicator_of_notMem hxB]
        have hge : ε ≤ dist x y := by simpa [Metric.mem_ball] using hxB
        split_ifs <;> [rw [hK_zero _ hge, ENNReal.ofReal_zero]; exact le_rfl]
    refine hle_ball.trans ?_
    have hm_ky : Measurable (fun z : M.core.Carrier => ENNReal.ofReal (K (dist y z))) :=
      (ENNReal.continuous_ofReal.comp (hK_cont.comp (continuous_const.dist continuous_id))).measurable
    let yReg : MReg M := ⟨y, hy_reg⟩
    let hb_y' : HasGlobalEuclideanBall d M.core.Sigma yReg.1 ε hε := hb_y
    rw [lintegral_vol_ballIso M hne hν_chart hb_y' (fun z => ENNReal.ofReal (K (dist y z))) hm_ky]
    have hrad : ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) ε,
        (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) ε then
          ENNReal.ofReal (K (dist y (ballPt M hb_y' ξ hξ).1)) else 0) ∂volume =
        ∫⁻ ξ : EuclideanVec d, ENNReal.ofReal (K ‖ξ‖) ∂volume := by
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_congr fun ξ => ?_
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) ε
      · rw [Set.indicator_of_mem hξ, dite_eq_left hξ]
        have hd : dist y (ballPt M hb_y' ξ hξ).1 = ‖ξ‖ := by
          have h1 := ballIso_symm_dist M hb_y' ⟨0, Metric.mem_ball_self hε⟩ ⟨ξ, hξ⟩
          have h0 : ((ballIso M hb_y').symm ⟨0, Metric.mem_ball_self hε⟩).1 = y := by
            rw [← ballIso_center M hb_y', Equiv.symm_apply_apply]
          rw [h0] at h1; simpa [ballPt, dist_zero_left] using h1
        rw [hd]
      · rw [Set.indicator_of_notMem hξ]
        have hge : ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        rw [hK_zero _ hge, ENNReal.ofReal_zero]
    rw [hrad]
    have hK_int_rad : Integrable (fun ξ : EuclideanVec d => K ‖ξ‖) volume := by
      have hsupp : HasCompactSupport (fun ξ : EuclideanVec d => K ‖ξ‖) :=
        (isCompact_closedBall (0 : EuclideanVec d) ε).of_isClosed_subset isClosed_closure
          (closure_minimal (fun ξ hξ => by
            rw [Function.mem_support] at hξ
            rw [Metric.mem_closedBall, dist_zero_right]
            by_contra hgt; push_neg at hgt; exact hξ (hK_zero _ hgt.le)) Metric.isClosed_closedBall)
      exact (hK_cont.comp continuous_norm).integrable_of_hasCompactSupport hsupp
    rw [← ofReal_integral_eq_lintegral_ofReal hK_int_rad (Eventually.of_forall fun ξ => hK_nn _), hK_int]
  · -- No `x ∈ D_M` has `dist x y < ε`, so the integrand is identically `0`!
    push_neg at hex
    have h0 : ∀ x : M.core.Carrier, (if x ∈ D_M then ENNReal.ofReal (K (dist x y)) else 0) = 0 := fun x => by
      by_cases hx : x ∈ D_M
      · rw [if_pos hx, hK_zero _ (hex x hx), ENNReal.ofReal_zero]
      · rw [if_neg hx]
    simp only [h0, lintegral_zero, zero_le]

/-- Continuity of `ballTrivInv M hb` on `{ z : UnitTangent M // (utProj M z).1 ∈ ball x₀.1 R }`! -/
lemma continuous_ballTrivInv {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR) :
    Continuous (fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R } =>
      ballTrivInv M hb z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, hz₀⟩
  set y₀ := (ballIso M hb ⟨(utProj M z₀).1, hz₀⟩).1
  have hy₀ : y₀ ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z₀).1, hz₀⟩).2
  set c := frameChart M (utProj M z₀); have hc := frameChart_mem M (utProj M z₀)
  have hpt₀ : ballPt M hb y₀ hy₀ = utProj M z₀ := by
    apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z₀).1, hz₀⟩)).1 = (utProj M z₀).1
    rw [Equiv.symm_apply_apply]
  have hsrc₀ : (ballPt M hb y₀ hy₀).1 ∈ c.source := hpt₀.symm ▸ mem_frameChart_source M (utProj M z₀)
  obtain ⟨δ, b, hδ, hsub_δ, haff⟩ := Classical.choose_spec (ballChart_local_affine M hb hy₀ hc hsrc₀).exists
  set Q₀ := ballChartRot M hb y₀ hy₀ c hc hsrc₀
  have hiso_cont : Continuous (fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R } =>
      (ballIso M hb ⟨(utProj M z.1).1, z.2⟩).1) :=
    continuous_subtypeVal.comp ((Isometry.continuous (f := ballIso M hb) fun a b => by
      change edist (ballIso M hb a).1 (ballIso M hb b).1 = edist a.1 b.1
      rw [edist_dist, edist_dist, ballIso_dist M hb]).comp
      (((continuous_subtypeVal.comp (continuous_utProj M)).comp continuous_subtypeVal).subtype_mk _))
  have hU_open : IsOpen { z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R } |
      (ballIso M hb ⟨(utProj M z.1).1, z.2⟩).1 ∈ Metric.ball y₀ δ } :=
    Metric.isOpen_ball.preimage hiso_cont
  have hU_mem : (⟨z₀, hz₀⟩ : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R }) ∈
      { z | (ballIso M hb ⟨(utProj M z.1).1, z.2⟩).1 ∈ Metric.ball y₀ δ } := Metric.mem_ball_self hδ
  have hU_src : ∀ z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R },
      (ballIso M hb ⟨(utProj M z.1).1, z.2⟩).1 ∈ Metric.ball y₀ δ → (utProj M z.1).1 ∈ c.source := by
    intro z hz_u
    have hpt_z : ballPt M hb (ballIso M hb ⟨(utProj M z.1).1, z.2⟩).1 (hsub_δ hz_u) = utProj M z.1 := by
      apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z.1).1, z.2⟩)).1 = (utProj M z.1).1
      rw [Equiv.symm_apply_apply]
    rw [← hpt_z]; exact (haff _ hz_u).1
  let U := { z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R } |
      (ballIso M hb ⟨(utProj M z.1).1, z.2⟩).1 ∈ Metric.ball y₀ δ }
  have hvel_cont : ContinuousOn (fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball x₀.1 R } =>
      (ballTrivInv M hb z.1 z.2).2) U := by
    let gv : U → Metric.sphere (0 : EuclideanVec d) 1 := fun z =>
      orthSphereMap Q₀⁻¹ (utChartHomeomorph M c hc ⟨z.1.1, hU_src z.1 z.2⟩).2
    have hgv_cont : Continuous gv :=
      ((Q₀⁻¹.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).comp
        (continuous_snd.comp ((utChartHomeomorph M c hc).continuous.comp
          ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hgv_cont.congr fun z => ?_
    set yz := (ballIso M hb ⟨(utProj M z.1.1).1, z.1.2⟩).1
    have hyz_δ : yz ∈ Metric.ball y₀ δ := z.2
    have hyz_R : yz ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z.1.1).1, z.1.2⟩).2
    have hpt_z : ballPt M hb yz hyz_R = utProj M z.1.1 := by
      apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z.1.1).1, z.1.2⟩)).1 = (utProj M z.1.1).1
      rw [Equiv.symm_apply_apply]
    have hsrc_z : (ballPt M hb yz hyz_R).1 ∈ c.source := (haff yz hyz_δ).1
    have hQ_eq : ballChartRot M hb yz hyz_R c hc hsrc_z = Q₀ := by
      refine (ballChart_local_affine M hb hyz_R hc hsrc_z).unique
        (Classical.choose_spec (ballChart_local_affine M hb hyz_R hc hsrc_z).exists) ?_
      obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball yz hyz_δ
      exact ⟨δ', b, hδ', hsub'.trans hsub_δ, fun z' hz' => haff z' (hsub' hz')⟩
    have hmk := ballTrivMk_ballTrivInv M hb z.1.1 z.1.2
    have hv_eq := utChartEquiv_ballTrivMk M hb hyz_R hc hsrc_z (ballTrivInv M hb z.1.1 z.1.2).2
    have hsub_eq : (⟨ballTrivMk M hb yz hyz_R (ballTrivInv M hb z.1.1 z.1.2).2, hsrc_z⟩ :
        { u : UnitTangent M // (utProj M u).1 ∈ c.source }) = ⟨z.1.1, hU_src z.1 z.2⟩ :=
      Subtype.ext hmk
    rw [hsub_eq, hQ_eq] at hv_eq
    change orthSphereMap Q₀⁻¹ (utChartEquiv M c hc ⟨z.1.1, hU_src z.1 z.2⟩).2 = (ballTrivInv M hb z.1.1 z.1.2).2
    rw [hv_eq]
    apply Subtype.ext; change (Q₀⁻¹.1 * Q₀.1).val _ = _; simp
  exact (hiso_cont.continuousAt).prodMk (hvel_cont.continuousAt (hU_open.mem_nhds hU_mem))

/-- Joint measurability of `rawMollify M hne hε u₀` for any measurable `u₀ : UnitTangent M → ℂ`! -/
theorem measurable_rawMollify {ε : ℝ} (hε : 0 < ε) {u₀ : UnitTangent M → ℂ} (hu₀_m : Measurable u₀) :
    Measurable (rawMollify M hne hε u₀) := by
  let D_M : Set M.core.Carrier := { x | ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε }
  have hopen_ball : ∀ x : D_M, IsOpen (Metric.ball x.1 ε) := fun _ => Metric.isOpen_ball
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : D_M => Metric.ball x.1 ε) hopen_ball
  by_cases hS_empty : S = ∅
  · have h0 : rawMollify M hne hε u₀ = 0 := by
      ext z; unfold rawMollify
      have hnot : utProj M z ∉ mollD M hne ε := fun hm => by
        have hmem : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hm⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hS_empty, Set.biUnion_empty] at hmem; exact hmem
      rw [dite_eq_right hnot]; rfl
    rw [h0]; exact measurable_const
  · obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hS_empty)
    let B_M : ℕ → Set M.core.Carrier := fun n => Metric.ball (seq n).1 ε
    let E_M : ℕ → Set M.core.Carrier := fun n => (B_M n \ ⋃ k < n, B_M k) ∩ D_M
    let E_Z : ℕ → Set (UnitTangent M) := fun n => { z | (utProj M z).1 ∈ E_M n }
    have hD_meas : MeasurableSet D_M := by
      have heq : D_M = { x : M.core.Carrier | ((mollK M hne : ℝ) - 2) * ε < regularScale x M.core.Sigma } := by
        ext x; simp only [D_M, mollD, distToSigma, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hlt⟩; exact hlt
        · intro hlt
          have hK10 : (10 : ℝ) ≤ (mollK M hne : ℝ) := Nat.ofNat_le_cast.mpr (mollK_ge_ten M hne)
          have hpos : 0 < regularScale x M.core.Sigma := by nlinarith
          exact ⟨fun hm => by rw [regularScale_zero_of_mem hm] at hpos; linarith, hlt⟩
      rw [heq]; exact (isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma)).measurableSet
    have hEM_meas : ∀ n, MeasurableSet (E_M n) := fun n =>
      (Metric.isOpen_ball.measurableSet.diff
        (MeasurableSet.biUnion (Set.to_countable _) fun k _ => Metric.isOpen_ball.measurableSet)).inter hD_meas
    have hEZ_meas : ∀ n, MeasurableSet (E_Z n) := fun n =>
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable (hEM_meas n)
    have hpiece_m : ∀ n : ℕ, Measurable ((E_Z n).indicator (rawMollify M hne hε u₀)) := fun n => by
      set xₙ : MReg M := ⟨(seq n).1, (seq n).2.1⟩
      set hbₙ := ballAtD M hne hε (seq n).2.2
      let F_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hbₙ q.1 hξ q.2) else 0
      have hFn_m : Measurable F_n := measurable_ballTrivPullback M hbₙ hu₀_m
      let G_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
        ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (q.1 - ξ) : ℝ) : ℂ) * F_n (ξ, q.2)
      have hGn_m : StronglyMeasurable G_n := by
        have hker_m : StronglyMeasurable (fun p : (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) × EuclideanVec d =>
            ((scaledBump d ε (p.1.1 - p.2) : ℝ) : ℂ) * F_n (p.2, p.1.2)) :=
          ((Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp
            ((continuous_fst.comp continuous_fst).sub continuous_snd))).stronglyMeasurable).mul
            (hFn_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
        exact hker_m.integral_prod_right'
      have hopen_B : IsOpen { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) } :=
        Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_utProj M))
      let h_n : UnitTangent M → ℂ := fun z =>
        if hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) then G_n (ballTrivInv M hbₙ z hz) else 0
      have hhn_m : Measurable h_n := by
        intro s hs
        have hpre : h_n ⁻¹' s =
            (Subtype.val '' ((fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) } =>
              G_n (ballTrivInv M hbₙ z.1 z.2)) ⁻¹' s)) ∪
            (if (0 : ℂ) ∈ s then { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) }ᶜ else ∅) := by
          ext z; by_cases hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε)
          · rw [Set.mem_preimage]; dsimp only [h_n]; rw [dite_eq_left hz]
            simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff, Set.mem_ofPred_eq]
            constructor
            · intro h1; left; exact ⟨z, hz, h1, rfl⟩
            · rintro (⟨_, _, h1, rfl⟩ | h2)
              · exact h1
              · split_ifs at h2 with h0
                · exact absurd hz h2
                · exact False.elim h2
          · rw [Set.mem_preimage]; dsimp only [h_n]; rw [dite_eq_right hz]
            simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff, Set.mem_ofPred_eq]
            constructor
            · intro h0; right; rw [if_pos h0]; exact hz
            · rintro (⟨_, hz', _, rfl⟩ | h2)
              · exact absurd hz' hz
              · split_ifs at h2 with h0
                · exact h0
                · exact False.elim h2
        rw [hpre]
        refine ((MeasurableEmbedding.subtypeVal hopen_B.measurableSet).measurableSet_image.mpr
          ((hGn_m.measurable.comp (continuous_ballTrivInv M hbₙ).measurable) hs)).union ?_
        split_ifs
        · exact hopen_B.measurableSet.compl
        · exact MeasurableSet.empty
      have heq_ind : (E_Z n).indicator (rawMollify M hne hε u₀) = (E_Z n).indicator h_n := by
        ext z; by_cases hz : z ∈ E_Z n
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          have hzB1 : (utProj M z).1 ∈ Metric.ball xₙ.1 ε := hz.1.1
          have hzB4 : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) := Metric.ball_subset_ball (by linarith) hzB1
          have hzD : utProj M z ∈ mollD M hne ε := hz.2.2
          dsimp only [h_n]; rw [dite_eq_left hzB4]
          set y := (ballTrivInv M hbₙ z hzB4).1
          set w := (ballTrivInv M hbₙ z hzB4).2
          have hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
            have h1 := ballIso_dist M hbₙ ⟨(utProj M z).1, hzB4⟩ ⟨xₙ.1, Metric.mem_ball_self (by positivity)⟩
            rw [ballIso_center M hbₙ] at h1
            rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).1 0 < 2 * ε
            rw [← h1]; exact lt_trans (Metric.mem_ball.mp hzB1) (by linarith)
          have hy4 : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hy2
          have hmk := ballTrivMk_ballTrivInv M hbₙ z hzB4
          have hpt : ballPt M hbₙ y hy4 = utProj M z := by rw [← utProj_ballTrivMk M hbₙ y hy4 w, hmk]
          have hconv := rawMollify_ballTrivMk M hne hε u₀ hbₙ hy2 (hpt.symm ▸ hzD) w
          have hmk' : ballTrivMk M hbₙ y (Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2) w = z := hmk
          rw [hmk'] at hconv
          exact hconv
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      rw [heq_ind]; exact hhn_m.indicator (hEZ_meas n)
    have hEZ_cov : ∀ z : UnitTangent M, utProj M z ∈ mollD M hne ε → ∃! n : ℕ, z ∈ E_Z n := by
      intro z hzD
      have hmem_cov : (utProj M z).1 ∈ ⋃ n : ℕ, B_M n := by
        have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hzD⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
      rw [Set.mem_iUnion] at hmem_cov
      let n₀ := Nat.find hmem_cov
      refine ⟨n₀, ⟨⟨Nat.find_spec hmem_cov, by simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min hmem_cov hk⟩,
        (utProj M z).2, hzD⟩, fun m hm => ?_⟩
      by_contra hne_mn
      rcases lt_or_gt_of_ne hne_mn with hlt | hgt
      · exact Nat.find_min hmem_cov hlt hm.1.1
      · exact hm.1.2 (Set.mem_iUnion₂.mpr ⟨n₀, hgt, Nat.find_spec hmem_cov⟩)
    have hlim_pt : ∀ z : UnitTangent M,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (E_Z n).indicator (rawMollify M hne hε u₀) z)
          atTop (𝓝 (rawMollify M hne hε u₀ z)) := by
      intro z
      by_cases hzD : utProj M z ∈ mollD M hne ε
      · obtain ⟨n₀, hn₀, huniq⟩ := hEZ_cov z hzD
        refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
        rw [Finset.sum_eq_single n₀]
        · exact Set.indicator_of_mem hn₀ _
        · intro m _ hm; exact Set.indicator_of_notMem (fun h => hm (huniq m h)) _
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · have h0 : rawMollify M hne hε u₀ z = 0 := by unfold rawMollify; rw [dite_eq_right hzD]
        rw [h0]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun n _ => ?_
        exact Set.indicator_of_notMem (fun (hm : z ∈ E_Z n) => hzD hm.2.2) _
    exact measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum _ fun n _ => hpiece_m n)
      (tendsto_pi_nhds.mpr hlim_pt)

set_option maxHeartbeats 800000 in
include hne hν_chart in
/-- Sharp `L²` contraction: `MemLp (rawMollify ε u₀) 2 ν` and `eLpNorm (rawMollify ε u₀) 2 ν ≤ eLpNorm u₀ 2 ν`! -/
theorem memLp_rawMollify {ε : ℝ} (hε : 0 < ε) {u₀ : UnitTangent M → ℂ}
    (hu₀_m : Measurable u₀) (hu₀_lp : MemLp u₀ 2 ν) :
    MemLp (rawMollify M hne hε u₀) 2 ν ∧
    eLpNorm (rawMollify M hne hε u₀) 2 ν ≤ eLpNorm u₀ 2 ν := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  have hm : Measurable (rawMollify M hne hε u₀) := measurable_rawMollify M hne hε hu₀_m
  have hL_eq : eLpNorm (rawMollify M hne hε u₀) 2 ν = (∫⁻ z, ‖rawMollify M hne hε u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
    simp
  have hR_eq : eLpNorm u₀ 2 ν = (∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hu₀_m.aestronglyMeasurable]
    simp
  have hlint_le : ∫⁻ z, ‖rawMollify M hne hε u₀ z‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [lintegral_nu_eq_vol_fiber M hne hν_chart _ (hm.enorm.pow_const (2 : ℝ)),
      lintegral_nu_eq_vol_fiber M hne hν_chart _ (hu₀_m.enorm.pow_const (2 : ℝ))]
    refine mul_le_mul' le_rfl ?_
    set U : M.core.Carrier → ℝ≥0∞ := fiberLinteg M (fun z => ‖u₀ z‖ₑ ^ (2 : ℝ))
    have hU_m : Measurable U := measurable_fiberLinteg M _ (hu₀_m.enorm.pow_const (2 : ℝ))
    have hpt_x : ∀ x : M.core.Carrier,
        fiberLinteg M (fun z => ‖rawMollify M hne hε u₀ z‖ₑ ^ (2 : ℝ)) x ≤
          if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
            ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ENNReal.ofReal (scaledBump d ε ξ) * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
              else 0) ∂volume
          else 0 := by
      intro x
      by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
      · rw [dite_eq_left hx]
        set p : MReg M := ⟨x, hx.1⟩
        set hb := ballAtD M hne hε hx.2
        have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
        have hpt0 : (ballPt M hb 0 h0_mem).1 = x := by
          change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x
          rw [← ballIso_center M hb, Equiv.symm_apply_apply]
        have hpt0_reg : ballPt M hb 0 h0_mem = p := Subtype.ext hpt0
        conv_lhs => rw [← hpt0]
        rw [fiberLinteg_eq_ball M _ hb h0_mem]
        -- For `σ`-a.e. `w`, `ξ ↦ ‖u₀ (ballTrivMk hb ξ w)‖²` is integrable on `ball 0 (4 * ε)`!
        have hmem_F := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hu₀_m hu₀_lp).1
        have hae_w : ∀ᵐ w ∂(sphereProbMeasure d),
            IntegrableOn (fun ξ : EuclideanVec d =>
              if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0)
              (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume := by
          have hsq := (hmem_F.integrable_norm_pow (by norm_num)).prod_left_ae
          filter_upwards [hsq] with w hw
          refine hw.congr (Eventually.of_forall fun ξ => ?_)
          dsimp only; split_ifs <;> simp
        -- Integrate the pointwise bound over `(w, ξ)` by Tonelli.
        have hbound_w : ∀ᵐ w ∂(sphereProbMeasure d),
            ‖rawMollify M hne hε u₀ (ballTrivMk M hb 0 h0_mem w)‖ₑ ^ (2 : ℝ) ≤
              ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ENNReal.ofReal (scaledBump d ε ξ) * ‖u₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)
                else 0) ∂volume := by
          filter_upwards [hae_w] with w hw
          set z := ballTrivMk M hb 0 h0_mem w
          have hz_proj : utProj M z = p := hpt0_reg
          have hz_D : utProj M z ∈ mollD M hne ε := hz_proj ▸ hx.2
          have hconv0 := rawMollify_ballTrivMk M hne hε u₀ hb (Metric.mem_ball_self (by positivity))
            (by simpa [hpt0_reg] using hx.2) w
          have h0_sub : Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) (Metric.mem_ball_self (by positivity)) = h0_mem := rfl
          -- From `hconv0`, `rawMollify u₀ z = ∫ ξ in ball 0 (3ε), ρ_ε(-ξ) * u₀(ballTrivMk hb ξ w)`!
          -- Even simpler: prove `‖rawMollify u₀ z‖² ≤ ∫ ξ in ball 0 (4ε), ρ_ε(ξ) * ‖u₀(ballTrivMk hb ξ w)‖²` directly from `hconv0`!
          have hle_R : ‖rawMollify M hne hε u₀ z‖ ^ 2 ≤
              ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                scaledBump d ε ξ * (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0) := by
            have hconv0' : rawMollify M hne hε u₀ z =
                ∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w) else 0 := by
              rw [hconv0, ← integral_indicator Metric.isOpen_ball.measurableSet]
              refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
              by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
              · have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hξ3
                rw [Set.indicator_of_mem hξ3]; dsimp only
                rw [zero_sub, scaledBump_neg, dite_eq_left hξ4, dite_eq_left hξ4]
              · rw [Set.indicator_of_notMem hξ3]; dsimp only
                have hge : ε ≤ ‖ξ‖ := by
                  have : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
                  linarith
                rw [scaledBump_eq_zero_of_ge d hε hge]; split_ifs <;> simp
            let g : EuclideanVec d → ℝ := fun ξ =>
              if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ else 0
            have hg_sq : ∀ ξ, g ξ ^ 2 = if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0 := fun ξ => by dsimp only [g]; split_ifs <;> simp
            have hraw_le : ‖rawMollify M hne hε u₀ z‖ ≤ ∫ ξ : EuclideanVec d, scaledBump d ε ξ * g ξ := by
              rw [hconv0']
              calc ‖∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                      ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w) else 0‖
                  ≤ ∫ ξ : EuclideanVec d, ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                      ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w) else 0‖ :=
                    norm_integral_le_integral_norm _
                _ = ∫ ξ : EuclideanVec d, scaledBump d ε ξ * g ξ := by
                    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                    dsimp only [g]; split_ifs with hξ
                    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d hε ξ)]
                    · simp
            have hρ_int : Integrable (scaledBump d ε) volume :=
              (contDiff_scaledBump d ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d hε)
            obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
            have hρ_g2_int : Integrable (fun ξ => scaledBump d ε ξ * g ξ ^ 2) volume := by
              have hrew : (fun ξ => scaledBump d ε ξ * g ξ ^ 2) =
                  (Metric.ball (0 : EuclideanVec d) (4 * ε)).indicator (fun ξ => scaledBump d ε ξ * g ξ ^ 2) := by
                ext ξ; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                · rw [Set.indicator_of_mem hξ]
                · rw [Set.indicator_of_notMem hξ, hg_sq, dite_eq_right hξ, mul_zero]
              rw [hrew, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
              have hmeas_g2 : AEStronglyMeasurable (fun ξ => g ξ ^ 2) (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
                simp_rw [hg_sq]; exact hw.aestronglyMeasurable
              refine (hw.norm.const_mul (max Bρ 0)).mono'
                ((contDiff_scaledBump d ε).continuous.aestronglyMeasurable.mul hmeas_g2)
                (Eventually.of_forall fun ξ => ?_)
              rw [norm_mul, Real.norm_of_nonneg (scaledBump_nonneg d hε ξ), Real.norm_of_nonneg (sq_nonneg _), hg_sq,
                Real.norm_of_nonneg (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])]
              have h1 : scaledBump d ε ξ ≤ max Bρ 0 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hBρ ξ).trans (le_max_left _ _))
              exact mul_le_mul_of_nonneg_right h1 (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
            have hρ_g_int : Integrable (fun ξ => scaledBump d ε ξ * g ξ) volume := by
              have hm_g : AEStronglyMeasurable g volume := by
                have h1 : AEStronglyMeasurable (fun ξ => ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖) volume :=
                  (measurable_ballTrivPullback_slice M hb hu₀_m w).norm.aestronglyMeasurable
                refine h1.congr (Eventually.of_forall fun ξ => ?_)
                dsimp only [g]; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                · rw [dite_eq_left hξ, dite_eq_left hξ]
                · rw [dite_eq_right hξ, dite_eq_right hξ, norm_zero]
              refine (hρ_int.add hρ_g2_int).mono' ((contDiff_scaledBump d ε).continuous.aestronglyMeasurable.mul hm_g)
                (Eventually.of_forall fun ξ => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (scaledBump_nonneg d hε ξ) (by dsimp only [g]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]))]
              have h1 : g ξ ≤ 1 + g ξ ^ 2 := by nlinarith [sq_nonneg (g ξ - 1)]
              have h2 := mul_le_mul_of_nonneg_left h1 (scaledBump_nonneg d hε ξ)
              rw [Pi.add_apply]; linarith
            have hcs := cauchy_schwarz_weight_sq (scaledBump_nonneg d hε) hρ_int hρ_g_int hρ_g2_int
            rw [integral_scaledBump d hε, one_mul] at hcs
            have hI2_ball : (∫ ξ : EuclideanVec d, scaledBump d ε ξ * g ξ ^ 2) =
                ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  scaledBump d ε ξ * (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0) := by
              rw [← integral_indicator Metric.isOpen_ball.measurableSet]
              refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
              by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
              · dsimp only; rw [Set.indicator_of_mem hξ, hg_sq]
              · dsimp only; rw [Set.indicator_of_notMem hξ, hg_sq, dite_eq_right hξ, mul_zero]
            rw [← hI2_ball]
            exact (pow_le_pow_left₀ (norm_nonneg _) hraw_le 2).trans hcs
          have hL_enorm : ‖rawMollify M hne hε u₀ z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖rawMollify M hne hε u₀ z‖ ^ 2) := by
            rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          rw [hL_enorm]
          refine (ENNReal.ofReal_le_ofReal hle_R).trans ?_
          rw [ofReal_integral_eq_lintegral_ofReal]
          · refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ξ hξ
            rw [dite_eq_left hξ, dite_eq_left hξ, ENNReal.ofReal_mul (scaledBump_nonneg d hε ξ),
              ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
          · obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
            refine (hw.norm.const_mul (max Bρ 0)).mono'
              ((contDiff_scaledBump d ε).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
              (Eventually.of_forall fun ξ => ?_)
            rw [norm_mul, Real.norm_of_nonneg (scaledBump_nonneg d hε ξ)]
            have h1 : scaledBump d ε ξ ≤ max Bρ 0 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hBρ ξ).trans (le_max_left _ _))
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          · exact Eventually.of_forall fun ξ => mul_nonneg (scaledBump_nonneg d hε ξ) (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
        -- Integrate `hbound_w` over `w ∈ S^{d-1}` and swap `w` and `ξ` via Tonelli (`lintegral_lintegral_swap`)!
        refine (lintegral_mono_ae hbound_w).trans ?_
        have hjoint : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
            if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
              ENNReal.ofReal (scaledBump d ε p.2) * ‖u₀ (ballTrivMk M hb p.2 hξ p.1)‖ₑ ^ (2 : ℝ)
            else 0) :=
          measurable_ballTrivPullback_joint_mul M hb hu₀_m
            (ENNReal.continuous_ofReal.comp (contDiff_scaledBump d ε).continuous).measurable
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
        refine le_of_eq (setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_)
        rw [dite_eq_left hξ]
        have hmeas_w : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            ‖u₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)) :=
          measurable_ballTrivPullback_fiber_eNorm_sq M hb hu₀_m hξ
        simp_rw [dite_eq_left hξ]
        rw [lintegral_const_mul _ hmeas_w]; congr 1
        exact (fiberLinteg_eq_ball M (fun z => ‖u₀ z‖ₑ ^ (2 : ℝ)) hb hξ).symm
      · -- `x ∉ D_M`: `rawMollify u₀ = 0` on the entire fiber `S_x M°`!
        rw [dite_eq_right hx]
        unfold fiberLinteg
        by_cases hreg : x ∉ M.core.Sigma
        · rw [dite_eq_left hreg]
          have hnotD : (⟨x, hreg⟩ : MReg M) ∉ mollD M hne ε := fun hm => hx ⟨hreg, hm⟩
          have h0 : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
              ‖rawMollify M hne hε u₀ (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                (mem_frameChart_source M ⟨x, hreg⟩) w)‖ₑ ^ (2 : ℝ) = 0 := fun w => by
            unfold rawMollify
            have hnotD' : utProj M (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                (mem_frameChart_source M ⟨x, hreg⟩) w) ∉ mollD M hne ε := hnotD
            rw [dite_eq_right hnotD']; simp
          simp only [h0, lintegral_zero, le_rfl]
        · rw [dite_eq_right hreg]
    -- Apply `tonelli_schur_vol` with `K r := ε^{-d} stdRadialBumpRad d (r / ε)` and `C_K = 1`!
    refine (lintegral_mono hpt_x).trans ?_
    have hschur := tonelli_schur_vol M hne hν_chart hε (C_K := 1)
      (fun r => ε ^ (-(d : ℤ)) * stdRadialBumpRad d (r / ε))
      (continuous_const.mul ((continuous_stdRadialBumpRad d).comp (continuous_id.div_const ε)))
      (fun r => mul_nonneg (zpow_nonneg hε.le _) (stdRadialBumpRad_nonneg d _))
      (fun r hr => by
        rw [stdRadialBumpRad_eq_zero_of_ge d (by
          rw [abs_of_nonneg (div_nonneg (le_trans hε.le hr) hε.le), one_le_div hε]; exact hr), mul_zero])
      (by
        have heq : (fun ξ : EuclideanVec d => ε ^ (-(d : ℤ)) * stdRadialBumpRad d (‖ξ‖ / ε)) = scaledBump d ε :=
          funext fun ξ => (scaledBump_eq_rad d hε ξ).symm
        rw [heq]; exact integral_scaledBump d hε)
      U hU_m
    rw [ENNReal.ofReal_one, one_mul] at hschur
    refine le_trans (le_of_eq ?_) hschur
    refine lintegral_congr fun x => ?_
    by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
    · rw [dite_eq_left hx, dite_eq_left hx]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
      rw [dite_eq_left hξ, dite_eq_left hξ, scaledBump_eq_rad d hε ξ]
    · rw [dite_eq_right hx, dite_eq_right hx]
  have hlt_top : eLpNorm (rawMollify M hne hε u₀) 2 ν ≤ eLpNorm u₀ 2 ν := by
    rw [hL_eq, hR_eq]
    exact ENNReal.rpow_le_rpow hlint_le (by norm_num)
  refine ⟨?_, hlt_top⟩
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  exact lt_of_le_of_lt hlt_top hu₀_lp.eLpNorm_lt_top

set_option maxHeartbeats 1200000 in
include hne hν_chart in
/-- Sharp gradient `L²` bound: `MemLp (rawMollifyGrad ε u₀) 2 ν` and
    `eLpNorm (rawMollifyGrad ε u₀) 2 ν ≤ ENNReal.ofReal (mollCrho d * ε⁻¹) * eLpNorm u₀ 2 ν`! -/
theorem memLp_rawMollifyGrad {ε : ℝ} (hε : 0 < ε) {u₀ : UnitTangent M → ℂ}
    (hu₀_m : Measurable u₀) (hu₀_lp : MemLp u₀ 2 ν) :
    MemLp (rawMollifyGrad M hne hε u₀) 2 ν ∧
    eLpNorm (rawMollifyGrad M hne hε u₀) 2 ν ≤
      ENNReal.ofReal (mollCrho d * ε⁻¹) * eLpNorm u₀ 2 ν := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  -- Step 1: Build an explicit measurable function `g_grad` agreeing with `rawMollifyGrad u₀` on `S_x M°` for `σ`-a.e. `w` at EVERY `x` (and `ν`-a.e.)!
  let D_M : Set M.core.Carrier := { x | ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε }
  have hopen_ball : ∀ x : D_M, IsOpen (Metric.ball x.1 ε) := fun _ => Metric.isOpen_ball
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : D_M => Metric.ball x.1 ε) hopen_ball
  by_cases hS_empty : S = ∅
  · have h0 : rawMollifyGrad M hne hε u₀ = 0 := by
      ext z a; unfold rawMollifyGrad
      have hnot : utProj M z ∉ mollD M hne ε := fun hm => by
        have hmem : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hm⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hS_empty, Set.biUnion_empty] at hmem; exact hmem
      rw [dite_eq_right hnot]; rfl
    rw [h0]; exact ⟨MemLp.zero, by simp⟩
  · obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hS_empty)
    let B_M : ℕ → Set M.core.Carrier := fun n => Metric.ball (seq n).1 ε
    let E_M : ℕ → Set M.core.Carrier := fun n => (B_M n \ ⋃ k < n, B_M k) ∩ D_M
    let E_Z : ℕ → Set (UnitTangent M) := fun n => { z | (utProj M z).1 ∈ E_M n }
    have hD_meas : MeasurableSet D_M := by
      have heq : D_M = { x : M.core.Carrier | ((mollK M hne : ℝ) - 2) * ε < regularScale x M.core.Sigma } := by
        ext x; simp only [D_M, mollD, distToSigma, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hlt⟩; exact hlt
        · intro hlt
          have hK10 : (10 : ℝ) ≤ (mollK M hne : ℝ) := Nat.ofNat_le_cast.mpr (mollK_ge_ten M hne)
          have hpos : 0 < regularScale x M.core.Sigma := by nlinarith
          exact ⟨fun hm => by rw [regularScale_zero_of_mem hm] at hpos; linarith, hlt⟩
      rw [heq]; exact (isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma)).measurableSet
    have hEM_meas : ∀ n, MeasurableSet (E_M n) := fun n =>
      (Metric.isOpen_ball.measurableSet.diff
        (MeasurableSet.biUnion (Set.to_countable _) fun k _ => Metric.isOpen_ball.measurableSet)).inter hD_meas
    have hEZ_meas : ∀ n, MeasurableSet (E_Z n) := fun n =>
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable (hEM_meas n)
    -- Measurability of the rotation matrix `z ↦ orthApplyC (ballChartRot hbₙ y (frameChart (utProj z)))`!
    have hrot_meas : ∀ (n : ℕ) (V : UnitTangent M → EuclideanSpace ℂ (Fin d)), Measurable V →
        Measurable (fun z : UnitTangent M =>
          if hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) then
            let hbₙ := ballAtD M hne hε (seq n).2.2
            let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
            have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
            have hpt : ballPt M hbₙ y hy = utProj M z := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
              rw [Equiv.symm_apply_apply]
            orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
              (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
          else 0) := by
      intro n V hV_m
      set xₙ : MReg M := ⟨(seq n).1, (seq n).2.1⟩
      set hbₙ := ballAtD M hne hε (seq n).2.2
      -- Decompose over countable chart pieces `pieceZ k` where `frameChart M (utProj z) = atlasSeq M k`!
      let pieceZ : ℕ → Set (UnitTangent M) := fun k =>
        { z | (utProj M z).1 ∈ ((atlasSeq M k).source \ ⋃ j < k, (atlasSeq M j).source) ∩ Metric.ball xₙ.1 (4 * ε) }
      have hpZ_meas : ∀ k, MeasurableSet (pieceZ k) := fun k =>
        (continuous_subtypeVal.comp (continuous_utProj M)).measurable
          (((atlasSeq M k).isOpen_source.measurableSet.diff
            (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (atlasSeq M j).isOpen_source.measurableSet)).inter
            Metric.isOpen_ball.measurableSet)
      -- On each `pieceZ k`, `y ↦ ballChartRot hbₙ y (atlasSeq M k)` is locally constant on an open set, hence continuous!
      have hpiece_m : ∀ k : ℕ, Measurable ((pieceZ k).indicator fun z : UnitTangent M =>
          if hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) then
            let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
            have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
            have hpt : ballPt M hbₙ y hy = utProj M z := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
              rw [Equiv.symm_apply_apply]
            orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
              (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
          else 0) := fun k => by
        set c := atlasSeq M k; have hc := atlasSeq_mem M k
        set U_k : Set (UnitTangent M) := { z | (utProj M z).1 ∈ c.source ∩ Metric.ball xₙ.1 (4 * ε) }
        have hUk_open : IsOpen U_k :=
          (c.isOpen_source.inter Metric.isOpen_ball).preimage (continuous_subtypeVal.comp (continuous_utProj M))
        -- For every `z ∈ U_k`, `ballChartRot` into `c` is constant on an open neighborhood of `z`!
        let f_k : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
          if hz : z ∈ U_k then
            let y := (ballIso M hbₙ ⟨(utProj M z).1, hz.2⟩).1
            have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz.2⟩).2
            have hpt : ballPt M hbₙ y hy = utProj M z := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz.2⟩)).1 = (utProj M z).1
              rw [Equiv.symm_apply_apply]
            orthApplyC (ballChartRot M hbₙ y hy c hc (hpt.symm ▸ hz.1)) (V z)
          else 0
        have hfk_m : Measurable f_k := by
          -- Cover `U_k` by countably many open sets where `ballChartRot hbₙ y c` is constant `Q_i`!
          have hloc_Q : ∀ z : U_k, ∃ (W : Set (UnitTangent M)), IsOpen W ∧ z.1 ∈ W ∧ W ⊆ U_k ∧
              ∃ Q : OrthGroup (EuclideanVec d), ∀ z' ∈ W, f_k z' = orthApplyC Q (V z') := by
            rintro ⟨z₀, hz₀⟩
            set y₀ := (ballIso M hbₙ ⟨(utProj M z₀).1, hz₀.2⟩).1
            have hy₀ : y₀ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z₀).1, hz₀.2⟩).2
            have hpt₀ : ballPt M hbₙ y₀ hy₀ = utProj M z₀ := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z₀).1, hz₀.2⟩)).1 = (utProj M z₀).1
              rw [Equiv.symm_apply_apply]
            have hsrc₀ : (ballPt M hbₙ y₀ hy₀).1 ∈ c.source := hpt₀.symm ▸ hz₀.1
            obtain ⟨δ, b, hδ, hsub_δ, haff⟩ := Classical.choose_spec (ballChart_local_affine M hbₙ hy₀ hc hsrc₀).exists
            set Q₀ := ballChartRot M hbₙ y₀ hy₀ c hc hsrc₀
            set W : Set (UnitTangent M) := { z | ∃ hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε),
              (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1 ∈ Metric.ball y₀ δ }
            have hW_sub : W ⊆ U_k := by
              rintro z ⟨hz, hy_δ⟩
              have hpt_z : ballPt M hbₙ (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1 (hsub_δ hy_δ) = utProj M z := by
                apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
                rw [Equiv.symm_apply_apply]
              exact ⟨hpt_z ▸ (haff _ hy_δ).1, hz⟩
            have hW_open : IsOpen W := by
              have hB_open : IsOpen { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) } :=
                Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_utProj M))
              have heqW : W = Subtype.val '' { z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) } |
                  (ballTrivInv M hbₙ z.1 z.2).1 ∈ Metric.ball y₀ δ } := by
                ext z; simp only [W, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
                constructor
                · rintro ⟨hz, hy_δ⟩; exact ⟨z, hz, hy_δ, rfl⟩
                · rintro ⟨_, hz, hy_δ, rfl⟩; exact ⟨hz, hy_δ⟩
              rw [heqW]
              exact hB_open.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage (continuous_fst.comp (continuous_ballTrivInv M hbₙ)))
            refine ⟨W, hW_open, ⟨hz₀.2, Metric.mem_ball_self hδ⟩, hW_sub, Q₀, fun z' hz' => ?_⟩
            have hz'U : z' ∈ U_k := hW_sub hz'
            dsimp only [f_k]; rw [dite_eq_left hz'U]
            rcases hz' with ⟨hz'B, hy'δ⟩
            set y' := (ballIso M hbₙ ⟨(utProj M z').1, hz'U.2⟩).1
            have hy'4 : y' ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z').1, hz'U.2⟩).2
            have hpt' : ballPt M hbₙ y' hy'4 = utProj M z' := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z').1, hz'U.2⟩)).1 = (utProj M z').1
              rw [Equiv.symm_apply_apply]
            have hQ' : ballChartRot M hbₙ y' hy'4 c hc (hpt'.symm ▸ hz'U.1) = Q₀ := by
              refine (ballChart_local_affine M hbₙ hy'4 hc (hpt'.symm ▸ hz'U.1)).unique
                (Classical.choose_spec (ballChart_local_affine M hbₙ hy'4 hc (hpt'.symm ▸ hz'U.1)).exists) ?_
              obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y' hy'δ
              exact ⟨δ', b, hδ', hsub'.trans hsub_δ, fun z'' hz'' => haff z'' (hsub' hz'')⟩
            rw [hQ']
          -- Lindelöf on `U_k` via `UnitTangent M`? Better: push `W` down to `M.core.Carrier` (which is `SecondCountableTopology`!)!
          have hloc_M : ∀ p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball xₙ.1 (4 * ε) },
              ∃ (W_M : Set M.core.Carrier), IsOpen W_M ∧ p.1 ∈ W_M ∧ W_M ⊆ c.source ∩ Metric.ball xₙ.1 (4 * ε) ∧
                ∃ Q : OrthGroup (EuclideanVec d), ∀ z : UnitTangent M, (utProj M z).1 ∈ W_M → f_k z = orthApplyC Q (V z) := by
            rintro ⟨p, hp⟩
            have hreg : p ∉ M.core.Sigma := Set.disjoint_left.mp c.disjoint_sigma hp.1
            obtain ⟨W, hW_open, hzW, hWU, Q, hWQ⟩ := hloc_Q ⟨utMk M c hc ⟨p, hreg⟩ hp.1 (⟨eVec d 0, by simp [eVec]⟩), hp⟩
            -- Use the ball centered at the base point in `M.core.Carrier`.
            set y₀ := (ballIso M hbₙ ⟨p, hp.2⟩).1
            have hy₀ : y₀ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨p, hp.2⟩).2
            have hpt₀ : (ballPt M hbₙ y₀ hy₀).1 = p := by
              change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨p, hp.2⟩)).1 = p; rw [Equiv.symm_apply_apply]
            have hsrc₀ : (ballPt M hbₙ y₀ hy₀).1 ∈ c.source := hpt₀.symm ▸ hp.1
            obtain ⟨δ, b, hδ, hsub_δ, haff⟩ := Classical.choose_spec (ballChart_local_affine M hbₙ hy₀ hc hsrc₀).exists
            set Q₀ := ballChartRot M hbₙ y₀ hy₀ c hc hsrc₀
            set W_M : Set M.core.Carrier := Metric.ball p δ ∩ Metric.ball xₙ.1 (4 * ε)
            have hWM_sub : W_M ⊆ c.source ∩ Metric.ball xₙ.1 (4 * ε) := by
              rintro q ⟨hqδ, hq4⟩
              have hyq_δ : (ballIso M hbₙ ⟨q, hq4⟩).1 ∈ Metric.ball y₀ δ := by
                rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨q, hq4⟩).1 (ballIso M hbₙ ⟨p, hp.2⟩).1 < δ
                rw [← ballIso_dist M hbₙ]; exact Metric.mem_ball.mp hqδ
              have hptq : (ballPt M hbₙ (ballIso M hbₙ ⟨q, hq4⟩).1 (hsub_δ hyq_δ)).1 = q := by
                change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨q, hq4⟩)).1 = q; rw [Equiv.symm_apply_apply]
              exact ⟨hptq ▸ (haff _ hyq_δ).1, hq4⟩
            refine ⟨W_M, Metric.isOpen_ball.inter Metric.isOpen_ball, ⟨Metric.mem_ball_self hδ, hp.2⟩, hWM_sub, Q₀, fun z hz => ?_⟩
            have hzU : z ∈ U_k := hWM_sub hz
            dsimp only [f_k]; rw [dite_eq_left hzU]
            set y' := (ballIso M hbₙ ⟨(utProj M z).1, hzU.2⟩).1
            have hy'4 : y' ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hzU.2⟩).2
            have hy'δ : y' ∈ Metric.ball y₀ δ := by
              rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨(utProj M z).1, hzU.2⟩).1 (ballIso M hbₙ ⟨p, hp.2⟩).1 < δ
              rw [← ballIso_dist M hbₙ]; exact Metric.mem_ball.mp hz.1
            have hpt' : ballPt M hbₙ y' hy'4 = utProj M z := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hzU.2⟩)).1 = (utProj M z).1
              rw [Equiv.symm_apply_apply]
            have hQ' : ballChartRot M hbₙ y' hy'4 c hc (hpt'.symm ▸ hzU.1) = Q₀ := by
              refine (ballChart_local_affine M hbₙ hy'4 hc (hpt'.symm ▸ hzU.1)).unique
                (Classical.choose_spec (ballChart_local_affine M hbₙ hy'4 hc (hpt'.symm ▸ hzU.1)).exists) ?_
              obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y' hy'δ
              exact ⟨δ', b, hδ', hsub'.trans hsub_δ, fun z'' hz'' => haff z'' (hsub' hz'')⟩
            rw [hQ']
          obtain ⟨Sw, hSw_count, hSw_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
            (fun p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball xₙ.1 (4 * ε) } => Classical.choose (hloc_M p))
            (fun p => (Classical.choose_spec (hloc_M p)).1)
          by_cases hSw_empty : Sw = ∅
          · have hfk0 : f_k = 0 := by
              ext z a; dsimp only [f_k]
              have hnot : z ∉ U_k := fun hm => by
                have h1 : (utProj M z).1 ∈ ⋃ p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball xₙ.1 (4 * ε) },
                    Classical.choose (hloc_M p) :=
                  Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hm⟩, (Classical.choose_spec (hloc_M ⟨(utProj M z).1, hm⟩)).2.1⟩
                rw [← hSw_cov, hSw_empty, Set.biUnion_empty] at h1; exact h1
              rw [dite_eq_right hnot]; rfl
            rw [hfk0]; exact measurable_const
          · obtain ⟨pseq, hpseq⟩ := hSw_count.exists_eq_range (Set.nonempty_iff_ne_empty.mpr hSw_empty)
            let W_n : ℕ → Set M.core.Carrier := fun j => Classical.choose (hloc_M (pseq j))
            let F_n : ℕ → Set (UnitTangent M) := fun j => { z | (utProj M z).1 ∈ W_n j \ ⋃ i < j, W_n i }
            have hFn_meas : ∀ j, MeasurableSet (F_n j) := fun j =>
              (continuous_subtypeVal.comp (continuous_utProj M)).measurable
                ((Classical.choose_spec (hloc_M (pseq j))).1.measurableSet.diff
                  (MeasurableSet.biUnion (Set.to_countable _) fun i _ => (Classical.choose_spec (hloc_M (pseq i))).1.measurableSet))
            have hpiece_fk : ∀ j, Measurable ((F_n j).indicator f_k) := fun j => by
              obtain ⟨Q_j, hQj⟩ := (Classical.choose_spec (hloc_M (pseq j))).2.2.2
              have heq : (F_n j).indicator f_k = (F_n j).indicator (fun z => orthApplyC Q_j (V z)) := by
                ext z; by_cases hz : z ∈ F_n j
                · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hQj z hz.1]
                · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
              rw [heq]
              exact ((orthApplyC Q_j).continuous.measurable.comp hV_m).indicator (hFn_meas j)
            have hlim_fk : ∀ z : UnitTangent M,
                Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (F_n j).indicator f_k z) atTop (𝓝 (f_k z)) := by
              intro z
              by_cases hzU : z ∈ U_k
              · have hmemW : (utProj M z).1 ∈ ⋃ j : ℕ, W_n j := by
                  have h1 : (utProj M z).1 ∈ ⋃ p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball xₙ.1 (4 * ε) },
                      Classical.choose (hloc_M p) :=
                    Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hzU⟩, (Classical.choose_spec (hloc_M ⟨(utProj M z).1, hzU⟩)).2.1⟩
                  rw [← hSw_cov, hpseq, Set.biUnion_range] at h1; exact h1
                rw [Set.mem_iUnion] at hmemW
                let j₀ := Nat.find hmemW
                have hj₀ : z ∈ F_n j₀ := ⟨Nat.find_spec hmemW, by simp only [Set.mem_iUnion, not_exists]; exact fun i hi => Nat.find_min hmemW hi⟩
                refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
                rw [Finset.sum_eq_single j₀]
                · exact Set.indicator_of_mem hj₀ _
                · intro j _ hj; exact Set.indicator_of_notMem (fun hzj => by
                    rcases lt_or_gt_of_ne hj with hlt | hgt
                    · exact Nat.find_min hmemW hlt hzj.1
                    · exact hzj.2 (Set.mem_iUnion₂.mpr ⟨j₀, hgt, Nat.find_spec hmemW⟩)) _
                · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
              · have h0 : f_k z = 0 := by dsimp only [f_k]; rw [dite_eq_right hzU]
                rw [h0]
                refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun j _ => ?_
                exact Set.indicator_of_notMem (fun (hzj : z ∈ F_n j) => hzU ((Classical.choose_spec (hloc_M (pseq j))).2.2.1 hzj.1)) _
            exact measurable_of_tendsto_metrizable
              (fun N => Finset.measurable_sum _ fun j _ => hpiece_fk j)
              (tendsto_pi_nhds.mpr hlim_fk)
        have heq_p : (pieceZ k).indicator (fun z : UnitTangent M =>
            if hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) then
              let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
              have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
              have hpt : ballPt M hbₙ y hy = utProj M z := by
                apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
                rw [Equiv.symm_apply_apply]
              orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
            else 0) = (pieceZ k).indicator f_k := by
          ext z; by_cases hz : z ∈ pieceZ k
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            have hz4 : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) := hz.2
            have hzU : z ∈ U_k := ⟨hz.1.1, hz4⟩
            rw [dite_eq_left hz4]; dsimp only [f_k]; rw [dite_eq_left hzU]
            have hidx : frameIdx M (utProj M z) = k := by
              unfold frameIdx
              rw [Nat.find_eq_iff]
              exact ⟨hz.1.1, fun j hj hsrc_j => hz.1.2 (Set.mem_iUnion₂.mpr ⟨j, hj, hsrc_j⟩)⟩
            have hfc : frameChart M (utProj M z) = c := by unfold frameChart; rw [hidx]
            have hcongr_rot : ∀ (c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d) (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
                (h₁ : (ballPt M hbₙ (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩).1 (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩).2).1 ∈ c₁.source)
                (h₂ : (ballPt M hbₙ (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩).1 (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩).2).1 ∈ c₂.source),
                c₁ = c₂ → ballChartRot M hbₙ _ _ c₁ hc₁ h₁ = ballChartRot M hbₙ _ _ c₂ hc₂ h₂ := by
              rintro c₁ _ hc₁ hc₂ h₁ h₂ rfl; rfl
            have hpt_z : ballPt M hbₙ (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩).1 (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩).2 = utProj M z := by
              apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz4⟩)).1 = (utProj M z).1
              rw [Equiv.symm_apply_apply]
            have hreq := hcongr_rot (frameChart M (utProj M z)) c (frameChart_mem M (utProj M z)) hc
              (hpt_z.symm ▸ mem_frameChart_source M (utProj M z)) (hpt_z.symm ▸ hz.1.1) hfc
            rw [hreq]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        rw [heq_p]; exact hfk_m.indicator (hpZ_meas k)
      have hlim_all : ∀ z : UnitTangent M,
          Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (pieceZ k).indicator (fun z : UnitTangent M =>
            if hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) then
              let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
              have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
              have hpt : ballPt M hbₙ y hy = utProj M z := by
                apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
                rw [Equiv.symm_apply_apply]
              orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
            else 0) z) atTop (𝓝 (if hz : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε) then
              let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
              have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
              have hpt : ballPt M hbₙ y hy = utProj M z := by
                apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
                rw [Equiv.symm_apply_apply]
              orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
            else 0)) := by
        intro z
        by_cases hz4 : (utProj M z).1 ∈ Metric.ball xₙ.1 (4 * ε)
        · set k₀ := frameIdx M (utProj M z)
          have hk₀ : z ∈ pieceZ k₀ :=
            ⟨⟨Nat.find_spec (atlasSeq_cover M (utProj M z)),
              by simp only [Set.mem_iUnion, not_exists]; exact fun j hj => Nat.find_min (atlasSeq_cover M (utProj M z)) hj⟩, hz4⟩
          refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN => ?_
          rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hk₀ _
          · intro k _ hk; exact Set.indicator_of_notMem (fun hzk => by
              rcases lt_or_gt_of_ne hk with hlt | hgt
              · exact Nat.find_min (atlasSeq_cover M (utProj M z)) hlt hzk.1.1
              · exact hzk.1.2 (Set.mem_iUnion₂.mpr ⟨k₀, hgt, Nat.find_spec (atlasSeq_cover M (utProj M z))⟩)) _
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [dite_eq_right hz4]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun k _ => ?_
          exact Set.indicator_of_notMem (fun (hzk : z ∈ pieceZ k) => hz4 hzk.2) _
      exact measurable_of_tendsto_metrizable
        (fun N => Finset.measurable_sum _ fun k _ => hpiece_m k)
        (tendsto_pi_nhds.mpr hlim_all)
    -- Now define the explicit measurable piece `h_n_grad` on each `E_Z n`!
    let h_n_grad : ℕ → UnitTangent M → EuclideanSpace ℂ (Fin d) := fun n z =>
      let hbₙ := ballAtD M hne hε (seq n).2.2
      let F_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hbₙ q.1 hξ q.2) else 0
      let V_n : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z' =>
        if hz : (utProj M z').1 ∈ Metric.ball (seq n).1 (4 * ε) then
          let q := ballTrivInv M hbₙ z' hz
          WithLp.toLp 2 fun a : Fin d =>
            ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
              ((fderiv ℝ (scaledBump d ε) (q.1 - ξ) (eVec d a) : ℝ) : ℂ) * F_n (ξ, q.2)
        else 0
      if hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) then
        let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
        have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
        have hpt : ballPt M hbₙ y hy = utProj M z := by
          apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
          rw [Equiv.symm_apply_apply]
        orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
          (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V_n z)
      else 0
    have h_n_grad_m : ∀ n : ℕ, Measurable (h_n_grad n) := fun n => by
      set hbₙ := ballAtD M hne hε (seq n).2.2
      let F_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
        if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hbₙ q.1 hξ q.2) else 0
      have hFn_m : Measurable F_n := measurable_ballTrivPullback M hbₙ hu₀_m
      have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
        ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num)
      let G_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanSpace ℂ (Fin d) := fun q =>
        WithLp.toLp 2 fun a : Fin d =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((fderiv ℝ (scaledBump d ε) (q.1 - ξ) (eVec d a) : ℝ) : ℂ) * F_n (ξ, q.2)
      have hGn_m : Measurable G_n := by
        have hcomp_m : ∀ a : Fin d, Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
              ((fderiv ℝ (scaledBump d ε) (q.1 - ξ) (eVec d a) : ℝ) : ℂ) * F_n (ξ, q.2)) := fun a => by
          have hker_m : StronglyMeasurable (fun p : (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) × EuclideanVec d =>
              ((fderiv ℝ (scaledBump d ε) (p.1.1 - p.2) (eVec d a) : ℝ) : ℂ) * F_n (p.2, p.1.2)) :=
            ((Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp
              (hfd_cont.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)))).stronglyMeasurable).mul
              (hFn_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
          exact hker_m.integral_prod_right'.measurable
        exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).measurable.comp (measurable_pi_iff.mpr hcomp_m)
      have hopen_B : IsOpen { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) } :=
        Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_utProj M))
      have hVn_m : Measurable (fun z' : UnitTangent M =>
          if hz : (utProj M z').1 ∈ Metric.ball (seq n).1 (4 * ε) then G_n (ballTrivInv M hbₙ z' hz) else 0) := by
        intro s hs
        have hpre : (fun z' : UnitTangent M =>
            if hz : (utProj M z').1 ∈ Metric.ball (seq n).1 (4 * ε) then G_n (ballTrivInv M hbₙ z' hz) else 0) ⁻¹' s =
            (Subtype.val '' ((fun z' : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) } =>
              G_n (ballTrivInv M hbₙ z'.1 z'.2)) ⁻¹' s)) ∪
            (if (0 : EuclideanSpace ℂ (Fin d)) ∈ s then { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) }ᶜ else ∅) := by
          ext z'; by_cases hz : (utProj M z').1 ∈ Metric.ball (seq n).1 (4 * ε)
          · rw [Set.mem_preimage, dite_eq_left hz]
            simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff, Set.mem_ofPred_eq]
            constructor
            · intro h1; left; exact ⟨z', hz, h1, rfl⟩
            · rintro (⟨_, _, h1, rfl⟩ | h2)
              · exact h1
              · split_ifs at h2 with h0
                · exact absurd hz h2
                · exact False.elim h2
          · rw [Set.mem_preimage, dite_eq_right hz]
            simp only [Set.mem_union, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_compl_iff, Set.mem_ofPred_eq]
            constructor
            · intro h0; right; rw [if_pos h0]; exact hz
            · rintro (⟨_, hz', _, rfl⟩ | h2)
              · exact absurd hz' hz
              · split_ifs at h2 with h0
                · exact h0
                · exact False.elim h2
        rw [hpre]
        refine ((MeasurableEmbedding.subtypeVal hopen_B.measurableSet).measurableSet_image.mpr
          ((hGn_m.comp (continuous_ballTrivInv M hbₙ).measurable) hs)).union ?_
        split_ifs
        · exact hopen_B.measurableSet.compl
        · exact MeasurableSet.empty
      exact hrot_meas n _ hVn_m
    -- Assemble `g_grad` as the disjoint sum over `E_Z n`!
    have hEZ_cov : ∀ z : UnitTangent M, utProj M z ∈ mollD M hne ε → ∃! n : ℕ, z ∈ E_Z n := by
      intro z hzD
      have hmem_cov : (utProj M z).1 ∈ ⋃ n : ℕ, B_M n := by
        have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hzD⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
      rw [Set.mem_iUnion] at hmem_cov
      let n₀ := Nat.find hmem_cov
      refine ⟨n₀, ⟨⟨Nat.find_spec hmem_cov, by simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min hmem_cov hk⟩,
        (utProj M z).2, hzD⟩, fun m hm => ?_⟩
      by_contra hne_mn
      rcases lt_or_gt_of_ne hne_mn with hlt | hgt
      · exact Nat.find_min hmem_cov hlt hm.1.1
      · exact hm.1.2 (Set.mem_iUnion₂.mpr ⟨n₀, hgt, Nat.find_spec hmem_cov⟩)
    let g_grad : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
      if hzD : utProj M z ∈ mollD M hne ε then
        h_n_grad (Classical.choose (hEZ_cov z hzD).exists) z
      else 0
    have hg_grad_lim : ∀ z : UnitTangent M,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (E_Z n).indicator (h_n_grad n) z) atTop (𝓝 (g_grad z)) := by
      intro z
      by_cases hzD : utProj M z ∈ mollD M hne ε
      · set n₀ := Classical.choose (hEZ_cov z hzD).exists
        have hn₀ : z ∈ E_Z n₀ := Classical.choose_spec (hEZ_cov z hzD).exists
        dsimp only [g_grad]; rw [dite_eq_left hzD]
        refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
        rw [Finset.sum_eq_single n₀]
        · exact Set.indicator_of_mem hn₀ _
        · intro m _ hm; exact Set.indicator_of_notMem (fun hzm => hm ((hEZ_cov z hzD).unique hzm hn₀)) _
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · dsimp only [g_grad]; rw [dite_eq_right hzD]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun n _ => ?_
        exact Set.indicator_of_notMem (fun (hzn : z ∈ E_Z n) => hzD hzn.2.2) _
    have hg_grad_m : Measurable g_grad :=
      measurable_of_tendsto_metrizable
        (fun N => Finset.measurable_sum _ fun n _ => (h_n_grad_m n).indicator (hEZ_meas n))
        (tendsto_pi_nhds.mpr hg_grad_lim)
    -- Step 2: `rawMollifyGrad u₀ =ᵐ[ν] g_grad` AND on EVERY fiber `S_x M°`, `rawMollifyGrad u₀ =ᵐ[σ] g_grad`!
    have hbad_n : ∀ n : ℕ, ∃ N_n : Set (Metric.sphere (0 : EuclideanVec d) 1),
        MeasurableSet N_n ∧ sphereProbMeasure d N_n = 0 ∧
        ∀ w ∉ N_n, IntegrableOn (fun ξ : EuclideanVec d =>
          if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            u₀ (ballTrivMk M (ballAtD M hne hε (seq n).2.2) ξ hξ w)
          else 0) (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume := fun n => by
      have hae := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart (ballAtD M hne hε (seq n).2.2) hu₀_m hu₀_lp).2
      obtain ⟨N_n, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
      refine ⟨N_n, hNm, hN0, fun w hw => ?_⟩
      have h4 : IntegrableOn (fun ξ : EuclideanVec d =>
          if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            u₀ (ballTrivMk M (ballAtD M hne hε (seq n).2.2) ξ hξ w)
          else 0) (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume := by
        by_contra hnot; exact hw (hsub hnot)
      exact h4.mono_set (Metric.ball_subset_ball (by linarith))
    choose N_n hNn_m hNn_0 hNn_int using hbad_n
    have hgood_eq : ∀ n (z : UnitTangent M) (hz : z ∈ E_Z n),
        (ballTrivInv M (ballAtD M hne hε (seq n).2.2) z (Metric.ball_subset_ball (by linarith) hz.1.1)).2 ∉ N_n n →
        rawMollifyGrad M hne hε u₀ z = g_grad z := by
      intro n z hz hw_ok
      set hbₙ := ballAtD M hne hε (seq n).2.2
      have hzB4 : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) := Metric.ball_subset_ball (by linarith) hz.1.1
      have hzD : utProj M z ∈ mollD M hne ε := hz.2.2
      set y := (ballTrivInv M hbₙ z hzB4).1
      set w := (ballTrivInv M hbₙ z hzB4).2
      have hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        have h1 := ballIso_dist M hbₙ ⟨(utProj M z).1, hzB4⟩ ⟨(seq n).1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hbₙ] at h1
        rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).1 0 < 2 * ε
        rw [← h1]; exact lt_trans (Metric.mem_ball.mp hz.1.1) (by linarith)
      have hy4 : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hy2
      have hmk := ballTrivMk_ballTrivInv M hbₙ z hzB4
      have hpt : ballPt M hbₙ y hy4 = utProj M z := by rw [← utProj_ballTrivMk M hbₙ y hy4 w, hmk]
      have hconv := rawMollifyGrad_ballTrivMk M hne hε u₀ hbₙ hy2 (hpt.symm ▸ hzD) w (hNn_int n w hw_ok)
      dsimp only at hconv
      have hn_eq : Classical.choose (hEZ_cov z hzD).exists = n :=
        (hEZ_cov z hzD).unique (Classical.choose_spec (hEZ_cov z hzD).exists) hz
      dsimp only [g_grad]; rw [dite_eq_left hzD, hn_eq]
      dsimp only [h_n_grad]; rw [dite_eq_left hzB4]
      have hmk' : ballTrivMk M hbₙ y (Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2) w = z := hmk
      rw [hmk'] at hconv
      rw [hconv]
      have hrot_eq : ∀ (p₁ p₂ : MReg M) (hp : p₁ = p₂)
          (h₁ : (ballPt M hbₙ y hy4).1 ∈ (frameChart M p₁).source)
          (h₂ : (ballPt M hbₙ y hy4).1 ∈ (frameChart M p₂).source),
          ballChartRot M hbₙ y hy4 (frameChart M p₁) (frameChart_mem M p₁) h₁ =
            ballChartRot M hbₙ y hy4 (frameChart M p₂) (frameChart_mem M p₂) h₂ := by
        rintro p₁ _ rfl h₁ h₂; rfl
      have hreq := hrot_eq (ballPt M hbₙ y hy4) (utProj M z) hpt (mem_frameChart_source M (ballPt M hbₙ y hy4))
        (by rw [hpt]; exact mem_frameChart_source M (utProj M z))
      rw [hreq, dite_eq_left hzB4]
      rfl
    have hae_grad : rawMollifyGrad M hne hε u₀ =ᵐ[ν] g_grad := by
      let badZ : Set (UnitTangent M) := ⋃ n : ℕ,
        { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε)),
            ballTrivInv M (ballAtD M hne hε (seq n).2.2) z hz ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) ×ˢ N_n n }
      have hbadZ_0 : ν badZ = 0 := by
        refine measure_mono_null (Set.Subset.rfl) (measure_iUnion_null fun n => ?_)
        rw [nu_ballTriv M hν_chart (ballAtD M hne hε (seq n).2.2) _
          (Metric.isOpen_ball.measurableSet.prod (hNn_m n)) (Set.prod_mono Subset.rfl (Set.subset_univ _)),
          Measure.prod_prod, hNn_0 n, mul_zero, mul_zero]
      have hgood : ∀ᵐ z ∂ν, z ∉ badZ := by rw [ae_iff]; simpa using hbadZ_0
      filter_upwards [hgood] with z hz
      by_cases hzD : utProj M z ∈ mollD M hne ε
      · set n₀ := Classical.choose (hEZ_cov z hzD).exists
        have hn₀ : z ∈ E_Z n₀ := Classical.choose_spec (hEZ_cov z hzD).exists
        refine hgood_eq n₀ z hn₀ fun hmem => hz (Set.mem_iUnion.mpr ⟨n₀, Metric.ball_subset_ball (by linarith) hn₀.1.1, ?_⟩)
        exact ⟨(ballIso M (ballAtD M hne hε (seq n₀).2.2) ⟨(utProj M z).1, Metric.ball_subset_ball (by linarith) hn₀.1.1⟩).2, hmem⟩
      · have hL0 : rawMollifyGrad M hne hε u₀ z = 0 := by unfold rawMollifyGrad; rw [dite_eq_right hzD]
        have hR0 : g_grad z = 0 := by dsimp only [g_grad]; rw [dite_eq_right hzD]
        rw [hL0, hR0]
    -- Integrate the pointwise gradient estimate with `tonelli_schur_vol`.
    have hL_eq : eLpNorm (rawMollifyGrad M hne hε u₀) 2 ν = (∫⁻ z, ‖g_grad z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
      rw [eLpNorm_congr_ae hae_grad,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg_grad_m.aestronglyMeasurable]
      simp
    have hR_eq : eLpNorm u₀ 2 ν = (∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hu₀_m.aestronglyMeasurable]
      simp
    set C := mollCrho d * ε⁻¹
    have hC_nn : 0 ≤ C := mul_nonneg (mollCrho_nonneg d) (inv_pos.mpr hε).le
    have hlint_le : ∫⁻ z, ‖g_grad z‖ₑ ^ (2 : ℝ) ∂ν ≤
        ENNReal.ofReal (C ^ 2) * ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [lintegral_nu_eq_vol_fiber M hne hν_chart _ (hg_grad_m.enorm.pow_const (2 : ℝ)),
        lintegral_nu_eq_vol_fiber M hne hν_chart _ (hu₀_m.enorm.pow_const (2 : ℝ))]
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      set U : M.core.Carrier → ℝ≥0∞ := fiberLinteg M (fun z => ‖u₀ z‖ₑ ^ (2 : ℝ))
      have hU_m : Measurable U := measurable_fiberLinteg M _ (hu₀_m.enorm.pow_const (2 : ℝ))
      have hpt_x : ∀ x : M.core.Carrier,
          fiberLinteg M (fun z => ‖g_grad z‖ₑ ^ (2 : ℝ)) x ≤
            if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
              ENNReal.ofReal C *
                ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                    ENNReal.ofReal ‖fderiv ℝ (scaledBump d ε) ξ‖ * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
                  else 0) ∂volume
            else 0 := by
        intro x
        by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
        · rw [dite_eq_left hx]
          set p : MReg M := ⟨x, hx.1⟩
          set hb := ballAtD M hne hε hx.2
          have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
          have hpt0_val : (ballPt M hb 0 h0_mem).1 = x := by
            change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x
            rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          have hpt0 : ballPt M hb 0 h0_mem = p := Subtype.ext hpt0_val
          conv_lhs => rw [← hpt0_val]
          rw [fiberLinteg_eq_ball M _ hb h0_mem]
          -- On this fiber `S_p M°`, for `σ`-a.e. `w`, `g_grad (ballTrivMk hb 0 w) = rawMollifyGrad u₀ (ballTrivMk hb 0 w)`!
          have hmem_cov : x ∈ ⋃ n : ℕ, B_M n := by
            have h1 : x ∈ ⋃ q : D_M, Metric.ball q.1 ε := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩
            rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
          rw [Set.mem_iUnion] at hmem_cov
          let n₀ := Nat.find hmem_cov
          have hp_En0 : x ∈ E_M n₀ :=
            ⟨⟨Nat.find_spec hmem_cov, by simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min hmem_cov hk⟩, hx⟩
          set hbₙ₀ := ballAtD M hne hε (seq n₀).2.2
          have hp_B4 : x ∈ Metric.ball (seq n₀).1 (4 * ε) := Metric.ball_subset_ball (by linarith) hp_En0.1.1
          -- Map `N_n n₀` across the constant fiber rotation `R₀ : S^{d-1} ≃ S^{d-1}` between `hb` and `hbₙ₀` at `p`!
          set c₀ := frameChart M p; have hc₀ := frameChart_mem M p; have hsrc₀ := mem_frameChart_source M p
          set y₀' := (ballIso M hbₙ₀ ⟨x, hp_B4⟩).1
          have hy₀' : y₀' ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ₀ ⟨x, hp_B4⟩).2
          have hpt₀'_val : (ballPt M hbₙ₀ y₀' hy₀').1 = x := by
            change ((ballIso M hbₙ₀).symm (ballIso M hbₙ₀ ⟨x, hp_B4⟩)).1 = x; rw [Equiv.symm_apply_apply]
          have hpt₀' : ballPt M hbₙ₀ y₀' hy₀' = p := Subtype.ext hpt₀'_val
          set R₀ : OrthGroup (EuclideanVec d) :=
            (ballChartRot M hbₙ₀ y₀' hy₀' c₀ hc₀ (hpt₀'_val.symm ▸ hsrc₀))⁻¹ *
            ballChartRot M hb 0 h0_mem c₀ hc₀ (hpt0_val.symm ▸ hsrc₀)
          have hvel_tr : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
              (ballTrivInv M hbₙ₀ (ballTrivMk M hb 0 h0_mem w) (by change (ballPt M hb 0 h0_mem).1 ∈ _; rw [hpt0_val]; exact hp_B4)).2 =
                orthSphereMap R₀ w := fun w => by
            set z := ballTrivMk M hb 0 h0_mem w
            have hz_p : utProj M z = p := hpt0
            have hz_B4 : (utProj M z).1 ∈ Metric.ball (seq n₀).1 (4 * ε) := by
              change (ballPt M hb 0 h0_mem).1 ∈ _; rw [hpt0_val]; exact hp_B4
            have hmk1 := ballTrivMk_ballTrivInv M hbₙ₀ z hz_B4
            have hv1 := utChartEquiv_ballTrivMk M hb h0_mem hc₀ (hpt0_val.symm ▸ hsrc₀) w
            have hv2 := utChartEquiv_ballTrivMk M hbₙ₀ hy₀' hc₀ (hpt₀'_val.symm ▸ hsrc₀) (ballTrivInv M hbₙ₀ z hz_B4).2
            have hy_eq : (ballTrivInv M hbₙ₀ z hz_B4).1 = y₀' := by
              change (ballIso M hbₙ₀ ⟨(utProj M z).1, hz_B4⟩).1 = (ballIso M hbₙ₀ ⟨x, hp_B4⟩).1
              congr 2; exact Subtype.ext hpt0_val
            have hcongr_mk : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε))
                (v : Metric.sphere (0 : EuclideanVec d) 1), a₁ = a₂ → ballTrivMk M hbₙ₀ a₁ h₁ v = ballTrivMk M hbₙ₀ a₂ h₂ v := by
              rintro a₁ _ h₁ h₂ v rfl; rfl
            have hsrc_z : (utProj M z).1 ∈ c₀.source := by change (ballPt M hb 0 h0_mem).1 ∈ c₀.source; rw [hpt0]; exact hsrc₀
            have hmk_eq : (⟨ballTrivMk M hbₙ₀ y₀' hy₀' (ballTrivInv M hbₙ₀ z hz_B4).2, hpt₀'_val.symm ▸ hsrc₀⟩ :
                { u : UnitTangent M // (utProj M u).1 ∈ c₀.source }) = ⟨z, hsrc_z⟩ :=
              Subtype.ext ((hcongr_mk _ _ _ _ _ hy_eq.symm).trans hmk1)
            rw [hmk_eq, hv1] at hv2
            apply Subtype.ext
            have h3 := congrArg (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
              orthApply (ballChartRot M hbₙ₀ y₀' hy₀' c₀ hc₀ (hpt₀'_val.symm ▸ hsrc₀))⁻¹ v.1) hv2
            change orthApply _ (orthApply _ w.1) = orthApply _ (orthApply _ _) at h3
            have hcan : ∀ (A : OrthGroup (EuclideanVec d)) (v : EuclideanVec d), orthApply A⁻¹ (orthApply A v) = v := fun A v => by
              change (A⁻¹.1 * A.1).val v = v; simp
            rw [hcan] at h3; exact h3.symm
          have hmpR₀ : MeasurePreserving (orthSphereMap R₀) (sphereProbMeasure d) (sphereProbMeasure d) :=
            haar_measurePreserving_orthSphereMap R₀
          have hae_eq_w : ∀ᵐ w ∂(sphereProbMeasure d),
              g_grad (ballTrivMk M hb 0 h0_mem w) = rawMollifyGrad M hne hε u₀ (ballTrivMk M hb 0 h0_mem w) := by
            have h0_pre : sphereProbMeasure d (orthSphereMap R₀ ⁻¹' N_n n₀) = 0 := by
              rw [hmpR₀.measure_preimage (hNn_m n₀).nullMeasurableSet, hNn_0 n₀]
            have hgood_w : ∀ᵐ w ∂(sphereProbMeasure d), orthSphereMap R₀ w ∉ N_n n₀ := by
              rw [ae_iff]; simpa [Set.preimage] using h0_pre
            filter_upwards [hgood_w] with w hw
            have hzE : ballTrivMk M hb 0 h0_mem w ∈ E_Z n₀ := by
              change (ballPt M hb 0 h0_mem).1 ∈ E_M n₀; rw [hpt0_val]; exact hp_En0
            exact (hgood_eq n₀ (ballTrivMk M hb 0 h0_mem w) hzE (by rw [hvel_tr w]; exact hw)).symm
          -- Integrability of `ξ ↦ ‖u₀ (ballTrivMk hb ξ w)‖²` for `σ`-a.e. `w`!
          have hmem_F := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hu₀_m hu₀_lp).1
          have hae_sq_w : ∀ᵐ w ∂(sphereProbMeasure d),
              IntegrableOn (fun ξ : EuclideanVec d =>
                if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0)
                (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume := by
            filter_upwards [(hmem_F.integrable_norm_pow (by norm_num)).prod_left_ae] with w hw
            refine hw.congr (Eventually.of_forall fun ξ => by
              dsimp only; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
              · rw [dite_eq_left hξ, dite_eq_left hξ]
              · rw [dite_eq_right hξ, dite_eq_right hξ]; simp)
          have hbound_w : ∀ᵐ w ∂(sphereProbMeasure d),
              ‖g_grad (ballTrivMk M hb 0 h0_mem w)‖ₑ ^ (2 : ℝ) ≤
                ENNReal.ofReal C *
                  ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                    (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                      ENNReal.ofReal ‖fderiv ℝ (scaledBump d ε) ξ‖ * ‖u₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)
                    else 0) ∂volume := by
            filter_upwards [hae_eq_w, hae_sq_w] with w heq_w hw_sq
            rw [heq_w]
            set z := ballTrivMk M hb 0 h0_mem w
            have hw_int3 : IntegrableOn (fun ξ : EuclideanVec d =>
                if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0)
                (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume := by
              have hball4 : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
              have hm_w : Measurable (fun ξ : EuclideanVec d =>
                  if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0) :=
                measurable_ballTrivPullback_slice M hb hu₀_m w
              have hmem2 : MemLp (fun ξ : EuclideanVec d =>
                  if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0)
                  2 (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
                rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
                  eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm_w.aestronglyMeasurable]
                simp only [ENNReal.toReal_ofNat]
                refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hw_sq.2))
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ξ hξ
                rw [dite_eq_left hξ, dite_eq_left hξ, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
                  Real.eNorm_eq_ofReal (sq_nonneg _)]
              exact IntegrableOn.mono_set (hmem2.integrable one_le_two) (Metric.ball_subset_ball (by linarith))
            have hconv0 := rawMollifyGrad_ballTrivMk M hne hε u₀ hb (Metric.mem_ball_self (by positivity))
              (by simpa [hpt0] using hx.2) w hw_int3
            have hle_R : ‖rawMollifyGrad M hne hε u₀ z‖ ^ 2 ≤
                C * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  ‖fderiv ℝ (scaledBump d ε) ξ‖ *
                    (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0) := by
              have hgrad_vec_norm : ∀ ξ : EuclideanVec d,
                  ‖(WithLp.toLp 2 fun a : Fin d => ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) : EuclideanSpace ℂ (Fin d))‖ =
                    ‖fderiv ℝ (scaledBump d ε) ξ‖ := fun ξ => by
                set L := fderiv ℝ (scaledBump d ε) ξ
                let vL : EuclideanVec d := WithLp.toLp 2 fun a : Fin d => L (eVec d a)
                have hL_eq : L = innerSL ℝ vL := by
                  ext v; conv_lhs => rw [← sum_coord_smul_eVec v]
                  rw [map_sum, innerSL_apply_apply, PiLp.inner_apply]
                  refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, real_inner_eq_re_inner]; simp [vL, mul_comm]
                have hnorm_C : ‖(WithLp.toLp 2 fun a : Fin d => ((L (eVec d a) : ℝ) : ℂ) : EuclideanSpace ℂ (Fin d))‖ = ‖vL‖ := by
                  have hsq : ‖(WithLp.toLp 2 fun a : Fin d => ((L (eVec d a) : ℝ) : ℂ) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = ‖vL‖ ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                    refine Finset.sum_congr rfl fun a _ => by simp [vL]
                  nlinarith [norm_nonneg (WithLp.toLp 2 fun a : Fin d => ((L (eVec d a) : ℝ) : ℂ) : EuclideanSpace ℂ (Fin d)), norm_nonneg vL]
                rw [hnorm_C, hL_eq, innerSL_apply_norm]
              let g : EuclideanVec d → ℝ := fun ξ =>
                if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ else 0
              have hg_sq : ∀ ξ, g ξ ^ 2 = if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0 := fun ξ => by dsimp only [g]; split_ifs <;> simp
              have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
                ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num)
              have hfd_supp : HasCompactSupport (fderiv ℝ (scaledBump d ε)) := (hasCompactSupport_scaledBump d hε).fderiv ℝ
              have hfd_norm_int : Integrable (fun ξ : EuclideanVec d => ‖fderiv ℝ (scaledBump d ε) ξ‖) volume :=
                hfd_cont.norm.integrable_of_hasCompactSupport hfd_supp.norm
              obtain ⟨Bfd, hBfd⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
              have hfd_g2_int : Integrable (fun ξ => ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ ^ 2) volume := by
                have hrew : (fun ξ => ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ ^ 2) =
                    (Metric.ball (0 : EuclideanVec d) (4 * ε)).indicator (fun ξ => ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ ^ 2) := by
                  ext ξ; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                  · rw [Set.indicator_of_mem hξ]
                  · rw [Set.indicator_of_notMem hξ, hg_sq, dite_eq_right hξ, mul_zero]
                rw [hrew, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
                have hmeas_g2 : AEStronglyMeasurable (fun ξ => g ξ ^ 2) (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
                  simp_rw [hg_sq]; exact hw_sq.aestronglyMeasurable
                refine (hw_sq.norm.const_mul (max Bfd 0)).mono' (hfd_cont.norm.aestronglyMeasurable.mul hmeas_g2)
                  (Eventually.of_forall fun ξ => ?_)
                rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg _), hg_sq,
                  Real.norm_of_nonneg (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])]
                exact mul_le_mul_of_nonneg_right ((hBfd ξ).trans (le_max_left _ _)) (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
              have hfd_g_int : Integrable (fun ξ => ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ) volume := by
                have hm_g : AEStronglyMeasurable g volume := by
                  have h1 : AEStronglyMeasurable (fun ξ => ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖) volume :=
                    (measurable_ballTrivPullback_slice M hb hu₀_m w).norm.aestronglyMeasurable
                  refine h1.congr (Eventually.of_forall fun ξ => ?_)
                  dsimp only [g]; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                  · rw [dite_eq_left hξ, dite_eq_left hξ]
                  · rw [dite_eq_right hξ, dite_eq_right hξ, norm_zero]
                refine (hfd_norm_int.add hfd_g2_int).mono' (hfd_cont.norm.aestronglyMeasurable.mul hm_g)
                  (Eventually.of_forall fun ξ => ?_)
                rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by dsimp only [g]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]))]
                have h1 : g ξ ≤ 1 + g ξ ^ 2 := by nlinarith [sq_nonneg (g ξ - 1)]
                have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (fderiv ℝ (scaledBump d ε) ξ))
                rw [Pi.add_apply]; linarith
              let F_vec : EuclideanVec d → EuclideanSpace ℂ (Fin d) := fun ξ =>
                (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then -u₀ (ballTrivMk M hb ξ hξ w) else 0) •
                  (WithLp.toLp 2 fun a : Fin d => ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ))
              have hF_vec_int : Integrable F_vec volume := by
                have hm1 : Measurable (fun ξ : EuclideanVec d =>
                    if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then -u₀ (ballTrivMk M hb ξ hξ w) else 0) :=
                  measurable_ballTrivPullback_slice M hb hu₀_m.neg w
                have hm2 : Continuous (fun ξ : EuclideanVec d =>
                    (WithLp.toLp 2 fun a : Fin d => ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) : EuclideanSpace ℂ (Fin d))) :=
                  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
                    Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp hfd_cont))
                refine hfd_g_int.mono' (hm1.aestronglyMeasurable.smul hm2.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
                dsimp only [F_vec, g]; rw [norm_smul, hgrad_vec_norm]; split_ifs <;> simp [mul_comm]
              have hraw_eq_vec : ‖rawMollifyGrad M hne hε u₀ z‖ = ‖∫ ξ : EuclideanVec d, F_vec ξ‖ := by
                dsimp only at hconv0
                rw [hconv0, (orthApplyC _).norm_map]; congr 1; ext a
                have hproj := (EuclideanSpace.proj (𝕜 := ℂ) a).integral_comp_comm hF_vec_int
                change (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), _) =
                  (EuclideanSpace.proj (𝕜 := ℂ) a) (∫ ξ : EuclideanVec d, F_vec ξ)
                rw [← hproj, ← integral_indicator Metric.isOpen_ball.measurableSet]
                refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                change (Metric.ball (0 : EuclideanVec d) (3 * ε)).indicator _ ξ = (F_vec ξ).ofLp a
                dsimp only [F_vec]; rw [PiLp.smul_apply, smul_eq_mul]
                by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
                · have hξ4 := Metric.ball_subset_ball (by linarith : 3 * ε ≤ 4 * ε) hξ3
                  rw [Set.indicator_of_mem hξ3]; dsimp only
                  rw [zero_sub, fderiv_scaledBump_neg d hε, dite_eq_left hξ4, dite_eq_left hξ4]; push_cast; ring
                · rw [Set.indicator_of_notMem hξ3]
                  have hge : ε ≤ ‖ξ‖ := by
                    have : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
                    linarith
                  rw [fderiv_scaledBump_eq_zero_of_ge d hε hge]; simp
              have hraw_le : ‖rawMollifyGrad M hne hε u₀ z‖ ≤ ∫ ξ : EuclideanVec d, ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ := by
                rw [hraw_eq_vec]
                calc ‖∫ ξ : EuclideanVec d, F_vec ξ‖ ≤ ∫ ξ : EuclideanVec d, ‖F_vec ξ‖ := norm_integral_le_integral_norm _
                  _ = ∫ ξ : EuclideanVec d, ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ :=
                      integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only [F_vec, g]; rw [norm_smul, hgrad_vec_norm]; split_ifs <;> simp [mul_comm])
              have hcs := cauchy_schwarz_weight_sq (fun _ => norm_nonneg _) hfd_norm_int hfd_g_int hfd_g2_int
              rw [integral_norm_fderiv_scaledBump d hε] at hcs
              have hI2_ball : (∫ ξ : EuclideanVec d, ‖fderiv ℝ (scaledBump d ε) ξ‖ * g ξ ^ 2) =
                  ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                    ‖fderiv ℝ (scaledBump d ε) ξ‖ * (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then ‖u₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0) := by
                rw [← integral_indicator Metric.isOpen_ball.measurableSet]
                refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                · dsimp only; rw [Set.indicator_of_mem hξ, hg_sq]
                · dsimp only; rw [Set.indicator_of_notMem hξ, hg_sq, dite_eq_right hξ, mul_zero]
              rw [← hI2_ball]
              exact (pow_le_pow_left₀ (norm_nonneg _) hraw_le 2).trans hcs
            have hL_enorm : ‖rawMollifyGrad M hne hε u₀ z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖rawMollifyGrad M hne hε u₀ z‖ ^ 2) := by
              rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            rw [hL_enorm]
            refine (ENNReal.ofReal_le_ofReal hle_R).trans ?_
            rw [ENNReal.ofReal_mul hC_nn, ofReal_integral_eq_lintegral_ofReal]
            · refine mul_le_mul' le_rfl ?_
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ξ hξ
              rw [dite_eq_left hξ, dite_eq_left hξ, ENNReal.ofReal_mul (norm_nonneg _),
                ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two]
              simp only [ofReal_norm]; exact le_rfl
            · have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
                ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num)
              obtain ⟨Bfd, hBfd⟩ := ((hasCompactSupport_scaledBump d hε).fderiv ℝ).exists_bound_of_continuous hfd_cont
              refine (hw_sq.norm.const_mul (max Bfd 0)).mono'
                (hfd_cont.norm.aestronglyMeasurable.mul hw_sq.aestronglyMeasurable)
                (Eventually.of_forall fun ξ => ?_)
              rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
              exact mul_le_mul_of_nonneg_right ((hBfd ξ).trans (le_max_left _ _)) (norm_nonneg _)
            · exact Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
          refine (lintegral_mono_ae hbound_w).trans ?_
          have hjoint : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
              if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ENNReal.ofReal ‖fderiv ℝ (scaledBump d ε) p.2‖ * ‖u₀ (ballTrivMk M hb p.2 hξ p.1)‖ₑ ^ (2 : ℝ)
              else 0) := by
            have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
              ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num)
            exact measurable_ballTrivPullback_joint_mul M hb hu₀_m
              (ENNReal.continuous_ofReal.comp hfd_cont.norm).measurable
          rw [lintegral_const_mul _ hjoint.lintegral_prod_right', lintegral_lintegral_swap hjoint.aemeasurable]
          refine mul_le_mul' le_rfl ?_
          refine le_of_eq (setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_)
          rw [dite_eq_left hξ]
          have hmeas_w : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              ‖u₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)) :=
            measurable_ballTrivPullback_fiber_eNorm_sq M hb hu₀_m hξ
          simp_rw [dite_eq_left hξ]
          rw [lintegral_const_mul _ hmeas_w]; congr 1
          exact (fiberLinteg_eq_ball M (fun z => ‖u₀ z‖ₑ ^ (2 : ℝ)) hb hξ).symm
        · rw [dite_eq_right hx]
          unfold fiberLinteg
          by_cases hreg : x ∉ M.core.Sigma
          · rw [dite_eq_left hreg]
            have hnotD : (⟨x, hreg⟩ : MReg M) ∉ mollD M hne ε := fun hm => hx ⟨hreg, hm⟩
            have h0 : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
                ‖g_grad (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                  (mem_frameChart_source M ⟨x, hreg⟩) w)‖ₑ ^ (2 : ℝ) = 0 := fun w => by
              dsimp only [g_grad]
              have hnotD' : utProj M (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                  (mem_frameChart_source M ⟨x, hreg⟩) w) ∉ mollD M hne ε := hnotD
              rw [dite_eq_right hnotD']; simp
            simp only [h0, lintegral_zero, le_rfl]
          · rw [dite_eq_right hreg]
      refine (lintegral_mono hpt_x).trans ?_
      have hschur := tonelli_schur_vol M hne hν_chart hε (C_K := C)
        (fun r => ε ^ (-(d : ℤ) - 1) * stdRadialBumpGradRad d (r / ε))
        (continuous_const.mul ((continuous_stdRadialBumpGradRad d).comp (continuous_id.div_const ε)))
        (fun r => mul_nonneg (zpow_nonneg hε.le _) (stdRadialBumpGradRad_nonneg d _))
        (fun r hr => by
          rw [stdRadialBumpGradRad_eq_zero_of_ge d (by
            rw [abs_of_nonneg (div_nonneg (le_trans hε.le hr) hε.le), one_le_div hε]; exact hr), mul_zero])
        (by
          have heq : (fun ξ : EuclideanVec d => ε ^ (-(d : ℤ) - 1) * stdRadialBumpGradRad d (‖ξ‖ / ε)) =
              fun ξ => ‖fderiv ℝ (scaledBump d ε) ξ‖ := funext fun ξ => (norm_fderiv_scaledBump_eq_rad d hε ξ).symm
          rw [heq]; exact integral_norm_fderiv_scaledBump d hε)
        U hU_m
      have hpull_C : ∫⁻ x : M.core.Carrier,
          (if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
            ENNReal.ofReal C *
              ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ENNReal.ofReal ‖fderiv ℝ (scaledBump d ε) ξ‖ * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
                else 0) ∂volume
          else 0) ∂M.core.vol =
          ENNReal.ofReal C *
            ∫⁻ x : M.core.Carrier,
              (if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
                ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                    ENNReal.ofReal (ε ^ (-(d : ℤ) - 1) * stdRadialBumpGradRad d (‖ξ‖ / ε)) * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
                  else 0) ∂volume
              else 0) ∂M.core.vol := by
        rw [← lintegral_const_mul']
        · refine lintegral_congr fun x => ?_
          by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
          · rw [dite_eq_left hx, dite_eq_left hx]; congr 1
            refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
            rw [dite_eq_left hξ, dite_eq_left hξ, norm_fderiv_scaledBump_eq_rad d hε ξ]
          · rw [dite_eq_right hx, dite_eq_right hx, mul_zero]
        · exact ENNReal.ofReal_ne_top
      rw [hpull_C]
      calc ENNReal.ofReal C * _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * ∫⁻ y, U y ∂M.core.vol) := by gcongr
        _ = ENNReal.ofReal (C ^ 2) * ∫⁻ y, U y ∂M.core.vol := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC_nn, sq]
    have hlt_top : eLpNorm (rawMollifyGrad M hne hε u₀) 2 ν ≤ ENNReal.ofReal C * eLpNorm u₀ 2 ν := by
      rw [hL_eq, hR_eq]
      calc (∫⁻ z, ‖g_grad z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2)
          ≤ (ENNReal.ofReal (C ^ 2) * ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow hlint_le (by norm_num)
        _ = (ENNReal.ofReal (C ^ 2)) ^ ((1 : ℝ) / 2) * (∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal C * (∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
            congr 1
            rw [ENNReal.ofReal_pow hC_nn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
    refine ⟨?_, hlt_top⟩
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    exact lt_of_le_of_lt hlt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu₀_lp.eLpNorm_lt_top)

/-! ### Part 3: Bounded Linear Operators `mollifyOp` & `mollifyGradOp` and `L^∞` Contraction -/

/-- Canonical measurable representative `u₀` of `u : Lp ℂ 2 ν`. -/
noncomputable def lpMeasRep (u : Lp ℂ 2 ν) : UnitTangent M → ℂ :=
  (Lp.aestronglyMeasurable u).mk u

lemma measurable_lpMeasRep (u : Lp ℂ 2 ν) : Measurable (lpMeasRep M u) :=
  (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable

lemma lpMeasRep_ae_eq (u : Lp ℂ 2 ν) : (u : UnitTangent M → ℂ) =ᵐ[ν] lpMeasRep M u :=
  (Lp.aestronglyMeasurable u).ae_eq_mk

lemma memLp_lpMeasRep (u : Lp ℂ 2 ν) : MemLp (lpMeasRep M u) 2 ν :=
  (Lp.memLp u).ae_eq (lpMeasRep_ae_eq M u)

include hne hν_chart in
lemma rawMollify_add_ae {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : UnitTangent M → ℂ}
    (hu₁_m : Measurable u₁) (hu₂_m : Measurable u₂)
    (hu₁_lp : MemLp u₁ 2 ν) (hu₂_lp : MemLp u₂ 2 ν) :
    rawMollify M hne hε (u₁ + u₂) =ᵐ[ν] rawMollify M hne hε u₁ + rawMollify M hne hε u₂ := by
  set bad : Set (UnitTangent M) :=
    { z | rawMollify M hne hε (u₁ + u₂) z ≠ rawMollify M hne hε u₁ z + rawMollify M hne hε u₂ z }
  have hbad_m : MeasurableSet bad :=
    (measurableSet_eq_fun (measurable_rawMollify M hne hε (hu₁_m.add hu₂_m))
      ((measurable_rawMollify M hne hε hu₁_m).add (measurable_rawMollify M hne hε hu₂_m))).compl
  have hF_m : Measurable (bad.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hbad_m
  have h0_int : ∫⁻ z, bad.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν = 0 := by
    rw [lintegral_nu_eq_vol_fiber M hne hν_chart _ hF_m]
    suffices hfib0 : ∀ x : M.core.Carrier, fiberLinteg M (bad.indicator (fun _ => (1 : ℝ≥0∞))) x = 0 by simp [hfib0]
    intro x
    by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
    · set p : MReg M := ⟨x, hx.1⟩; set hb := ballAtD M hne hε hx.2
      have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
      have hpt0 : (ballPt M hb 0 h0_mem).1 = x := by
        change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
      rw [← hpt0, fiberLinteg_eq_ball M _ hb h0_mem]
      have hi1 := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hu₁_m hu₁_lp).2
      have hi2 := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hu₂_m hu₂_lp).2
      obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
      have hae0 : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          bad.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb 0 h0_mem w)) =ᵐ[sphereProbMeasure d] fun _ => 0 := by
        filter_upwards [hi1, hi2] with w hw1 hw2
        have hnotbad : ballTrivMk M hb 0 h0_mem w ∉ bad := by
          intro hne'; apply hne'
          have h3 : Metric.ball (0 : EuclideanVec d) (3 * ε) ⊆ Metric.ball (0 : EuclideanVec d) (4 * ε) :=
            Metric.ball_subset_ball (by linarith)
          have hD0 : ballPt M hb 0 (Metric.ball_subset_ball (by linarith) (Metric.mem_ball_self (by positivity))) ∈ mollD M hne ε := by
            change ((mollK M hne : ℝ) - 2) * ε < regularScale (ballPt M hb 0 _).1 M.core.Sigma
            rw [hpt0]; exact hx.2
          have hconv1 := rawMollify_ballTrivMk M hne hε u₁ hb (Metric.mem_ball_self (by positivity)) hD0 w
          have hconv2 := rawMollify_ballTrivMk M hne hε u₂ hb (Metric.mem_ball_self (by positivity)) hD0 w
          have hconv12 := rawMollify_ballTrivMk M hne hε (u₁ + u₂) hb (Metric.mem_ball_self (by positivity)) hD0 w
          rw [hconv12, hconv1, hconv2]
          have hint_u : ∀ (u' : UnitTangent M → ℂ),
              IntegrableOn (fun ξ => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u' (ballTrivMk M hb ξ hξ w) else 0)
                (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume →
              Integrable (fun ξ => ((scaledBump d ε (0 - ξ) : ℝ) : ℂ) *
                (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u' (ballTrivMk M hb ξ hξ w) else 0))
                (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) := fun u' hu' =>
            ((hu'.mono_set h3).norm.const_mul (max Bρ 0)).mono'
              (((Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
                (hu'.mono_set h3).aestronglyMeasurable)
              (Eventually.of_forall fun ξ => by
                rw [norm_mul, Complex.norm_real]
                exact mul_le_mul_of_nonneg_right ((hBρ (0 - ξ)).trans (le_max_left _ _)) (norm_nonneg _))
          rw [← integral_add (hint_u u₁ hw1) (hint_u u₂ hw2)]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only; split_ifs <;> [simp [Pi.add_apply, mul_add]; simp]
        exact Set.indicator_of_notMem hnotbad _
      rw [lintegral_congr_ae hae0, lintegral_zero]
    · unfold fiberLinteg
      by_cases hreg : x ∉ M.core.Sigma
      · rw [dite_eq_left hreg]
        have hnotD : (⟨x, hreg⟩ : MReg M) ∉ mollD M hne ε := fun hm => hx ⟨hreg, hm⟩
        have h0 : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
            bad.indicator (fun _ => (1 : ℝ≥0∞))
              (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                (mem_frameChart_source M ⟨x, hreg⟩) w) = 0 := fun w => by
          refine Set.indicator_of_notMem (show _ ∉ bad from fun hne' => hne' ?_) _
          have hnotD' : utProj M (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
              (mem_frameChart_source M ⟨x, hreg⟩) w) ∉ mollD M hne ε := hnotD
          unfold rawMollify; rw [dite_eq_right hnotD', dite_eq_right hnotD', dite_eq_right hnotD', add_zero]
        simp only [h0, lintegral_zero]
      · rw [dite_eq_right hreg]
  have hae0 := (lintegral_eq_zero_iff hF_m).mp h0_int
  filter_upwards [hae0] with z hz
  by_contra hne'
  have h1 : bad.indicator (fun _ => (1 : ℝ≥0∞)) z = 1 := Set.indicator_of_mem hne' _
  rw [h1] at hz; exact one_ne_zero hz

lemma rawMollify_smul (ε : ℝ) (hε : 0 < ε) (α : ℂ) (u : UnitTangent M → ℂ) (z : UnitTangent M) :
    rawMollify M hne hε (α • u) z = α * rawMollify M hne hε u z := by
  unfold rawMollify
  split_ifs with hx
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; split_ifs <;> [simp [Pi.smul_apply, smul_eq_mul]; simp]; ring
  · simp

include hne hν_chart in
lemma rawMollify_ae_congr {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : UnitTangent M → ℂ}
    (hu₁_m : Measurable u₁) (hu₂_m : Measurable u₂)
    (hu₁_lp : MemLp u₁ 2 ν) (hu₂_lp : MemLp u₂ 2 ν) (hae : u₁ =ᵐ[ν] u₂) :
    rawMollify M hne hε u₁ =ᵐ[ν] rawMollify M hne hε u₂ := by
  have hdiff_0 : eLpNorm (u₁ + (-1 : ℂ) • u₂) 2 ν = 0 := by
    rw [eLpNorm_congr_ae (show u₁ + (-1 : ℂ) • u₂ =ᵐ[ν] 0 by filter_upwards [hae] with z hz; simp [hz]), eLpNorm_zero]
  have hmem_d := (memLp_rawMollify M hne hν_chart hε (hu₁_m.add (hu₂_m.const_smul (-1 : ℂ)))
    (hu₁_lp.add (hu₂_lp.const_smul (-1 : ℂ)))).2
  rw [hdiff_0, nonpos_iff_eq_zero] at hmem_d
  have h0_ae : rawMollify M hne hε (u₁ + (-1 : ℂ) • u₂) =ᵐ[ν] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hmem_d
  have hadd := rawMollify_add_ae M hne hν_chart hε hu₁_m (hu₂_m.const_smul (-1 : ℂ)) hu₁_lp (hu₂_lp.const_smul (-1 : ℂ))
  filter_upwards [h0_ae, hadd] with z h0 ha
  rw [Pi.zero_apply] at h0
  rw [ha, Pi.add_apply, rawMollify_smul M hne ε hε (-1 : ℂ) u₂ z] at h0
  exact sub_eq_zero.mp (by linear_combination h0)

include hne hν_chart in
lemma rawMollifyGrad_add_ae {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : UnitTangent M → ℂ}
    (hu₁_m : Measurable u₁) (hu₂_m : Measurable u₂)
    (hu₁_lp : MemLp u₁ 2 ν) (hu₂_lp : MemLp u₂ 2 ν) :
    rawMollifyGrad M hne hε (u₁ + u₂) =ᵐ[ν] rawMollifyGrad M hne hε u₁ + rawMollifyGrad M hne hε u₂ := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  let D_M : Set M.core.Carrier := { x | ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε }
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : D_M => Metric.ball x.1 ε) (fun _ => Metric.isOpen_ball)
  by_cases hS_empty : S = ∅
  · filter_upwards with z
    have hnot : utProj M z ∉ mollD M hne ε := fun hm => by
      have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
        Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hm⟩, Metric.mem_ball_self hε⟩
      rw [← hS_cov, hS_empty, Set.biUnion_empty] at h1; exact h1
    simp [rawMollifyGrad, hnot]
  · obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hS_empty)
    have hbad_n : ∀ n : ℕ, ∃ N_n : Set (Metric.sphere (0 : EuclideanVec d) 1),
        MeasurableSet N_n ∧ sphereProbMeasure d N_n = 0 ∧
        ∀ w ∉ N_n,
          IntegrableOn (fun ξ : EuclideanVec d =>
            if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
              u₁ (ballTrivMk M (ballAtD M hne hε (seq n).2.2) ξ hξ w) else 0)
            (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume ∧
          IntegrableOn (fun ξ : EuclideanVec d =>
            if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
              u₂ (ballTrivMk M (ballAtD M hne hε (seq n).2.2) ξ hξ w) else 0)
            (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume := fun n => by
      have hi1 := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart (ballAtD M hne hε (seq n).2.2) hu₁_m hu₁_lp).2
      have hi2 := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart (ballAtD M hne hε (seq n).2.2) hu₂_m hu₂_lp).2
      obtain ⟨N_n, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hi1.and hi2))
      refine ⟨N_n, hNm, hN0, fun w hw => ?_⟩
      have h12 : IntegrableOn (fun ξ => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          u₁ (ballTrivMk M (ballAtD M hne hε (seq n).2.2) ξ hξ w) else 0) (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume ∧
        IntegrableOn (fun ξ => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          u₂ (ballTrivMk M (ballAtD M hne hε (seq n).2.2) ξ hξ w) else 0) (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume := by
        by_contra hnot; exact hw (hsub hnot)
      exact ⟨h12.1.mono_set (Metric.ball_subset_ball (by linarith)), h12.2.mono_set (Metric.ball_subset_ball (by linarith))⟩
    choose N_n hNn_m hNn_0 hNn_int using hbad_n
    let badZ : Set (UnitTangent M) := ⋃ n : ℕ,
      { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε)),
          ballTrivInv M (ballAtD M hne hε (seq n).2.2) z hz ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) ×ˢ N_n n }
    have hbadZ_0 : ν badZ = 0 := by
      refine measure_mono_null Set.Subset.rfl (measure_iUnion_null fun n => ?_)
      rw [nu_ballTriv M hν_chart (ballAtD M hne hε (seq n).2.2) _
        (Metric.isOpen_ball.measurableSet.prod (hNn_m n)) (Set.prod_mono Subset.rfl (Set.subset_univ _)),
        Measure.prod_prod, hNn_0 n, mul_zero, mul_zero]
    have hgood : ∀ᵐ z ∂ν, z ∉ badZ := by rw [ae_iff]; simpa using hbadZ_0
    have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
      ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num)
    obtain ⟨Bfd, hBfd⟩ := ((hasCompactSupport_scaledBump d hε).fderiv ℝ).exists_bound_of_continuous hfd_cont
    filter_upwards [hgood] with z hz
    by_cases hzD : utProj M z ∈ mollD M hne ε
    · have hmem_cov : (utProj M z).1 ∈ ⋃ n : ℕ, Metric.ball (seq n).1 ε := by
        have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hzD⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem_cov
      set hbₙ := ballAtD M hne hε (seq n).2.2
      have hzB4 : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) := Metric.ball_subset_ball (by linarith) hn
      set y := (ballTrivInv M hbₙ z hzB4).1; set w := (ballTrivInv M hbₙ z hzB4).2
      have hw_ok : w ∉ N_n n := fun hm => hz (Set.mem_iUnion.mpr ⟨n, hzB4, (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).2, hm⟩)
      obtain ⟨hw1, hw2⟩ := hNn_int n w hw_ok
      have hw12 : IntegrableOn (fun ξ : EuclideanVec d =>
          if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then (u₁ + u₂) (ballTrivMk M hbₙ ξ hξ w) else 0)
          (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume :=
        (hw1.add hw2).congr (Eventually.of_forall fun ξ => by
          rw [Pi.add_apply]; dsimp only; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
          · rw [dite_eq_left hξ, dite_eq_left hξ, dite_eq_left hξ]; rfl
          · rw [dite_eq_right hξ, dite_eq_right hξ, dite_eq_right hξ, add_zero])
      have hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        have h1 := ballIso_dist M hbₙ ⟨(utProj M z).1, hzB4⟩ ⟨(seq n).1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hbₙ] at h1
        rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).1 0 < 2 * ε
        rw [← h1]; exact lt_trans (Metric.mem_ball.mp hn) (by linarith)
      have hy4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2
      have hmk := ballTrivMk_ballTrivInv M hbₙ z hzB4
      have hpt : ballPt M hbₙ y hy4 = utProj M z := by rw [← utProj_ballTrivMk M hbₙ y hy4 w, hmk]
      have hc1 := rawMollifyGrad_ballTrivMk M hne hε u₁ hbₙ hy2 (hpt.symm ▸ hzD) w hw1
      have hc2 := rawMollifyGrad_ballTrivMk M hne hε u₂ hbₙ hy2 (hpt.symm ▸ hzD) w hw2
      have hc12 := rawMollifyGrad_ballTrivMk M hne hε (u₁ + u₂) hbₙ hy2 (hpt.symm ▸ hzD) w hw12
      dsimp only at hc1 hc2 hc12
      have hmk' : ballTrivMk M hbₙ y (Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2) w = z := hmk
      rw [hmk'] at hc1 hc2 hc12
      rw [Pi.add_apply, hc12, hc1, hc2, ← map_add]
      congr 1; ext a; rw [PiLp.add_apply]
      have hint_a : ∀ (u' : UnitTangent M → ℂ),
          IntegrableOn (fun ξ => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u' (ballTrivMk M hbₙ ξ hξ w) else 0)
            (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume →
          Integrable (fun ξ => ((fderiv ℝ (scaledBump d ε) (y - ξ) (eVec d a) : ℝ) : ℂ) *
            (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u' (ballTrivMk M hbₙ ξ hξ w) else 0))
            (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) := fun u' hu' =>
        (hu'.norm.const_mul (max Bfd 0)).mono'
          (((Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp
            (hfd_cont.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable).mul hu'.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by
            rw [norm_mul, Complex.norm_real]
            have h1 : ‖fderiv ℝ (scaledBump d ε) (y - ξ) (eVec d a)‖ ≤ ‖fderiv ℝ (scaledBump d ε) (y - ξ)‖ * ‖eVec d a‖ :=
              ContinuousLinearMap.le_opNorm _ _
            have h2 : ‖eVec d a‖ = 1 := by simp [eVec]
            rw [h2, mul_one] at h1
            exact mul_le_mul_of_nonneg_right (h1.trans ((hBfd (y - ξ)).trans (le_max_left _ _))) (norm_nonneg _))
      change (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), _) =
        (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), _) + ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), _
      rw [← integral_add (hint_a u₁ hw1) (hint_a u₂ hw2)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; split_ifs <;> [simp [Pi.add_apply, mul_add]; simp]
    · simp [rawMollifyGrad, hzD]

lemma rawMollifyGrad_smul (ε : ℝ) (hε : 0 < ε) (α : ℂ) (u : UnitTangent M → ℂ) (z : UnitTangent M) :
    rawMollifyGrad M hne hε (α • u) z = α • rawMollifyGrad M hne hε u z := by
  unfold rawMollifyGrad
  by_cases hx : utProj M z ∈ mollD M hne ε
  · rw [dite_eq_left hx, dite_eq_left hx]
    dsimp only
    rw [← map_smul]; congr 1; ext a
    change (-∫ ξ : EuclideanVec d, _) = α * (-∫ ξ : EuclideanVec d, _)
    rw [mul_neg, neg_inj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; split_ifs <;> [simp [Pi.smul_apply, smul_eq_mul]; simp]; ring
  · rw [dite_eq_right hx, dite_eq_right hx, smul_zero]

include hne hν_chart in
lemma rawMollifyGrad_ae_congr {ε : ℝ} (hε : 0 < ε) {u₁ u₂ : UnitTangent M → ℂ}
    (hu₁_m : Measurable u₁) (hu₂_m : Measurable u₂)
    (hu₁_lp : MemLp u₁ 2 ν) (hu₂_lp : MemLp u₂ 2 ν) (hae : u₁ =ᵐ[ν] u₂) :
    rawMollifyGrad M hne hε u₁ =ᵐ[ν] rawMollifyGrad M hne hε u₂ := by
  have hdiff_0 : eLpNorm (u₁ + (-1 : ℂ) • u₂) 2 ν = 0 := by
    rw [eLpNorm_congr_ae (show u₁ + (-1 : ℂ) • u₂ =ᵐ[ν] 0 by filter_upwards [hae] with z hz; simp [hz]), eLpNorm_zero]
  have hmem := memLp_rawMollifyGrad M hne hν_chart hε (hu₁_m.add (hu₂_m.const_smul (-1 : ℂ)))
    (hu₁_lp.add (hu₂_lp.const_smul (-1 : ℂ)))
  have h0_e : eLpNorm (rawMollifyGrad M hne hε (u₁ + (-1 : ℂ) • u₂)) 2 ν = 0 := by
    have h1 := hmem.2; rw [hdiff_0, mul_zero, nonpos_iff_eq_zero] at h1; exact h1
  have h0_ae : rawMollifyGrad M hne hε (u₁ + (-1 : ℂ) • u₂) =ᵐ[ν] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h0_e
  have hadd := rawMollifyGrad_add_ae M hne hν_chart hε hu₁_m (hu₂_m.const_smul (-1 : ℂ)) hu₁_lp (hu₂_lp.const_smul (-1 : ℂ))
  filter_upwards [h0_ae, hadd] with z h0 ha
  rw [Pi.zero_apply] at h0
  rw [ha, Pi.add_apply, rawMollifyGrad_smul M hne ε hε (-1 : ℂ) u₂ z, neg_one_smul] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

include hne hν_chart in
/-- **Radial spatial mollifier `S_ε : L²(SM°, ν) →L[ℂ] L²(SM°, ν)` (Lemma 2.5):**
    bounded linear contraction `‖mollifyOp ε‖ ≤ 1`. -/
noncomputable def mollifyOp (ε : ℝ) (hε : 0 < ε) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1.toLp
          (rawMollify M hne hε (lpMeasRep M u))
      map_add' := fun u₁ u₂ => by
        apply Lp.ext
        have hsum_ae : lpMeasRep M (u₁ + u₂) =ᵐ[ν] lpMeasRep M u₁ + lpMeasRep M u₂ := by
          filter_upwards [lpMeasRep_ae_eq M (u₁ + u₂), Lp.coeFn_add u₁ u₂,
            lpMeasRep_ae_eq M u₁, lpMeasRep_ae_eq M u₂] with z h1 h2 h3 h4
          rw [← h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
        have hc := rawMollify_ae_congr M hne hν_chart hε (measurable_lpMeasRep M (u₁ + u₂))
          ((measurable_lpMeasRep M u₁).add (measurable_lpMeasRep M u₂))
          (memLp_lpMeasRep M (u₁ + u₂)) ((memLp_lpMeasRep M u₁).add (memLp_lpMeasRep M u₂)) hsum_ae
        have ha := rawMollify_add_ae M hne hν_chart hε (measurable_lpMeasRep M u₁) (measurable_lpMeasRep M u₂)
          (memLp_lpMeasRep M u₁) (memLp_lpMeasRep M u₂)
        have hm12 := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M (u₁ + u₂)) (memLp_lpMeasRep M (u₁ + u₂))).1
        have hm1 := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u₁) (memLp_lpMeasRep M u₁)).1
        have hm2 := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u₂) (memLp_lpMeasRep M u₂)).1
        filter_upwards [MemLp.coeFn_toLp hm12, MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
          Lp.coeFn_add (hm1.toLp _) (hm2.toLp _), hc, ha] with z h1 h2 h3 h4 h5 h6
        rw [h1, h4, Pi.add_apply, h2, h3, h5, h6, Pi.add_apply]
      map_smul' := fun α u => by
        apply Lp.ext
        have hsm_ae : lpMeasRep M (α • u) =ᵐ[ν] α • lpMeasRep M u := by
          filter_upwards [lpMeasRep_ae_eq M (α • u), Lp.coeFn_smul α u, lpMeasRep_ae_eq M u] with z h1 h2 h3
          rw [← h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
        have hc := rawMollify_ae_congr M hne hν_chart hε (measurable_lpMeasRep M (α • u))
          ((measurable_lpMeasRep M u).const_smul α)
          (memLp_lpMeasRep M (α • u)) ((memLp_lpMeasRep M u).const_smul α) hsm_ae
        have hm_au := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M (α • u)) (memLp_lpMeasRep M (α • u))).1
        have hm_u := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1
        filter_upwards [MemLp.coeFn_toLp hm_au, MemLp.coeFn_toLp hm_u, Lp.coeFn_smul α (hm_u.toLp _), hc] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, h4, rawMollify_smul] }
    1
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hm_u := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hm_u)]
      have hle := (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).2
      rw [← eLpNorm_congr_ae (lpMeasRep_ae_eq M u)] at hle
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hle)

include hne hν_chart in
/-- **Spatial gradient of radial mollifier `∇_x S_ε : L²(SM°, ν) →L[ℂ] L²(SM°, ν; ℂ^d)` (Lemma 2.5):**
    bounded linear operator with `‖mollifyGradOp ε‖ ≤ mollCrho d * ε⁻¹`. -/
noncomputable def mollifyGradOp (ε : ℝ) (hε : 0 < ε) :
    Lp ℂ 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1.toLp
          (rawMollifyGrad M hne hε (lpMeasRep M u))
      map_add' := fun u₁ u₂ => by
        apply Lp.ext
        have hsum_ae : lpMeasRep M (u₁ + u₂) =ᵐ[ν] lpMeasRep M u₁ + lpMeasRep M u₂ := by
          filter_upwards [lpMeasRep_ae_eq M (u₁ + u₂), Lp.coeFn_add u₁ u₂,
            lpMeasRep_ae_eq M u₁, lpMeasRep_ae_eq M u₂] with z h1 h2 h3 h4
          rw [← h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
        have hc := rawMollifyGrad_ae_congr M hne hν_chart hε (measurable_lpMeasRep M (u₁ + u₂))
          ((measurable_lpMeasRep M u₁).add (measurable_lpMeasRep M u₂))
          (memLp_lpMeasRep M (u₁ + u₂)) ((memLp_lpMeasRep M u₁).add (memLp_lpMeasRep M u₂)) hsum_ae
        have ha := rawMollifyGrad_add_ae M hne hν_chart hε (measurable_lpMeasRep M u₁) (measurable_lpMeasRep M u₂)
          (memLp_lpMeasRep M u₁) (memLp_lpMeasRep M u₂)
        have hm12 := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M (u₁ + u₂)) (memLp_lpMeasRep M (u₁ + u₂))).1
        have hm1 := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u₁) (memLp_lpMeasRep M u₁)).1
        have hm2 := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u₂) (memLp_lpMeasRep M u₂)).1
        filter_upwards [MemLp.coeFn_toLp hm12, MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
          Lp.coeFn_add (hm1.toLp _) (hm2.toLp _), hc, ha] with z h1 h2 h3 h4 h5 h6
        rw [h1, h4, Pi.add_apply, h2, h3, h5, h6, Pi.add_apply]
      map_smul' := fun α u => by
        apply Lp.ext
        have hsm_ae : lpMeasRep M (α • u) =ᵐ[ν] α • lpMeasRep M u := by
          filter_upwards [lpMeasRep_ae_eq M (α • u), Lp.coeFn_smul α u, lpMeasRep_ae_eq M u] with z h1 h2 h3
          rw [← h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
        have hc := rawMollifyGrad_ae_congr M hne hν_chart hε (measurable_lpMeasRep M (α • u))
          ((measurable_lpMeasRep M u).const_smul α)
          (memLp_lpMeasRep M (α • u)) ((memLp_lpMeasRep M u).const_smul α) hsm_ae
        have hm_au := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M (α • u)) (memLp_lpMeasRep M (α • u))).1
        have hm_u := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1
        filter_upwards [MemLp.coeFn_toLp hm_au, MemLp.coeFn_toLp hm_u, Lp.coeFn_smul α (hm_u.toLp _), hc] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2, h4, rawMollifyGrad_smul] }
    (mollCrho d * ε⁻¹)
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hm_u := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hm_u)]
      have hle := (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).2
      rw [← eLpNorm_congr_ae (lpMeasRep_ae_eq M u)] at hle
      have hC_nn : 0 ≤ mollCrho d * ε⁻¹ := mul_nonneg (mollCrho_nonneg d) (inv_pos.mpr hε).le
      have hne_top : ENNReal.ofReal (mollCrho d * ε⁻¹) * eLpNorm u 2 ν ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
      have htr := ENNReal.toReal_mono hne_top hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at htr)

include hne hν_chart in
lemma mollifyOp_coeFn {ε : ℝ} (hε : 0 < ε) (u : Lp ℂ 2 ν) :
    (mollifyOp M hne hν_chart ε hε u : UnitTangent M → ℂ) =ᵐ[ν] rawMollify M hne hε (lpMeasRep M u) :=
  MemLp.coeFn_toLp (memLp_rawMollify M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1

include hne hν_chart in
lemma mollifyGradOp_coeFn {ε : ℝ} (hε : 0 < ε) (u : Lp ℂ 2 ν) :
    (mollifyGradOp M hne hν_chart ε hε u : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      rawMollifyGrad M hne hε (lpMeasRep M u) :=
  MemLp.coeFn_toLp (memLp_rawMollifyGrad M hne hν_chart hε (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1

include hne hν_chart in
lemma mollifyOp_norm_le {ε : ℝ} (hε : 0 < ε) (u : Lp ℂ 2 ν) :
    ‖mollifyOp M hne hν_chart ε hε u‖ ≤ ‖u‖ := by
  have h1 : ‖mollifyOp M hne hν_chart ε hε‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖mollifyOp M hne hν_chart ε hε u‖ ≤ ‖mollifyOp M hne hν_chart ε hε‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
    _ = ‖u‖ := one_mul _

include hne hν_chart in
lemma mollifyGradOp_norm_le {ε : ℝ} (hε : 0 < ε) (u : Lp ℂ 2 ν) :
    ‖mollifyGradOp M hne hν_chart ε hε u‖ ≤ mollCrho d * ε⁻¹ * ‖u‖ := by
  have hC_nn : 0 ≤ mollCrho d * ε⁻¹ := mul_nonneg (mollCrho_nonneg d) (inv_pos.mpr hε).le
  have h1 : ‖mollifyGradOp M hne hν_chart ε hε‖ ≤ mollCrho d * ε⁻¹ :=
    LinearMap.mkContinuous_norm_le _ hC_nn _
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))

include hne hν_chart in
/-- **Lemma 2.5(a), `L^∞` contraction:** if `‖u‖_∞ ≤ H`, then `‖mollifyOp ε u‖_∞ ≤ H`! -/
theorem mollifyOp_ae_norm_le {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) {u : Lp ℂ 2 ν}
    (hu : ∀ᵐ z ∂ν, ‖u z‖ ≤ H) :
    ∀ᵐ z ∂ν, ‖(mollifyOp M hne hν_chart ε hε u) z‖ ≤ H := by
  -- Replace `lpMeasRep M u` by `u_clip z := if ‖lpMeasRep M u z‖ ≤ H then lpMeasRep M u z else 0` (everywhere `≤ H` and `=ᵐ[ν] lpMeasRep M u`)!
  let u_clip : UnitTangent M → ℂ := fun z =>
    if ‖lpMeasRep M u z‖ ≤ H then lpMeasRep M u z else 0
  have hclip_m : Measurable u_clip :=
    Measurable.ite (measurableSet_le (measurable_lpMeasRep M u).norm measurable_const)
      (measurable_lpMeasRep M u) measurable_const
  have hclip_ae : lpMeasRep M u =ᵐ[ν] u_clip := by
    filter_upwards [lpMeasRep_ae_eq M u, hu] with z h1 h2
    dsimp only [u_clip]; rw [← h1]; simp [h2]
  have hclip_lp : MemLp u_clip 2 ν := (memLp_lpMeasRep M u).ae_eq hclip_ae
  have hcongr := rawMollify_ae_congr M hne hν_chart hε (measurable_lpMeasRep M u) hclip_m
    (memLp_lpMeasRep M u) hclip_lp hclip_ae
  filter_upwards [mollifyOp_coeFn M hne hν_chart hε u, hcongr] with z h1 h2
  rw [h1, h2]
  unfold rawMollify
  split_ifs with hx
  · set hb := ballAtD M hne hε hx
    set w := (ballTrivInv M hb z (Metric.mem_ball_self (by positivity))).2
    have hpt : ∀ ξ : EuclideanVec d,
        ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          ((scaledBump d ε ξ : ℝ) : ℂ) * u_clip (ballTrivMk M hb ξ hξ w) else 0‖ ≤
          H * scaledBump d ε ξ := fun ξ => by
      split_ifs with hξ
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d hε ξ), mul_comm]
        have hbd : ‖u_clip (ballTrivMk M hb ξ hξ w)‖ ≤ H := by
          dsimp only [u_clip]; split_ifs with hle
          · exact hle
          · simpa using hH
        exact mul_le_mul_of_nonneg_right hbd (scaledBump_nonneg d hε ξ)
      · rw [norm_zero]; exact mul_nonneg hH (scaledBump_nonneg d hε ξ)
    have hρ_int : Integrable (fun ξ : EuclideanVec d => H * scaledBump d ε ξ) volume :=
      ((contDiff_scaledBump d ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d hε)).const_mul H
    have hmeas : AEStronglyMeasurable (fun ξ : EuclideanVec d =>
        if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          ((scaledBump d ε ξ : ℝ) : ℂ) * u_clip (ballTrivMk M hb ξ hξ w) else 0) volume := by
      have hm1 := (measurable_ballTrivPullback M hb hclip_m).comp (measurable_id.prodMk (measurable_const (a := w)))
      have hm2 := (Complex.continuous_ofReal.comp (contDiff_scaledBump d ε).continuous).measurable.mul hm1
      exact hm2.aestronglyMeasurable.congr (Eventually.of_forall fun ξ => by
        rw [Pi.mul_apply]; dsimp only [Function.comp_apply, id_eq]
        by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
        · rw [dite_eq_left hξ, dite_eq_left hξ]
        · rw [dite_eq_right hξ, dite_eq_right hξ, mul_zero])
    calc ‖∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((scaledBump d ε ξ : ℝ) : ℂ) * u_clip (ballTrivMk M hb ξ hξ w) else 0‖
        ≤ ∫ ξ : EuclideanVec d, ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((scaledBump d ε ξ : ℝ) : ℂ) * u_clip (ballTrivMk M hb ξ hξ w) else 0‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : EuclideanVec d, H * scaledBump d ε ξ :=
          integral_mono (hρ_int.mono' hmeas (Eventually.of_forall hpt)).norm hρ_int hpt
      _ = H := by rw [integral_const_mul, integral_scaledBump d hε, mul_one]
  · simpa using hH

end RadialMollifierOps

end PolyhedralBilliards

end
