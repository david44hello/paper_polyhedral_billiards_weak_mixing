-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.RadialMollifierPart2

/-!
# Radial Spatial Mollifier `S_ε` on `SM°` — Harmonic Commutation, Smoothness & `H^{1,0}` Approximation

Provides:
1. `projHarmonic_mollifyOp_comm`: `projHarmonic M j (mollifyOp ε u) = mollifyOp ε (projHarmonic M j u)`.
2. `projHarmonicVec_mollifyVecOp_comm`: `projHarmonicVec M j (mollifyVecOp ε G) = mollifyVecOp ε (projHarmonicVec M j G)`.
3. `projHarmonic_mollifyOp_mem_smooth`: `projHarmonic M j (mollifyOp ε g) ∈ SmoothScalarSubmodule M ν`
   whenever `g` vanishes a.e. for `distToSigma < (mollK + 1/2) * ε`.
4. `exists_smooth_approx_of_hasWeakGrad_compact`: smooth `H^{1,0}` approximation for Lemma 4.4.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section RadialMollifierHarm

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-! ### Part 1: Harmonic Commutation for `mollifyOp` and `mollifyVecOp` -/

/-- Orthogonality of rotated spherical harmonics of different degrees on `S^{d-1}`. -/
lemma orthSphereOp_inv_eq {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (u : Lp ℂ 2 (sphereProbMeasure d)) :
    orthSphereOp R⁻¹ u =
      Lp.compMeasurePreserving (orthSphereMap R) (haar_measurePreserving_orthSphereMap R) u := by
  unfold orthSphereOp
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (haar_measurePreserving_orthSphereMap (R⁻¹)⁻¹),
    Lp.coeFn_compMeasurePreserving u (haar_measurePreserving_orthSphereMap R)] with w h1 h2
  change (Lp.compMeasurePreserving (orthSphereMap (R⁻¹)⁻¹) (haar_measurePreserving_orthSphereMap (R⁻¹)⁻¹) u :
    Metric.sphere (0 : EuclideanVec d) 1 → ℂ) w = _
  rw [h1, h2, Function.comp_apply, Function.comp_apply, inv_inv]

/-- Expand a rotated degree-`j` harmonic basis polynomial in the orthonormal basis `harmBasisPoly d j`. -/
private lemma orthSphere_evalPolyVec_expand {d : ℕ} (hd : 2 ≤ d) (j : ℕ)
    (R : OrthGroup (EuclideanVec d)) (α : Fin (harmDim d j)) (u : Metric.sphere (0 : EuclideanVec d) 1) :
    evalPolyVec (harmBasisPoly d j α) (orthApply R u.1) =
      ∑ β : Fin (harmDim d j),
        (∫ z : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j β) z.1) * evalPolyVec (harmBasisPoly d j α) (orthApply R z.1)
          ∂(sphereProbMeasure d)) * evalPolyVec (harmBasisPoly d j β) u.1 := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : (sphereProbMeasure d).IsOpenPosMeasure := isOpenPosMeasure_sphereProbMeasure_of_neZero
  haveI : CompleteSpace (sphereHarmonicSubspace d j) := (isClosed_sphereHarmonicSubspace d j).completeSpace_coe
  have hmpR : MeasurePreserving (orthSphereMap R) (sphereProbMeasure d) (sphereProbMeasure d) :=
    haar_measurePreserving_orthSphereMap R
  have hmem : orthSphereOp R⁻¹ (polyToSphereLp d (harmBasisPoly d j α)) ∈ sphereHarmonicSubspace d j :=
    orthSphereOp_mem_sphereHarmonicSubspace hd j R⁻¹ (Submodule.subset_span ⟨_, harmBasisPoly_mem d j α, rfl⟩)
  have hproj : sphereHarmonicProj d j (orthSphereOp R⁻¹ (polyToSphereLp d (harmBasisPoly d j α))) =
      orthSphereOp R⁻¹ (polyToSphereLp d (harmBasisPoly d j α)) :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  rw [sphereHarmonicProj_eq_sum] at hproj
  let coeff : Fin (harmDim d j) → ℂ := fun β =>
    ∫ z : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d j β) z.1) * evalPolyVec (harmBasisPoly d j α) (orthApply R z.1)
      ∂(sphereProbMeasure d)
  have hhip : ∀ β : Fin (harmDim d j),
      ⟪polyToSphereLp d (harmBasisPoly d j β), orthSphereOp R⁻¹ (polyToSphereLp d (harmBasisPoly d j α))⟫_ℂ = coeff β := fun β => by
    rw [inner_polyToSphereLp_eq_integral, orthSphereOp_inv_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (polyToSphereLp d (harmBasisPoly d j α)) hmpR,
      hmpR.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d)
        (polyToSphereC (harmBasisPoly d j α)))] with z hz1 hz2
    rw [hz1, Function.comp_apply, show (polyToSphereLp d (harmBasisPoly d j α) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
        (orthSphereMap R z) = (polyToSphereC (harmBasisPoly d j α)).toLp 2 (sphereProbMeasure d) ℂ (orthSphereMap R z) from rfl, hz2]
    rfl
  have hae_eq : (fun z : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec (harmBasisPoly d j α) (orthApply R z.1)) =ᵐ[sphereProbMeasure d]
      fun z => ∑ β : Fin (harmDim d j), coeff β * evalPolyVec (harmBasisPoly d j β) z.1 := by
    have hL : (orthSphereOp R⁻¹ (polyToSphereLp d (harmBasisPoly d j α)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
        fun z => evalPolyVec (harmBasisPoly d j α) (orthApply R z.1) := by
      rw [orthSphereOp_inv_eq]
      filter_upwards [Lp.coeFn_compMeasurePreserving (polyToSphereLp d (harmBasisPoly d j α)) hmpR,
        hmpR.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d)
          (polyToSphereC (harmBasisPoly d j α)))] with z hz1 hz2
      rw [hz1, Function.comp_apply, show (polyToSphereLp d (harmBasisPoly d j α) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ)
          (orthSphereMap R z) = (polyToSphereC (harmBasisPoly d j α)).toLp 2 (sphereProbMeasure d) ℂ (orthSphereMap R z) from rfl, hz2]
      rfl
    have hR : ((∑ β : Fin (harmDim d j), coeff β • polyToSphereLp d (harmBasisPoly d j β) :
        Lp ℂ 2 (sphereProbMeasure d)) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) =ᵐ[sphereProbMeasure d]
        fun z => ∑ β : Fin (harmDim d j), coeff β * evalPolyVec (harmBasisPoly d j β) z.1 := by
      have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim d j)))
        (fun β => coeff β • polyToSphereLp d (harmBasisPoly d j β))
      have hall : ∀ᵐ z ∂(sphereProbMeasure d), ∀ β : Fin (harmDim d j),
          ((coeff β • polyToSphereLp d (harmBasisPoly d j β) : Lp ℂ 2 (sphereProbMeasure d)) :
            Metric.sphere (0 : EuclideanVec d) 1 → ℂ) z =
          coeff β * evalPolyVec (harmBasisPoly d j β) z.1 := ae_all_iff.mpr fun β => by
        filter_upwards [Lp.coeFn_smul (coeff β) (polyToSphereLp d (harmBasisPoly d j β)),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC (harmBasisPoly d j β))] with z h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, show (polyToSphereLp d (harmBasisPoly d j β) : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) z =
          (polyToSphereC (harmBasisPoly d j β)).toLp 2 (sphereProbMeasure d) ℂ z from rfl, h2]; rfl
      filter_upwards [hsum_ae, hall] with z h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun β _ => h2 β
    simp_rw [hhip] at hproj
    exact hL.symm.trans (hproj ▸ hR)
  have hc1 : Continuous (fun z : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec (harmBasisPoly d j α) (orthApply R z.1)) :=
    (polyToSphereC (harmBasisPoly d j α)).continuous.comp (haar_continuous_orthSphereMap R)
  have hc2 : Continuous (fun z : Metric.sphere (0 : EuclideanVec d) 1 => ∑ β : Fin (harmDim d j), coeff β * evalPolyVec (harmBasisPoly d j β) z.1) :=
    continuous_sum_finset _ _ fun β _ => continuous_const.mul (polyToSphereC _).continuous
  exact congrFun ((Continuous.ae_eq_iff_eq (sphereProbMeasure d) hc1 hc2).mp hae_eq) u

lemma integral_sphere_conj_homogHarmonic_orth_eq_zero {d : ℕ} (hd : 2 ≤ d) {j k : ℕ} (hjk : j ≠ k)
    {p q : MvPolynomial (Fin d) ℂ} (hp : p ∈ homogHarmonicPoly d k) (hq : q ∈ homogHarmonicPoly d j)
    (R : OrthGroup (EuclideanVec d)) :
    ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec q w.1) * evalPolyVec p (orthApply R w.1) ∂(sphereProbMeasure d) = 0 := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  have h1 : ⟪polyToSphereLp d q, orthSphereOp R⁻¹ (polyToSphereLp d p)⟫_ℂ = 0 :=
    sphereHarmonicSubspace_orthogonal hd hjk _ (Submodule.subset_span ⟨q, hq, rfl⟩)
      _ (orthSphereOp_mem_sphereHarmonicSubspace hd k R⁻¹ (Submodule.subset_span ⟨p, hp, rfl⟩))
  rw [← h1, inner_polyToSphereLp_eq_integral, orthSphereOp_inv_eq]
  refine integral_congr_ae ?_
  have hmp := haar_measurePreserving_orthSphereMap R
  filter_upwards [Lp.coeFn_compMeasurePreserving (polyToSphereLp d p) hmp,
    hmp.quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure d) (polyToSphereC p))] with w hw1 hw2
  rw [hw1, Function.comp_apply, show (polyToSphereLp d p : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) (orthSphereMap R w) =
      (polyToSphereC p).toLp 2 (sphereProbMeasure d) ℂ (orthSphereMap R w) from rfl, hw2]
  rfl

/-- `O(d)` invariance of the degree-`j` spherical harmonic reproducing kernel! -/
lemma harmReproducingKernel_orth {d : ℕ} (hd : 2 ≤ d) (j : ℕ) (Q : OrthGroup (EuclideanVec d))
    (v ω : Metric.sphere (0 : EuclideanVec d) 1) :
    ∑ α : Fin (harmDim d j), conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
      evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ v.1) =
    ∑ β : Fin (harmDim d j), conj (evalPolyVec (harmBasisPoly d j β) (orthApply Q ω.1)) *
      evalPolyVec (harmBasisPoly d j β) v.1 := by
  let coeff : Fin (harmDim d j) → Fin (harmDim d j) → ℂ := fun α β =>
    ∫ u : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d j β) u.1) * evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ u.1)
      ∂(sphereProbMeasure d)
  let eSphQ : Metric.sphere (0 : EuclideanVec d) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec d) 1 :=
    { toFun := orthSphereMap Q, invFun := orthSphereMap Q⁻¹
      left_inv := fun z => Subtype.ext (moll_orthApply_inv_apply Q z.1)
      right_inv := fun z => Subtype.ext (moll_orthApply_apply_inv Q z.1)
      measurable_toFun := (haar_continuous_orthSphereMap Q).measurable
      measurable_invFun := (haar_continuous_orthSphereMap Q⁻¹).measurable }
  have hmpE : MeasurePreserving eSphQ (sphereProbMeasure d) (sphereProbMeasure d) :=
    haar_measurePreserving_orthSphereMap Q
  have hcoeff_conj : ∀ α β : Fin (harmDim d j),
      (∫ z : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d j α) z.1) * evalPolyVec (harmBasisPoly d j β) (orthApply Q z.1)
        ∂(sphereProbMeasure d)) = conj (coeff α β) := fun α β => by
    dsimp only [coeff]; rw [← integral_conj]
    conv_rhs => rw [← hmpE.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [eSphQ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, orthSphereMap, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, moll_orthApply_inv_apply]
    ring
  calc ∑ α : Fin (harmDim d j), conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
        evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ v.1)
      = ∑ α : Fin (harmDim d j), ∑ β : Fin (harmDim d j),
          conj (evalPolyVec (harmBasisPoly d j α) ω.1) * (coeff α β * evalPolyVec (harmBasisPoly d j β) v.1) := by
        refine Finset.sum_congr rfl fun α _ => by rw [orthSphere_evalPolyVec_expand hd j Q⁻¹ α v, Finset.mul_sum]
    _ = ∑ β : Fin (harmDim d j), (∑ α : Fin (harmDim d j),
          conj (evalPolyVec (harmBasisPoly d j α) ω.1) * coeff α β) * evalPolyVec (harmBasisPoly d j β) v.1 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by ring
    _ = ∑ β : Fin (harmDim d j), conj (evalPolyVec (harmBasisPoly d j β) (orthApply Q ω.1)) *
          evalPolyVec (harmBasisPoly d j β) v.1 := by
        refine Finset.sum_congr rfl fun β _ => ?_; congr 1
        rw [orthSphere_evalPolyVec_expand hd j Q β ω, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hcoeff_conj α β]; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

lemma ballTrivInv_ballTrivMk {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (y : EuclideanVec d) (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    (w : Metric.sphere (0 : EuclideanVec d) 1)
    (hz : (utProj M (ballTrivMk M hb y hy w)).1 ∈ Metric.ball x.1 R) :
    ballTrivInv M hb (ballTrivMk M hb y hy w) hz = (y, w) := by
  have hy_eq : (ballIso M hb ⟨(utProj M (ballTrivMk M hb y hy w)).1, hz⟩).1 = y := by
    have hsub : (⟨(utProj M (ballTrivMk M hb y hy w)).1, hz⟩ : Metric.ball x.1 R) = (ballIso M hb).symm ⟨y, hy⟩ :=
      Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
  refine Prod.ext hy_eq ?_
  set z := ballTrivMk M hb y hy w
  have hmk := ballTrivMk_ballTrivInv M hb z hz
  have hmk' : ballTrivMk M hb y hy (ballTrivInv M hb z hz).2 = z := by
    have hcongr : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ Metric.ball 0 R) (h₂ : u₂ ∈ Metric.ball 0 R),
        u₁ = u₂ → ballTrivMk M hb u₁ h₁ (ballTrivInv M hb z hz).2 = ballTrivMk M hb u₂ h₂ (ballTrivInv M hb z hz).2 := by
      rintro u₁ _ h₁ h₂ rfl; rfl
    exact (hcongr y _ hy _ hy_eq.symm).trans hmk
  set p := ballPt M hb y hy
  set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
  have h1 := utChartEquiv_ballTrivMk M hb hy hc hsrc (ballTrivInv M hb z hz).2
  have h2 := utChartEquiv_ballTrivMk M hb hy hc hsrc w
  have hsub : (⟨ballTrivMk M hb y hy (ballTrivInv M hb z hz).2, hsrc⟩ : { u : UnitTangent M // (utProj M u).1 ∈ c.source }) =
      ⟨z, hsrc⟩ := Subtype.ext hmk'
  rw [hsub, h2] at h1
  apply Subtype.ext
  exact (orthToLinearIsometryEquiv (ballChartRot M hb y hy c hc hsrc)).injective (congrArg Subtype.val h1).symm

lemma projHarmonic_eq_self_of_mem {j : ℕ} {u : Lp ℂ 2 ν} (hu : u ∈ harmSubspace M j) :
    projHarmonic M j u = u := by
  unfold projHarmonic
  haveI : CompleteSpace (harmSubspace (ν := ν) M j) := (isClosed_harmSubspace M j).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hu

/-- Helper: at the center `x = c'.invFun y` of `hb := ballAtD`, `ballTrivInv M hb (utChartInv c' y w)`
    has velocity component `orthSphereMap Q₀⁻¹ w` where `Q₀ = ballChartRot M hb 0 c'`. -/
lemma ballTrivInv_snd_utChartInv_center {ε : ℝ} (hε : 0 < ε)
    {c' : FlatChart M.core.Carrier M.core.Sigma d} (hc' : c' ∈ M.charts)
    {y : EuclideanVec d} (hyt : y ∈ c'.target)
    {x : MReg M} (hx_val : x.1 = c'.invFun y) (hxD : x ∈ mollD M hne ε)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    let hb := ballAtD M hne hε hxD
    have h0 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
    have hpt0 : (ballPt M hb 0 h0).1 = x.1 := by
      change ((ballIso M hb).symm ⟨0, h0⟩).1 = x.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
    have hsrc0 : (ballPt M hb 0 h0).1 ∈ c'.source := by rw [hpt0, hx_val]; exact c'.invMapsTo hyt
    let Q₀ := ballChartRot M hb 0 h0 c' hc' hsrc0
    (ballTrivInv M hb (utChartInv M c' hc' y hyt w)
      (by
        have : (utProj M (utChartInv M c' hc' y hyt w)).1 = x.1 := hx_val.symm
        rw [this]; exact Metric.mem_ball_self (by positivity))).2 = orthSphereMap Q₀⁻¹ w := by
  intro hb h0 hpt0 hsrc0 Q₀
  set z := utChartInv M c' hc' y hyt w
  have hz_pt : (utProj M z).1 = x.1 := hx_val.symm
  have hz_in : (utProj M z).1 ∈ Metric.ball x.1 (4 * ε) := by rw [hz_pt]; exact Metric.mem_ball_self (by positivity)
  have hinv := ballTrivMk_ballTrivInv M hb z hz_in
  have hy0 : (ballIso M hb ⟨(utProj M z).1, hz_in⟩).1 = 0 := by
    have : (⟨(utProj M z).1, hz_in⟩ : Metric.ball x.1 (4 * ε)) = ⟨x.1, Metric.mem_ball_self (by positivity)⟩ :=
      Subtype.ext hz_pt
    rw [this, ballIso_center M hb]
  have hmk0 : ballTrivMk M hb 0 h0 (ballTrivInv M hb z hz_in).2 = z := by
    have hcongr : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : u₂ ∈ Metric.ball 0 (4 * ε)),
        u₁ = u₂ → ballTrivMk M hb u₁ h₁ (ballTrivInv M hb z hz_in).2 =
          ballTrivMk M hb u₂ h₂ (ballTrivInv M hb z hz_in).2 := by rintro u₁ _ h₁ h₂ rfl; rfl
    exact (hcongr 0 _ h0 _ hy0.symm).trans hinv
  have hsrc_z : (utProj M z).1 ∈ c'.source := c'.invMapsTo hyt
  have hv1 := utChartEquiv_ballTrivMk M hb h0 hc' hsrc0 (ballTrivInv M hb z hz_in).2
  have hsub : (⟨ballTrivMk M hb 0 h0 (ballTrivInv M hb z hz_in).2, hsrc0⟩ :
      { u : UnitTangent M // (utProj M u).1 ∈ c'.source }) = ⟨z, hsrc_z⟩ := Subtype.ext hmk0
  rw [hsub] at hv1
  have hv2 : (utChartEquiv M c' hc' ⟨z, hsrc_z⟩).2 = w :=
    congrArg Prod.snd (utChartFwd_utChartInv M c' hc' y hyt w)
  rw [hv2] at hv1
  apply Subtype.ext
  have hval := congrArg Subtype.val hv1
  change w.1 = orthApply Q₀ (ballTrivInv M hb z hz_in).2.1 at hval
  change (ballTrivInv M hb z hz_in).2.1 = orthApply Q₀⁻¹ w.1
  rw [hval, moll_orthApply_inv_apply]

include hne hν_chart in
/-- `mollifyOp ε` maps every generator `chartTensorLp` of degree `k` into `harmSubspace M k`! -/
private lemma mollifyOp_chartTensorLp_mem_harmSubspace {ε : ℝ} (hε : 0 < ε)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ c.target) {k : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ homogHarmonicPoly d k) :
    mollifyOp M hne hν_chart ε hε (chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p) ∈ harmSubspace M k := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set u : Lp ℂ 2 ν := chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p
  set u₀ := chartTensorFn M c hc φ p
  have hu₀_m : Measurable u₀ := (chartTensorFn_continuous M c hc hφ_cont hφ_supp hφ_sub p).measurable
  have hu₀_ae : (u : UnitTangent M → ℂ) =ᵐ[ν] u₀ :=
    MemLp.coeFn_toLp (chartTensorFn_memLp (ν := ν) M c hc hφ_cont hφ_supp hφ_sub p)
  have hSu_ae : (mollifyOp M hne hν_chart ε hε u : UnitTangent M → ℂ) =ᵐ[ν] rawMollify M hne hε u₀ :=
    (mollifyOp_coeFn M hne hν_chart hε u).trans
      (rawMollify_ae_congr M hne hν_chart hε (measurable_lpMeasRep M u) hu₀_m (memLp_lpMeasRep M u)
        ((Lp.memLp u).ae_eq hu₀_ae) ((lpMeasRep_ae_eq M u).symm.trans hu₀_ae))
  obtain ⟨Bφ, hBφ⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  obtain ⟨Bp, hBp_nn, hBp⟩ := exists_bound_evalPolyVec_sphere d p
  obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
  have hu₀_bdd : ∀ z : UnitTangent M, ‖u₀ z‖ ≤ max Bφ 0 * Bp := fun z => by
    unfold u₀ chartTensorFn; split_ifs with hz
    · rw [norm_mul]; exact mul_le_mul ((hBφ _).trans (le_max_left _ _)) (hBp _) (norm_nonneg _) (le_max_right _ _)
    · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) hBp_nn
  -- Show `projHarmonic M j (mollifyOp ε u) = 0` for all `j ≠ k`!
  have hproj_zero : ∀ j : ℕ, j ≠ k → projHarmonic M j (mollifyOp M hne hν_chart ε hε u) = 0 := by
    intro j hjk
    apply Lp.ext
    refine (ae_eq_of_chartPullbackFn_ae_eq M hne hν_chart (g := fun _ : UnitTangent M => (0 : ℂ)) fun c' hc' => ?_).trans (Lp.coeFn_zero ℂ 2 ν).symm
    set μc' := (volume.restrict c'.target).prod (sphereProbMeasure d)
    have hform := projHarmonic_chart_formula M hne hν_chart c' hc' j (mollifyOp M hne hν_chart ε hε u)
    have hpb_ae := chartPullbackFn_ae_eq M hne hν_chart c' hc' hSu_ae
    have hslice := Measure.ae_ae_of_ae_prod hpb_ae
    have hfst := Measure.quasiMeasurePreserving_fst (μ := volume.restrict c'.target) (ν := sphereProbMeasure d)
    filter_upwards [hform, hfst.ae hslice, hfst.ae (ae_restrict_mem c'.isOpen_target.measurableSet)] with q hq hq_sl hqt
    rw [hq, show chartPullbackFn M c' hc' (fun _ : UnitTangent M => (0 : ℂ)) q = 0 by simp [chartPullbackFn]]
    refine Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left ?_ _
    have hcongr_w : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
        conj (evalPolyVec (harmBasisPoly d j α) w.1) * chartPullbackFn M c' hc' (mollifyOp M hne hν_chart ε hε u) (q.1, w)) =ᵐ[sphereProbMeasure d]
        fun w => conj (evalPolyVec (harmBasisPoly d j α) w.1) * rawMollify M hne hε u₀ (utChartInv M c' hc' q.1 hqt w) := by
      filter_upwards [hq_sl] with w hw
      rw [hw]; unfold chartPullbackFn; rw [dite_eq_left hqt]
    rw [integral_congr_ae hcongr_w]
    let x : MReg M := ⟨c'.invFun q.1, Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hqt)⟩
    by_cases hxD : x ∈ mollD M hne ε
    · set hb := ballAtD M hne hε hxD
      have h0 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
      have hpt0 : (ballPt M hb 0 h0).1 = x.1 := by
        change ((ballIso M hb).symm ⟨0, h0⟩).1 = x.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
      have hsrc0 : (ballPt M hb 0 h0).1 ∈ c'.source := by rw [hpt0]; exact c'.invMapsTo hqt
      set Q₀ := ballChartRot M hb 0 h0 c' hc' hsrc0
      have hraw_w : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
          rawMollify M hne hε u₀ (utChartInv M c' hc' q.1 hqt w) =
            ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))
              else 0 := fun w => by
        have hproj_z : utProj M (utChartInv M c' hc' q.1 hqt w) = x := Subtype.ext rfl
        have hzD : utProj M (utChartInv M c' hc' q.1 hqt w) ∈ mollD M hne ε := hproj_z.symm ▸ hxD
        unfold rawMollify; rw [dite_eq_left hzD]
        have hw_snd := ballTrivInv_snd_utChartInv_center M hne hε hc' hqt rfl hxD w
        have hcongr_hb : ∀ (p₁ : MReg M) (hp : p₁ = x) (h₁ : p₁ ∈ mollD M hne ε)
            (h_in : (utProj M (utChartInv M c' hc' q.1 hqt w)).1 ∈ Metric.ball p₁.1 (4 * ε)),
            (fun ξ : EuclideanVec d => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
              ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M (ballAtD M hne hε h₁) ξ hξ
                (ballTrivInv M (ballAtD M hne hε h₁) (utChartInv M c' hc' q.1 hqt w) h_in).2) else 0) =
            (fun ξ : EuclideanVec d => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
              ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w)) else 0) := by
          rintro _ rfl _ _; funext ξ; split_ifs with hξ
          · exact congrArg (fun v => ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ v)) hw_snd
          · rfl
        have hcongr_int := congrArg (fun f : EuclideanVec d → ℂ => ∫ ξ, f ξ)
          (hcongr_hb (utProj M (utChartInv M c' hc' q.1 hqt w)) hproj_z hzD (Metric.mem_ball_self (by positivity)))
        dsimp only at hcongr_int ⊢
        rw [hcongr_int, ← integral_indicator Metric.isOpen_ball.measurableSet]
        exact integral_congr_ae (Eventually.of_forall fun ξ => by
          dsimp only; by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε)
          · rw [Set.indicator_of_mem hξ]
          · rw [Set.indicator_of_notMem hξ, dite_eq_right hξ])
      simp_rw [hraw_w]
      -- Swap `∫_w` and `∫_ξ` on the bounded measurable product `σ × volume|_B`!
      set μB4 := volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))
      obtain ⟨Bq, hBq_nn, hBq⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d j α)
      let uB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun p =>
        if hξ : p.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb p.1 hξ p.2) else 0
      have huB_m : Measurable uB := measurable_ballTrivPullback M hb hu₀_m
      have hjoint_m : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
          conj (evalPolyVec (harmBasisPoly d j α) p.1.1) *
            (((scaledBump d ε p.2 : ℝ) : ℂ) * uB (p.2, orthSphereMap Q₀⁻¹ p.1))) :=
        (Complex.continuous_conj.measurable.comp ((polyToSphereC _).continuous.measurable.comp measurable_fst)).mul
          ((Complex.continuous_ofReal.measurable.comp ((contDiff_scaledBump d ε).continuous.measurable.comp measurable_snd)).mul
            (huB_m.comp (measurable_snd.prodMk ((haar_continuous_orthSphereMap Q₀⁻¹).measurable.comp measurable_fst))))
      have hjoint_int : Integrable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
          conj (evalPolyVec (harmBasisPoly d j α) p.1.1) *
            (((scaledBump d ε p.2 : ℝ) : ℂ) * uB (p.2, orthSphereMap Q₀⁻¹ p.1))) ((sphereProbMeasure d).prod μB4) := by
        have hdom_c : Integrable (fun _ : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
            Bq * (max Bρ 0 * (max Bφ 0 * Bp))) ((sphereProbMeasure d).prod μB4) := integrable_const _
        refine hdom_c.mono' hjoint_m.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
        have huB_le : ‖uB (p.2, orthSphereMap Q₀⁻¹ p.1)‖ ≤ max Bφ 0 * Bp := by
          dsimp only [uB]; split_ifs with hξ
          · exact hu₀_bdd _
          · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) hBp_nn
        exact mul_le_mul (hBq p.1)
          (mul_le_mul ((hBρ p.2).trans (le_max_left _ _)) huB_le (norm_nonneg _) (le_max_right _ _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBq_nn
      have hswap : ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) w.1) *
              (∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))
                else 0) ∂(sphereProbMeasure d) =
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
            ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                (((scaledBump d ε ξ : ℝ) : ℂ) * uB (ξ, orthSphereMap Q₀⁻¹ w)) ∂(sphereProbMeasure d) := by
        have h1 : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec (harmBasisPoly d j α) w.1) *
              (∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ((scaledBump d ε ξ : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))
                else 0)) =
            fun w => ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                (((scaledBump d ε ξ : ℝ) : ℂ) * uB (ξ, orthSphereMap Q₀⁻¹ w)) := funext fun w => by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only [uB]; split_ifs <;> simp
        rw [h1, ← integral_prod _ hjoint_int, integral_prod_symm _ hjoint_int]
      rw [hswap]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [Pi.zero_apply]
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
      · by_cases hsrc : (ballPt M hb ξ hξ).1 ∈ c.source
        · set Q_ξ := ballChartRot M hb ξ hξ c hc hsrc
          have hu_val : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                (((scaledBump d ε ξ : ℝ) : ℂ) * uB (ξ, orthSphereMap Q₀⁻¹ w)) =
              (((scaledBump d ε ξ : ℝ) : ℂ) * φ (c.toFun (ballPt M hb ξ hξ).1)) *
                (conj (evalPolyVec (harmBasisPoly d j α) w.1) * evalPolyVec p (orthApply (Q_ξ * Q₀⁻¹) w.1)) := fun w => by
            dsimp only [uB]; rw [dite_eq_left hξ]
            dsimp only [u₀]; unfold chartTensorFn
            have hsrc' : (utProj M (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))).1 ∈ c.source := hsrc
            rw [dite_eq_left hsrc']
            have hv := utChartEquiv_ballTrivMk M hb hξ hc hsrc (orthSphereMap Q₀⁻¹ w)
            rw [hv]
            have hrot : (orthSphereMap Q_ξ (orthSphereMap Q₀⁻¹ w)).1 = orthApply (Q_ξ * Q₀⁻¹) w.1 := rfl
            have hpt_eq : (utProj M (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))).1 = (ballPt M hb ξ hξ).1 := rfl
            rw [hrot, hpt_eq]; ring
          simp_rw [hu_val, integral_const_mul]
          rw [integral_sphere_conj_homogHarmonic_orth_eq_zero hd hjk hp (harmBasisPoly_mem d j α) (Q_ξ * Q₀⁻¹), mul_zero]
        · refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
          dsimp only [Pi.zero_apply, uB]; rw [dite_eq_left hξ]; dsimp only [u₀]; unfold chartTensorFn
          have hsrc' : (utProj M (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))).1 ∉ c.source := hsrc
          rw [dite_eq_right hsrc']; simp
      · refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
        dsimp only [Pi.zero_apply, uB]; rw [dite_eq_right hξ]; simp
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
      dsimp only [Pi.zero_apply]
      have hnotD : utProj M (utChartInv M c' hc' q.1 hqt w) ∉ mollD M hne ε := hxD
      unfold rawMollify; rw [dite_eq_right hnotD, mul_zero]
  -- From `projHarmonic_parseval`, `mollifyOp ε u = projHarmonic M k (mollifyOp ε u) ∈ harmSubspace M k`!
  have hpar := projHarmonic_parseval M hne hν_chart (mollifyOp M hne hν_chart ε hε u)
  have heq_k : mollifyOp M hne hν_chart ε hε u = projHarmonic M k (mollifyOp M hne hν_chart ε hε u) := by
    have hsum : HasSum (fun j => projHarmonic M j (mollifyOp M hne hν_chart ε hε u))
        (projHarmonic M k (mollifyOp M hne hν_chart ε hε u)) :=
      hasSum_single k (fun j hj => hproj_zero j hj)
    exact hpar.2.2.unique hsum
  rw [heq_k]; exact projHarmonic_mem M k _

include hne hν_chart in
/-- **`mollifyOp ε` commutes with `projHarmonic M j` for all `u : Lp ℂ 2 ν` and `j : ℕ`!** -/
theorem projHarmonic_mollifyOp_comm {ε : ℝ} (hε : 0 < ε) (j : ℕ) (u : Lp ℂ 2 ν) :
    projHarmonic M j (mollifyOp M hne hν_chart ε hε u) =
      mollifyOp M hne hν_chart ε hε (projHarmonic M j u) := by
  -- Step 1: `mollifyOp ε` maps `harmSubspace M k` into `harmSubspace M k` for every `k`!
  have hpres : ∀ k : ℕ, ∀ w ∈ harmSubspace M k,
      mollifyOp M hne hν_chart ε hε w ∈ harmSubspace M k := by
    intro k
    have hspan : (chartHarmSpan (ν := ν) M k : Set (Lp ℂ 2 ν)) ⊆
        (mollifyOp M hne hν_chart ε hε) ⁻¹' (harmSubspace (ν := ν) M k : Set (Lp ℂ 2 ν)) := by
      change chartHarmSpan (ν := ν) M k ≤ (harmSubspace M k).comap (mollifyOp M hne hν_chart ε hε).toLinearMap
      unfold chartHarmSpan; rw [Submodule.span_le]
      rintro _ ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, hp, rfl⟩
      exact mollifyOp_chartTensorLp_mem_harmSubspace M hne hν_chart hε c hc hφ_cd.continuous hφ_supp hφ_sub hp
    have hclosed : IsClosed ((mollifyOp M hne hν_chart ε hε) ⁻¹' (harmSubspace (ν := ν) M k : Set (Lp ℂ 2 ν))) :=
      (isClosed_harmSubspace M k).preimage (mollifyOp M hne hν_chart ε hε).continuous
    exact closure_minimal hspan hclosed
  -- Step 2: Both CLMs agree on `harmSubspace M k` for every `k`!
  have hker : ∀ k : ℕ, ∀ w ∈ harmSubspace M k,
      projHarmonic M j (mollifyOp M hne hν_chart ε hε w) =
        mollifyOp M hne hν_chart ε hε (projHarmonic M j w) := by
    intro k w hw
    by_cases hjk : j = k
    · subst hjk
      have h1 : projHarmonic M j w = w := projHarmonic_eq_self_of_mem M hw
      have h2 : projHarmonic M j (mollifyOp M hne hν_chart ε hε w) = mollifyOp M hne hν_chart ε hε w :=
        projHarmonic_eq_self_of_mem M (hpres j w hw)
      rw [h1, h2]
    · have h1 : projHarmonic M j w = 0 := by
        refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
        have hself : ⟪projHarmonic M j w, projHarmonic M j w⟫_ℂ = ⟪projHarmonic M j w, w⟫_ℂ := by
          calc ⟪projHarmonic M j w, projHarmonic M j w⟫_ℂ
              = ⟪projHarmonic M j (projHarmonic M j w), w⟫_ℂ := (projHarmonic_self_adjoint M j _ _).symm
            _ = ⟪projHarmonic M j w, w⟫_ℂ := by rw [projHarmonic_idempotent]
        rw [hself]; exact harmSubspace_orthogonal M hne hν_chart hjk (projHarmonic_mem M j w) hw
      have h2 : projHarmonic M j (mollifyOp M hne hν_chart ε hε w) = 0 := by
        refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
        have hself : ⟪projHarmonic M j (mollifyOp M hne hν_chart ε hε w),
            projHarmonic M j (mollifyOp M hne hν_chart ε hε w)⟫_ℂ =
            ⟪projHarmonic M j (mollifyOp M hne hν_chart ε hε w), mollifyOp M hne hν_chart ε hε w⟫_ℂ := by
          calc _ = ⟪projHarmonic M j (projHarmonic M j (mollifyOp M hne hν_chart ε hε w)),
                    mollifyOp M hne hν_chart ε hε w⟫_ℂ := (projHarmonic_self_adjoint M j _ _).symm
            _ = _ := by rw [projHarmonic_idempotent]
        rw [hself]; exact harmSubspace_orthogonal M hne hν_chart hjk (projHarmonic_mem M j _) (hpres k w hw)
      rw [h1, h2, map_zero]
  -- Step 3: Extend to all `u` via `projHarmonic_parseval`!
  have hpar := projHarmonic_parseval M hne hν_chart u
  have hL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      projHarmonic M j (mollifyOp M hne hν_chart ε hε (projHarmonic M k u)))
      atTop (𝓝 (projHarmonic M j (mollifyOp M hne hν_chart ε hε u))) := by
    have h1 := (((projHarmonic M j).comp (mollifyOp M hne hν_chart ε hε)).continuous.tendsto u).comp
      hpar.2.2.tendsto_sum_nat
    refine h1.congr fun N => by simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sum]
  have hR : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      mollifyOp M hne hν_chart ε hε (projHarmonic M j (projHarmonic M k u)))
      atTop (𝓝 (mollifyOp M hne hν_chart ε hε (projHarmonic M j u))) := by
    have h1 := (((mollifyOp M hne hν_chart ε hε).comp (projHarmonic M j)).continuous.tendsto u).comp
      hpar.2.2.tendsto_sum_nat
    refine h1.congr fun N => by simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine tendsto_nhds_unique (hL.congr fun N => Finset.sum_congr rfl fun k _ => hker k _ (projHarmonic_mem M k u)) hR

include hne hν_chart in
/-- **`mollifyVecOp ε` commutes with `projHarmonicVec M j` for all `G` and `j`!** -/
theorem projHarmonicVec_mollifyVecOp_comm {ε : ℝ} (hε : 0 < ε) (j : ℕ)
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    projHarmonicVec M j (mollifyVecOp M hne hν_chart ε hε G) =
      mollifyVecOp M hne hν_chart ε hε (projHarmonicVec M j G) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  -- The vector harmonic subspace is defined coordinatewise.
  let hVecSub : ℕ → Submodule ℂ (Lp (EuclideanSpace ℂ (Fin d)) 2 ν) := fun k =>
    ⨅ a : Fin d, (harmSubspace M k).comap (vecCoordLp M a).toLinearMap
  have hVecClosed : ∀ k, IsClosed (hVecSub k : Set (Lp (EuclideanSpace ℂ (Fin d)) 2 ν)) := fun k => by
    have heq : (hVecSub k : Set (Lp (EuclideanSpace ℂ (Fin d)) 2 ν)) =
        ⋂ a : Fin d, (vecCoordLp M a) ⁻¹' (harmSubspace (ν := ν) M k : Set (Lp ℂ 2 ν)) := by
      ext V; simp [hVecSub]
    rw [heq]
    exact isClosed_iInter fun a => (isClosed_harmSubspace M k).preimage (vecCoordLp M a).continuous
  -- Helper: embed `u : Lp ℂ 2 ν` in coordinate `a₀ : Fin d`!
  have hcoord_embed : ∀ (a₀ : Fin d) (u : Lp ℂ 2 ν), MemLp (fun z => (u z) • (WithLp.toLp 2 (Pi.single a₀ (1 : ℂ)) : EuclideanSpace ℂ (Fin d))) 2 ν := fun a₀ u => by
    set e₀ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (Pi.single a₀ (1 : ℂ))
    exact ((Lp.memLp u).const_smul ‖e₀‖).of_le
      ((Lp.aestronglyMeasurable u).smul aestronglyMeasurable_const)
      (Eventually.of_forall fun z => by rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm])
  -- Check that `mollifyVecOp ε` maps `hVecSub k` into `hVecSub k`!
  -- First on generators `u • e_{a₀}` where `u = chartTensorLp c hc φ p`, `p ∈ homogHarmonicPoly d k`!
  have hpres_gen : ∀ (k : ℕ) (a₀ : Fin d) (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      {φ : EuclideanVec d → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
      {p : MvPolynomial (Fin d) ℂ} (hp : p ∈ homogHarmonicPoly d k),
      mollifyVecOp M hne hν_chart ε hε
        ((hcoord_embed a₀ (chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p)).toLp _) ∈ hVecSub k := by
    intro k a₀ c hc φ hφ_cont hφ_supp hφ_sub p hp
    set u : Lp ℂ 2 ν := chartTensorLp M c hc hφ_cont hφ_supp hφ_sub p
    set u₀ := chartTensorFn M c hc φ p
    set e₀ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (Pi.single a₀ (1 : ℂ))
    set G_gen : Lp (EuclideanSpace ℂ (Fin d)) 2 ν := (hcoord_embed a₀ u).toLp _
    let G₀ : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z => u₀ z • e₀
    have hu₀_m : Measurable u₀ := (chartTensorFn_continuous M c hc hφ_cont hφ_supp hφ_sub p).measurable
    have hG₀_m : Measurable G₀ := hu₀_m.smul measurable_const
    have hG₀_ae : (G_gen : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] G₀ := by
      filter_upwards [MemLp.coeFn_toLp (hcoord_embed a₀ u),
        MemLp.coeFn_toLp (chartTensorFn_memLp (ν := ν) M c hc hφ_cont hφ_supp hφ_sub p)] with z h1 h2
      dsimp only [G₀]; rw [h1]; exact congrArg (· • e₀) h2
    have hSG_ae : (mollifyVecOp M hne hν_chart ε hε G_gen : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
        rawMollifyVec M hne hε G₀ :=
      (mollifyVecOp_coeFn M hne hν_chart hε G_gen).trans
        (rawMollifyVec_ae_congr M hne hν_chart hε (measurable_lpMeasRepVec M G_gen) hG₀_m
          (memLp_lpMeasRepVec M G_gen) ((Lp.memLp G_gen).ae_eq hG₀_ae)
          ((lpMeasRepVec_ae_eq M G_gen).symm.trans hG₀_ae))
    obtain ⟨Bφ, hBφ⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    obtain ⟨Bp, hBp_nn, hBp⟩ := exists_bound_evalPolyVec_sphere d p
    obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
    have hu₀_bdd : ∀ z : UnitTangent M, ‖u₀ z‖ ≤ max Bφ 0 * Bp := fun z => by
      unfold u₀ chartTensorFn; split_ifs with hz
      · rw [norm_mul]; exact mul_le_mul ((hBφ _).trans (le_max_left _ _)) (hBp _) (norm_nonneg _) (le_max_right _ _)
      · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) hBp_nn
    rw [Submodule.mem_iInf]
    intro b
    change vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen) ∈ harmSubspace M k
    -- Show `projHarmonic M m (vecCoordLp b (mollifyVecOp ε G_gen)) = 0` for all `m ≠ k`!
    have hzero : ∀ m : ℕ, m ≠ k → projHarmonic M m (vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen)) = 0 := by
      intro m hmk
      apply Lp.ext
      refine (ae_eq_of_chartPullbackFn_ae_eq M hne hν_chart (g := fun _ : UnitTangent M => (0 : ℂ)) fun c' hc' => ?_).trans (Lp.coeFn_zero ℂ 2 ν).symm
      have hcoord_ae : (vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen) : UnitTangent M → ℂ) =ᵐ[ν]
          fun z => (rawMollifyVec M hne hε G₀ z).ofLp b := by
        filter_upwards [vecCoordLp_coeFn M b (mollifyVecOp M hne hν_chart ε hε G_gen), hSG_ae] with z h1 h2
        rw [h1, h2]
      have hform := projHarmonic_chart_formula M hne hν_chart c' hc' m
        (vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen))
      have hpb_ae := chartPullbackFn_ae_eq M hne hν_chart c' hc' hcoord_ae
      have hslice := Measure.ae_ae_of_ae_prod hpb_ae
      have hfst := Measure.quasiMeasurePreserving_fst (μ := volume.restrict c'.target) (ν := sphereProbMeasure d)
      filter_upwards [hform, hfst.ae hslice, hfst.ae (ae_restrict_mem c'.isOpen_target.measurableSet)] with q hq hq_sl hqt
      rw [hq, show chartPullbackFn M c' hc' (fun _ : UnitTangent M => (0 : ℂ)) q = 0 by simp [chartPullbackFn]]
      refine Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left ?_ _
      have hcongr_w : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          conj (evalPolyVec (harmBasisPoly d m α) w.1) *
            chartPullbackFn M c' hc' (vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen)) (q.1, w)) =ᵐ[sphereProbMeasure d]
          fun w => conj (evalPolyVec (harmBasisPoly d m α) w.1) *
            (rawMollifyVec M hne hε G₀ (utChartInv M c' hc' q.1 hqt w)).ofLp b := by
        filter_upwards [hq_sl] with w hw
        rw [hw]; unfold chartPullbackFn; rw [dite_eq_left hqt]
      rw [integral_congr_ae hcongr_w]
      let x : MReg M := ⟨c'.invFun q.1, Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hqt)⟩
      by_cases hxD : x ∈ mollD M hne ε
      · set hb := ballAtD M hne hε hxD
        have h0 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
        have hpt0 : (ballPt M hb 0 h0).1 = x.1 := by
          change ((ballIso M hb).symm ⟨0, h0⟩).1 = x.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
        have hsrc0 : (ballPt M hb 0 h0).1 ∈ c'.source := by rw [hpt0]; exact c'.invMapsTo hqt
        set Q₀ := ballChartRot M hb 0 h0 c' hc' hsrc0
        set Q_f0 := ballChartRot M hb 0 h0 (frameChart M x) (frameChart_mem M x) (hpt0.symm ▸ mem_frameChart_source M x)
        -- For every `w`, express `(rawMollifyVec G₀ (utChartInv c' q.1 w)).ofLp b` as `∫ ξ in B(0, 4ε), ...`!
        have hraw_w : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
            (rawMollifyVec M hne hε G₀ (utChartInv M c' hc' q.1 hqt w)).ofLp b =
              ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                ((scaledBump d ε ξ : ℝ) : ℂ) *
                  (orthApplyC Q_f0 (ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b := fun w => by
          have hproj_z : utProj M (utChartInv M c' hc' q.1 hqt w) = x := Subtype.ext rfl
          have hzD : utProj M (utChartInv M c' hc' q.1 hqt w) ∈ mollD M hne ε := hproj_z.symm ▸ hxD
          unfold rawMollifyVec; rw [dite_eq_left hzD]
          have hw_snd := ballTrivInv_snd_utChartInv_center M hne hε hc' hqt rfl hxD w
          have hcongr_hb : ∀ (p₁ : MReg M) (hp : p₁ = x) (h₁ : p₁ ∈ mollD M hne ε)
              (h_in : (utProj M (utChartInv M c' hc' q.1 hqt w)).1 ∈ Metric.ball p₁.1 (4 * ε))
              (hpt1 : (ballPt M (ballAtD M hne hε h₁) 0 h0).1 = p₁.1),
              (orthApplyC (ballChartRot M (ballAtD M hne hε h₁) 0 h0 (frameChart M p₁) (frameChart_mem M p₁)
                (hpt1.symm ▸ mem_frameChart_source M p₁))
                (∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) •
                  ballVecPullback M (ballAtD M hne hε h₁) G₀ (ξ,
                    (ballTrivInv M (ballAtD M hne hε h₁) (utChartInv M c' hc' q.1 hqt w) h_in).2))).ofLp b =
              (orthApplyC Q_f0 (∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) •
                ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b := by
            rintro _ rfl _ _ _
            exact congrArg (fun v => (orthApplyC Q_f0 (∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) •
              ballVecPullback M hb G₀ (ξ, v))).ofLp b) hw_snd
          have hpt_z0 : (ballPt M (ballAtD M hne hε hzD) 0 h0).1 = (utProj M (utChartInv M c' hc' q.1 hqt w)).1 := by
            change ((ballIso M (ballAtD M hne hε hzD)).symm ⟨0, h0⟩).1 = _
            rw [← ballIso_center M (ballAtD M hne hε hzD), Equiv.symm_apply_apply]
          have hgoal_congr := hcongr_hb (utProj M (utChartInv M c' hc' q.1 hqt w)) hproj_z hzD
            (Metric.mem_ball_self (by positivity)) hpt_z0
          dsimp only; rw [hgoal_congr]
          -- Pull the bounded linear map `(proj b) ∘ (orthApplyC Q_f0)` inside `∫ ξ`!
          have hint_ξ : Integrable (fun ξ : EuclideanVec d =>
              ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w)) volume := by
            have hm_ξ : Measurable (fun ξ : EuclideanVec d =>
                ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w)) :=
              (Complex.continuous_ofReal.measurable.comp (contDiff_scaledBump d ε).continuous.measurable).smul
                (measurable_ballVecPullback_slice M hb hG₀_m (orthSphereMap Q₀⁻¹ w))
            have hdom_int : Integrable ((Metric.ball (0 : EuclideanVec d) (4 * ε)).indicator
                (fun _ : EuclideanVec d => max Bρ 0 * (max Bφ 0 * Bp * ‖e₀‖))) volume :=
              (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
                (integrableOn_const (hs := measure_ball_lt_top.ne))
            refine hdom_int.mono' hm_ξ.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
            by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
            · rw [Set.indicator_of_mem hξ, norm_smul, Complex.norm_real]
              have hbv : ‖ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w)‖ ≤ max Bφ 0 * Bp * ‖e₀‖ := by
                rw [norm_ballVecPullback, dite_eq_left hξ]
                dsimp only [G₀]; rw [norm_smul]
                exact mul_le_mul_of_nonneg_right (hu₀_bdd _) (norm_nonneg _)
              exact mul_le_mul ((hBρ ξ).trans (le_max_left _ _)) hbv (norm_nonneg _) (le_max_right _ _)
            · rw [Set.indicator_of_notMem hξ, norm_smul]
              unfold ballVecPullback; rw [dite_eq_right hξ]; simp
          let L : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
            (EuclideanSpace.proj (𝕜 := ℂ) b).comp (orthApplyC Q_f0).toContinuousLinearMap
          change L (∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) •
              ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w)) = _
          rw [← L.integral_comp_comm hint_ξ, ← integral_indicator Metric.isOpen_ball.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only [L, ContinuousLinearMap.comp_apply]
          by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
          · rw [Set.indicator_of_mem hξ, map_smul]; rfl
          · rw [Set.indicator_of_notMem hξ]; unfold ballVecPullback; rw [dite_eq_right hξ, smul_zero, map_zero]; rfl
        simp_rw [hraw_w]
        -- Swap `∫_w` and `∫_ξ`!
        set μB4 := volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))
        obtain ⟨Bq, hBq_nn, hBq⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d m α)
        have hjoint_m : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
            conj (evalPolyVec (harmBasisPoly d m α) p.1.1) *
              (((scaledBump d ε p.2 : ℝ) : ℂ) *
                (orthApplyC Q_f0 (ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1))).ofLp b)) := by
          have h1 := measurable_ballVecPullback M hb hG₀_m
          have h2 : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
              (orthApplyC Q_f0 (ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1))).ofLp b) :=
            ((EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp (orthApplyC Q_f0).continuous).measurable.comp
              (h1.comp (measurable_snd.prodMk ((haar_continuous_orthSphereMap Q₀⁻¹).measurable.comp measurable_fst)))
          exact (Complex.continuous_conj.measurable.comp ((polyToSphereC _).continuous.measurable.comp measurable_fst)).mul
            ((Complex.continuous_ofReal.measurable.comp ((contDiff_scaledBump d ε).continuous.measurable.comp measurable_snd)).mul h2)
        have hjoint_int : Integrable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
            conj (evalPolyVec (harmBasisPoly d m α) p.1.1) *
              (((scaledBump d ε p.2 : ℝ) : ℂ) *
                (orthApplyC Q_f0 (ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1))).ofLp b))
            ((sphereProbMeasure d).prod μB4) := by
          refine (integrable_const (Bq * (max Bρ 0 * (max Bφ 0 * Bp * ‖e₀‖)))).mono' hjoint_m.aestronglyMeasurable
            (Eventually.of_forall fun p => ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
          have hbv : ‖(orthApplyC Q_f0 (ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1))).ofLp b‖ ≤
              max Bφ 0 * Bp * ‖e₀‖ := by
            calc ‖(orthApplyC Q_f0 (ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1))).ofLp b‖
                ≤ ‖orthApplyC Q_f0 (ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1))‖ := PiLp.norm_apply_le _ b
              _ = ‖ballVecPullback M hb G₀ (p.2, orthSphereMap Q₀⁻¹ p.1)‖ := (orthApplyC Q_f0).norm_map _
              _ ≤ max Bφ 0 * Bp * ‖e₀‖ := by
                  rw [norm_ballVecPullback]; split_ifs with hξ
                  · dsimp only [G₀]; rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hu₀_bdd _) (norm_nonneg _)
                  · positivity
          exact mul_le_mul (hBq p.1)
            (mul_le_mul ((hBρ p.2).trans (le_max_left _ _)) hbv (norm_nonneg _) (le_max_right _ _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBq_nn
        have hswap : ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d m α) w.1) *
                (∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  ((scaledBump d ε ξ : ℝ) : ℂ) *
                    (orthApplyC Q_f0 (ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b) ∂(sphereProbMeasure d) =
            ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d m α) w.1) *
                  (((scaledBump d ε ξ : ℝ) : ℂ) *
                    (orthApplyC Q_f0 (ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b) ∂(sphereProbMeasure d) := by
          have h1 : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              conj (evalPolyVec (harmBasisPoly d m α) w.1) *
                (∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  ((scaledBump d ε ξ : ℝ) : ℂ) *
                    (orthApplyC Q_f0 (ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b)) =
              fun w => ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                conj (evalPolyVec (harmBasisPoly d m α) w.1) *
                  (((scaledBump d ε ξ : ℝ) : ℂ) *
                    (orthApplyC Q_f0 (ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b) :=
            funext fun w => (integral_const_mul _ _).symm
          rw [h1, ← integral_prod _ hjoint_int, integral_prod_symm _ hjoint_int]
        rw [hswap]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only [Pi.zero_apply]
        by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
        · by_cases hsrc : (ballPt M hb ξ hξ).1 ∈ c.source
          · set Q_ξ := ballChartRot M hb ξ hξ c hc hsrc
            set Q_fξ := ballChartRot M hb ξ hξ (frameChart M (ballPt M hb ξ hξ)) (frameChart_mem M (ballPt M hb ξ hξ))
              (mem_frameChart_source M (ballPt M hb ξ hξ))
            have hval : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d m α) w.1) *
                  (((scaledBump d ε ξ : ℝ) : ℂ) *
                    (orthApplyC Q_f0 (ballVecPullback M hb G₀ (ξ, orthSphereMap Q₀⁻¹ w))).ofLp b) =
                (((scaledBump d ε ξ : ℝ) : ℂ) * φ (c.toFun (ballPt M hb ξ hξ).1) *
                    (orthApplyC Q_f0 (orthApplyC Q_fξ⁻¹ e₀)).ofLp b) *
                  (conj (evalPolyVec (harmBasisPoly d m α) w.1) * evalPolyVec p (orthApply (Q_ξ * Q₀⁻¹) w.1)) := fun w => by
              unfold ballVecPullback; rw [dite_eq_left hξ]
              dsimp only [G₀]; rw [map_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
              dsimp only [u₀]; unfold chartTensorFn
              have hsrc' : (utProj M (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))).1 ∈ c.source := hsrc
              rw [dite_eq_left hsrc']
              have hv := utChartEquiv_ballTrivMk M hb hξ hc hsrc (orthSphereMap Q₀⁻¹ w)
              have hpt_eq : (utProj M (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))).1 = (ballPt M hb ξ hξ).1 := rfl
              rw [hv, hpt_eq, haar_orthApply_mul]
              dsimp only [Q_fξ, Q_ξ, orthSphereMap]
              ring
            simp_rw [hval, integral_const_mul]
            rw [integral_sphere_conj_homogHarmonic_orth_eq_zero hd hmk hp (harmBasisPoly_mem d m α) (Q_ξ * Q₀⁻¹), mul_zero]
          · refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
            dsimp only [Pi.zero_apply]; unfold ballVecPullback; rw [dite_eq_left hξ]
            dsimp only [G₀, u₀]; unfold chartTensorFn
            have hsrc' : (utProj M (ballTrivMk M hb ξ hξ (orthSphereMap Q₀⁻¹ w))).1 ∉ c.source := hsrc
            rw [dite_eq_right hsrc', zero_smul, map_zero, map_zero]; simp
        · refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
          dsimp only [Pi.zero_apply]; unfold ballVecPullback; rw [dite_eq_right hξ, map_zero]; simp
      · refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
        dsimp only [Pi.zero_apply]
        have hnotD : utProj M (utChartInv M c' hc' q.1 hqt w) ∉ mollD M hne ε := hxD
        unfold rawMollifyVec; rw [dite_eq_right hnotD]; simp
    have hpar := projHarmonic_parseval M hne hν_chart (vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen))
    have heq_k : vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen) =
        projHarmonic M k (vecCoordLp M b (mollifyVecOp M hne hν_chart ε hε G_gen)) :=
      hpar.2.2.unique (hasSum_single k (fun m hm => hzero m hm))
    rw [heq_k]; exact projHarmonic_mem M k _
  -- Extend `mollifyVecOp ε` preserving `hVecSub k` to ALL `W ∈ hVecSub k`!
  have hpres : ∀ k : ℕ, ∀ W ∈ hVecSub k, mollifyVecOp M hne hν_chart ε hε W ∈ hVecSub k := by
    intro k W hW
    -- Write `W = ∑ a : Fin d, (vecCoordLp a W) • e_a`!
    have hW_sum : W = ∑ a : Fin d, (hcoord_embed a (vecCoordLp M a W)).toLp _ := by
      apply Lp.ext
      have hsum_ae : ∀ s : Finset (Fin d),
          ((∑ a ∈ s, (hcoord_embed a (vecCoordLp M a W)).toLp _ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
          fun z => ∑ a ∈ s, ((hcoord_embed a (vecCoordLp M a W)).toLp _ : UnitTangent M → EuclideanSpace ℂ (Fin d)) z := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          have h0 := Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 ν
          filter_upwards [h0] with z hz; simpa using hz
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((hcoord_embed a (vecCoordLp M a W)).toLp _) _, ih] with z h1 h2
          rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
      have hall := ae_all_iff.mpr fun a : Fin d =>
        (MemLp.coeFn_toLp (hcoord_embed a (vecCoordLp M a W))).trans
          (by filter_upwards [vecCoordLp_coeFn M a W] with z hz; rw [hz])
      filter_upwards [hsum_ae Finset.univ, hall] with z hz1 hz2
      rw [hz1]; ext i
      have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℂ) i) (fun a : Fin d => ((hcoord_embed a (vecCoordLp M a W)).toLp _ : UnitTangent M → EuclideanSpace ℂ (Fin d)) z) Finset.univ
      change (W z).ofLp i = (EuclideanSpace.proj (𝕜 := ℂ) i) (∑ a : Fin d, _)
      rw [hproj]
      have hrew : ∀ a : Fin d, (EuclideanSpace.proj (𝕜 := ℂ) i) (((hcoord_embed a (vecCoordLp M a W)).toLp _ : UnitTangent M → EuclideanSpace ℂ (Fin d)) z) =
          (W z).ofLp a * Pi.single (M := fun _ : Fin d => ℂ) a (1 : ℂ) i := fun a => by
        rw [hz2 a]; rfl
      simp_rw [hrew]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Pi.single_eq_of_ne (Ne.symm hbi)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hW_sum, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    have ha_mem : vecCoordLp M a W ∈ harmSubspace M k := (Submodule.mem_iInf _).mp hW a
    -- Define CLM `emb a : Lp ℂ 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν`, `u ↦ u • e_a`!
    let emb : Lp ℂ 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
      LinearMap.mkContinuous
        { toFun := fun u => (hcoord_embed a u).toLp _
          map_add' := fun u₁ u₂ => by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (hcoord_embed a (u₁ + u₂)), MemLp.coeFn_toLp (hcoord_embed a u₁),
              MemLp.coeFn_toLp (hcoord_embed a u₂), Lp.coeFn_add u₁ u₂,
              Lp.coeFn_add ((hcoord_embed a u₁).toLp _) ((hcoord_embed a u₂).toLp _)] with z h1 h2 h3 h4 h5
            rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, add_smul]
          map_smul' := fun α u => by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (hcoord_embed a (α • u)), MemLp.coeFn_toLp (hcoord_embed a u),
              Lp.coeFn_smul α u, Lp.coeFn_smul α ((hcoord_embed a u).toLp _)] with z h1 h2 h3 h4
            simp only [RingHom.id_apply]; rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, h2, mul_smul] }
        ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖
        (fun u => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          set e₀ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (Pi.single a (1 : ℂ))
          rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hcoord_embed a u))]
          have heLp : eLpNorm (fun z => (u z) • e₀) 2 ν ≤ ENNReal.ofReal ‖e₀‖ * eLpNorm u 2 ν := by
            calc eLpNorm (fun z => (u z) • e₀) 2 ν
                ≤ eLpNorm (‖e₀‖ • (u : UnitTangent M → ℂ)) 2 ν :=
                  eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).smul aestronglyMeasurable_const)
                    (Eventually.of_forall fun z => by rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm])
              _ = ENNReal.ofReal ‖e₀‖ * eLpNorm u 2 ν := by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
          have hne_top : ENNReal.ofReal ‖e₀‖ * eLpNorm u 2 ν ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
          have htr := ENNReal.toReal_mono hne_top heLp
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at htr)
    have hspan : (chartHarmSpan (ν := ν) M k : Set (Lp ℂ 2 ν)) ⊆
        ((mollifyVecOp M hne hν_chart ε hε).comp emb) ⁻¹' (hVecSub k : Set (Lp (EuclideanSpace ℂ (Fin d)) 2 ν)) := by
      change chartHarmSpan (ν := ν) M k ≤ (hVecSub k).comap ((mollifyVecOp M hne hν_chart ε hε).comp emb).toLinearMap
      unfold chartHarmSpan; rw [Submodule.span_le]
      rintro _ ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, hp, rfl⟩
      exact hpres_gen k a c hc hφ_cd.continuous hφ_supp hφ_sub hp
    exact closure_minimal hspan ((hVecClosed k).preimage ((mollifyVecOp M hne hν_chart ε hε).comp emb).continuous) ha_mem
  -- Now finish via `projHarmonicVec_parseval`!
  have hker : ∀ k : ℕ, ∀ W ∈ hVecSub k,
      projHarmonicVec M j (mollifyVecOp M hne hν_chart ε hε W) =
        mollifyVecOp M hne hν_chart ε hε (projHarmonicVec M j W) := by
    intro k W hW
    by_cases hjk : j = k
    · subst hjk
      have h1 : projHarmonicVec M j W = W := by
        apply Lp.ext
        have hall : ∀ a : Fin d, projHarmonic M j (vecCoordLp M a W) = vecCoordLp M a W := fun a =>
          projHarmonic_eq_self_of_mem M ((Submodule.mem_iInf _).mp hW a)
        filter_upwards [projHarmonicVec_coeFn M j W,
          ae_all_iff.mpr fun a => (hall a).symm ▸ vecCoordLp_coeFn M a W] with z hz1 hz2
        rw [hz1]; ext a; exact hz2 a
      have h2 : projHarmonicVec M j (mollifyVecOp M hne hν_chart ε hε W) = mollifyVecOp M hne hν_chart ε hε W := by
        have hSW := hpres j W hW
        apply Lp.ext
        have hall : ∀ a : Fin d, projHarmonic M j (vecCoordLp M a (mollifyVecOp M hne hν_chart ε hε W)) =
            vecCoordLp M a (mollifyVecOp M hne hν_chart ε hε W) := fun a =>
          projHarmonic_eq_self_of_mem M ((Submodule.mem_iInf _).mp hSW a)
        filter_upwards [projHarmonicVec_coeFn M j (mollifyVecOp M hne hν_chart ε hε W),
          ae_all_iff.mpr fun a => (hall a).symm ▸ vecCoordLp_coeFn M a (mollifyVecOp M hne hν_chart ε hε W)] with z hz1 hz2
        rw [hz1]; ext a; exact hz2 a
      rw [h1, h2]
    · have hzero_of : ∀ V ∈ hVecSub k, projHarmonicVec M j V = 0 := fun V hV => by
        apply Lp.ext
        have hall : ∀ a : Fin d, projHarmonic M j (vecCoordLp M a V) = 0 := fun a => by
          refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
          have hself : ⟪projHarmonic M j (vecCoordLp M a V), projHarmonic M j (vecCoordLp M a V)⟫_ℂ =
              ⟪projHarmonic M j (vecCoordLp M a V), vecCoordLp M a V⟫_ℂ := by
            calc _ = ⟪projHarmonic M j (projHarmonic M j (vecCoordLp M a V)), vecCoordLp M a V⟫_ℂ :=
                      (projHarmonic_self_adjoint M j _ _).symm
              _ = _ := by rw [projHarmonic_idempotent]
          rw [hself]
          exact harmSubspace_orthogonal M hne hν_chart hjk (projHarmonic_mem M j _) ((Submodule.mem_iInf _).mp hV a)
        filter_upwards [projHarmonicVec_coeFn M j V, Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 ν,
          ae_all_iff.mpr fun a => (hall a).symm ▸ Lp.coeFn_zero ℂ 2 ν] with z hz1 hz2 hz3
        rw [hz1, hz2]; ext a; exact hz3 a
      rw [hzero_of W hW, hzero_of _ (hpres k W hW), map_zero]
  -- `G = ∑' k, projHarmonicVec M k G` in `L²` (via `projHarmonic_parseval` coordinatewise)!
  have hG_tendsto : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, projHarmonicVec M k G) atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ N : ℕ, ‖(∑ k ∈ Finset.range N, projHarmonicVec M k G) - G‖ ^ 2 =
        ∑ a : Fin d, ‖(∑ k ∈ Finset.range N, projHarmonic M k (vecCoordLp M a G)) - vecCoordLp M a G‖ ^ 2 := fun N => by
      have hcoord_sq : ∀ V : Lp (EuclideanSpace ℂ (Fin d)) 2 ν, ‖V‖ ^ 2 = ∑ a : Fin d, ‖vecCoordLp M a V‖ ^ 2 := fun V => by
        have hL : (‖V‖ ^ 2 : ℂ) = ∫ z, ∑ a : Fin d, (V z).ofLp a * conj ((V z).ofLp a) ∂ν := by
          rw [← ip_self_eq_norm_sq V]; change ⟪V, V⟫_ℂ = _; rw [L2.inner_def]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]
        have hR : (∑ a : Fin d, (‖vecCoordLp M a V‖ ^ 2 : ℂ)) =
            ∫ z, ∑ a : Fin d, (V z).ofLp a * conj ((V z).ofLp a) ∂ν := by
          have hi : ∀ a ∈ (Finset.univ : Finset (Fin d)), Integrable (fun z => (V z).ofLp a * conj ((V z).ofLp a)) ν := fun a _ =>
            (L2.integrable_inner (𝕜 := ℂ) (vecCoordLp M a V) (vecCoordLp M a V)).congr
              (by filter_upwards [vecCoordLp_coeFn M a V] with z hz; rw [RCLike.inner_apply, hz])
          rw [integral_sum_finset _ _ hi]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [L2.inner_def]
          refine integral_congr_ae (by filter_upwards [vecCoordLp_coeFn M a V] with z hz; rw [RCLike.inner_apply, hz])
        have hre := congrArg Complex.re (hL.trans hR.symm)
        simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using hre
      rw [hcoord_sq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sub, map_sum]; simp_rw [vecCoordLp_projHarmonicVec]
    have h0 : Tendsto (fun N : ℕ => ‖(∑ k ∈ Finset.range N, projHarmonicVec M k G) - G‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hsq]
      have ha0 : ∀ a : Fin d, Tendsto (fun N : ℕ => ‖(∑ k ∈ Finset.range N, projHarmonic M k (vecCoordLp M a G)) - vecCoordLp M a G‖ ^ 2) atTop (𝓝 0) := fun a => by
        have ht := ((projHarmonic_parseval M hne hν_chart (vecCoordLp M a G)).2.2.tendsto_sum_nat)
        rw [tendsto_iff_norm_sub_tendsto_zero] at ht
        simpa using ht.pow 2
      have hsum_t : ∀ s : Finset (Fin d),
          Tendsto (fun N : ℕ => ∑ a ∈ s, ‖(∑ k ∈ Finset.range N, projHarmonic M k (vecCoordLp M a G)) - vecCoordLp M a G‖ ^ 2) atTop (𝓝 0) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | insert a s ha ih =>
          have heq : (fun N : ℕ => ∑ b ∈ insert a s, ‖(∑ k ∈ Finset.range N, projHarmonic M k (vecCoordLp M b G)) - vecCoordLp M b G‖ ^ 2) =
              fun N => ‖(∑ k ∈ Finset.range N, projHarmonic M k (vecCoordLp M a G)) - vecCoordLp M a G‖ ^ 2 +
                ∑ b ∈ s, ‖(∑ k ∈ Finset.range N, projHarmonic M k (vecCoordLp M b G)) - vecCoordLp M b G‖ ^ 2 :=
            funext fun N => Finset.sum_insert ha
          rw [heq]; simpa using (ha0 a).add ih
      exact hsum_t Finset.univ
    have hrt := (Real.continuous_sqrt.tendsto 0).comp h0
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt
  have hmem_k : ∀ k : ℕ, projHarmonicVec M k G ∈ hVecSub k := fun k => by
    rw [Submodule.mem_iInf]; intro a
    change vecCoordLp M a (projHarmonicVec M k G) ∈ harmSubspace M k
    rw [vecCoordLp_projHarmonicVec]; exact projHarmonic_mem M k _
  have hL := (((projHarmonicVec M j).comp (mollifyVecOp M hne hν_chart ε hε)).continuous.tendsto G).comp hG_tendsto
  have hR := (((mollifyVecOp M hne hν_chart ε hε).comp (projHarmonicVec M j)).continuous.tendsto G).comp hG_tendsto
  refine tendsto_nhds_unique (hL.congr fun N => ?_) hR
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => hker k _ (hmem_k k)

/-! ### Part 2: Smoothness of Mollified Harmonic Modes & Lemma 4.4 Smooth `H^{1,0}` Approximation -/

include hne hν_chart in
/-- Single-ball smoothness: if `((mollK M hne : ℝ) + 1 / 4) * ε ≤ distToSigma M x₀` and `g`
    vanishes a.e. outside `Metric.ball x₀.1 (ε / 4)`, then `projHarmonic M j (mollifyOp ε g)`
    belongs to `SmoothScalarSubmodule M ν`! -/
private lemma projHarmonic_mollifyOp_mem_smooth_of_ball {ε : ℝ} (hε : 0 < ε) {x₀ : MReg M}
    (hx₀ : ((mollK M hne : ℝ) + 1 / 4) * ε ≤ distToSigma M x₀)
    (j : ℕ) (g : Lp ℂ 2 ν)
    (hg_supp : ∀ᵐ z ∂ν, (utProj M z).1 ∉ Metric.ball x₀.1 (ε / 4) → g z = 0) :
    projHarmonic M j (mollifyOp M hne hν_chart ε hε g) ∈ SmoothScalarSubmodule M ν := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hx₀D : x₀ ∈ mollD M hne ε := by
    show ((mollK M hne : ℝ) - 2) * ε < distToSigma M x₀; linarith
  set hb := ballAtD M hne hε hx₀D
  have hpt_D : ∀ {y : EuclideanVec d} (hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)),
      ballPt M hb y (Metric.ball_subset_ball (by linarith) hy2) ∈ mollD M hne ε := by
    intro y hy2
    have hy4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2
    have hd : dist x₀.1 (ballPt M hb y hy4).1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb ⟨0, Metric.mem_ball_self (by positivity)⟩ ⟨y, hy4⟩
      have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
        rw [← ballIso_center M hb, Equiv.symm_apply_apply]
      rw [h0] at h1
      change dist x₀.1 ((ballIso M hb).symm ⟨y, hy4⟩).1 < 2 * ε
      rw [h1]; simpa [dist_zero_left] using Metric.mem_ball.mp hy2
    have hlip := regularScale_le_regularScale_add_dist (x := x₀.1) (y := (ballPt M hb y hy4).1) (s := M.core.Sigma)
    show ((mollK M hne : ℝ) - 2) * ε < regularScale (ballPt M hb y hy4).1 M.core.Sigma
    have hx₀' : ((mollK M hne : ℝ) + 1 / 4) * ε ≤ regularScale x₀.1 M.core.Sigma := hx₀
    linarith
  -- Clean representative `g₀` supported strictly in `Metric.ball x₀.1 (ε / 4)`
  let B_q_ut : Set (UnitTangent M) := { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball x₀.1 (ε / 4) }
  have hB_q_m : MeasurableSet B_q_ut :=
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
  let g₀ : UnitTangent M → ℂ := B_q_ut.indicator (lpMeasRep M g)
  have hg₀_m : Measurable g₀ := (measurable_lpMeasRep M g).indicator hB_q_m
  have hg₀_ae : g₀ =ᵐ[ν] lpMeasRep M g := by
    filter_upwards [hg_supp, lpMeasRep_ae_eq M g] with z hz1 hz2
    dsimp only [g₀]; by_cases hm : z ∈ B_q_ut
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, ← hz2, hz1 hm]
  have hg₀_mem : MemLp g₀ 2 ν := (memLp_lpMeasRep M g).ae_eq hg₀_ae.symm
  have hSg_ae : (mollifyOp M hne hν_chart ε hε g : UnitTangent M → ℂ) =ᵐ[ν] rawMollify M hne hε g₀ :=
    (mollifyOp_coeFn M hne hν_chart hε g).trans
      (rawMollify_ae_congr M hne hν_chart hε hg₀_m (measurable_lpMeasRep M g) hg₀_mem (memLp_lpMeasRep M g) hg₀_ae).symm
  let gB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
    if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then g₀ (ballTrivMk M hb q.1 hξ q.2) else 0
  have hgB_m : Measurable gB := measurable_ballTrivPullback M hb hg₀_m
  have hgB_mem := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb hg₀_m hg₀_mem).1
  have hgB_int : Integrable gB ((volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)) :=
    hgB_mem.integrable one_le_two
  have hgB_zero_ge : ∀ (ξ : EuclideanVec d) (w : Metric.sphere (0 : EuclideanVec d) 1),
      ε / 4 ≤ ‖ξ‖ → gB (ξ, w) = 0 := fun ξ w hge => by
    dsimp only [gB]; split_ifs with hξ4
    · have hnot : ballTrivMk M hb ξ hξ4 w ∉ B_q_ut := by
        intro hm
        have h1 := ballIso_symm_dist M hb ⟨ξ, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
        have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
          rw [← ballIso_center M hb, Equiv.symm_apply_apply]
        rw [h0] at h1
        have hlt : ‖ξ‖ < ε / 4 := by rw [← dist_zero_right, ← h1]; exact Metric.mem_ball.mp hm
        linarith
      exact Set.indicator_of_notMem hnot _
    · rfl
  -- Define `c_α ξ := ∫ ω, conj (p_α(ω)) * gB (ξ, ω) dσ(ω)` and `F_α η := ∫ ξ in B(0, 3ε), ρ_ε(η - ξ) * c_α ξ`!
  let c_α : Fin (harmDim d j) → EuclideanVec d → ℂ := fun α ξ =>
    ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d j α) ω.1) * gB (ξ, ω) ∂(sphereProbMeasure d)
  have hcα_int : ∀ α : Fin (harmDim d j), IntegrableOn (c_α α) (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume := fun α => by
    obtain ⟨Bp, hBp_nn, hBp⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d j α)
    have hprod_int : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        conj (evalPolyVec (harmBasisPoly d j α) q.2.1) * gB q)
        ((volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)) :=
      (hgB_int.norm.const_mul Bp).mono'
        ((Complex.continuous_conj.measurable.comp ((polyToSphereC _).continuous.measurable.comp measurable_snd)).mul hgB_m).aestronglyMeasurable
        (Eventually.of_forall fun q => by rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hBp q.2) (norm_nonneg _))
    exact IntegrableOn.mono_set hprod_int.integral_prod_left (Metric.ball_subset_ball (by linarith))
  let F_α : Fin (harmDim d j) → EuclideanVec d → ℂ := fun α η =>
    ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (η - ξ) : ℝ) : ℂ) * c_α α ξ
  have hFα_cd : ∀ α : Fin (harmDim d j), ContDiff ℝ (⊤ : ℕ∞) (F_α α) := fun α =>
    contDiff_integral_ball_kernel (contDiff_scaledBump d ε) (hasCompactSupport_scaledBump d hε) (hcα_int α)
  have hFα_zero : ∀ α : Fin (harmDim d j), ∀ η : EuclideanVec d, 3 / 2 * ε ≤ ‖η‖ → F_α α η = 0 := fun α η hge => by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hξ : ‖ξ‖ < ε / 4
    · have hdist : ε ≤ ‖η - ξ‖ := by
        have htri : ‖η‖ ≤ ‖η - ξ‖ + ‖ξ‖ := by
          calc ‖η‖ = ‖(η - ξ) + ξ‖ := by abel_nf
            _ ≤ ‖η - ξ‖ + ‖ξ‖ := norm_add_le _ _
        linarith
      rw [scaledBump_eq_zero_of_ge d hε hdist]; simp
    · have hc0 : c_α α ξ = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun ω => by
        dsimp only [Pi.zero_apply]; rw [hgB_zero_ge ξ ω (not_lt.mp hξ), mul_zero])
      rw [hc0, mul_zero]
  -- Define smooth global representative `F : UnitTangent M → ℂ`!
  let F : UnitTangent M → ℂ := fun z =>
    if hz : (utProj M z).1 ∈ Metric.ball x₀.1 (2 * ε) then
      let q := ballTrivInv M hb z (Metric.ball_subset_ball (by linarith) hz)
      ∑ α : Fin (harmDim d j), F_α α q.1 * evalPolyVec (harmBasisPoly d j α) q.2.1
    else 0
  have hF_zero_out : ∀ z : UnitTangent M, (utProj M z).1 ∉ Metric.ball x₀.1 (3 / 2 * ε) → F z = 0 := fun z hz => by
    dsimp only [F]; split_ifs with hz2
    · refine Finset.sum_eq_zero fun α _ => ?_
      have hge : 3 / 2 * ε ≤ ‖(ballTrivInv M hb z (Metric.ball_subset_ball (by linarith) hz2)).1‖ := by
        have h1 := ballIso_dist M hb ⟨(utProj M z).1, Metric.ball_subset_ball (by linarith) hz2⟩
          ⟨x₀.1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hb] at h1
        have h2 : 3 / 2 * ε ≤ dist (utProj M z).1 x₀.1 := by simpa [Metric.mem_ball] using hz
        change 3 / 2 * ε ≤ ‖(ballIso M hb ⟨(utProj M z).1, Metric.ball_subset_ball (by linarith) hz2⟩).1‖
        rw [← dist_zero_right, ← h1]; exact h2
      rw [hFα_zero α _ hge, zero_mul]
    · rfl
  -- Verify `IsSmoothCompactScalar M F`!
  have hF_sm : IsSmoothCompactScalar M F := by
    refine ⟨⟨((mollK M hne : ℝ) - 5 / 4) * ε, ?_, ?_⟩, ?_⟩
    · have hk := mollK_ge_ten M hne; have hkR : (10 : ℝ) ≤ (mollK M hne : ℝ) := by exact_mod_cast hk
      nlinarith
    · intro z hz
      refine hF_zero_out z fun hm => ?_
      have hlip := regularScale_le_regularScale_add_dist (x := x₀.1) (y := (utProj M z).1) (s := M.core.Sigma)
      have hd : dist x₀.1 (utProj M z).1 < 3 / 2 * ε := by rw [dist_comm]; exact Metric.mem_ball.mp hm
      have hx₀' : ((mollK M hne : ℝ) + 1 / 4) * ε ≤ regularScale x₀.1 M.core.Sigma := hx₀
      have hz' : regularScale (utProj M z).1 M.core.Sigma < ((mollK M hne : ℝ) - 5 / 4) * ε := hz
      linarith
    · intro c hc
      rw [IsOpen.contDiffOn_iff (c.isOpen_target.prod isOpen_compl_singleton)]
      rintro ⟨y, v⟩ ⟨hyt, hv0⟩
      by_cases hmem : c.invFun y ∈ Metric.closedBall x₀.1 (7 / 4 * ε)
      · have hmem2 : c.invFun y ∈ Metric.ball x₀.1 (2 * ε) :=
          Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hmem).trans_lt (by linarith))
        have hmem4 : c.invFun y ∈ Metric.ball x₀.1 (4 * ε) := Metric.ball_subset_ball (by linarith) hmem2
        set η₀ := (ballIso M hb ⟨c.invFun y, hmem4⟩).1
        have hη₀4 := (ballIso M hb ⟨c.invFun y, hmem4⟩).2
        have hpt0 : (ballPt M hb η₀ hη₀4).1 = c.invFun y := by
          change ((ballIso M hb).symm (ballIso M hb ⟨c.invFun y, hmem4⟩)).1 = c.invFun y
          rw [Equiv.symm_apply_apply]
        have hsrc0 : (ballPt M hb η₀ hη₀4).1 ∈ c.source := by rw [hpt0]; exact c.invMapsTo hyt
        obtain ⟨Q, δ', b, hδ', hsub', haff'⟩ := (ballChart_local_affine M hb hη₀4 hc hsrc0).exists
        have hQ_eq : orthApply Q η₀ + b = y := by
          have h1 := (haff' η₀ (Metric.mem_ball_self hδ')).2
          rw [hpt0, c.right_inv y hyt] at h1; exact h1.symm
        have hη₀_norm : ‖η₀‖ < 2 * ε := by
          have h1 := ballIso_dist M hb ⟨c.invFun y, hmem4⟩ ⟨x₀.1, Metric.mem_ball_self (by positivity)⟩
          rw [ballIso_center M hb] at h1; rw [← dist_zero_right, ← h1]; exact Metric.mem_ball.mp hmem2
        obtain ⟨rt, hrt, hbt⟩ := Metric.isOpen_iff.mp c.isOpen_target y hyt
        set r := min rt (min δ' (2 * ε - ‖η₀‖))
        have hr : 0 < r := by positivity
        -- On `ball y r × {0}ᶜ`, `chartExtScalar M c hc F` equals `∑ α, F_α (Q⁻¹(y' - b)) * homogZeroExt j p_α (Q⁻¹ v')`!
        let G_loc : EuclideanVec d × EuclideanVec d → ℂ := fun p =>
          ∑ α : Fin (harmDim d j),
            F_α α (orthApply Q⁻¹ (p.1 - b)) * homogZeroExt j (harmBasisPoly d j α) (orthApply Q⁻¹ p.2)
        have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G_loc (y, v) := by
          have hT1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => orthApply Q⁻¹ (p.1 - b)) (y, v) :=
            ((orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt
          have hT2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => orthApply Q⁻¹ p.2) (y, v) :=
            ((orthToLinearIsometryEquiv Q⁻¹).toContinuousLinearMap.contDiff.comp contDiff_snd).contDiffAt
          have hv0' : v ≠ 0 := hv0
          have hQinv_v0 : orthApply Q⁻¹ v ≠ 0 := fun h0 => hv0' (by rw [← moll_orthApply_apply_inv Q v, h0, orthApply_zero])
          have hsum_cd : ∀ s : Finset (Fin (harmDim d j)), ContDiffAt ℝ (⊤ : ℕ∞)
              (fun p : EuclideanVec d × EuclideanVec d =>
                ∑ α ∈ s, F_α α (orthApply Q⁻¹ (p.1 - b)) * homogZeroExt j (harmBasisPoly d j α) (orthApply Q⁻¹ p.2)) (y, v) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using (contDiffAt_const (c := (0 : ℂ)))
            | insert α s hα ih =>
              have heq : (fun p : EuclideanVec d × EuclideanVec d =>
                  ∑ β ∈ insert α s, F_α β (orthApply Q⁻¹ (p.1 - b)) * homogZeroExt j (harmBasisPoly d j β) (orthApply Q⁻¹ p.2)) =
                  fun p => F_α α (orthApply Q⁻¹ (p.1 - b)) * homogZeroExt j (harmBasisPoly d j α) (orthApply Q⁻¹ p.2) +
                    ∑ β ∈ s, F_α β (orthApply Q⁻¹ (p.1 - b)) * homogZeroExt j (harmBasisPoly d j β) (orthApply Q⁻¹ p.2) :=
                funext fun p => Finset.sum_insert hα
              rw [heq]
              exact (((hFα_cd α).contDiffAt.comp (y, v) hT1).mul
                (((contDiffOn_homogZeroExt j (harmBasisPoly d j α)).contDiffAt
                  (isOpen_compl_singleton.mem_nhds hQinv_v0)).comp (y, v) hT2)).add ih
          exact hsum_cd Finset.univ
        refine hG_cd.congr_of_eventuallyEq ?_
        filter_upwards [(Metric.isOpen_ball.prod isOpen_compl_singleton).mem_nhds
          (Set.mk_mem_prod (Metric.mem_ball_self hr) hv0)] with p ⟨hp1, hp2⟩
        have hpyt : p.1 ∈ c.target := hbt (Metric.ball_subset_ball (min_le_left _ _) hp1)
        have hdist_η : dist (orthApply Q⁻¹ (p.1 - b)) η₀ < r := by
          have h1 : p.1 - b - orthApply Q η₀ = p.1 - y := by rw [← hQ_eq]; abel
          have h2 : orthApply Q⁻¹ (p.1 - b) - η₀ = orthApply Q⁻¹ (p.1 - y) := by
            rw [← moll_orthApply_inv_apply Q η₀]
            change (orthToLinearIsometryEquiv Q⁻¹) (p.1 - b) - (orthToLinearIsometryEquiv Q⁻¹) (orthApply Q η₀) =
              (orthToLinearIsometryEquiv Q⁻¹) (p.1 - y)
            rw [← map_sub, h1]
          rw [dist_eq_norm, h2, moll_orthApply_norm]; exact Metric.mem_ball.mp hp1
        have hη_δ : orthApply Q⁻¹ (p.1 - b) ∈ Metric.ball η₀ δ' :=
          Metric.mem_ball.mpr (hdist_η.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have hη_2 : orthApply Q⁻¹ (p.1 - b) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
          rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖orthApply Q⁻¹ (p.1 - b)‖ ≤ ‖η₀‖ + dist (orthApply Q⁻¹ (p.1 - b)) η₀ := by
            rw [dist_eq_norm]; calc ‖orthApply Q⁻¹ (p.1 - b)‖ = ‖η₀ + (orthApply Q⁻¹ (p.1 - b) - η₀)‖ := by abel_nf
              _ ≤ ‖η₀‖ + ‖orthApply Q⁻¹ (p.1 - b) - η₀‖ := norm_add_le _ _
          have hr2 : r ≤ 2 * ε - ‖η₀‖ := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hη_4 : orthApply Q⁻¹ (p.1 - b) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) :=
          Metric.ball_subset_ball (by linarith) hη_2
        obtain ⟨hsrc', hto'⟩ := haff' (orthApply Q⁻¹ (p.1 - b)) hη_δ
        have hto'' : c.toFun (ballPt M hb (orthApply Q⁻¹ (p.1 - b)) hη_4).1 = p.1 := by
          rw [hto', moll_orthApply_apply_inv, sub_add_cancel]
        have hpt_eq : (ballPt M hb (orthApply Q⁻¹ (p.1 - b)) hη_4).1 = c.invFun p.1 := by
          have := c.left_inv _ hsrc'; rw [hto''] at this; exact this.symm
        have hrot_Q : ballChartRot M hb (orthApply Q⁻¹ (p.1 - b)) hη_4 c hc hsrc' = Q := by
          refine (ballChart_local_affine M hb hη_4 hc hsrc').unique
            (Classical.choose_spec (ballChart_local_affine M hb hη_4 hc hsrc').exists) ?_
          obtain ⟨δ'', hδ'', hsub''⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (orthApply Q⁻¹ (p.1 - b)) hη_δ
          exact ⟨δ'', b, hδ'', hsub''.trans hsub', fun z' hz' => haff' z' (hsub'' hz')⟩
        have hnorm_p2_pos : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp2
        have hnorm_Qp2_pos : ‖orthApply Q⁻¹ p.2‖ ≠ 0 := by rw [moll_orthApply_norm]; exact hnorm_p2_pos
        have hp2_mem : ‖p.2‖⁻¹ • p.2 ∈ Metric.sphere (0 : EuclideanVec d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm_p2_pos]
        have hQp2_mem : ‖orthApply Q⁻¹ p.2‖⁻¹ • orthApply Q⁻¹ p.2 ∈ Metric.sphere (0 : EuclideanVec d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm_Qp2_pos]
        set w_unit : Metric.sphere (0 : EuclideanVec d) 1 := ⟨‖orthApply Q⁻¹ p.2‖⁻¹ • orthApply Q⁻¹ p.2, hQp2_mem⟩
        have hunit : (⟨‖p.2‖⁻¹ • p.2, hp2_mem⟩ : Metric.sphere (0 : EuclideanVec d) 1) = orthSphereMap Q w_unit := by
          apply Subtype.ext; change ‖p.2‖⁻¹ • p.2 = orthApply Q (‖orthApply Q⁻¹ p.2‖⁻¹ • orthApply Q⁻¹ p.2)
          rw [moll_orthApply_norm]
          change ‖p.2‖⁻¹ • p.2 = (orthToLinearIsometryEquiv Q) (‖p.2‖⁻¹ • orthApply Q⁻¹ p.2)
          rw [map_smul]; exact congrArg (‖p.2‖⁻¹ • ·) (moll_orthApply_apply_inv Q p.2).symm
        have hz_eq : utChartInv M c hc p.1 hpyt ⟨‖p.2‖⁻¹ • p.2, hp2_mem⟩ =
            ballTrivMk M hb (orthApply Q⁻¹ (p.1 - b)) hη_4 w_unit := by
          rw [hunit]
          have hfwd := utChartEquiv_ballTrivMk M hb hη_4 hc hsrc' w_unit
          rw [hrot_Q] at hfwd
          have hinv := utChartInv_utChartFwd M c hc (ballTrivMk M hb (orthApply Q⁻¹ (p.1 - b)) hη_4 w_unit) hsrc'
          have hcongr2 : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ c.target) (h₂ : u₂ ∈ c.target)
              (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1), u₁ = u₂ → v₁ = v₂ →
              utChartInv M c hc u₁ h₁ v₁ = utChartInv M c hc u₂ h₂ v₂ := by rintro u₁ _ h₁ h₂ v₁ _ rfl rfl; rfl
          exact (hcongr2 _ _ _ (c.mapsTo hsrc') _ _ hto''.symm hfwd.symm).trans hinv
        have hcinv_in2 : c.invFun p.1 ∈ Metric.ball x₀.1 (2 * ε) := by
          rw [← hpt_eq]
          have h1 := ballIso_symm_dist M hb ⟨orthApply Q⁻¹ (p.1 - b), hη_4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
          have h0 : ((ballIso M hb).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 = x₀.1 := by
            rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          rw [h0] at h1; rw [Metric.mem_ball]; change dist ((ballIso M hb).symm _).1 x₀.1 < 2 * ε
          rw [h1]; exact Metric.mem_ball.mp hη_2
        have hp2' : p.2 ≠ 0 := hp2
        change chartExtScalar M c hc F p.1 p.2 = G_loc p
        unfold chartExtScalar; rw [dite_eq_left ⟨hpyt, hp2'⟩]
        change F (utChartInv M c hc p.1 hpyt ⟨‖p.2‖⁻¹ • p.2, hp2_mem⟩) = G_loc p
        rw [hz_eq]
        dsimp only [F]
        have hz_in2 : (utProj M (ballTrivMk M hb (orthApply Q⁻¹ (p.1 - b)) hη_4 w_unit)).1 ∈ Metric.ball x₀.1 (2 * ε) := by
          change (ballPt M hb (orthApply Q⁻¹ (p.1 - b)) hη_4).1 ∈ Metric.ball x₀.1 (2 * ε)
          rw [hpt_eq]; exact hcinv_in2
        rw [dite_eq_left hz_in2]
        have hinv_b := ballTrivInv_ballTrivMk M hb (orthApply Q⁻¹ (p.1 - b)) hη_4 w_unit (Metric.ball_subset_ball (by linarith) hz_in2)
        rw [hinv_b]
        dsimp only [G_loc]
        refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        have hhom := (harmBasisPoly_mem d j α).1
        unfold homogZeroExt evalPolyVec
        have hscale : (fun a : Fin d => (((w_unit.1 a : ℝ) : ℂ))) =
            ((‖orthApply Q⁻¹ p.2‖⁻¹ : ℝ) : ℂ) • (fun a : Fin d => ((orthApply Q⁻¹ p.2 a : ℝ) : ℂ)) := by
          ext a; change ((‖orthApply Q⁻¹ p.2‖⁻¹ * orthApply Q⁻¹ p.2 a : ℝ) : ℂ) = _; push_cast; rfl
        rw [hscale, MvPolynomial.IsHomogeneous.eval_smul hhom, Complex.real_smul]
        simp only [Complex.ofReal_inv, Complex.ofReal_pow, inv_pow, smul_eq_mul]
      · -- Outside `closedBall x₀.1 (7/4 ε)`: `F = 0` on a neighborhood of `(y, v)`!
        have hop : IsOpen (c.target ∩ c.invFun ⁻¹' (Metric.closedBall x₀.1 (7 / 4 * ε))ᶜ) :=
          c.continuousOn_invFun.isOpen_inter_preimage c.isOpen_target Metric.isClosed_closedBall.isOpen_compl
        refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [(hop.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod ⟨hyt, hmem⟩ hv0)] with p ⟨⟨hpyt, hpnot⟩, hp2⟩
        have hp2' : p.2 ≠ 0 := hp2
        change chartExtScalar M c hc F p.1 p.2 = 0
        unfold chartExtScalar; rw [dite_eq_left ⟨hpyt, hp2'⟩]
        refine hF_zero_out _ fun hm => hpnot (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : 3 / 2 * ε ≤ 7 / 4 * ε) hm))
  -- Verify `F =ᵐ[ν] projHarmonic M j (mollifyOp ε g)` via `ae_eq_of_chartPullbackFn_ae_eq`!
  have hF_ae : F =ᵐ[ν] (projHarmonic M j (mollifyOp M hne hν_chart ε hε g) : UnitTangent M → ℂ) := by
    refine ae_eq_of_chartPullbackFn_ae_eq M hne hν_chart fun c' hc' => ?_
    have hform := projHarmonic_chart_formula M hne hν_chart c' hc' j (mollifyOp M hne hν_chart ε hε g)
    have hpb_ae := chartPullbackFn_ae_eq M hne hν_chart c' hc' hSg_ae
    have hslice := Measure.ae_ae_of_ae_prod hpb_ae
    have hfst := Measure.quasiMeasurePreserving_fst (μ := volume.restrict c'.target) (ν := sphereProbMeasure d)
    filter_upwards [hform, hfst.ae hslice, hfst.ae (ae_restrict_mem c'.isOpen_target.measurableSet)] with q hq hq_sl hqt
    rw [hq]
    have hcongr_w : ∀ α : Fin (harmDim d j),
        ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) *
            chartPullbackFn M c' hc' (mollifyOp M hne hν_chart ε hε g) (q.1, w) ∂(sphereProbMeasure d) =
        ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
          conj (evalPolyVec (harmBasisPoly d j α) w.1) *
            rawMollify M hne hε g₀ (utChartInv M c' hc' q.1 hqt w) ∂(sphereProbMeasure d) := fun α =>
      integral_congr_ae (by filter_upwards [hq_sl] with w hw; rw [hw]; unfold chartPullbackFn; rw [dite_eq_left hqt])
    simp_rw [hcongr_w]
    unfold chartPullbackFn; rw [dite_eq_left hqt]
    by_cases hmem2 : c'.invFun q.1 ∈ Metric.ball x₀.1 (2 * ε)
    · have hmem4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hmem2
      set η := (ballIso M hb ⟨c'.invFun q.1, hmem4⟩).1
      have hη4 := (ballIso M hb ⟨c'.invFun q.1, hmem4⟩).2
      have hη2 : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        have h1 := ballIso_dist M hb ⟨c'.invFun q.1, hmem4⟩ ⟨x₀.1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hb] at h1; rw [Metric.mem_ball, ← h1]; exact Metric.mem_ball.mp hmem2
      have hpt_η : (ballPt M hb η hη4).1 = c'.invFun q.1 := by
        change ((ballIso M hb).symm (ballIso M hb ⟨c'.invFun q.1, hmem4⟩)).1 = c'.invFun q.1
        rw [Equiv.symm_apply_apply]
      have hsrc_η : (ballPt M hb η hη4).1 ∈ c'.source := by rw [hpt_η]; exact c'.invMapsTo hqt
      set Q := ballChartRot M hb η hη4 c' hc' hsrc_η
      have hut_w : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
          utChartInv M c' hc' q.1 hqt w = ballTrivMk M hb η hη4 (orthSphereMap Q⁻¹ w) := fun w => by
        have hfwd := utChartEquiv_ballTrivMk M hb hη4 hc' hsrc_η (orthSphereMap Q⁻¹ w)
        have hQQ : orthSphereMap Q (orthSphereMap Q⁻¹ w) = w := Subtype.ext (moll_orthApply_apply_inv Q w.1)
        rw [hQQ] at hfwd
        have hto : c'.toFun (ballPt M hb η hη4).1 = q.1 := by rw [hpt_η]; exact c'.right_inv q.1 hqt
        have hinv := utChartInv_utChartFwd M c' hc' (ballTrivMk M hb η hη4 (orthSphereMap Q⁻¹ w)) hsrc_η
        have hcongr2 : ∀ (u₁ u₂ : EuclideanVec d) (h₁ : u₁ ∈ c'.target) (h₂ : u₂ ∈ c'.target)
            (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1), u₁ = u₂ → v₁ = v₂ →
            utChartInv M c' hc' u₁ h₁ v₁ = utChartInv M c' hc' u₂ h₂ v₂ := by rintro u₁ _ h₁ h₂ v₁ _ rfl rfl; rfl
        exact (hcongr2 _ _ _ (c'.mapsTo hsrc_η) _ _ hto.symm hfwd.symm).trans hinv
      -- Evaluate `F (utChartInv c' q.1 q.2)`!
      have hF_val : F (utChartInv M c' hc' q.1 hqt q.2) =
          ∑ α : Fin (harmDim d j), F_α α η * evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ q.2.1) := by
        rw [hut_w q.2]; dsimp only [F]
        have hz2 : (utProj M (ballTrivMk M hb η hη4 (orthSphereMap Q⁻¹ q.2))).1 ∈ Metric.ball x₀.1 (2 * ε) := by
          change (ballPt M hb η hη4).1 ∈ Metric.ball x₀.1 (2 * ε); rw [hpt_η]; exact hmem2
        rw [dite_eq_left hz2, ballTrivInv_ballTrivMk M hb η hη4 (orthSphereMap Q⁻¹ q.2) (Metric.ball_subset_ball (by linarith) hz2)]
        rfl
      rw [hF_val]
      -- On the RHS, use `rawMollify_ballTrivMk` + Fubini on `(ξ, ω)` + `sphereHarmonicProj_orth`!
      set f_η : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun ω =>
        ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε), ((scaledBump d ε (η - ξ) : ℝ) : ℂ) * gB (ξ, ω)
      have hraw_eq : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
          rawMollify M hne hε g₀ (utChartInv M c' hc' q.1 hqt w) = f_η (orthSphereMap Q⁻¹ w) := fun w => by
        rw [hut_w w, rawMollify_ballTrivMk M hne hε g₀ hb hη2 (hpt_D hη2) (orthSphereMap Q⁻¹ w)]
      simp_rw [hraw_eq]
      -- Show `f_η ∈ L²(S^{d-1})` and both sides equal `sphereHarmonicProj d j (f_η ∘ Q⁻¹)` evaluated at `q.2`!
      have hfη_int : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          ((scaledBump d ε (η - p.1) : ℝ) : ℂ) * gB p)
          ((volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))).prod (sphereProbMeasure d)) := by
        obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
        refine ((hgB_int.mono_measure (Measure.prod_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) le_rfl)).norm.const_mul (max Bρ 0)).mono'
          ((Complex.continuous_ofReal.measurable.comp ((contDiff_scaledBump d ε).continuous.measurable.comp
            (continuous_const.sub continuous_fst).measurable)).mul hgB_m).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right ((hBρ _).trans (le_max_left _ _)) (norm_nonneg _))
      -- By Fubini, `F_α α η = ∫ ω, conj (p_α ω) * f_η ω ∂σ`!
      have hfη_int_s : Integrable f_η (sphereProbMeasure d) := hfη_int.integral_prod_right
      have hFα_eq : ∀ α : Fin (harmDim d j),
          F_α α η = ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) ω.1) * f_η ω ∂(sphereProbMeasure d) := fun α => by
        obtain ⟨Bp, hBp_nn, hBp⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d j α)
        have hjoint : Integrable (fun p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec (harmBasisPoly d j α) p.2.1) * (((scaledBump d ε (η - p.1) : ℝ) : ℂ) * gB p))
            ((volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))).prod (sphereProbMeasure d)) :=
          (hfη_int.norm.const_mul Bp).mono'
            ((Complex.continuous_conj.measurable.comp ((polyToSphereC _).continuous.measurable.comp measurable_snd)).aestronglyMeasurable.mul
              hfη_int.aestronglyMeasurable)
            (Eventually.of_forall fun p => by
              rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hBp p.2) (norm_nonneg _))
        have h1 : ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) ω.1) * f_η ω ∂(sphereProbMeasure d) =
            ∫ p : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j α) p.2.1) * (((scaledBump d ε (η - p.1) : ℝ) : ℂ) * gB p)
              ∂((volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))).prod (sphereProbMeasure d)) := by
          rw [integral_prod_symm _ hjoint]
          exact integral_congr_ae (Eventually.of_forall fun ω => (integral_const_mul _ _).symm)
        rw [h1, integral_prod _ hjoint]
        dsimp only [F_α, c_α]
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
      -- Reproducing-kernel `O(d)` invariance on `S^{d-1}`!
      have hker_orth := harmReproducingKernel_orth hd j Q
      -- Pull sums inside `∫ ω`, apply `hker_orth`, and change variables `w = Q ω`!
      simp_rw [hFα_eq]
      have hi_L : ∀ α ∈ (Finset.univ : Finset (Fin (harmDim d j))),
          Integrable (fun ω : Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec (harmBasisPoly d j α) ω.1) * f_η ω * evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ q.2.1))
            (sphereProbMeasure d) := fun α _ => by
        obtain ⟨Bp, _, hBp⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d j α)
        refine (hfη_int_s.norm.const_mul (Bp * ‖evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ q.2.1)‖)).mono'
          (((Complex.continuous_conj.measurable.comp (polyToSphereC _).continuous.measurable).aestronglyMeasurable.mul
            hfη_int_s.aestronglyMeasurable).mul aestronglyMeasurable_const)
          (Eventually.of_forall fun ω => by
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have := mul_le_mul_of_nonneg_right (hBp ω) (norm_nonneg (f_η ω))
            nlinarith [norm_nonneg (evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ q.2.1))])
      have hL_sum : ∑ α : Fin (harmDim d j),
          (∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j α) ω.1) * f_η ω ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ q.2.1) =
          ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            (∑ α : Fin (harmDim d j), conj (evalPolyVec (harmBasisPoly d j α) ω.1) *
              evalPolyVec (harmBasisPoly d j α) (orthApply Q⁻¹ q.2.1)) * f_η ω ∂(sphereProbMeasure d) := by
        simp_rw [← integral_mul_const]
        rw [← integral_sum_finset _ _ hi_L]
        exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by ring)
      let eSphQ : Metric.sphere (0 : EuclideanVec d) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec d) 1 :=
        { toFun := orthSphereMap Q, invFun := orthSphereMap Q⁻¹
          left_inv := fun z => Subtype.ext (moll_orthApply_inv_apply Q z.1)
          right_inv := fun z => Subtype.ext (moll_orthApply_apply_inv Q z.1)
          measurable_toFun := (haar_continuous_orthSphereMap Q).measurable
          measurable_invFun := (haar_continuous_orthSphereMap Q⁻¹).measurable }
      have hmpE : MeasurePreserving eSphQ (sphereProbMeasure d) (sphereProbMeasure d) :=
        haar_measurePreserving_orthSphereMap Q
      have hi_R : ∀ β ∈ (Finset.univ : Finset (Fin (harmDim d j))),
          Integrable (fun ω : Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec (harmBasisPoly d j β) (orthApply Q ω.1)) * f_η ω * evalPolyVec (harmBasisPoly d j β) q.2.1)
            (sphereProbMeasure d) := fun β _ => by
        obtain ⟨Bp, hBp_nn, hBp⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d j β)
        refine (hfη_int_s.norm.const_mul (Bp * ‖evalPolyVec (harmBasisPoly d j β) q.2.1‖)).mono'
          (((Complex.continuous_conj.measurable.comp ((polyToSphereC _).continuous.comp (haar_continuous_orthSphereMap Q)).measurable).aestronglyMeasurable.mul
            hfη_int_s.aestronglyMeasurable).mul aestronglyMeasurable_const)
          (Eventually.of_forall fun ω => by
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have h1 := mul_le_mul_of_nonneg_right (hBp (orthSphereMap Q ω)) (norm_nonneg (f_η ω))
            have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (evalPolyVec (harmBasisPoly d j β) q.2.1))
            change ‖evalPolyVec (harmBasisPoly d j β) (orthApply Q ω.1)‖ * ‖f_η ω‖ * ‖evalPolyVec (harmBasisPoly d j β) q.2.1‖ ≤ _ at h2
            linarith)
      have hR_sum : ∑ β : Fin (harmDim d j),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d j β) w.1) * f_η (orthSphereMap Q⁻¹ w) ∂(sphereProbMeasure d)) *
          evalPolyVec (harmBasisPoly d j β) q.2.1 =
          ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
            (∑ β : Fin (harmDim d j), conj (evalPolyVec (harmBasisPoly d j β) (orthApply Q ω.1)) *
              evalPolyVec (harmBasisPoly d j β) q.2.1) * f_η ω ∂(sphereProbMeasure d) := by
        have hchg : ∀ β : Fin (harmDim d j),
            ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j β) w.1) * f_η (orthSphereMap Q⁻¹ w) ∂(sphereProbMeasure d) =
            ∫ ω : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d j β) (orthApply Q ω.1)) * f_η ω ∂(sphereProbMeasure d) := fun β => by
          rw [← hmpE.integral_comp']
          exact integral_congr_ae (Eventually.of_forall fun ω => by
            dsimp only
            have hQQ : orthSphereMap Q⁻¹ (eSphQ ω) = ω := Subtype.ext (moll_orthApply_inv_apply Q ω.1)
            rw [hQQ]; rfl)
        simp_rw [hchg, ← integral_mul_const]
        rw [← integral_sum_finset _ _ hi_R]
        exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ => by ring)
      rw [hL_sum, hR_sum]
      exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [hker_orth q.2 ω])
    · -- Outside `ball x₀.1 (2 * ε)`: `F = 0` and `rawMollify g₀ = 0`!
      rw [hF_zero_out _ fun hm => hmem2 (Metric.ball_subset_ball (by linarith) hm)]
      refine (Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left ?_ _).symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
      dsimp only [Pi.zero_apply]
      have h0 : rawMollify M hne hε g₀ (utChartInv M c' hc' q.1 hqt w) = 0 := by
        unfold rawMollify; split_ifs with hzD
        · refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only [Pi.zero_apply]; split_ifs with hξ4
          · by_cases hξ1 : ‖ξ‖ < ε
            · have hd1 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 (utProj M (utChartInv M c' hc' q.1 hqt w)).1 < ε := by
                have h1 := ballIso_symm_dist M (ballAtD M hne hε hzD) ⟨ξ, hξ4⟩ ⟨0, Metric.mem_ball_self (by positivity)⟩
                have h0' : ((ballIso M (ballAtD M hne hε hzD)).symm ⟨0, Metric.mem_ball_self (by positivity)⟩).1 =
                    (utProj M (utChartInv M c' hc' q.1 hqt w)).1 := by
                  rw [← ballIso_center M (ballAtD M hne hε hzD), Equiv.symm_apply_apply]
                rw [h0'] at h1; change dist ((ballIso M _).symm ⟨ξ, hξ4⟩).1 _ < ε; rw [h1]; simpa [dist_zero_right] using hξ1
              have hnot : ballTrivMk M (ballAtD M hne hε hzD) ξ hξ4
                  (ballTrivInv M (ballAtD M hne hε hzD) (utChartInv M c' hc' q.1 hqt w) (Metric.mem_ball_self (by positivity))).2 ∉ B_q_ut := by
                intro hm
                have h2 : 2 * ε ≤ dist (c'.invFun q.1) x₀.1 := by simpa [Metric.mem_ball] using hmem2
                have h3 : dist (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1 < ε / 4 := Metric.mem_ball.mp hm
                have htri := dist_triangle (c'.invFun q.1) (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1 x₀.1
                rw [dist_comm (c'.invFun q.1) (ballPt M (ballAtD M hne hε hzD) ξ hξ4).1] at htri
                change dist (ballPt M _ ξ hξ4).1 (c'.invFun q.1) < ε at hd1; linarith
              rw [show g₀ _ = 0 from Set.indicator_of_notMem hnot _, mul_zero]
            · rw [scaledBump_eq_zero_of_ge d hε (not_lt.mp hξ1)]; simp
          · rfl
        · rfl
      rw [h0, mul_zero]
  -- Conclude `projHarmonic M j (mollifyOp ε g) = (mkSmoothScalar M F hF_sm).1 ∈ SmoothScalarSubmodule M ν`!
  have heq_lp : projHarmonic M j (mollifyOp M hne hν_chart ε hε g) = (mkSmoothScalar M F hF_sm).1 :=
    Lp.ext (hF_ae.symm.trans (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M hF_sm)).symm)
  rw [heq_lp]; exact (mkSmoothScalar M F hF_sm).2

include hne hν_chart in
/-- **Smoothness of every mollified harmonic mode:**
    Whenever `g` vanishes a.e. where `distToSigma M (utProj M z) < (mollK + 1 / 2) * ε`
    (in particular, whenever `g` vanishes a.e. off `mollA M hne ε`),
    `projHarmonic M j (mollifyOp ε g) ∈ SmoothScalarSubmodule M ν`! -/
theorem projHarmonic_mollifyOp_mem_smooth {ε : ℝ} (hε : 0 < ε) (j : ℕ) (g : Lp ℂ 2 ν)
    (hg : ∀ᵐ z ∂ν, distToSigma M (utProj M z) < ((mollK M hne : ℝ) + 1 / 2) * ε → g z = 0) :
    projHarmonic M j (mollifyOp M hne hν_chart ε hε g) ∈ SmoothScalarSubmodule M ν := by
  let K : Set M.core.Carrier := { p | ((mollK M hne : ℝ) + 1 / 4) * ε ≤ regularScale p M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (((mollK M hne : ℝ) + 1 / 4) * ε)
  have hK_reg : ∀ p ∈ K, p ∉ M.core.Sigma := fun p hp hm => by
    have hk : (10 : ℝ) ≤ (mollK M hne : ℝ) := by exact_mod_cast mollK_ge_ten M hne
    have hp' : ((mollK M hne : ℝ) + 1 / 4) * ε ≤ regularScale p M.core.Sigma := hp
    rw [regularScale_zero_of_mem hm] at hp'; nlinarith
  have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (ε / 4) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨S, hS⟩ := hK_comp.elim_finite_subcover (fun p : K => Metric.ball p.1 (ε / 4))
    (fun _ => Metric.isOpen_ball) hcov
  let e := S.equivFin; let N := S.card
  let x : Fin N → MReg M := fun i => ⟨(e.symm i).1.1, hK_reg (e.symm i).1.1 (e.symm i).1.2⟩
  let A_set : Set (UnitTangent M) := { z : UnitTangent M | ((mollK M hne : ℝ) + 1 / 2) * ε ≤ distToSigma M (utProj M z) }
  have hA_meas : MeasurableSet A_set :=
    (isClosed_le continuous_const ((continuous_distToSigma M).comp (continuous_utProj M))).measurableSet
  let E : Fin N → Set (UnitTangent M) := fun i =>
    { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 4) ∧
      (∀ j : Fin N, j < i → (utProj M z).1 ∉ Metric.ball (x j).1 (ε / 4)) ∧ z ∈ A_set }
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i => by
    have h1 : MeasurableSet { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 4) } :=
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet
    have h2 : MeasurableSet { z : UnitTangent M | ∀ j : Fin N, j < i → (utProj M z).1 ∉ Metric.ball (x j).1 (ε / 4) } := by
      have heq : { z : UnitTangent M | ∀ j : Fin N, j < i → (utProj M z).1 ∉ Metric.ball (x j).1 (ε / 4) } =
          ⋂ j : Fin N, ⋂ (_ : j < i), { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (x j).1 (ε / 4) }ᶜ := by ext z; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        ((continuous_subtypeVal.comp (continuous_utProj M)).measurable Metric.isOpen_ball.measurableSet).compl
    exact h1.inter (h2.inter hA_meas)
  have hE_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (E i₁) (E i₂) := fun i₁ i₂ hij => by
    rw [Set.disjoint_left]; intro z h1 h2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h2.2.1 i₁ hlt h1.1
    · exact h1.2.1 i₂ hgt h2.1
  have hE_union : ⋃ i, E i = A_set := by
    ext z; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hi.2.2
    · intro hzA
      have hzK : (utProj M z).1 ∈ K := by
        show ((mollK M hne : ℝ) + 1 / 4) * ε ≤ regularScale (utProj M z).1 M.core.Sigma
        have hzA' : ((mollK M hne : ℝ) + 1 / 2) * ε ≤ regularScale (utProj M z).1 M.core.Sigma := hzA
        linarith
      have hex : ∃ i : Fin N, (utProj M z).1 ∈ Metric.ball (x i).1 (ε / 4) := by
        have hm := hS hzK; simp only [Set.mem_iUnion] at hm
        obtain ⟨p, hpS, hball⟩ := hm; refine ⟨e ⟨p, hpS⟩, ?_⟩; simpa [x, e] using hball
      let P : ℕ → Prop := fun k => ∃ hk : k < N, (utProj M z).1 ∈ Metric.ball (x ⟨k, hk⟩).1 (ε / 4)
      have hP : ∃ k, P k := by obtain ⟨i, hi⟩ := hex; exact ⟨i.1, i.2, hi⟩
      refine ⟨⟨Nat.find hP, (Nat.find_spec hP).1⟩, (Nat.find_spec hP).2, ?_, hzA⟩
      intro j hj hmem; exact Nat.find_min hP hj ⟨j.2, hmem⟩
  have hg_eq : g = ∑ i : Fin N, lpIndicator g (hE_meas i) := by
    apply Lp.ext
    have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin N)) (fun i => lpIndicator g (hE_meas i))
    have hall := ae_all_iff.mpr fun i : Fin N => lpIndicator_coeFn g (hE_meas i)
    filter_upwards [hg, hsum_ae, hall] with z hzg hsum hind
    rw [hsum]
    by_cases hzA : z ∈ A_set
    · have hmem : z ∈ ⋃ i, E i := by rw [hE_union]; exact hzA
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
      rw [Finset.sum_eq_single i₀]
      · rw [hind i₀, Set.indicator_of_mem hi₀]
      · intro j' _ hji; rw [hind j', Set.indicator_of_notMem (Set.disjoint_left.mp (hE_disj i₀ j' hji.symm) hi₀)]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · have hlt : distToSigma M (utProj M z) < ((mollK M hne : ℝ) + 1 / 2) * ε := not_le.mp hzA
      rw [hzg hlt]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have hnot : z ∉ E i := fun hm => hzA (hE_union ▸ Set.mem_iUnion.mpr ⟨i, hm⟩)
      rw [hind i, Set.indicator_of_notMem hnot]
  rw [hg_eq, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine projHarmonic_mollifyOp_mem_smooth_of_ball M hne hν_chart hε (x₀ := x i) (e.symm i).1.2 j (lpIndicator g (hE_meas i)) ?_
  filter_upwards [lpIndicator_coeFn g (hE_meas i)] with z hz hnot
  rw [hz, Set.indicator_of_notMem (show z ∉ E i from fun hm => hnot hm.1)]

include hne hν_chart in
/-- **Smooth `H^{1,0}` mode approximation for Lemma 4.4:**
    If `HasWeakGrad M u G`, `u ∈ harmSubspace M j`, and `u` vanishes a.e. where `distToSigma < δ`
    (`δ > 0`), then there exists `φ : ℕ → SmoothScalarSubmodule M ν` with `(φ k).1 ∈ harmSubspace M j`,
    `(φ k).1 → u`, and `smGradX M (φ k) → G` strongly in `L²`! -/
theorem exists_smooth_approx_of_hasWeakGrad_compact {j : ℕ}
    {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G) (hu_harm : u ∈ harmSubspace M j)
    {δ : ℝ} (hδ : 0 < δ) (hsupp : ∀ᵐ z ∂ν, distToSigma M (utProj M z) < δ → u z = 0) :
    ∃ φ : ℕ → SmoothScalarSubmodule M ν,
      (∀ k, (φ k).1 ∈ harmSubspace M j) ∧
      Tendsto (fun k => (φ k).1) atTop (𝓝 u) ∧
      Tendsto (fun k => smGradX M (φ k)) atTop (𝓝 G) := by
  let ε : ℕ → ℝ := fun k => δ / (((mollL M hne : ℝ) + 1) * ((k : ℝ) + 1))
  have hL_pos : (0 : ℝ) < (mollL M hne : ℝ) + 1 := by positivity
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.const_mul (δ / ((mollL M hne : ℝ) + 1))
    rw [mul_zero] at h2
    refine h2.congr fun k => by dsimp only [ε]; field_simp
  have hsupp_mollA : ∀ k, ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne (ε k) → u z = 0 := fun k => by
    filter_upwards [hsupp] with z hz hnot
    refine hz (lt_of_lt_of_le (not_le.mp hnot) ?_)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : (mollL M hne : ℝ) ≤ ((mollL M hne : ℝ) + 1) * ((k : ℝ) + 1) := by nlinarith
    dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hmem_sm : ∀ k, mollifyOp M hne hν_chart (ε k) (hε_pos k) u ∈ SmoothScalarSubmodule M ν := fun k => by
    have hP : projHarmonic M j u = u := projHarmonic_eq_self_of_mem M hu_harm
    rw [← hP, ← projHarmonic_mollifyOp_comm M hne hν_chart (hε_pos k) j u]
    refine projHarmonic_mollifyOp_mem_smooth M hne hν_chart (hε_pos k) j u ?_
    filter_upwards [hsupp_mollA k] with z hz hlt
    refine hz fun hm => ?_
    have hL_eq : (mollL M hne : ℝ) = (mollK M hne : ℝ) + 2 := by unfold mollL; push_cast; rfl
    have hm' : ((mollK M hne : ℝ) + 2) * ε k ≤ distToSigma M (utProj M z) := by rw [← hL_eq]; exact hm
    have := hε_pos k; linarith
  let φ : ℕ → SmoothScalarSubmodule M ν := fun k => ⟨mollifyOp M hne hν_chart (ε k) (hε_pos k) u, hmem_sm k⟩
  refine ⟨φ, fun k => ?_, mollifyOp_tendsto_L2 M hne hν_chart hε_pos hε_zero u, ?_⟩
  · have hP : projHarmonic M j u = u := projHarmonic_eq_self_of_mem M hu_harm
    change mollifyOp M hne hν_chart (ε k) (hε_pos k) u ∈ harmSubspace M j
    rw [← hP, ← projHarmonic_mollifyOp_comm M hne hν_chart (hε_pos k) j u]
    exact projHarmonic_mem M j _
  · have hgrad_eq : ∀ k, smGradX M (φ k) = mollifyVecOp M hne hν_chart (ε k) (hε_pos k) G := fun k => by
      have h1 := hasWeakGrad_smoothScalar M hne hν_chart (φ k)
      have h2 := hasWeakGrad_mollifyOp M hne hν_chart (hε_pos k) u (hsupp_mollA k)
      have h3 := hasWeakGrad_unique M hne hν_chart h1 h2
      rw [h3]; exact mollifyGradOp_eq_mollifyVecOp_of_hasWeakGrad M hne hν_chart (hε_pos k) h
    simp_rw [hgrad_eq]
    exact mollifyVecOp_tendsto_L2 M hne hν_chart hε_pos hε_zero G

end RadialMollifierHarm

end PolyhedralBilliards

end
