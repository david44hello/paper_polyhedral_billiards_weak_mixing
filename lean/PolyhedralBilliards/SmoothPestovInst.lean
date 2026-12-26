-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovModes

/-!
# Instantiation of `FlatPestovSystem` on `C_c^∞(SM°)` (Section 3, Lemma 3.1(a)–(b))

Defines the six chart-independent differential operators `smX`, `smXVec`, `smGradPerp`, `smGradV`,
`smDivV`, `smLapV` (and full spatial gradient `smGradX`) on `SmoothScalarSubmodule M ν` and
`SmoothTanVecSubmodule M ν`, proves `HasWeakGrad M u.1 (smGradX u)`, verifies `X_skew`,
`X_vec_skew` (via finite partition of unity + `ibp_euclidean`), `gradV_adj` (via
`SphereHarmonics.integral_sphere_gradV_eq_neg_divV`), and the pointwise Pestov identities
`(3.4)–(3.6)`, yielding `mfdPestovSystem : FlatPestovSystem d (SmoothScalarSubmodule M ν) (SmoothTanVecSubmodule M ν)`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section SmoothPestovInst

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Degree-0 homogeneous extension of spherical divergence: `divV0 Z y w = ‖w‖ * divV Z y w`.
    Equals `divV Z y v` on `S^{d-1}` (`‖v‖ = 1`) and is degree-0 homogeneous in `w` whenever `Z` is. -/
noncomputable def divV0 {d : ℕ} (Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ)
    (y w : EuclideanVec d) : ℂ :=
  (‖w‖ : ℂ) * divV Z y w

lemma divV0_eq_sum_gradV0 {d : ℕ} (Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ)
    (y w : EuclideanVec d) :
    divV0 Z y w = ∑ a : Fin d, gradV0 (fun y' z => Z y' z a) y w a := by
  unfold divV0 divV gradV0 gradV
  rw [Finset.mul_sum]

lemma divV0_of_norm_eq_one {d : ℕ} (Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ)
    {y v : EuclideanVec d} (hv : ‖v‖ = 1) :
    divV0 Z y v = divV Z y v := by
  simp [divV0, hv]

lemma isHomogZeroV_divV0 {d : ℕ} {Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ}
    (hZ : ∀ a, IsHomogZeroV (fun y w => Z y w a)) :
    IsHomogZeroV (divV0 Z) := by
  intro y w hw0 r hr
  rw [divV0_eq_sum_gradV0, divV0_eq_sum_gradV0]
  refine Finset.sum_congr rfl fun a _ => isHomogZeroV_gradV0 (hZ a) a y w hw0 r hr

lemma contDiffAt_divV0_top {d : ℕ} {Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ}
    {x v : EuclideanVec d} (hv0 : v ≠ 0)
    (hZ : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun y w => Z y w a)) (x, v)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (divV0 Z)) (x, v) := by
  have heq : Function.uncurry (divV0 Z) = fun p => ∑ a : Fin d, gradV0 (fun y w => Z y w a) p.1 p.2 a := by
    ext ⟨y, w⟩; exact divV0_eq_sum_gradV0 Z y w
  rw [heq]
  exact ContDiffAt.sum fun a _ => contDiffAt_gradV0_top hv0 (hZ a) a

/-! ### Raw Pointwise Differential Operators in the `frameChart` Frame -/

/-- Pointwise spatial gradient `∇_x u` in the `frameChart` frame. -/
noncomputable def rawGradX (u : UnitTangent M → ℂ) (z : UnitTangent M) : EuclideanSpace ℂ (Fin d) :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  WithLp.toLp 2 (fun a : Fin d => gradX (chartExtScalar M c hc u) (c.toFun (utProj M z).1) (frameVel M z).1 a)

/-- Pointwise geodesic derivative `X u` in the `frameChart` frame. -/
noncomputable def rawX (u : UnitTangent M → ℂ) (z : UnitTangent M) : ℂ :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  geodesicX (chartExtScalar M c hc u) (c.toFun (utProj M z).1) (frameVel M z).1

/-- Pointwise transverse spatial gradient `∇^⊥ u` in the `frameChart` frame. -/
noncomputable def rawGradPerp (u : UnitTangent M → ℂ) (z : UnitTangent M) : EuclideanSpace ℂ (Fin d) :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  WithLp.toLp 2 (fun a : Fin d => gradPerp (chartExtScalar M c hc u) (c.toFun (utProj M z).1) (frameVel M z).1 a)

/-- Pointwise spherical gradient `∇^v u` in the `frameChart` frame. -/
noncomputable def rawGradV (u : UnitTangent M → ℂ) (z : UnitTangent M) : EuclideanSpace ℂ (Fin d) :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  WithLp.toLp 2 (fun a : Fin d => gradV0 (chartExtScalar M c hc u) (c.toFun (utProj M z).1) (frameVel M z).1 a)

/-- Pointwise geodesic derivative `X_vec Z` of a covariant vector field `Z` in the `frameChart` frame. -/
noncomputable def rawXVec (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) (z : UnitTangent M) :
    EuclideanSpace ℂ (Fin d) :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  WithLp.toLp 2 (fun a : Fin d => geodesicX_vec (chartExtVec M c hc Z) (c.toFun (utProj M z).1) (frameVel M z).1 a)

/-- Pointwise spherical divergence `div_v Z` in the `frameChart` frame. -/
noncomputable def rawDivV (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) (z : UnitTangent M) : ℂ :=
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  divV0 (chartExtVec M c hc Z) (c.toFun (utProj M z).1) (frameVel M z).1

/-- Pointwise spherical Laplacian `Δ_v u := div_v (∇^v u)` in the `frameChart` frame. -/
noncomputable def rawLapV (u : UnitTangent M → ℂ) (z : UnitTangent M) : ℂ :=
  rawDivV M (rawGradV M u) z

/-! ### Chart independence for the seven operators -/

private lemma chart_vel_from_frame {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y : EuclideanVec d} (hy : y ∈ c.target) {w : EuclideanVec d} (hw : w ≠ 0) :
    let z := utChartInv M c hc y hy (normSphere w hw)
    let R := frameToChartRot M c z
    orthApply R (frameVel M z).1 = (normSphere w hw).1 := by
  intro z R
  have hzc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have htr := utChartEquiv_transition M (frameChart M (utProj M z)) c
    (frameChart_mem M (utProj M z)) hc z (mem_frameChart_source M (utProj M z)) hzc
  have hvel : (utChartEquiv M c hc ⟨z, hzc⟩).2 = normSphere w hw := by
    unfold z utChartInv; rw [utChartEquiv_utMk_self]
  rw [hvel] at htr
  exact (congrArg Subtype.val htr).symm

lemma chartExtVec_rawGradX {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) (a : Fin d) :
    chartExtVec M c hc (rawGradX M u) y w a = gradX (chartExtScalar M c hc u) y w a := by
  set z := utChartInv M c hc y hy (normSphere w hw)
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  have hxc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have hto_c : c.toFun (utProj M z).1 = y := c.right_inv y hy
  have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = (normSphere w hw).1 :=
    chart_vel_from_frame M hc hy hw
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
  have hnw0 : (normSphere w hw).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (normSphere w hw).2; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨t, haff, hev_x, _⟩ := chartExtScalar_transition M hc₀ hc hx₀ hxc u
  have hdiff_c : DifferentiableAt ℝ (fun y' => chartExtScalar M c hc u y' (normSphere w hw).1) y := by
    have hcd := (hu.2 c hc).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod hy hnw0))
    exact differentiableAt_first (chartExtScalar M c hc u) (hcd.differentiableAt (by simp))
  have hgrad_unit : gradX (chartExtScalar M c hc u) y (normSphere w hw).1 a =
      orthApplyC (frameToChartRot M c z) (rawGradX M u z) a := by
    have h1 := gradX_orth_conj (u₁ := chartExtScalar M c₀ hc₀ u) (u₂ := chartExtScalar M c hc u)
      (R := chartRot M c₀ c (utProj M z).1) (t := t) (x := c₀.toFun (utProj M z).1) (w := (frameVel M z).1)
      (by rw [show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v, ← haff, hto_c]; exact hdiff_c)
      (hev_x _ hv0) a
    rw [← haff, hto_c, show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v] at h1
    exact h1
  have hhom : gradX (chartExtScalar M c hc u) y (normSphere w hw).1 a =
      gradX (chartExtScalar M c hc u) y w a :=
    isHomogZeroV_gradX (isHomogZeroV_chartExtScalar M c hc u) a y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
  simp only [chartExtVec, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  rw [← hhom, hgrad_unit]

lemma chartExtScalar_rawX {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) :
    chartExtScalar M c hc (rawX M u) y w = geodesicX (chartExtScalar M c hc u) y w := by
  set z := utChartInv M c hc y hy (normSphere w hw)
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  have hxc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have hto_c : c.toFun (utProj M z).1 = y := c.right_inv y hy
  have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = (normSphere w hw).1 :=
    chart_vel_from_frame M hc hy hw
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
  have hnw0 : (normSphere w hw).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (normSphere w hw).2; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨t, haff, hev_x, _⟩ := chartExtScalar_transition M hc₀ hc hx₀ hxc u
  have hdiff_c : DifferentiableAt ℝ (fun y' => chartExtScalar M c hc u y' (normSphere w hw).1) y := by
    have hcd := (hu.2 c hc).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod hy hnw0))
    exact differentiableAt_first (chartExtScalar M c hc u) (hcd.differentiableAt (by simp))
  have hX_unit : geodesicX (chartExtScalar M c hc u) y (normSphere w hw).1 = rawX M u z := by
    have h1 := geodesicX_orth_conj (u₁ := chartExtScalar M c₀ hc₀ u) (u₂ := chartExtScalar M c hc u)
      (R := chartRot M c₀ c (utProj M z).1) (t := t) (x := c₀.toFun (utProj M z).1) (w := (frameVel M z).1)
      (by rw [show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v, ← haff, hto_c]; exact hdiff_c)
      (hev_x _ hv0)
    rw [← haff, hto_c, show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v] at h1
    exact h1
  have hhom : geodesicX (chartExtScalar M c hc u) y (normSphere w hw).1 =
      geodesicX (chartExtScalar M c hc u) y w :=
    isHomogZeroV_geodesicX (isHomogZeroV_chartExtScalar M c hc u) y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
  simp only [chartExtScalar, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  rw [← hhom, hX_unit]

lemma chartExtVec_rawGradPerp {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) (a : Fin d) :
    chartExtVec M c hc (rawGradPerp M u) y w a = gradPerp (chartExtScalar M c hc u) y w a := by
  set z := utChartInv M c hc y hy (normSphere w hw)
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  have hxc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have hto_c : c.toFun (utProj M z).1 = y := c.right_inv y hy
  have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = (normSphere w hw).1 :=
    chart_vel_from_frame M hc hy hw
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
  have hnw0 : (normSphere w hw).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (normSphere w hw).2; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨t, haff, hev_x, _⟩ := chartExtScalar_transition M hc₀ hc hx₀ hxc u
  have hdiff_c : DifferentiableAt ℝ (fun y' => chartExtScalar M c hc u y' (normSphere w hw).1) y := by
    have hcd := (hu.2 c hc).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod hy hnw0))
    exact differentiableAt_first (chartExtScalar M c hc u) (hcd.differentiableAt (by simp))
  have hp_unit : gradPerp (chartExtScalar M c hc u) y (normSphere w hw).1 a =
      orthApplyC (frameToChartRot M c z) (rawGradPerp M u z) a := by
    have h1 := gradPerp_orth_conj (u₁ := chartExtScalar M c₀ hc₀ u) (u₂ := chartExtScalar M c hc u)
      (R := chartRot M c₀ c (utProj M z).1) (t := t) (x := c₀.toFun (utProj M z).1) (w := (frameVel M z).1)
      (by rw [show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v, ← haff, hto_c]; exact hdiff_c)
      (hev_x _ hv0) a
    rw [← haff, hto_c, show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v] at h1
    exact h1
  have hhom : gradPerp (chartExtScalar M c hc u) y (normSphere w hw).1 a =
      gradPerp (chartExtScalar M c hc u) y w a := by
    unfold gradPerp
    have hgx := isHomogZeroV_gradX (isHomogZeroV_chartExtScalar M c hc u) a y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
    have hX := isHomogZeroV_geodesicX (isHomogZeroV_chartExtScalar M c hc u) y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
    have huc := unitCoord_smul (v := w) (inv_pos.mpr (norm_pos_iff.mpr hw)) a
    dsimp only at hgx
    change gradX (chartExtScalar M c hc u) y (‖w‖⁻¹ • w) a -
        geodesicX (chartExtScalar M c hc u) y (‖w‖⁻¹ • w) * (unitCoord (‖w‖⁻¹ • w) a : ℂ) = _
    rw [hgx, hX, huc]
  simp only [chartExtVec, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  rw [← hhom, hp_unit]

lemma chartExtVec_rawGradV {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) (a : Fin d) :
    chartExtVec M c hc (rawGradV M u) y w a = gradV0 (chartExtScalar M c hc u) y w a := by
  set z := utChartInv M c hc y hy (normSphere w hw)
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  have hxc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have hto_c : c.toFun (utProj M z).1 = y := c.right_inv y hy
  have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = (normSphere w hw).1 :=
    chart_vel_from_frame M hc hy hw
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
  have hnw0 : (normSphere w hw).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (normSphere w hw).2; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨t, haff, _, hev_v⟩ := chartExtScalar_transition M hc₀ hc hx₀ hxc u
  have hdiff_c : DifferentiableAt ℝ (fun v' => chartExtScalar M c hc u y v') (normSphere w hw).1 := by
    have hcd := (hu.2 c hc).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod hy hnw0))
    exact differentiableAt_second (chartExtScalar M c hc u) (hcd.differentiableAt (by simp))
  have hv_unit : gradV0 (chartExtScalar M c hc u) y (normSphere w hw).1 a =
      orthApplyC (frameToChartRot M c z) (rawGradV M u z) a := by
    have h1 := gradV0_orth_conj (u₁ := chartExtScalar M c₀ hc₀ u) (u₂ := chartExtScalar M c hc u)
      (R := chartRot M c₀ c (utProj M z).1) (t := t) (x := c₀.toFun (utProj M z).1) (w := (frameVel M z).1)
      (by rw [show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v, ← haff, hto_c]; exact hdiff_c)
      (by rw [← haff]; exact hev_v _ hv0) a
    rw [← haff, hto_c, show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v] at h1
    exact h1
  have hhom : gradV0 (chartExtScalar M c hc u) y (normSphere w hw).1 a =
      gradV0 (chartExtScalar M c hc u) y w a :=
    isHomogZeroV_gradV0 (isHomogZeroV_chartExtScalar M c hc u) a y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
  simp only [chartExtVec, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  rw [← hhom, hv_unit]

lemma chartExtVec_rawXVec {Z : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hZ : IsSmoothCompactTanVec M Z)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) (a : Fin d) :
    chartExtVec M c hc (rawXVec M Z) y w a = geodesicX_vec (chartExtVec M c hc Z) y w a := by
  set z := utChartInv M c hc y hy (normSphere w hw)
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  have hxc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have hto_c : c.toFun (utProj M z).1 = y := c.right_inv y hy
  have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = (normSphere w hw).1 :=
    chart_vel_from_frame M hc hy hw
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
  have hnw0 : (normSphere w hw).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (normSphere w hw).2; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨t, haff, hev_x, _⟩ := chartExtVec_transition M hc₀ hc hx₀ hxc Z
  have hdiff_0 : ∀ b, DifferentiableAt ℝ (fun y' => chartExtVec M c₀ hc₀ Z y' (frameVel M z).1 b) (c₀.toFun (utProj M z).1) :=
    fun b => differentiableAt_first (fun y' v' => chartExtVec M c₀ hc₀ Z y' v' b)
      (((hZ.2.2 c₀ hc₀ b).contDiffAt ((c₀.isOpen_target.prod isOpen_compl_singleton).mem_nhds
        (Set.mk_mem_prod (c₀.mapsTo hx₀) hv0))).differentiableAt (by simp))
  have hdiff_c : ∀ b, DifferentiableAt ℝ (fun y' => chartExtVec M c hc Z y' (normSphere w hw).1 b) y :=
    fun b => differentiableAt_first (fun y' v' => chartExtVec M c hc Z y' v' b)
      (((hZ.2.2 c hc b).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds
        (Set.mk_mem_prod hy hnw0))).differentiableAt (by simp))
  have hXv_unit : geodesicX_vec (chartExtVec M c hc Z) y (normSphere w hw).1 a =
      orthApplyC (frameToChartRot M c z) (rawXVec M Z z) a := by
    have h1 := geodesicX_vec_orth_conj (Z₁ := chartExtVec M c₀ hc₀ Z) (Z₂ := chartExtVec M c hc Z)
      (R := chartRot M c₀ c (utProj M z).1) (t := t) (x := c₀.toFun (utProj M z).1) (w := (frameVel M z).1)
      hdiff_0 (fun b => by rw [show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v, ← haff, hto_c]; exact hdiff_c b)
      (hev_x _ hv0) a
    rw [← haff, hto_c, show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v] at h1
    exact h1
  have hhom : geodesicX_vec (chartExtVec M c hc Z) y (normSphere w hw).1 a =
      geodesicX_vec (chartExtVec M c hc Z) y w a :=
    isHomogZeroV_geodesicX (isHomogZeroV_chartExtVec M c hc Z a) y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
  simp only [chartExtVec, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  rw [← hhom, hXv_unit]

lemma chartExtScalar_rawDivV {Z : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hZ : IsSmoothCompactTanVec M Z)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y w : EuclideanVec d} (hy : y ∈ c.target) (hw : w ≠ 0) :
    chartExtScalar M c hc (rawDivV M Z) y w = divV0 (chartExtVec M c hc Z) y w := by
  set z := utChartInv M c hc y hy (normSphere w hw)
  set c₀ := frameChart M (utProj M z)
  have hc₀ := frameChart_mem M (utProj M z)
  have hx₀ : (utProj M z).1 ∈ c₀.source := mem_frameChart_source M (utProj M z)
  have hxc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc y hy (normSphere w hw)
  have hto_c : c.toFun (utProj M z).1 = y := c.right_inv y hy
  have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = (normSphere w hw).1 :=
    chart_vel_from_frame M hc hy hw
  have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
  have hnw0 : (normSphere w hw).1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp (normSphere w hw).2; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨t, haff, _, hev_v⟩ := chartExtVec_transition M hc₀ hc hx₀ hxc Z
  have hdiff_0 : ∀ b, DifferentiableAt ℝ (fun v' => chartExtVec M c₀ hc₀ Z (c₀.toFun (utProj M z).1) v' b) (frameVel M z).1 :=
    fun b => differentiableAt_second (fun y' v' => chartExtVec M c₀ hc₀ Z y' v' b)
      (((hZ.2.2 c₀ hc₀ b).contDiffAt ((c₀.isOpen_target.prod isOpen_compl_singleton).mem_nhds
        (Set.mk_mem_prod (c₀.mapsTo hx₀) hv0))).differentiableAt (by simp))
  have hdiff_c : ∀ b, DifferentiableAt ℝ (fun v' => chartExtVec M c hc Z y v' b) (normSphere w hw).1 :=
    fun b => differentiableAt_second (fun y' v' => chartExtVec M c hc Z y' v' b)
      (((hZ.2.2 c hc b).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds
        (Set.mk_mem_prod hy hnw0))).differentiableAt (by simp))
  have hdiv_unit : divV0 (chartExtVec M c hc Z) y (normSphere w hw).1 = rawDivV M Z z := by
    rw [divV0_of_norm_eq_one _ (mem_sphere_zero_iff_norm.mp (normSphere w hw).2)]
    unfold rawDivV
    rw [divV0_of_norm_eq_one _ (mem_sphere_zero_iff_norm.mp (frameVel M z).2)]
    have h1 := divV_orth_conj (Z₁ := chartExtVec M c₀ hc₀ Z) (Z₂ := chartExtVec M c hc Z)
      (R := chartRot M c₀ c (utProj M z).1) (t := t) (x := c₀.toFun (utProj M z).1) (w := (frameVel M z).1)
      hdiff_0 (fun b => by rw [show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v, ← haff, hto_c]; exact hdiff_c b)
      (fun b => by rw [← haff]; exact hev_v _ hv0 b)
    rw [← haff, hto_c, show orthApply (chartRot M c₀ c (utProj M z).1) (frameVel M z).1 = (normSphere w hw).1 from hrot_v] at h1
    exact h1
  have hhom : divV0 (chartExtVec M c hc Z) y (normSphere w hw).1 = divV0 (chartExtVec M c hc Z) y w :=
    isHomogZeroV_divV0 (isHomogZeroV_chartExtVec M c hc Z) y w hw ‖w‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hw))
  simp only [chartExtScalar, hy, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  rw [← hhom, hdiv_unit]

/-! ### Closure of `IsSmoothCompactScalar` and `IsSmoothCompactTanVec` under All Six Operators -/

private lemma support_vanish_gradX_on_lt {u : UnitTangent M → ℂ} {δ : ℝ}
    (hsupp : ∀ z : UnitTangent M, distToSigma M (utProj M z) < δ → u z = 0)
    {z : UnitTangent M} (hz : distToSigma M (utProj M z) < δ)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (hxs : (utProj M z).1 ∈ c.source) (w : EuclideanVec d) (hw : w ≠ 0) :
    (fun y => chartExtScalar M c hc u y w) =ᶠ[𝓝 (c.toFun (utProj M z).1)] fun _ => 0 := by
  have hop : IsOpen (c.target ∩ (fun y => regularScale (c.invFun y) M.core.Sigma) ⁻¹' Set.Iio δ) :=
    (continuous_regularScale_pt M.core.Sigma |>.comp_continuousOn c.continuousOn_invFun).isOpen_inter_preimage
      c.isOpen_target isOpen_Iio
  have hmem : c.toFun (utProj M z).1 ∈ c.target ∩ (fun y => regularScale (c.invFun y) M.core.Sigma) ⁻¹' Set.Iio δ := by
    refine ⟨c.mapsTo hxs, ?_⟩; rw [Set.mem_preimage, Set.mem_Iio, c.left_inv _ hxs]; exact hz
  filter_upwards [hop.mem_nhds hmem] with y ⟨hyt, hylt⟩
  simp only [chartExtScalar, hyt, hw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
  exact hsupp _ hylt

lemma isSmoothCompactScalar_rawX {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) :
    IsSmoothCompactScalar M (rawX M u) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, hsupp⟩ := hu.1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hev := support_vanish_gradX_on_lt M hsupp hz c₀ hc₀ hx₀ (frameVel M z).1 hv0
    unfold rawX geodesicX gradX dX
    refine Finset.sum_eq_zero fun a _ => by rw [hev.fderiv_eq]; simp
  · intro c hc
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      c.isOpen_target.prod isOpen_compl_singleton
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    have hev : Function.uncurry (chartExtScalar M c hc (rawX M u)) =ᶠ[𝓝 (y, w)]
        Function.uncurry (geodesicX (chartExtScalar M c hc u)) := by
      filter_upwards [hopen.mem_nhds (Set.mk_mem_prod hy hw)] with ⟨y', w'⟩ ⟨hy', hw'⟩
      exact chartExtScalar_rawX M hu hc hy' hw'
    exact ((contDiffAt_geodesicX_top hw ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hw)))).congr_of_eventuallyEq hev).contDiffWithinAt

lemma isSmoothCompactTanVec_rawGradPerp {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) :
    IsSmoothCompactTanVec M (rawGradPerp M u) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hsupp⟩ := hu.1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hev := support_vanish_gradX_on_lt M hsupp hz c₀ hc₀ hx₀ (frameVel M z).1 hv0
    ext a
    have hfd0 : fderiv ℝ (fun y => chartExtScalar M c₀ hc₀ u y (frameVel M z).1) (c₀.toFun (utProj M z).1) = 0 := by
      rw [hev.fderiv_eq]; simp
    change fderiv ℝ (fun y => chartExtScalar M c₀ hc₀ u y (frameVel M z).1) (c₀.toFun (utProj M z).1) (eVec d a) -
      (∑ b : Fin d, (unitCoord (frameVel M z).1 b : ℂ) *
        fderiv ℝ (fun y => chartExtScalar M c₀ hc₀ u y (frameVel M z).1) (c₀.toFun (utProj M z).1) (eVec d b)) *
        (unitCoord (frameVel M z).1 a : ℂ) = 0
    rw [hfd0]; simp
  · intro z
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    exact gradPerp_tangential _ hv0
  · intro c hc a
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      c.isOpen_target.prod isOpen_compl_singleton
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    have hev : Function.uncurry (fun y' w' => chartExtVec M c hc (rawGradPerp M u) y' w' a) =ᶠ[𝓝 (y, w)]
        Function.uncurry (fun y' w' => gradPerp (chartExtScalar M c hc u) y' w' a) := by
      filter_upwards [hopen.mem_nhds (Set.mk_mem_prod hy hw)] with ⟨y', w'⟩ ⟨hy', hw'⟩
      exact chartExtVec_rawGradPerp M hu hc hy' hw' a
    exact ((contDiffAt_gradPerp_top hw ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hw))) a).congr_of_eventuallyEq hev).contDiffWithinAt

lemma isSmoothCompactTanVec_rawGradV {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) :
    IsSmoothCompactTanVec M (rawGradV M u) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hsupp⟩ := hu.1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hev : (fun w => chartExtScalar M c₀ hc₀ u (c₀.toFun (utProj M z).1) w) =ᶠ[𝓝 (frameVel M z).1] fun _ => 0 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
      have hw0 : w ≠ 0 := hw
      simp only [chartExtScalar, c₀.mapsTo hx₀, hw0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hproj : utProj M (utChartInv M c₀ hc₀ (c₀.toFun (utProj M z).1) (c₀.mapsTo hx₀) (normSphere w hw0)) =
          utProj M z := Subtype.ext (c₀.left_inv _ hx₀)
      exact hsupp _ (show distToSigma M (utProj M _) < δ by rw [hproj]; exact hz)
    ext a
    have hfd0 : fderiv ℝ (fun w => chartExtScalar M c₀ hc₀ u (c₀.toFun (utProj M z).1) w) (frameVel M z).1 = 0 := by
      rw [hev.fderiv_eq]; simp
    change (‖(frameVel M z).1‖ : ℂ) * fderiv ℝ (fun w => chartExtScalar M c₀ hc₀ u (c₀.toFun (utProj M z).1) w) (frameVel M z).1 (eVec d a) = 0
    rw [hfd0]; simp
  · intro z
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hdiff : DifferentiableAt ℝ (fun w => chartExtScalar M c₀ hc₀ u (c₀.toFun (utProj M z).1) w) (frameVel M z).1 :=
      differentiableAt_second (chartExtScalar M c₀ hc₀ u)
        (((hu.2 c₀ hc₀).contDiffAt ((c₀.isOpen_target.prod isOpen_compl_singleton).mem_nhds
          (Set.mk_mem_prod (c₀.mapsTo hx₀) hv0))).differentiableAt (by simp))
    exact gradV0_tangential (isHomogZeroV_chartExtScalar M c₀ hc₀ u) hv0 hdiff
  · intro c hc a
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      c.isOpen_target.prod isOpen_compl_singleton
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    have hev : Function.uncurry (fun y' w' => chartExtVec M c hc (rawGradV M u) y' w' a) =ᶠ[𝓝 (y, w)]
        Function.uncurry (fun y' w' => gradV0 (chartExtScalar M c hc u) y' w' a) := by
      filter_upwards [hopen.mem_nhds (Set.mk_mem_prod hy hw)] with ⟨y', w'⟩ ⟨hy', hw'⟩
      exact chartExtVec_rawGradV M hu hc hy' hw' a
    exact ((contDiffAt_gradV0_top hw ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hw))) a).congr_of_eventuallyEq hev).contDiffWithinAt

lemma isSmoothCompactTanVec_rawXVec {Z : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (hZ : IsSmoothCompactTanVec M Z) :
    IsSmoothCompactTanVec M (rawXVec M Z) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hsupp⟩ := hZ.1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hop : IsOpen (c₀.target ∩ (fun y => regularScale (c₀.invFun y) M.core.Sigma) ⁻¹' Set.Iio δ) :=
      (continuous_regularScale_pt M.core.Sigma |>.comp_continuousOn c₀.continuousOn_invFun).isOpen_inter_preimage
        c₀.isOpen_target isOpen_Iio
    have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ (fun y => regularScale (c₀.invFun y) M.core.Sigma) ⁻¹' Set.Iio δ := by
      refine ⟨c₀.mapsTo hx₀, ?_⟩; rw [Set.mem_preimage, Set.mem_Iio, c₀.left_inv _ hx₀]; exact hz
    ext a
    have hev : (fun y => chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
      filter_upwards [hop.mem_nhds hmem] with y ⟨hyt, hylt⟩
      simp only [chartExtVec, hyt, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hlt : distToSigma M (utProj M (utChartInv M c₀ hc₀ y hyt (normSphere (frameVel M z).1 hv0))) < δ := hylt
      rw [hsupp _ hlt, map_zero]; rfl
    have hfd0 : fderiv ℝ (fun y => chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) (c₀.toFun (utProj M z).1) = 0 := by
      rw [hev.fderiv_eq]; simp
    change ∑ b : Fin d, (unitCoord (frameVel M z).1 b : ℂ) *
      fderiv ℝ (fun y => chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) (c₀.toFun (utProj M z).1) (eVec d b) = 0
    rw [hfd0]; simp
  · intro z
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have htan_y : (fun y => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
      filter_upwards [c₀.isOpen_target.mem_nhds (c₀.mapsTo hx₀)] with y hyt
      set w := utChartInv M c₀ hc₀ y hyt (frameVel M z)
      have hrot_v : orthApply (frameToChartRot M c₀ w) (frameVel M w).1 = (frameVel M z).1 := by
        have := chart_vel_from_frame M hc₀ hyt hv0
        rwa [normSphere_of_norm_eq_one hv0] at this
      have hvec_eq : ∀ a, chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a =
          orthApplyC (frameToChartRot M c₀ w) (Z w) a := fun a => chartExtVec_unit M c₀ hc₀ Z hyt (frameVel M z) a
      simp_rw [hvec_eq, ← hrot_v, sum_orthSphere_orthApplyC, hZ.2.1 w]
    have hdiff_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y => ((frameVel M z).1 a : ℂ) * chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a)
          (c₀.toFun (utProj M z).1) := fun a _ =>
      (differentiableAt_const _).fun_mul (differentiableAt_first (fun y v => chartExtVec M c₀ hc₀ Z y v a)
        (((hZ.2.2 c₀ hc₀ a).contDiffAt ((c₀.isOpen_target.prod isOpen_compl_singleton).mem_nhds
          (Set.mk_mem_prod (c₀.mapsTo hx₀) hv0))).differentiableAt (by simp)))
    have hswap : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * rawXVec M Z z a =
        ∑ b : Fin d, (unitCoord (frameVel M z).1 b : ℂ) *
          fderiv ℝ (fun y => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a)
            (c₀.toFun (utProj M z).1) (eVec d b) := by
      calc ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * rawXVec M Z z a
          = ∑ a : Fin d, ∑ b : Fin d, ((frameVel M z).1 a : ℂ) *
              ((unitCoord (frameVel M z).1 b : ℂ) * gradX (fun y v => chartExtVec M c₀ hc₀ Z y v a) (c₀.toFun (utProj M z).1) (frameVel M z).1 b) :=
            Finset.sum_congr rfl fun a _ => by simp only [rawXVec, PiLp.toLp_apply, geodesicX_vec, geodesicX, Finset.mul_sum]; rfl
        _ = ∑ b : Fin d, ∑ a : Fin d, ((frameVel M z).1 a : ℂ) *
              ((unitCoord (frameVel M z).1 b : ℂ) * gradX (fun y v => chartExtVec M c₀ hc₀ Z y v a) (c₀.toFun (utProj M z).1) (frameVel M z).1 b) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [fderiv_fun_sum hdiff_a]
            have hsum_ev : (∑ a : Fin d, fderiv ℝ (fun y => ((frameVel M z).1 a : ℂ) * chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) (c₀.toFun (utProj M z).1)) (eVec d b) =
                ∑ a : Fin d, fderiv ℝ (fun y => ((frameVel M z).1 a : ℂ) * chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) (c₀.toFun (utProj M z).1) (eVec d b) := by simp
            rw [hsum_ev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hd_a : DifferentiableAt ℝ (fun y => chartExtVec M c₀ hc₀ Z y (frameVel M z).1 a) (c₀.toFun (utProj M z).1) :=
              differentiableAt_first (fun y v => chartExtVec M c₀ hc₀ Z y v a)
                (((hZ.2.2 c₀ hc₀ a).contDiffAt ((c₀.isOpen_target.prod isOpen_compl_singleton).mem_nhds
                  (Set.mk_mem_prod (c₀.mapsTo hx₀) hv0))).differentiableAt (by simp))
            rw [fderiv_const_mul hd_a]; simp [gradX, dX]; ring
    rw [hswap]
    exact Finset.sum_eq_zero fun b _ => by rw [htan_y.fderiv_eq]; simp
  · intro c hc a
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      c.isOpen_target.prod isOpen_compl_singleton
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    have hev : Function.uncurry (fun y' w' => chartExtVec M c hc (rawXVec M Z) y' w' a) =ᶠ[𝓝 (y, w)]
        Function.uncurry (fun y' w' => geodesicX_vec (chartExtVec M c hc Z) y' w' a) := by
      filter_upwards [hopen.mem_nhds (Set.mk_mem_prod hy hw)] with ⟨y', w'⟩ ⟨hy', hw'⟩
      exact chartExtVec_rawXVec M hZ hc hy' hw' a
    exact ((contDiffAt_geodesicX_top hw ((hZ.2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hw)))).congr_of_eventuallyEq hev).contDiffWithinAt

lemma isSmoothCompactScalar_rawDivV {Z : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (hZ : IsSmoothCompactTanVec M Z) :
    IsSmoothCompactScalar M (rawDivV M Z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, hsupp⟩ := hZ.1
    refine ⟨δ, hδ, fun z hz => ?_⟩
    set c₀ := frameChart M (utProj M z)
    have hc₀ := frameChart_mem M (utProj M z)
    have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    unfold rawDivV divV0 divV
    have hzero : ∀ a : Fin d, fderiv ℝ (fun w => chartExtVec M c₀ hc₀ Z (c₀.toFun (utProj M z).1) w a) (frameVel M z).1 (eVec d a) = 0 := fun a => by
      have hev : (fun w => chartExtVec M c₀ hc₀ Z (c₀.toFun (utProj M z).1) w a) =ᶠ[𝓝 (frameVel M z).1] fun _ => 0 := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
        have hw0 : w ≠ 0 := hw
        simp only [chartExtVec, c₀.mapsTo hx₀, hw0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
        have hproj : utProj M (utChartInv M c₀ hc₀ (c₀.toFun (utProj M z).1) (c₀.mapsTo hx₀) (normSphere w hw0)) =
            utProj M z := Subtype.ext (c₀.left_inv _ hx₀)
        rw [hsupp _ (show distToSigma M (utProj M _) < δ by rw [hproj]; exact hz), map_zero]; rfl
      rw [hev.fderiv_eq]; simp
    change (‖(frameVel M z).1‖ : ℂ) * ∑ a : Fin d,
      fderiv ℝ (fun w => chartExtVec M c₀ hc₀ Z (c₀.toFun (utProj M z).1) w a) (frameVel M z).1 (eVec d a) = 0
    simp [hzero]
  · intro c hc
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      c.isOpen_target.prod isOpen_compl_singleton
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    have hev : Function.uncurry (chartExtScalar M c hc (rawDivV M Z)) =ᶠ[𝓝 (y, w)]
        Function.uncurry (divV0 (chartExtVec M c hc Z)) := by
      filter_upwards [hopen.mem_nhds (Set.mk_mem_prod hy hw)] with ⟨y', w'⟩ ⟨hy', hw'⟩
      exact chartExtScalar_rawDivV M hZ hc hy' hw'
    exact ((contDiffAt_divV0_top hw (fun a => (hZ.2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hw)))).congr_of_eventuallyEq hev).contDiffWithinAt

lemma isSmoothCompactScalar_rawLapV {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) :
    IsSmoothCompactScalar M (rawLapV M u) :=
  isSmoothCompactScalar_rawDivV M (isSmoothCompactTanVec_rawGradV M hu)

/-- Key chart formula for `rawLapV`: on `‖v‖ = 1`, `chartExtScalar c (rawLapV u) y v = lapV (chartExtScalar c u) y v`! -/
lemma chartExtScalar_rawLapV_unit {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    {y v : EuclideanVec d} (hy : y ∈ c.target) (hv : ‖v‖ = 1) :
    chartExtScalar M c hc (rawLapV M u) y v = lapV (chartExtScalar M c hc u) y v := by
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; norm_num at hv
  unfold rawLapV
  rw [chartExtScalar_rawDivV M (isSmoothCompactTanVec_rawGradV M hu) hc hy hv0,
    divV0_of_norm_eq_one _ hv]
  have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
  have hev_a : ∀ a, (fun w => chartExtVec M c hc (rawGradV M u) y w a) =ᶠ[𝓝 v]
      fun w => gradV0 (chartExtScalar M c hc u) y w a := fun a => by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
    exact chartExtVec_rawGradV M hu hc hy hw a
  have hdiv_eq : divV (chartExtVec M c hc (rawGradV M u)) y v = divV (gradV0 (chartExtScalar M c hc u)) y v := by
    unfold divV; exact Finset.sum_congr rfl fun a _ => by rw [(hev_a a).fderiv_eq]
  rw [hdiv_eq]
  exact divV_gradV0_eq_lapV (isHomogZeroV_chartExtScalar M c hc u) hv
    (((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hv0))).of_le (WithTop.coe_le_coe.mpr le_top))

/-! ### Linear Operators on `SmoothScalarSubmodule` and `SmoothTanVecSubmodule` -/

section SmoothOperators

variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]

/-- Helper: equality in `SmoothScalarSubmodule` from pointwise equality of smooth representatives! -/
lemma smoothScalar_ext {u v : SmoothScalarSubmodule M ν} (h : smRep M u = smRep M v) : u = v := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [smRep_ae_eq M u, smRep_ae_eq M v] with z hu hv
  rw [hu, hv, h]

/-- Helper: equality in `SmoothTanVecSubmodule` from pointwise equality of smooth representatives! -/
lemma smoothTanVec_ext {Z₁ Z₂ : SmoothTanVecSubmodule M ν} (h : smVecRep M Z₁ = smVecRep M Z₂) : Z₁ = Z₂ := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [smVecRep_ae_eq M Z₁, smVecRep_ae_eq M Z₂] with z h1 h2
  rw [h1, h2, h]

/-- Helper: linearity of Bochner integral over finite sums. -/
lemma integral_sum_finset {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  have hint_sum : ∀ t : Finset ι, (∀ j ∈ t, Integrable (f j) μ) → Integrable (fun a => ∑ j ∈ t, f j a) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [integrable_zero]
    | insert j t' hj iht =>
      intro hft
      have h1 : (fun a => ∑ k ∈ insert j t', f k a) = fun a => f j a + ∑ k ∈ t', f k a := by
        ext a; exact Finset.sum_insert hj
      rw [h1]
      exact (hft j (Finset.mem_insert_self j t')).add (iht fun k hk => hft k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hf_t : ∀ j ∈ t, Integrable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsplit : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsplit, integral_add (hf i (Finset.mem_insert_self i t)) (hint_sum t hf_t), ih hf_t, Finset.sum_insert hi]

/-- Full spatial gradient `smGradX u ∈ Lp ℂ^d 2 ν` for `u : SmoothScalarSubmodule M ν`. -/
lemma rawGradX_memLp {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) :
    MemLp (rawGradX M u) 2 ν := by
  have h1 : MemLp (rawGradPerp M u) 2 ν := memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradPerp M hu)
  have h2 : MemLp (rawX M u) 2 ν := memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hu)
  have h3 : MemLp (fun z : UnitTangent M => rawX M u z • WithLp.toLp 2 (fun a : Fin d => ((frameVel M z).1 a : ℂ))) 2 ν := by
    have hsm : AEStronglyMeasurable (fun z : UnitTangent M =>
        rawX M u z • WithLp.toLp 2 (fun a : Fin d => ((frameVel M z).1 a : ℂ))) ν :=
      h2.aestronglyMeasurable.smul
        (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
          Complex.continuous_ofReal.comp ((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal))).measurable.comp
          (measurable_frameVel M)).aestronglyMeasurable
    refine h2.of_le hsm (Eventually.of_forall fun z => ?_)
    have hv1 : ‖WithLp.toLp 2 (fun a : Fin d => ((frameVel M z).1 a : ℂ))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      have ha : ∀ a, ‖(WithLp.toLp 2 (fun b : Fin d => ((frameVel M z).1 b : ℂ))) a‖ ^ 2 = ((frameVel M z).1 a) ^ 2 := fun a => by
        simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [ha, sum_coord_sq_eq_norm_sq, mem_sphere_zero_iff_norm.mp (frameVel M z).2, one_pow]
    rw [norm_smul, hv1, mul_one]
  have heq : rawGradX M u = fun z => rawGradPerp M u z + rawX M u z • WithLp.toLp 2 (fun a : Fin d => ((frameVel M z).1 a : ℂ)) := by
    ext z a
    simp only [rawGradX, rawGradPerp, rawX, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
      gradPerp, unitCoord_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (frameVel M z).2)]
    ring
  rw [heq]; exact h1.add h3

noncomputable def smGradX (u : SmoothScalarSubmodule M ν) : Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  (rawGradX_memLp M (smRep_smooth M u)).toLp (rawGradX M (smRep M u))

variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
include hne hν_chart

lemma smRep_add (u v : SmoothScalarSubmodule M ν) :
    smRep M (u + v) = fun z => smRep M u z + smRep M v z := by
  have hadd : IsSmoothCompactScalar M (fun z => smRep M u z + smRep M v z) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨δ₁, hδ₁, hs₁⟩ := (smRep_smooth M u).1; obtain ⟨δ₂, hδ₂, hs₂⟩ := (smRep_smooth M v).1
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => by
        dsimp only; rw [hs₁ z (lt_of_lt_of_le hz (min_le_left _ _)), hs₂ z (lt_of_lt_of_le hz (min_le_right _ _)), add_zero]⟩
    · intro c hc
      have heq : Function.uncurry (chartExtScalar M c hc (fun z => smRep M u z + smRep M v z)) =
          fun p => Function.uncurry (chartExtScalar M c hc (smRep M u)) p +
                   Function.uncurry (chartExtScalar M c hc (smRep M v)) p := by
        ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
      rw [heq]; exact ((smRep_smooth M u).2 c hc).add ((smRep_smooth M v).2 c hc)
  refine eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M (u + v)) hadd ?_
  filter_upwards [smRep_ae_eq M (u + v), Lp.coeFn_add u.1 v.1, smRep_ae_eq M u, smRep_ae_eq M v] with z h1 h2 h3 h4
  change smRep M (u + v) z = smRep M u z + smRep M v z
  rw [← h1]; change (u.1 + v.1 : Lp ℂ 2 ν) z = _; rw [h2, Pi.add_apply, h3, h4]

lemma smRep_smul (α : ℂ) (u : SmoothScalarSubmodule M ν) :
    smRep M (α • u) = fun z => α * smRep M u z := by
  have hsm : IsSmoothCompactScalar M (fun z => α * smRep M u z) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := (smRep_smooth M u).1
      exact ⟨δ, hδ, fun z hz => by dsimp only; rw [hs z hz, mul_zero]⟩
    · intro c hc
      have heq : Function.uncurry (chartExtScalar M c hc (fun z => α * smRep M u z)) =
          fun p => α * Function.uncurry (chartExtScalar M c hc (smRep M u)) p := by
        ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
      rw [heq]; exact contDiffOn_const.mul ((smRep_smooth M u).2 c hc)
  refine eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M (α • u)) hsm ?_
  filter_upwards [smRep_ae_eq M (α • u), Lp.coeFn_smul α u.1, smRep_ae_eq M u] with z h1 h2 h3
  rw [← h1]; change (α • u.1 : Lp ℂ 2 ν) z = _; rw [h2, Pi.smul_apply, smul_eq_mul, h3]

lemma smVecRep_add (Z₁ Z₂ : SmoothTanVecSubmodule M ν) :
    smVecRep M (Z₁ + Z₂) = fun z => smVecRep M Z₁ z + smVecRep M Z₂ z := by
  have hadd : IsSmoothCompactTanVec M (fun z => smVecRep M Z₁ z + smVecRep M Z₂ z) := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨δ₁, hδ₁, hs₁⟩ := (smVecRep_smooth M Z₁).1; obtain ⟨δ₂, hδ₂, hs₂⟩ := (smVecRep_smooth M Z₂).1
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => by
        dsimp only; rw [hs₁ z (lt_of_lt_of_le hz (min_le_left _ _)), hs₂ z (lt_of_lt_of_le hz (min_le_right _ _)), add_zero]⟩
    · intro z; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, (smVecRep_smooth M Z₁).2.1 z,
        (smVecRep_smooth M Z₂).2.1 z, add_zero]
    · intro c hc a
      have heq : Function.uncurry (fun y w => chartExtVec M c hc (fun z => smVecRep M Z₁ z + smVecRep M Z₂ z) y w a) =
          fun p => Function.uncurry (fun y w => chartExtVec M c hc (smVecRep M Z₁) y w a) p +
                   Function.uncurry (fun y w => chartExtVec M c hc (smVecRep M Z₂) y w a) p := by
        ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h, map_add]
      rw [heq]; exact ((smVecRep_smooth M Z₁).2.2 c hc a).add ((smVecRep_smooth M Z₂).2.2 c hc a)
  refine eq_of_isSmoothCompactTanVec_ae_eq M hne hν_chart (smVecRep_smooth M (Z₁ + Z₂)) hadd ?_
  filter_upwards [smVecRep_ae_eq M (Z₁ + Z₂), Lp.coeFn_add Z₁.1 Z₂.1, smVecRep_ae_eq M Z₁, smVecRep_ae_eq M Z₂] with z h1 h2 h3 h4
  rw [← h1]; change (Z₁.1 + Z₂.1 : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) z = _; rw [h2, Pi.add_apply, h3, h4]

lemma smVecRep_smul (α : ℂ) (Z : SmoothTanVecSubmodule M ν) :
    smVecRep M (α • Z) = fun z => α • smVecRep M Z z := by
  have hsm : IsSmoothCompactTanVec M (fun z => α • smVecRep M Z z) := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := (smVecRep_smooth M Z).1
      exact ⟨δ, hδ, fun z hz => by dsimp only; rw [hs z hz, smul_zero]⟩
    · intro z
      have : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (α • smVecRep M Z z) a =
          α * ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * smVecRep M Z z a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp [PiLp.smul_apply]; ring
      rw [this, (smVecRep_smooth M Z).2.1 z, mul_zero]
    · intro c hc a
      have heq : Function.uncurry (fun y w => chartExtVec M c hc (fun z => α • smVecRep M Z z) y w a) =
          fun p => α * Function.uncurry (fun y w => chartExtVec M c hc (smVecRep M Z) y w a) p := by
        ext ⟨y, w⟩; by_cases h' : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h', map_smul]
      rw [heq]; exact contDiffOn_const.mul ((smVecRep_smooth M Z).2.2 c hc a)
  refine eq_of_isSmoothCompactTanVec_ae_eq M hne hν_chart (smVecRep_smooth M (α • Z)) hsm ?_
  filter_upwards [smVecRep_ae_eq M (α • Z), Lp.coeFn_smul α Z.1, smVecRep_ae_eq M Z] with z h1 h2 h3
  rw [← h1]; change (α • Z.1 : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) z = _; rw [h2, Pi.smul_apply, h3]

/-- Linear geodesic derivative `X` on `SmoothScalarSubmodule M ν`. -/
noncomputable def smX : SmoothScalarSubmodule M ν →ₗ[ℂ] SmoothScalarSubmodule M ν where
  toFun u := mkSmoothScalar M (rawX M (smRep M u)) (isSmoothCompactScalar_rawX M (smRep_smooth M u))
  map_add' u v := by
    apply smoothScalar_ext M
    conv_rhs => rw [smRep_add M hne hν_chart]
    rw [smRep_mkSmoothScalar M hne hν_chart, smRep_mkSmoothScalar M hne hν_chart, smRep_mkSmoothScalar M hne hν_chart]
    ext z
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ (((smRep_smooth M u).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hdv : DifferentiableAt ℝ (fun y => chartExtScalar M c hc (smRep M v) y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ (((smRep_smooth M v).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hadd_fn : (fun y => chartExtScalar M c hc (smRep M (u + v)) y (frameVel M z).1) =
        fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1 + chartExtScalar M c hc (smRep M v) y (frameVel M z).1 := by
      ext y; rw [smRep_add M hne hν_chart]; by_cases h : y ∈ c.target ∧ (frameVel M z).1 ≠ 0 <;> simp [chartExtScalar, h]
    unfold rawX geodesicX gradX dX
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (unitCoord (frameVel M z).1 a : ℂ) * fderiv ℝ (fun y => chartExtScalar M c hc (smRep M (u + v)) y (frameVel M z).1) _ (eVec d a) = _
    rw [hadd_fn, fderiv_fun_add hdu hdv]; simp [mul_add]; dsimp only [c]
  map_smul' α u := by
    apply smoothScalar_ext M
    rw [RingHom.id_apply]
    conv_rhs => rw [smRep_smul M hne hν_chart]
    rw [smRep_mkSmoothScalar M hne hν_chart, smRep_mkSmoothScalar M hne hν_chart]
    ext z
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ (((smRep_smooth M u).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hsm_fn : (fun y => chartExtScalar M c hc (smRep M (α • u)) y (frameVel M z).1) =
        fun y => α * chartExtScalar M c hc (smRep M u) y (frameVel M z).1 := by
      ext y; rw [smRep_smul M hne hν_chart]; by_cases h : y ∈ c.target ∧ (frameVel M z).1 ≠ 0 <;> simp [chartExtScalar, h]
    unfold rawX geodesicX gradX dX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (unitCoord (frameVel M z).1 a : ℂ) * fderiv ℝ (fun y => chartExtScalar M c hc (smRep M (α • u)) y (frameVel M z).1) _ (eVec d a) = _
    rw [hsm_fn, fderiv_const_mul hdu α]; simp; ring

/-- Linear transverse gradient `∇^⊥` from `SmoothScalarSubmodule` to `SmoothTanVecSubmodule`. -/
noncomputable def smGradPerp : SmoothScalarSubmodule M ν →ₗ[ℂ] SmoothTanVecSubmodule M ν where
  toFun u := mkSmoothTanVec M (rawGradPerp M (smRep M u)) (isSmoothCompactTanVec_rawGradPerp M (smRep_smooth M u))
  map_add' u v := by
    apply smoothTanVec_ext M
    conv_rhs => rw [smVecRep_add M hne hν_chart]
    rw [smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ (((smRep_smooth M u).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hdv : DifferentiableAt ℝ (fun y => chartExtScalar M c hc (smRep M v) y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ (((smRep_smooth M v).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hadd_fn : (fun y => chartExtScalar M c hc (smRep M (u + v)) y (frameVel M z).1) =
        fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1 + chartExtScalar M c hc (smRep M v) y (frameVel M z).1 := by
      ext y; rw [smRep_add M hne hν_chart]; by_cases h : y ∈ c.target ∧ (frameVel M z).1 ≠ 0 <;> simp [chartExtScalar, h]
    simp only [rawGradPerp, PiLp.add_apply, PiLp.toLp_apply, gradPerp, geodesicX, gradX, dX]
    have hfd : fderiv ℝ (fun y => chartExtScalar M c hc (smRep M (u + v)) y (frameVel M z).1) (c.toFun (utProj M z).1) =
        fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) +
        fderiv ℝ (fun y => chartExtScalar M c hc (smRep M v) y (frameVel M z).1) (c.toFun (utProj M z).1) := by
      rw [hadd_fn]; exact fderiv_fun_add hdu hdv
    rw [hfd]
    have hadd_ev : ∀ w, (fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) +
        fderiv ℝ (fun y => chartExtScalar M c hc (smRep M v) y (frameVel M z).1) (c.toFun (utProj M z).1)) w =
        fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) w +
        fderiv ℝ (fun y => chartExtScalar M c hc (smRep M v) y (frameVel M z).1) (c.toFun (utProj M z).1) w := fun _ => rfl
    simp_rw [hadd_ev, mul_add, Finset.sum_add_distrib, add_mul]; ring
  map_smul' α u := by
    apply smoothTanVec_ext M
    rw [RingHom.id_apply]
    conv_rhs => rw [smVecRep_smul M hne hν_chart]
    rw [smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ (((smRep_smooth M u).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hsm_fn : (fun y => chartExtScalar M c hc (smRep M (α • u)) y (frameVel M z).1) =
        fun y => α * chartExtScalar M c hc (smRep M u) y (frameVel M z).1 := by
      ext y; rw [smRep_smul M hne hν_chart]; by_cases h : y ∈ c.target ∧ (frameVel M z).1 ≠ 0 <;> simp [chartExtScalar, h]
    simp only [rawGradPerp, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, gradPerp, geodesicX, gradX, dX]
    have hfd : fderiv ℝ (fun y => chartExtScalar M c hc (smRep M (α • u)) y (frameVel M z).1) (c.toFun (utProj M z).1) =
        α • fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) := by
      rw [hsm_fn]; exact fderiv_const_mul hdu α
    rw [hfd]
    have hsm_ev : ∀ w, (α • fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1)) w =
        α * fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) w := fun _ => rfl
    simp_rw [hsm_ev]
    have hsum : ∑ b : Fin d, (unitCoord (frameVel M z).1 b : ℂ) *
        (α * fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d b)) =
        α * ∑ b : Fin d, (unitCoord (frameVel M z).1 b : ℂ) *
          fderiv ℝ (fun y => chartExtScalar M c hc (smRep M u) y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d b) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsum]; ring

/-- Linear spherical gradient `∇^v` from `SmoothScalarSubmodule` to `SmoothTanVecSubmodule`. -/
noncomputable def smGradV : SmoothScalarSubmodule M ν →ₗ[ℂ] SmoothTanVecSubmodule M ν where
  toFun u := mkSmoothTanVec M (rawGradV M (smRep M u)) (isSmoothCompactTanVec_rawGradV M (smRep_smooth M u))
  map_add' u v := by
    apply smoothTanVec_ext M
    conv_rhs => rw [smVecRep_add M hne hν_chart]
    rw [smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun w => chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w) (frameVel M z).1 :=
      differentiableAt_second _ (((smRep_smooth M u).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hdv : DifferentiableAt ℝ (fun w => chartExtScalar M c hc (smRep M v) (c.toFun (utProj M z).1) w) (frameVel M z).1 :=
      differentiableAt_second _ (((smRep_smooth M v).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hadd_fn : (fun w => chartExtScalar M c hc (smRep M (u + v)) (c.toFun (utProj M z).1) w) =
        fun w => chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w +
                 chartExtScalar M c hc (smRep M v) (c.toFun (utProj M z).1) w := by
      ext w; rw [smRep_add M hne hν_chart]; by_cases h : c.toFun (utProj M z).1 ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
    simp only [rawGradV, PiLp.add_apply, PiLp.toLp_apply, gradV0, gradV]
    rw [hadd_fn, fderiv_fun_add hdu hdv]; simp [mul_add]; dsimp only [c]
  map_smul' α u := by
    apply smoothTanVec_ext M
    rw [RingHom.id_apply]
    conv_rhs => rw [smVecRep_smul M hne hν_chart]
    rw [smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun w => chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w) (frameVel M z).1 :=
      differentiableAt_second _ (((smRep_smooth M u).2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hsm_fn : (fun w => chartExtScalar M c hc (smRep M (α • u)) (c.toFun (utProj M z).1) w) =
        fun w => α * chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w := by
      ext w; rw [smRep_smul M hne hν_chart]; by_cases h : c.toFun (utProj M z).1 ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
    simp only [rawGradV, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, gradV0, gradV]
    rw [hsm_fn, fderiv_const_mul hdu α]
    change (‖(frameVel M z).1‖ : ℂ) * (α * fderiv ℝ (fun w => chartExtScalar M c hc (smRep M u) (c.toFun (utProj M z).1) w) (frameVel M z).1 (eVec d a)) = _
    dsimp only [c]; ring

/-- Linear vector geodesic derivative `X_vec` on `SmoothTanVecSubmodule`. -/
noncomputable def smXVec : SmoothTanVecSubmodule M ν →ₗ[ℂ] SmoothTanVecSubmodule M ν where
  toFun Z := mkSmoothTanVec M (rawXVec M (smVecRep M Z)) (isSmoothCompactTanVec_rawXVec M (smVecRep_smooth M Z))
  map_add' Z₁ Z₂ := by
    apply smoothTanVec_ext M
    conv_rhs => rw [smVecRep_add M hne hν_chart]
    rw [smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hd1 : DifferentiableAt ℝ (fun y => chartExtVec M c hc (smVecRep M Z₁) y (frameVel M z).1 a) (c.toFun (utProj M z).1) :=
      differentiableAt_first (fun y v => chartExtVec M c hc (smVecRep M Z₁) y v a)
        (((smVecRep_smooth M Z₁).2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hd2 : DifferentiableAt ℝ (fun y => chartExtVec M c hc (smVecRep M Z₂) y (frameVel M z).1 a) (c.toFun (utProj M z).1) :=
      differentiableAt_first (fun y v => chartExtVec M c hc (smVecRep M Z₂) y v a)
        (((smVecRep_smooth M Z₂).2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hadd_fn : (fun y => chartExtVec M c hc (smVecRep M (Z₁ + Z₂)) y (frameVel M z).1 a) =
        fun y => chartExtVec M c hc (smVecRep M Z₁) y (frameVel M z).1 a +
                 chartExtVec M c hc (smVecRep M Z₂) y (frameVel M z).1 a := by
      ext y; rw [smVecRep_add M hne hν_chart]; by_cases h : y ∈ c.target ∧ (frameVel M z).1 ≠ 0 <;> simp [chartExtVec, h, map_add]
    simp only [rawXVec, PiLp.add_apply, PiLp.toLp_apply, geodesicX_vec, geodesicX, gradX, dX]
    rw [hadd_fn, fderiv_fun_add hd1 hd2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (unitCoord (frameVel M z).1 b : ℂ) *
      (fderiv ℝ (fun y => chartExtVec M c hc (smVecRep M Z₁) y (frameVel M z).1 a) (c.toFun (utProj M z).1) (eVec d b) +
       fderiv ℝ (fun y => chartExtVec M c hc (smVecRep M Z₂) y (frameVel M z).1 a) (c.toFun (utProj M z).1) (eVec d b)) = _
    dsimp only [c]; ring
  map_smul' α Z := by
    apply smoothTanVec_ext M
    rw [RingHom.id_apply]
    conv_rhs => rw [smVecRep_smul M hne hν_chart]
    rw [smVecRep_mkSmoothTanVec M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hd1 : DifferentiableAt ℝ (fun y => chartExtVec M c hc (smVecRep M Z) y (frameVel M z).1 a) (c.toFun (utProj M z).1) :=
      differentiableAt_first (fun y v => chartExtVec M c hc (smVecRep M Z) y v a)
        (((smVecRep_smooth M Z).2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hsm_fn : (fun y => chartExtVec M c hc (smVecRep M (α • Z)) y (frameVel M z).1 a) =
        fun y => α * chartExtVec M c hc (smVecRep M Z) y (frameVel M z).1 a := by
      ext y; rw [smVecRep_smul M hne hν_chart]; by_cases h : y ∈ c.target ∧ (frameVel M z).1 ≠ 0 <;> simp [chartExtVec, h, map_smul]
    simp only [rawXVec, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, geodesicX_vec, geodesicX, gradX, dX]
    rw [hsm_fn, fderiv_const_mul hd1 α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by simp; ring

/-- Linear spherical divergence `div_v` from `SmoothTanVecSubmodule` to `SmoothScalarSubmodule`. -/
noncomputable def smDivV : SmoothTanVecSubmodule M ν →ₗ[ℂ] SmoothScalarSubmodule M ν where
  toFun Z := mkSmoothScalar M (rawDivV M (smVecRep M Z)) (isSmoothCompactScalar_rawDivV M (smVecRep_smooth M Z))
  map_add' Z₁ Z₂ := by
    apply smoothScalar_ext M
    conv_rhs => rw [smRep_add M hne hν_chart]
    rw [smRep_mkSmoothScalar M hne hν_chart, smRep_mkSmoothScalar M hne hν_chart, smRep_mkSmoothScalar M hne hν_chart]
    ext z
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    simp only [Pi.add_apply, rawDivV, divV0, divV]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    have hd1 : DifferentiableAt ℝ (fun w => chartExtVec M c hc (smVecRep M Z₁) (c.toFun (utProj M z).1) w a) (frameVel M z).1 :=
      differentiableAt_second (fun y v => chartExtVec M c hc (smVecRep M Z₁) y v a)
        (((smVecRep_smooth M Z₁).2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hd2 : DifferentiableAt ℝ (fun w => chartExtVec M c hc (smVecRep M Z₂) (c.toFun (utProj M z).1) w a) (frameVel M z).1 :=
      differentiableAt_second (fun y v => chartExtVec M c hc (smVecRep M Z₂) y v a)
        (((smVecRep_smooth M Z₂).2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hadd_fn : (fun w => chartExtVec M c hc (smVecRep M (Z₁ + Z₂)) (c.toFun (utProj M z).1) w a) =
        fun w => chartExtVec M c hc (smVecRep M Z₁) (c.toFun (utProj M z).1) w a +
                 chartExtVec M c hc (smVecRep M Z₂) (c.toFun (utProj M z).1) w a := by
      ext w; rw [smVecRep_add M hne hν_chart]; by_cases h : c.toFun (utProj M z).1 ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h, map_add]
    rw [hadd_fn, fderiv_fun_add hd1 hd2]; dsimp only [c]; rfl
  map_smul' α Z := by
    apply smoothScalar_ext M
    rw [RingHom.id_apply]
    conv_rhs => rw [smRep_smul M hne hν_chart]
    rw [smRep_mkSmoothScalar M hne hν_chart, smRep_mkSmoothScalar M hne hν_chart]
    ext z
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    simp only [Pi.smul_apply, smul_eq_mul, rawDivV, divV0, divV]
    rw [mul_left_comm]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd1 : DifferentiableAt ℝ (fun w => chartExtVec M c hc (smVecRep M Z) (c.toFun (utProj M z).1) w a) (frameVel M z).1 :=
      differentiableAt_second (fun y v => chartExtVec M c hc (smVecRep M Z) y v a)
        (((smVecRep_smooth M Z).2.2 c hc a).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hsm_fn : (fun w => chartExtVec M c hc (smVecRep M (α • Z)) (c.toFun (utProj M z).1) w a) =
        fun w => α * chartExtVec M c hc (smVecRep M Z) (c.toFun (utProj M z).1) w a := by
      ext w; rw [smVecRep_smul M hne hν_chart]; by_cases h : c.toFun (utProj M z).1 ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h, map_smul]
    rw [hsm_fn, fderiv_const_mul hd1 α]; dsimp only [c]; rfl

/-- Linear spherical Laplacian `Δ_v := div_v ∘ ∇^v` on `SmoothScalarSubmodule`. -/
noncomputable def smLapV : SmoothScalarSubmodule M ν →ₗ[ℂ] SmoothScalarSubmodule M ν :=
  (smDivV M hne hν_chart).comp (smGradV M hne hν_chart)

/-- Every `u : SmoothScalarSubmodule M ν` satisfies `HasWeakGrad M u.1 (smGradX M u)`! -/
theorem hasWeakGrad_smoothScalar (u : SmoothScalarSubmodule M ν) :
    HasWeakGrad M u.1 (smGradX M u) := by
  have : NeZero d := neZero_of_two_le hd
  intro c hc φ hφ_cd hφ_supp hφ_sub g hg a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  set u_rep := smRep M u
  have hu := smRep_smooth M u
  have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
  have hpb_u : ∀ᵐ q ∂μc, chartPullbackFn M c hc u.1 q = chartExtScalar M c hc u_rep q.1 q.2.1 := by
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (smRep_ae_eq M u)] with q hq
    rw [hq]
    by_cases hy : q.1 ∈ c.target
    · simp only [chartPullbackFn, hy, ↓reduceDIte]
      exact (chartExtScalar_unit M c hc u_rep hy q.2).symm
    · simp [chartPullbackFn, chartExtScalar, hy]
  have hpb_G : ∀ᵐ q ∂μc, vecChartPullback M c hc (smGradX M u) q a =
      gradX (chartExtScalar M c hc u_rep) q.1 q.2.1 a := by
    filter_upwards [vecChartPullback_ae_eq M hne hν_chart c hc (MemLp.coeFn_toLp (rawGradX_memLp M hu)),
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict c.target) (ν := sphereProbMeasure d)).ae
        (ae_restrict_mem c.isOpen_target.measurableSet)] with q hq hy
    change (vecChartPullback M c hc ((rawGradX_memLp M hu).toLp (rawGradX M u_rep)) q).ofLp a = _
    rw [hq]
    have hv0 : q.2.1 ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.mp q.2.2; rw [h, norm_zero] at this; norm_num at this
    simp only [vecChartPullback, hy, ↓reduceDIte]
    have h1 := chartExtVec_rawGradX M hu hc hy hv0 a
    rwa [chartExtVec_unit M c hc (rawGradX M u_rep) hy q.2 a] at h1
  -- Rewrite both sides with `hpb_u` and `hpb_G`, then apply `integral_prod_symm`!
  have hfd_cont : Continuous (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
      ((hφ_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_fderiv one_ne_zero)
  have hfd_supp : HasCompactSupport (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
    HasCompactSupport.comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) (hφ_supp.fderiv ℝ) rfl
  have hi_lhs : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      chartExtScalar M c hc u_rep q.1 q.2.1 * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)) μc :=
    (integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart c hc u.1) hfd_cont hfd_supp hg).congr
      (by filter_upwards [hpb_u] with q hq; rw [hq])
  have hmem_Ga : MemLp (fun q => vecChartPullback M c hc (smGradX M u) q a) 2 μc :=
    (vecChartPullback_memLp M hne hν_chart c hc (smGradX M u)).of_le
      ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable
        (vecChartPullback_memLp M hne hν_chart c hc (smGradX M u)).aestronglyMeasurable)
      (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
  have hi_rhs : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      gradX (chartExtScalar M c hc u_rep) q.1 q.2.1 a * φ q.1 * conj (g q.2)) μc :=
    (integrable_mul_compact_mul_conj M hmem_Ga hφ_cd.continuous hφ_supp hg).congr
      (by filter_upwards [hpb_G] with q hq; rw [hq])
  have hlhs_eq : ∫ q, chartPullbackFn M c hc u.1 q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2) ∂μc =
      ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (∫ y in c.target, chartExtScalar M c hc u_rep y v.1 * fderiv ℝ φ y (eVec d a) ∂volume) * conj (g v)
        ∂(sphereProbMeasure d) := by
    rw [integral_congr_ae (by filter_upwards [hpb_u] with q hq; rw [hq]), integral_prod_symm _ hi_lhs]
    refine integral_congr_ae (Eventually.of_forall fun v => by dsimp only; exact integral_mul_const _ _)
  have hrhs_eq : ∫ q, vecChartPullback M c hc (smGradX M u) q a * φ q.1 * conj (g q.2) ∂μc =
      ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (∫ y in c.target, gradX (chartExtScalar M c hc u_rep) y v.1 a * φ y ∂volume) * conj (g v)
        ∂(sphereProbMeasure d) := by
    rw [integral_congr_ae (by filter_upwards [hpb_G] with q hq; rw [hq]), integral_prod_symm _ hi_rhs]
    refine integral_congr_ae (Eventually.of_forall fun v => by dsimp only; exact integral_mul_const _ _)
  rw [hlhs_eq, hrhs_eq, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only; rw [← neg_mul]; congr 1
  -- For fixed `v ∈ S^{d-1}`, apply `integral_fderiv_eq_zero_of_hasCompactSupport` to `h y = chartExtScalar c u_rep y v.1 * φ y`!
  have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
  let h : EuclideanVec d → ℂ := fun y => chartExtScalar M c hc u_rep y v.1 * φ y
  have hh_cd : ContDiff ℝ (1 : WithTop ℕ∞) h := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ c.target
    · have hu_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) (fun y' => chartExtScalar M c hc u_rep y' v.1) y :=
        (((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hv0))).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).comp y
          (contDiffAt_id.prodMk contDiffAt_const)
      exact hu_cd.mul (hφ_cd.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt
    · have hnot : y ∉ tsupport φ := fun hm => hy (hφ_sub hm)
      have hev0 : h =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
        simp [h, image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from hz)]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hh_sub : tsupport h ⊆ tsupport φ :=
    closure_minimal (fun y hy => subset_closure (by
      simp only [Function.mem_support, h, ne_eq, mul_eq_zero, not_or] at hy ⊢; exact hy.2))
      (isClosed_tsupport φ)
  have hh_supp : HasCompactSupport h := hφ_supp.of_isClosed_subset isClosed_closure hh_sub
  have hzero := integral_fderiv_eq_zero_of_hasCompactSupport hh_cd hh_supp (eVec d a)
  -- Split `fderiv ℝ h y (eVec d a)` on `c.target` and show both integrands vanish off `c.target`!
  let F₁ : EuclideanVec d → ℂ := fun y => if y ∈ c.target then gradX (chartExtScalar M c hc u_rep) y v.1 a * φ y else 0
  let F₂ : EuclideanVec d → ℂ := fun y => if y ∈ c.target then chartExtScalar M c hc u_rep y v.1 * fderiv ℝ φ y (eVec d a) else 0
  have hF_sum : (fun y => fderiv ℝ h y (eVec d a)) = fun y => F₁ y + F₂ y := by
    ext y
    by_cases hy : y ∈ c.target
    · simp only [F₁, F₂, hy, ↓reduceIte]
      have hd1 : DifferentiableAt ℝ (fun y' => chartExtScalar M c hc u_rep y' v.1) y :=
        differentiableAt_first (chartExtScalar M c hc u_rep)
          (((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hv0))).differentiableAt (by simp))
      have hd2 : DifferentiableAt ℝ φ y := hφ_cd.differentiable (by simp) y
      have hmul := (hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt).fderiv
      have hev := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) hmul
      simpa [h, gradX, dX, add_comm, mul_comm] using hev
    · simp only [F₁, F₂, hy, ↓reduceIte, add_zero]
      have hnot : y ∉ tsupport h := fun hm => hy (hφ_sub (hh_sub hm))
      have hev0 : h =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport (show z ∉ tsupport h from hz)
      rw [hev0.fderiv_eq]; simp
  have hF₁_cont : Continuous F₁ := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ c.target
    · have hev : F₁ =ᶠ[𝓝 y] fun z => gradX (chartExtScalar M c hc u_rep) z v.1 a * φ z := by
        filter_upwards [c.isOpen_target.mem_nhds hy] with z hz; simp [F₁, hz]
      have hg_c : ContinuousAt (fun z => gradX (chartExtScalar M c hc u_rep) z v.1 a) y :=
        ((contDiffAt_gradX_top ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hv0))) a).continuousAt).comp
          (f := fun z => (z, v.1)) (continuousAt_id.prodMk continuousAt_const)
      exact (hg_c.mul hφ_cd.continuous.continuousAt).congr hev.symm
    · have hnot : y ∉ tsupport φ := fun hm => hy (hφ_sub hm)
      have hev0 : F₁ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
        simp [F₁, image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from hz)]
      exact continuousAt_const.congr hev0.symm
  have hF₁_supp : HasCompactSupport F₁ :=
    hφ_supp.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => subset_closure (by
      simp only [Function.mem_support, F₁, ne_eq] at hy ⊢; intro h0; exact hy (by simp [h0]))) (isClosed_tsupport φ))
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ c.target
    · have hev : F₂ =ᶠ[𝓝 y] fun z => chartExtScalar M c hc u_rep z v.1 * fderiv ℝ φ z (eVec d a) := by
        filter_upwards [c.isOpen_target.mem_nhds hy] with z hz; simp [F₂, hz]
      have hu_c : ContinuousAt (fun z => chartExtScalar M c hc u_rep z v.1) y :=
        (((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod hy hv0))).continuousAt).comp
          (f := fun z => (z, v.1)) (continuousAt_id.prodMk continuousAt_const)
      exact (hu_c.mul hfd_cont.continuousAt).congr hev.symm
    · have hnot : y ∉ tsupport (fun z => fderiv ℝ φ z (eVec d a)) := fun hm =>
        hy (hφ_sub (tsupport_fderiv_subset ℝ (closure_minimal (fun z hz => subset_closure (by
          intro h0; exact hz (by dsimp only; rw [h0]; simp))) (isClosed_tsupport _) hm)))
      have hev0 : F₂ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [F₂, image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (fun z => fderiv ℝ φ z (eVec d a)) from hz)]
      exact continuousAt_const.congr hev0.symm
  have hF₂_supp : HasCompactSupport F₂ :=
    hfd_supp.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => subset_closure (by
      simp only [Function.mem_support, F₂, ne_eq] at hy ⊢; intro h0; exact hy (by simp [h0]))) (isClosed_tsupport _))
  rw [hF_sum, integral_add (hF₁_cont.integrable_of_hasCompactSupport hF₁_supp)
    (hF₂_cont.integrable_of_hasCompactSupport hF₂_supp)] at hzero
  have hiF1 : ∫ y, F₁ y = ∫ y in c.target, gradX (chartExtScalar M c hc u_rep) y v.1 a * φ y := by
    rw [← integral_indicator c.isOpen_target.measurableSet]; rfl
  have hiF2 : ∫ y, F₂ y = ∫ y in c.target, chartExtScalar M c hc u_rep y v.1 * fderiv ℝ φ y (eVec d a) := by
    rw [← integral_indicator c.isOpen_target.measurableSet]; rfl
  rw [hiF1, hiF2] at hzero
  exact (eq_neg_of_add_eq_zero_left hzero).symm

/-- Compatibility: `vecGeodesicX (smGradX u) = (smX u).1` and `vecGradPerp (smGradX u) = (smGradPerp u).1`! -/
lemma vecGeodesicX_smGradX (u : SmoothScalarSubmodule M ν) :
    vecGeodesicX M (smGradX M u) = (smX M hne hν_chart u).1 := by
  apply Lp.ext
  filter_upwards [vecGeodesicX_coeFn M (smGradX M u),
    MemLp.coeFn_toLp (rawGradX_memLp M (smRep_smooth M u)),
    MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M (smRep_smooth M u)))] with z h1 h2 h3
  rw [h1]
  change ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * ((rawGradX_memLp M (smRep_smooth M u)).toLp _ z) a =
    ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M (smRep_smooth M u))).toLp _ z)
  rw [h2, h3]
  simp only [rawGradX, rawX, PiLp.toLp_apply, geodesicX,
    unitCoord_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (frameVel M z).2)]

lemma vecGradPerp_smGradX (u : SmoothScalarSubmodule M ν) :
    vecGradPerp M (smGradX M u) = (smGradPerp M hne hν_chart u).1 := by
  apply Lp.ext
  filter_upwards [vecGradPerp_coeFn M (smGradX M u),
    MemLp.coeFn_toLp (rawGradX_memLp M (smRep_smooth M u)),
    MemLp.coeFn_toLp (memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradPerp M (smRep_smooth M u)))] with z h1 h2 h3
  rw [h1]
  change WithLp.toLp 2 (fun a => ((rawGradX_memLp M (smRep_smooth M u)).toLp _ z) a -
      (∑ b, ((frameVel M z).1 b : ℂ) * ((rawGradX_memLp M (smRep_smooth M u)).toLp _ z) b) * ((frameVel M z).1 a : ℂ)) =
    ((memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradPerp M (smRep_smooth M u))).toLp _ z)
  rw [h2, h3]
  ext a
  simp only [rawGradX, rawGradPerp, PiLp.toLp_apply, gradPerp, geodesicX,
    unitCoord_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (frameVel M z).2)]

/-! ### Global Integration-by-Parts Identities: `integral_rawX_eq_zero`, `X_skew`, `X_vec_skew`, `gradV_adj` -/

/-- **Master divergence theorem for `X` on `SM°`:**
    For any `IsSmoothCompactScalar M f`, `∫ z, rawX M f z ∂ν = 0`! -/
theorem integral_rawX_eq_zero {f : UnitTangent M → ℂ} (hf : IsSmoothCompactScalar M f) :
    ∫ z, rawX M f z ∂ν = 0 := by
  have : NeZero d := neZero_of_two_le hd
  obtain ⟨δ, hδ, hsupp⟩ := hf.1
  set K : Set M.core.Carrier := { x : M.core.Carrier | δ / 2 ≤ regularScale x M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (δ / 2)
  have hK_reg : K ⊆ M.core.Sigmaᶜ := fun x hx hmem => by
    have hx' : δ / 2 ≤ regularScale x M.core.Sigma := hx
    rw [regularScale_zero_of_mem hmem] at hx'; linarith
  obtain ⟨N, c, hc, y, r, hr, hball, χ, hχ_sm, _, hχ_supp, hχ_sum⟩ :=
    exists_finite_smooth_partition_of_unity M hne K hK_comp hK_reg
  -- Define `f_i z = (χ i (utProj M z) : ℂ) * f z`, each smooth compactly supported inside `c i`!
  let fi : Fin N → UnitTangent M → ℂ := fun i z => (χ i (utProj M z) : ℂ) * f z
  have hfi_sm : ∀ i, IsSmoothCompactScalar M (fi i) := fun i => by
    refine ⟨⟨δ, hδ, fun z hz => by simp [fi, hsupp z hz]⟩, fun c' hc' => ?_⟩
    have heq : Function.uncurry (chartExtScalar M c' hc' (fi i)) =
        fun p => (chartScalarR M c' (χ i) p.1 : ℂ) * Function.uncurry (chartExtScalar M c' hc' f) p := by
      ext ⟨y', w'⟩; by_cases h : y' ∈ c'.target ∧ w' ≠ 0
      · simp only [Function.uncurry, chartExtScalar, chartScalarR, h.1, h.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte, fi]; rfl
      · simp [Function.uncurry, chartExtScalar, h]
    rw [heq]
    have hχ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => (chartScalarR M c' (χ i) p.1 : ℂ))
        (c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
      (Complex.ofRealCLM.contDiff.contDiffOn.comp ((hχ_sm i).2 c' hc') (Set.mapsTo_univ _ _)).comp
        contDiffOn_fst (fun _ hp => hp.1)
    exact hχ_cd.mul (hf.2 c' hc')
  -- `f = ∑ i, fi i` everywhere on `SM°`!
  have hf_eq_sum : f = fun z => ∑ i : Fin N, fi i z := by
    ext z
    by_cases hz : distToSigma M (utProj M z) < δ
    · rw [hsupp z hz]; exact (Finset.sum_eq_zero fun i _ => by simp [fi, hsupp z hz]).symm
    · have hmemK : (utProj M z).1 ∈ K := by
        unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
      simp only [fi, ← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK,
        Complex.ofReal_one, one_mul]
  -- Hence `rawX M f = ∑ i, rawX M (fi i)` everywhere on `SM°`!
  have hX_eq_sum : rawX M f = fun z => ∑ i : Fin N, rawX M (fi i) z := by
    ext z
    set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c₀.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c₀.isOpen_target.prod isOpen_compl_singleton
    have hsum_fn : (fun y' => chartExtScalar M c₀ hc₀ f y' (frameVel M z).1) =
        fun y' => ∑ i : Fin N, chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1 := by
      ext y'; by_cases hy' : y' ∈ c₀.target
      · simp only [chartExtScalar, hy', hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
        exact congrFun hf_eq_sum _
      · simp [chartExtScalar, hy']
    have hdiff_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        DifferentiableAt ℝ (fun y' => chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1) (c₀.toFun (utProj M z).1) :=
      fun i _ => differentiableAt_first _ (((hfi_sm i).2 c₀ hc₀).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c₀.mapsTo hx₀) hv0)) |>.differentiableAt (by simp))
    have hfd_sum : fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ f y' (frameVel M z).1) (c₀.toFun (utProj M z).1) =
        ∑ i : Fin N, fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1) (c₀.toFun (utProj M z).1) := by
      rw [hsum_fn]; exact fderiv_fun_sum hdiff_i
    change ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
        fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ f y' (frameVel M z).1) (c₀.toFun (utProj M z).1) (eVec d a) =
      ∑ i : Fin N, ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
        fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1) (c₀.toFun (utProj M z).1) (eVec d a)
    simp_rw [hfd_sum]
    have heval : ∀ a : Fin d, (∑ i : Fin N, fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1) (c₀.toFun (utProj M z).1)) (eVec d a) =
        ∑ i : Fin N, fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1) (c₀.toFun (utProj M z).1) (eVec d a) :=
      fun a => map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) _ _
    simp_rw [heval, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hX_eq_sum, integral_sum_finset _ _ fun i _ => (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M (hfi_sm i))).integrable one_le_two]
  refine Finset.sum_eq_zero fun i _ => ?_
  -- Show `∫ z, rawX M (fi i) z ∂ν = 0` via `integral_chart_domain` on `c i` + `integral_fderiv_eq_zero_of_hasCompactSupport`!
  have hsupp_i : ∀ z : UnitTangent M, (utProj M z).1 ∉ (c i).source → rawX M (fi i) z = 0 := by
    intro z hz_not
    set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    -- `closedBall (y i) (r i) ⊆ (c i).target` implies `(c i).invFun '' closedBall (y i) (r i)` is compact (hence closed) inside `(c i).source`!
    have hK_i : IsCompact ((c i).invFun '' Metric.closedBall (y i) (r i)) :=
      (isCompact_closedBall (y i) (r i)).image_of_continuousOn ((c i).continuousOn_invFun.mono (hball i))
    have hnot_Ki : (utProj M z).1 ∉ (c i).invFun '' Metric.closedBall (y i) (r i) := by
      rintro ⟨y', hy', heq⟩
      exact hz_not (heq ▸ (c i).invMapsTo (hball i hy'))
    have hop : IsOpen (c₀.target ∩ c₀.invFun ⁻¹' ((c i).invFun '' Metric.closedBall (y i) (r i))ᶜ) :=
      c₀.continuousOn_invFun.isOpen_inter_preimage c₀.isOpen_target hK_i.isClosed.isOpen_compl
    have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ c₀.invFun ⁻¹' ((c i).invFun '' Metric.closedBall (y i) (r i))ᶜ := by
      refine ⟨c₀.mapsTo hx₀, ?_⟩; rw [Set.mem_preimage, Set.mem_compl_iff, c₀.left_inv _ hx₀]; exact hnot_Ki
    have hev0 : (fun y' => chartExtScalar M c₀ hc₀ (fi i) y' (frameVel M z).1) =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
      filter_upwards [hop.mem_nhds hmem] with y' ⟨hy't, hy'not⟩
      simp only [chartExtScalar, hy't, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte, fi]
      have hnot_ball : c₀.invFun y' ∉ (c i).invFun '' Metric.ball (y i) (r i) := fun hm =>
        hy'not (Set.image_mono Metric.ball_subset_closedBall hm)
      rw [hχ_supp i _ hnot_ball, Complex.ofReal_zero, zero_mul]
    unfold rawX geodesicX gradX dX
    exact Finset.sum_eq_zero fun a _ => by rw [hev0.fderiv_eq]; simp
  rw [integral_chart_domain M hne hν_chart (c i) (hc i) _ hsupp_i]
  suffices hzero_int : ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
      (if hy : q.1 ∈ (c i).target then rawX M (fi i) (utChartInv M (c i) (hc i) q.1 hy q.2) else 0)
      ∂((volume.restrict (c i).target).prod (sphereProbMeasure d)) = 0 by
    rw [hzero_int, smul_zero]
  have hint_prod : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hy : q.1 ∈ (c i).target then rawX M (fi i) (utChartInv M (c i) (hc i) q.1 hy q.2) else 0)
      ((volume.restrict (c i).target).prod (sphereProbMeasure d)) := by
    have hvol_lt : volume (c i).target < ⊤ := by
      have hA : (c i).toFun '' (c i).source = (c i).target := Set.Subset.antisymm
        (by rintro _ ⟨x, hx, rfl⟩; exact (c i).mapsTo hx)
        (fun y' hy' => ⟨(c i).invFun y', (c i).invMapsTo hy', (c i).right_inv y' hy'⟩)
      rw [← hA, ← M.vol_chart (c i) (hc i) (c i).source (c i).isOpen_source.measurableSet Subset.rfl]
      exact (measure_mono (Set.subset_univ _)).trans_lt (vol_univ_lt_top M hne)
    haveI : IsFiniteMeasure (volume.restrict (c i).target) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
    have hmem := chartPullbackFn_memLp M hne hν_chart (c i) (hc i)
      ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M (hfi_sm i))).toLp (rawX M (fi i)))
    have hae := chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i)
      (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M (hfi_sm i))))
    exact (hmem.integrable one_le_two).congr hae
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
  have hopen_i : IsOpen ((c i).target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := (c i).isOpen_target.prod isOpen_compl_singleton
  -- `g y' = chartExtScalar M (c i) (hc i) (fi i) y' v.1` is `C^∞` on ALL of `EuclideanVec d` with compact support in `closedBall (y i) (r i)`!
  let gv : EuclideanVec d → ℂ := fun y' => chartExtScalar M (c i) (hc i) (fi i) y' v.1
  have hgv_supp_cb : ∀ y', y' ∉ Metric.closedBall (y i) (r i) → gv y' = 0 := fun y' hy' => by
    by_cases hyt : y' ∈ (c i).target
    · simp only [gv, chartExtScalar, hyt, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte, fi]
      have hnot_ball : (c i).invFun y' ∉ (c i).invFun '' Metric.ball (y i) (r i) := by
        rintro ⟨y'', hy'', heq⟩
        have hEq : y'' = y' := by
          rw [← (c i).right_inv y'' (hball i (Metric.ball_subset_closedBall hy'')), heq, (c i).right_inv y' hyt]
        exact hy' (hEq ▸ Metric.ball_subset_closedBall hy'')
      rw [hχ_supp i _ hnot_ball, Complex.ofReal_zero, zero_mul]
    · simp [gv, chartExtScalar, hyt]
  have hgv_cd : ContDiff ℝ (1 : WithTop ℕ∞) gv := by
    rw [contDiff_iff_contDiffAt]; intro y'
    by_cases hyt : y' ∈ (c i).target
    · exact ((((hfi_sm i).2 (c i) (hc i)).contDiffAt (hopen_i.mem_nhds (Set.mk_mem_prod hyt hv0))).of_le
        (WithTop.coe_le_coe.mpr le_top)).comp y' (contDiffAt_id.prodMk contDiffAt_const)
    · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
      have hev0 : gv =ᶠ[𝓝 y'] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        exact hgv_supp_cb z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hgv_supp : HasCompactSupport gv :=
    (isCompact_closedBall (y i) (r i)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y' hy' => by by_contra hnot; exact hy' (hgv_supp_cb y' hnot)) Metric.isClosed_closedBall)
  -- The `y'` integral equals `∫ y', fderiv ℝ gv y' v.1 = 0`!
  have hint_eq : ∫ y' in (c i).target,
      (if hy : y' ∈ (c i).target then rawX M (fi i) (utChartInv M (c i) (hc i) y' hy v) else 0) ∂volume =
      ∫ y' : EuclideanVec d, fderiv ℝ gv y' v.1 ∂volume := by
    rw [← integral_indicator (c i).isOpen_target.measurableSet]
    congr 1; ext y'
    by_cases hyt : y' ∈ (c i).target
    · rw [Set.indicator_of_mem hyt, dif_pos hyt]
      have h1 := chartExtScalar_rawX M (hfi_sm i) (hc i) hyt hv0
      rw [chartExtScalar_unit M (c i) (hc i) (rawX M (fi i)) hyt v] at h1
      rw [h1, geodesicX_of_norm_eq_one _ (mem_sphere_zero_iff_norm.mp v.2)]
      have hsum : v.1 = ∑ a : Fin d, (v.1 a) • eVec d a := (sum_coord_smul_eVec v.1).symm
      conv_rhs => rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Complex.real_smul]; rfl
    · rw [Set.indicator_of_notMem hyt]
      have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
      have hev0 : gv =ᶠ[𝓝 y'] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        exact hgv_supp_cb z hz
      rw [hev0.fderiv_eq]; simp
  dsimp only; rw [hint_eq]
  exact integral_fderiv_eq_zero_of_hasCompactSupport hgv_cd hgv_supp v.1

/-- Skew-adjointness of `smX` on `SmoothScalarSubmodule M ν`. -/
theorem smX_skew (u w : SmoothScalarSubmodule M ν) :
    ip (smX M hne hν_chart u) w = -ip u (smX M hne hν_chart w) := by
  set u_rep := smRep M u; set w_rep := smRep M w
  have hu := smRep_smooth M u; have hw := smRep_smooth M w
  let f : UnitTangent M → ℂ := fun z => u_rep z * conj (w_rep z)
  have hf_sm : IsSmoothCompactScalar M f := by
    refine ⟨?_, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := hu.1; exact ⟨δ, hδ, fun z hz => by simp [f, u_rep, hs z hz]⟩
    · intro c hc
      have heq : Function.uncurry (chartExtScalar M c hc f) =
          fun p => Function.uncurry (chartExtScalar M c hc u_rep) p *
            conj (Function.uncurry (chartExtScalar M c hc w_rep) p) := by
        ext ⟨y, v⟩; by_cases h : y ∈ c.target ∧ v ≠ 0 <;> simp [chartExtScalar, f, h]
      rw [heq]; exact (hu.2 c hc).mul (Complex.conjCLE.contDiff.contDiffOn.comp (hw.2 c hc) (Set.mapsTo_univ _ _))
  -- Product rule: `rawX f z = rawX u_rep z * conj (w_rep z) + u_rep z * conj (rawX w_rep z)`!
  have hprod : rawX M f = fun z => rawX M u_rep z * conj (w_rep z) + u_rep z * conj (rawX M w_rep z) := by
    ext z
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hdu : DifferentiableAt ℝ (fun y => chartExtScalar M c hc u_rep y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hdw : DifferentiableAt ℝ (fun y => chartExtScalar M c hc w_rep y (frameVel M z).1) (c.toFun (utProj M z).1) :=
      differentiableAt_first _ ((hw.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hconj_fd : ∀ a : Fin d,
        fderiv ℝ (fun y => conj (chartExtScalar M c hc w_rep y (frameVel M z).1)) (c.toFun (utProj M z).1) (eVec d a) =
        conj (fderiv ℝ (fun y => chartExtScalar M c hc w_rep y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a)) := fun a => by
      have h1 := (Complex.conjCLE.hasFDerivAt.comp (c.toFun (utProj M z).1) hdw.hasFDerivAt).fderiv
      exact congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) h1
    have hfn_eq : (fun y => chartExtScalar M c hc f y (frameVel M z).1) =
        fun y => chartExtScalar M c hc u_rep y (frameVel M z).1 * conj (chartExtScalar M c hc w_rep y (frameVel M z).1) := by
      ext y; by_cases hy : y ∈ c.target <;> simp [chartExtScalar, f, hy, hv0]
    have hu_at : chartExtScalar M c hc u_rep (c.toFun (utProj M z).1) (frameVel M z).1 = u_rep z := by
      rw [chartExtScalar_unit M c hc u_rep (c.mapsTo hx) (frameVel M z)]
      exact congrArg u_rep (utChartInv_utChartFwd M c hc z hx)
    have hw_at : chartExtScalar M c hc w_rep (c.toFun (utProj M z).1) (frameVel M z).1 = w_rep z := by
      rw [chartExtScalar_unit M c hc w_rep (c.mapsTo hx) (frameVel M z)]
      exact congrArg w_rep (utChartInv_utChartFwd M c hc z hx)
    have hdw_conj : HasFDerivAt (fun y => conj (chartExtScalar M c hc w_rep y (frameVel M z).1))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y => chartExtScalar M c hc w_rep y (frameVel M z).1) (c.toFun (utProj M z).1)))
        (c.toFun (utProj M z).1) := Complex.conjCLE.hasFDerivAt.comp _ hdw.hasFDerivAt
    unfold rawX geodesicX gradX dX
    rw [Finset.sum_mul, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (unitCoord (frameVel M z).1 a : ℂ) * fderiv ℝ (fun y => chartExtScalar M c hc f y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a) = _
    rw [hfn_eq, (hdu.hasFDerivAt.fun_mul hdw_conj).fderiv]
    have hev : (chartExtScalar M c hc u_rep (c.toFun (utProj M z).1) (frameVel M z).1 •
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y => chartExtScalar M c hc w_rep y (frameVel M z).1) (c.toFun (utProj M z).1))) +
        conj (chartExtScalar M c hc w_rep (c.toFun (utProj M z).1) (frameVel M z).1) •
          fderiv ℝ (fun y => chartExtScalar M c hc u_rep y (frameVel M z).1) (c.toFun (utProj M z).1)) (eVec d a) =
        u_rep z * conj (fderiv ℝ (fun y => chartExtScalar M c hc w_rep y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a)) +
        conj (w_rep z) * fderiv ℝ (fun y => chartExtScalar M c hc u_rep y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a) := by
      change chartExtScalar M c hc u_rep (c.toFun (utProj M z).1) (frameVel M z).1 *
          conj (fderiv ℝ (fun y => chartExtScalar M c hc w_rep y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a)) +
        conj (chartExtScalar M c hc w_rep (c.toFun (utProj M z).1) (frameVel M z).1) *
          fderiv ℝ (fun y => chartExtScalar M c hc u_rep y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a) = _
      rw [hu_at, hw_at]
    rw [hev, map_mul, Complex.conj_ofReal]; dsimp only [c]; ring
  have hzero := integral_rawX_eq_zero M hne hν_chart hf_sm
  rw [hprod] at hzero
  have hi1 : Integrable (fun z => rawX M u_rep z * conj (w_rep z)) ν :=
    ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hu)).integrable_mul
      ((memLp_of_isSmoothCompactScalar M hw).of_le
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (memLp_of_isSmoothCompactScalar M hw).aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp))).congr (Eventually.of_forall fun _ => rfl)
  have hi2 : Integrable (fun z => u_rep z * conj (rawX M w_rep z)) ν :=
    ((memLp_of_isSmoothCompactScalar M hu).integrable_mul
      ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hw)).of_le
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hw)).aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp))).congr (Eventually.of_forall fun _ => rfl)
  rw [integral_add hi1 hi2] at hzero
  have hip1 : ip (smX M hne hν_chart u) w = ∫ z, rawX M u_rep z * conj (w_rep z) ∂ν := by
    change ⟪w.1, (smX M hne hν_chart u).1⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smRep_ae_eq M w, MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hu))] with z hz1 hz2
    rw [RCLike.inner_apply]
    change ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hu)).toLp (rawX M u_rep) z) * conj (w.1 z) = _
    rw [hz1, hz2]
  have hip2 : ip u (smX M hne hν_chart w) = ∫ z, u_rep z * conj (rawX M w_rep z) ∂ν := by
    change ⟪(smX M hne hν_chart w).1, u.1⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smRep_ae_eq M u, MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hw))] with z hz1 hz2
    rw [RCLike.inner_apply]
    change u.1 z * conj ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawX M hw)).toLp (rawX M w_rep) z) = _
    rw [hz1, hz2]
  rw [hip1, hip2]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Skew-adjointness of `smXVec` on `SmoothTanVecSubmodule M ν`. -/
theorem smXVec_skew (Z W : SmoothTanVecSubmodule M ν) :
    ip (smXVec M hne hν_chart Z) W = -ip Z (smXVec M hne hν_chart W) := by
  set Z_rep := smVecRep M Z; set W_rep := smVecRep M W
  have hZ := smVecRep_smooth M Z; have hW := smVecRep_smooth M W
  let f : UnitTangent M → ℂ := fun z => ⟪W_rep z, Z_rep z⟫_ℂ
  have hf_sm : IsSmoothCompactScalar M f := by
    refine ⟨?_, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := hZ.1; exact ⟨δ, hδ, fun z hz => by simp [f, Z_rep, hs z hz]⟩
    · intro c hc
      have heq : Function.uncurry (chartExtScalar M c hc f) =
          fun p => ∑ a : Fin d, Function.uncurry (fun y v => chartExtVec M c hc Z_rep y v a) p *
            conj (Function.uncurry (fun y v => chartExtVec M c hc W_rep y v a) p) := by
        ext ⟨y, v⟩; by_cases h : y ∈ c.target ∧ v ≠ 0
        · simp only [Function.uncurry, chartExtScalar, chartExtVec, f, h.1, h.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
          set z := utChartInv M c hc y h.1 (normSphere v h.2)
          rw [← orthApplyC_inner (frameToChartRot M c z) (W_rep z) (Z_rep z), PiLp.inner_apply]
          rfl
        · simp [Function.uncurry, chartExtScalar, chartExtVec, h]
      rw [heq]
      exact ContDiffOn.sum fun a _ =>
        (hZ.2.2 c hc a).mul (Complex.conjCLE.contDiff.contDiffOn.comp (hW.2.2 c hc a) (Set.mapsTo_univ _ _))
  have hprod : rawX M f = fun z => ⟪W_rep z, rawXVec M Z_rep z⟫_ℂ + ⟪rawXVec M W_rep z, Z_rep z⟫_ℂ := by
    ext z
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hrot1 : frameToChartRot M c z = 1 := chartRot_self M hc hx
    have hz_inv : utChartInv M c hc (c.toFun (utProj M z).1) (c.mapsTo hx) (frameVel M z) = z :=
      utChartInv_utChartFwd M c hc z hx
    have hZ_at : ∀ b, chartExtVec M c hc Z_rep (c.toFun (utProj M z).1) (frameVel M z).1 b = Z_rep z b := fun b => by
      rw [chartExtVec_unit M c hc Z_rep (c.mapsTo hx) (frameVel M z) b, hz_inv, hrot1, orthApplyC_one]
    have hW_at : ∀ b, chartExtVec M c hc W_rep (c.toFun (utProj M z).1) (frameVel M z).1 b = W_rep z b := fun b => by
      rw [chartExtVec_unit M c hc W_rep (c.mapsTo hx) (frameVel M z) b, hz_inv, hrot1, orthApplyC_one]
    have hfn_eq : (fun y => chartExtScalar M c hc f y (frameVel M z).1) =
        fun y => ∑ b : Fin d, chartExtVec M c hc Z_rep y (frameVel M z).1 b *
          conj (chartExtVec M c hc W_rep y (frameVel M z).1 b) := by
      ext y; by_cases hy : y ∈ c.target
      · simp only [chartExtScalar, chartExtVec, f, hy, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
        set z' := utChartInv M c hc y hy (normSphere (frameVel M z).1 hv0)
        rw [← orthApplyC_inner (frameToChartRot M c z') (W_rep z') (Z_rep z'), PiLp.inner_apply]; rfl
      · simp [chartExtScalar, chartExtVec, hy]
    have hdZ : ∀ b, DifferentiableAt ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) :=
      fun b => differentiableAt_first (fun y v => chartExtVec M c hc Z_rep y v b)
        ((hZ.2.2 c hc b).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hdW : ∀ b, DifferentiableAt ℝ (fun y => chartExtVec M c hc W_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) :=
      fun b => differentiableAt_first (fun y v => chartExtVec M c hc W_rep y v b)
        ((hW.2.2 c hc b).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0)) |>.differentiableAt (by simp))
    have hdiff_b : ∀ b ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b *
          conj (chartExtVec M c hc W_rep y (frameVel M z).1 b)) (c.toFun (utProj M z).1) := fun b _ =>
      (hdZ b).fun_mul (Complex.conjCLE.differentiableAt.comp _ (hdW b))
    have hfd_sum : fderiv ℝ (fun y => chartExtScalar M c hc f y (frameVel M z).1) (c.toFun (utProj M z).1) =
        ∑ b : Fin d, fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b *
          conj (chartExtVec M c hc W_rep y (frameVel M z).1 b)) (c.toFun (utProj M z).1) := by
      rw [hfn_eq]; exact fderiv_fun_sum hdiff_b
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
        fderiv ℝ (fun y => chartExtScalar M c hc f y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a) =
      (∑ b : Fin d, (∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
          fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) (eVec d a)) *
        conj (W_rep z b)) +
      (∑ b : Fin d, Z_rep z b * conj (∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
          fderiv ℝ (fun y => chartExtVec M c hc W_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) (eVec d a)))
    simp_rw [hfd_sum]
    have heval : ∀ a : Fin d,
        (∑ b : Fin d, fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b *
          conj (chartExtVec M c hc W_rep y (frameVel M z).1 b)) (c.toFun (utProj M z).1)) (eVec d a) =
        ∑ b : Fin d, (Z_rep z b * conj (fderiv ℝ (fun y => chartExtVec M c hc W_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) (eVec d a)) +
          conj (W_rep z b) * fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) (eVec d a)) := by
      intro a
      have hs : (∑ b : Fin d, fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b *
          conj (chartExtVec M c hc W_rep y (frameVel M z).1 b)) (c.toFun (utProj M z).1)) (eVec d a) =
          ∑ b : Fin d, fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b *
          conj (chartExtVec M c hc W_rep y (frameVel M z).1 b)) (c.toFun (utProj M z).1) (eVec d a) :=
        map_sum (ContinuousLinearMap.apply ℝ ℂ (eVec d a)) _ _
      rw [hs]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hdW_conj : HasFDerivAt (fun y => conj (chartExtVec M c hc W_rep y (frameVel M z).1 b))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y => chartExtVec M c hc W_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1)))
          (c.toFun (utProj M z).1) := Complex.conjCLE.hasFDerivAt.comp _ (hdW b).hasFDerivAt
      rw [((hdZ b).hasFDerivAt.fun_mul hdW_conj).fderiv]
      change chartExtVec M c hc Z_rep (c.toFun (utProj M z).1) (frameVel M z).1 b *
          conj (fderiv ℝ (fun y => chartExtVec M c hc W_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) (eVec d a)) +
        conj (chartExtVec M c hc W_rep (c.toFun (utProj M z).1) (frameVel M z).1 b) *
          fderiv ℝ (fun y => chartExtVec M c hc Z_rep y (frameVel M z).1 b) (c.toFun (utProj M z).1) (eVec d a) = _
      rw [hZ_at b, hW_at b]
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [map_mul, Complex.conj_ofReal]; ring
  have hzero := integral_rawX_eq_zero M hne hν_chart hf_sm
  rw [hprod] at hzero
  have hZ_lp : MemLp Z_rep 2 ν := memLp_of_isSmoothCompactTanVec M hZ
  have hW_lp : MemLp W_rep 2 ν := memLp_of_isSmoothCompactTanVec M hW
  have hXZ_lp : MemLp (rawXVec M Z_rep) 2 ν := memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawXVec M hZ)
  have hXW_lp : MemLp (rawXVec M W_rep) 2 ν := memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawXVec M hW)
  have hi1 : Integrable (fun z => ⟪W_rep z, rawXVec M Z_rep z⟫_ℂ) ν := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (hW_lp.toLp W_rep) (hXZ_lp.toLp (rawXVec M Z_rep))
    refine h1.congr ?_
    filter_upwards [MemLp.coeFn_toLp hW_lp, MemLp.coeFn_toLp hXZ_lp] with z h1' h2'
    rw [h1', h2']
  have hi2 : Integrable (fun z => ⟪rawXVec M W_rep z, Z_rep z⟫_ℂ) ν := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (hXW_lp.toLp (rawXVec M W_rep)) (hZ_lp.toLp Z_rep)
    refine h1.congr ?_
    filter_upwards [MemLp.coeFn_toLp hXW_lp, MemLp.coeFn_toLp hZ_lp] with z h1' h2'
    rw [h1', h2']
  rw [integral_add hi1 hi2] at hzero
  have hip1 : ip (smXVec M hne hν_chart Z) W = ∫ z, ⟪W_rep z, rawXVec M Z_rep z⟫_ℂ ∂ν := by
    change ⟪W.1, (smXVec M hne hν_chart Z).1⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smVecRep_ae_eq M W, MemLp.coeFn_toLp hXZ_lp] with z hz1 hz2
    change ⟪W.1 z, hXZ_lp.toLp (rawXVec M Z_rep) z⟫_ℂ = _
    rw [hz1, hz2]
  have hip2 : ip Z (smXVec M hne hν_chart W) = ∫ z, ⟪rawXVec M W_rep z, Z_rep z⟫_ℂ ∂ν := by
    change ⟪(smXVec M hne hν_chart W).1, Z.1⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smVecRep_ae_eq M Z, MemLp.coeFn_toLp hXW_lp] with z hz1 hz2
    change ⟪hXW_lp.toLp (rawXVec M W_rep) z, Z.1 z⟫_ℂ = _
    rw [hz1, hz2]
  rw [hip1, hip2]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Adjointness `ip (smGradV u) Z = -ip u (smDivV Z)` via finite partition of unity +
    `SphereHarmonics.integral_sphere_gradV_eq_neg_divV`! -/
theorem smGradV_adj (u : SmoothScalarSubmodule M ν) (Z : SmoothTanVecSubmodule M ν) :
    ip (smGradV M hne hν_chart u) Z = -ip u (smDivV M hne hν_chart Z) := by
  have : NeZero d := neZero_of_two_le hd
  set u_rep := smRep M u; set Z_rep := smVecRep M Z
  have hu := smRep_smooth M u; have hZ := smVecRep_smooth M Z
  obtain ⟨δ, hδ, hsupp⟩ := hu.1
  set K : Set M.core.Carrier := { x : M.core.Carrier | δ / 2 ≤ regularScale x M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (δ / 2)
  have hK_reg : K ⊆ M.core.Sigmaᶜ := fun x hx hmem => by
    have hx' : δ / 2 ≤ regularScale x M.core.Sigma := hx
    rw [regularScale_zero_of_mem hmem] at hx'; linarith
  obtain ⟨N, c, hc, y, r, hr, hball, χ, hχ_sm, hχ_bd, hχ_supp, hχ_sum⟩ :=
    exists_finite_smooth_partition_of_unity M hne K hK_comp hK_reg
  have hip1 : ip (smGradV M hne hν_chart u) Z = ∫ z, ⟪Z_rep z, rawGradV M u_rep z⟫_ℂ ∂ν := by
    change ⟪Z.1, (smGradV M hne hν_chart u).1⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smVecRep_ae_eq M Z, MemLp.coeFn_toLp (memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradV M hu))] with z hz1 hz2
    change ⟪Z.1 z, (memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradV M hu)).toLp _ z⟫_ℂ = _; rw [hz1, hz2]
  have hip2 : ip u (smDivV M hne hν_chart Z) = ∫ z, u_rep z * conj (rawDivV M Z_rep z) ∂ν := by
    change ⟪(smDivV M hne hν_chart Z).1, u.1⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smRep_ae_eq M u, MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawDivV M hZ))] with z hz1 hz2
    rw [RCLike.inner_apply]
    change u.1 z * conj ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawDivV M hZ)).toLp _ z) = _
    rw [hz1, hz2]
  rw [hip1, hip2]
  -- Split both integrands with `∑ i, χ i`!
  have hL_sum : (fun z => ⟪Z_rep z, rawGradV M u_rep z⟫_ℂ) =
      fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * ⟪Z_rep z, rawGradV M u_rep z⟫_ℂ := by
    ext z
    by_cases hz : distToSigma M (utProj M z) < δ
    · have h0 : rawGradV M u_rep z = 0 := by
        set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
        have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
        have hev : (fun w => chartExtScalar M c₀ hc₀ u_rep (c₀.toFun (utProj M z).1) w) =ᶠ[𝓝 (frameVel M z).1] fun _ => 0 := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
          have hw0 : w ≠ 0 := hw
          simp only [chartExtScalar, c₀.mapsTo hx₀, hw0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
          have hproj : utProj M (utChartInv M c₀ hc₀ (c₀.toFun (utProj M z).1) (c₀.mapsTo hx₀) (normSphere w hw0)) =
              utProj M z := Subtype.ext (c₀.left_inv _ hx₀)
          exact hsupp _ (show distToSigma M (utProj M _) < δ by rw [hproj]; exact hz)
        have hfd0 : fderiv ℝ (fun w => chartExtScalar M c₀ hc₀ u_rep (c₀.toFun (utProj M z).1) w) (frameVel M z).1 = 0 := by
          rw [hev.fderiv_eq]; simp
        ext a
        change (‖(frameVel M z).1‖ : ℂ) * fderiv ℝ (fun w => chartExtScalar M c₀ hc₀ u_rep (c₀.toFun (utProj M z).1) w) (frameVel M z).1 (eVec d a) = 0
        rw [hfd0]; simp
      rw [h0, inner_zero_right]; exact (Finset.sum_eq_zero fun i _ => by simp).symm
    · have hmemK : (utProj M z).1 ∈ K := by unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK, Complex.ofReal_one, one_mul]
  have hR_sum : (fun z => u_rep z * conj (rawDivV M Z_rep z)) =
      fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * (u_rep z * conj (rawDivV M Z_rep z)) := by
    ext z
    by_cases hz : distToSigma M (utProj M z) < δ
    · dsimp only [u_rep]; rw [hsupp z hz, zero_mul]; exact (Finset.sum_eq_zero fun i _ => by simp).symm
    · have hmemK : (utProj M z).1 ∈ K := by unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK, Complex.ofReal_one, one_mul]
  have hχ_norm_le : ∀ i z, ‖(χ i (utProj M z) : ℂ)‖ ≤ 1 := fun i z => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_bd i _).1]; exact (hχ_bd i _).2
  have hχ_cont : ∀ i, Continuous (fun z : UnitTangent M => (χ i (utProj M z) : ℂ)) := fun i =>
    Complex.continuous_ofReal.comp ((continuous_of_isSmoothCompactOnM M (hχ_sm i)).comp (continuous_utProj M))
  have hiL_base : Integrable (fun z => ⟪Z_rep z, rawGradV M u_rep z⟫_ℂ) ν := by
    have hZ_lp : MemLp Z_rep 2 ν := memLp_of_isSmoothCompactTanVec M hZ
    have hG_lp : MemLp (rawGradV M u_rep) 2 ν := memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradV M hu)
    have h1 := L2.integrable_inner (𝕜 := ℂ) (hZ_lp.toLp Z_rep) (hG_lp.toLp (rawGradV M u_rep))
    refine h1.congr ?_
    filter_upwards [MemLp.coeFn_toLp hZ_lp, MemLp.coeFn_toLp hG_lp] with z h1' h2'
    rw [h1', h2']
  have hiR_base : Integrable (fun z => u_rep z * conj (rawDivV M Z_rep z)) ν :=
    ((memLp_of_isSmoothCompactScalar M hu).integrable_mul
      ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawDivV M hZ)).of_le
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawDivV M hZ)).aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp))).congr (Eventually.of_forall fun _ => rfl)
  have hiL : ∀ i : Fin N, Integrable (fun z => (χ i (utProj M z) : ℂ) * ⟪Z_rep z, rawGradV M u_rep z⟫_ℂ) ν := fun i =>
    hiL_base.norm.mono' ((hχ_cont i).aestronglyMeasurable.mul hiL_base.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ_norm_le i z))
  have hiR : ∀ i : Fin N, Integrable (fun z => (χ i (utProj M z) : ℂ) * (u_rep z * conj (rawDivV M Z_rep z))) ν := fun i =>
    hiR_base.norm.mono' ((hχ_cont i).aestronglyMeasurable.mul hiR_base.aestronglyMeasurable)
      (Eventually.of_forall fun z => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ_norm_le i z))
  rw [hL_sum, hR_sum, integral_sum_finset _ _ (fun i _ => hiL i), integral_sum_finset _ _ (fun i _ => hiR i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsupp_χ : ∀ z : UnitTangent M, (utProj M z).1 ∉ (c i).source → χ i (utProj M z) = 0 := fun z hz =>
    hχ_supp i (utProj M z) (by rintro ⟨y', hy', heq⟩; exact hz (heq ▸ (c i).invMapsTo (hball i (Metric.ball_subset_closedBall hy'))))
  rw [integral_chart_domain M hne hν_chart (c i) (hc i) _ (fun z hz => by simp [hsupp_χ z hz]),
    integral_chart_domain M hne hν_chart (c i) (hc i) _ (fun z hz => by simp [hsupp_χ z hz]), ← smul_neg]
  congr 1
  set μi := (volume.restrict (c i).target).prod (sphereProbMeasure d)
  -- Express both integrands cleanly as products of `chartScalarR (χ i) q.1` and the `c i`-chart quantities!
  have hiL_pb : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hy : q.1 ∈ (c i).target then
        (χ i (utProj M (utChartInv M (c i) (hc i) q.1 hy q.2)) : ℂ) *
          ⟪Z_rep (utChartInv M (c i) (hc i) q.1 hy q.2), rawGradV M u_rep (utChartInv M (c i) (hc i) q.1 hy q.2)⟫_ℂ
      else 0) μi := by
    have hZ_pb := vecChartPullback_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactTanVec M hZ).toLp Z_rep)
    have hG_pb := vecChartPullback_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradV M hu)).toLp (rawGradV M u_rep))
    have hZ_ae := vecChartPullback_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactTanVec M hZ))
    have hG_ae := vecChartPullback_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_rawGradV M hu)))
    have hint0 : Integrable (fun q => ⟪vecChartPullback M (c i) (hc i) Z_rep q, vecChartPullback M (c i) (hc i) (rawGradV M u_rep) q⟫_ℂ) μi := by
      have h1 := L2.integrable_inner (𝕜 := ℂ) ((hZ_pb.ae_eq hZ_ae).toLp _) ((hG_pb.ae_eq hG_ae).toLp _)
      refine h1.congr ?_
      filter_upwards [MemLp.coeFn_toLp (hZ_pb.ae_eq hZ_ae), MemLp.coeFn_toLp (hG_pb.ae_eq hG_ae)] with q h1' h2'
      rw [h1', h2']
    have hχ_m : AEStronglyMeasurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => (chartScalarR M (c i) (χ i) q.1 : ℂ)) μi := by
      have hcont : Continuous (fun y : EuclideanVec d => (chartScalarR M (c i) (χ i) y : ℂ)) := by
        rw [continuous_iff_continuousAt]; intro y'
        by_cases hy' : y' ∈ (c i).target
        · exact (Complex.continuous_ofReal.comp_continuousOn ((hχ_sm i).2 (c i) (hc i)).continuousOn).continuousAt
            ((c i).isOpen_target.mem_nhds hy')
        · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hy' (hball i hm)
          have hev0 : (fun y'' => (chartScalarR M (c i) (χ i) y'' : ℂ)) =ᶠ[𝓝 y'] fun _ => 0 := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y'' hy''
            by_cases hyt'' : y'' ∈ (c i).target
            · simp only [chartScalarR, hyt'', ↓reduceDIte]
              have hnot_b : (c i).invFun y'' ∉ (c i).invFun '' Metric.ball (y i) (r i) := by
                rintro ⟨y3, hy3, heq⟩
                have : y3 = y'' := by rw [← (c i).right_inv y3 (hball i (Metric.ball_subset_closedBall hy3)), heq, (c i).right_inv y'' hyt'']
                exact hy'' (this ▸ Metric.ball_subset_closedBall hy3)
              rw [hχ_supp i _ hnot_b, Complex.ofReal_zero]
            · simp [chartScalarR, hyt'']
          exact continuousAt_const.congr hev0.symm
      exact (hcont.comp continuous_fst).aestronglyMeasurable
    have hmul := hint0.norm.mono' (hχ_m.mul hint0.aestronglyMeasurable) (Eventually.of_forall fun q => by
      dsimp only [Pi.mul_apply]; rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases hy' : q.1 ∈ (c i).target
      · simp only [chartScalarR, hy', ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_bd i _).1]
        exact (hχ_bd i _).2
      · simp [chartScalarR, hy'])
    refine hmul.congr (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.mul_apply]
    by_cases hy' : q.1 ∈ (c i).target
    · simp only [hy', ↓reduceDIte, chartScalarR, vecChartPullback, orthApplyC_inner]; rfl
    · simp [hy', chartScalarR]
  have hiR_pb : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
      if hy : q.1 ∈ (c i).target then
        (χ i (utProj M (utChartInv M (c i) (hc i) q.1 hy q.2)) : ℂ) *
          (u_rep (utChartInv M (c i) (hc i) q.1 hy q.2) * conj (rawDivV M Z_rep (utChartInv M (c i) (hc i) q.1 hy q.2)))
      else 0) μi := by
    have hu_pb := chartPullbackFn_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactScalar M hu).toLp u_rep)
    have hD_pb := chartPullbackFn_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawDivV M hZ)).toLp (rawDivV M Z_rep))
    have hu_ae := chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M hu))
    have hD_ae := chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (isSmoothCompactScalar_rawDivV M hZ)))
    have hint0 : Integrable (fun q => chartPullbackFn M (c i) (hc i) u_rep q * conj (chartPullbackFn M (c i) (hc i) (rawDivV M Z_rep) q)) μi :=
      ((hu_pb.ae_eq hu_ae).integrable_mul
        ((hD_pb.ae_eq hD_ae).of_le
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hD_pb.ae_eq hD_ae).aestronglyMeasurable)
          (Eventually.of_forall fun _ => by simp))).congr (Eventually.of_forall fun _ => rfl)
    have hχ_m : AEStronglyMeasurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => (chartScalarR M (c i) (χ i) q.1 : ℂ)) μi := by
      have hcont : Continuous (fun y : EuclideanVec d => (chartScalarR M (c i) (χ i) y : ℂ)) := by
        rw [continuous_iff_continuousAt]; intro y'
        by_cases hy' : y' ∈ (c i).target
        · exact (Complex.continuous_ofReal.comp_continuousOn ((hχ_sm i).2 (c i) (hc i)).continuousOn).continuousAt
            ((c i).isOpen_target.mem_nhds hy')
        · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hy' (hball i hm)
          have hev0 : (fun y'' => (chartScalarR M (c i) (χ i) y'' : ℂ)) =ᶠ[𝓝 y'] fun _ => 0 := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y'' hy''
            by_cases hyt'' : y'' ∈ (c i).target
            · simp only [chartScalarR, hyt'', ↓reduceDIte]
              have hnot_b : (c i).invFun y'' ∉ (c i).invFun '' Metric.ball (y i) (r i) := by
                rintro ⟨y3, hy3, heq⟩
                have : y3 = y'' := by rw [← (c i).right_inv y3 (hball i (Metric.ball_subset_closedBall hy3)), heq, (c i).right_inv y'' hyt'']
                exact hy'' (this ▸ Metric.ball_subset_closedBall hy3)
              rw [hχ_supp i _ hnot_b, Complex.ofReal_zero]
            · simp [chartScalarR, hyt'']
          exact continuousAt_const.congr hev0.symm
      exact (hcont.comp continuous_fst).aestronglyMeasurable
    have hmul := hint0.norm.mono' (hχ_m.mul hint0.aestronglyMeasurable) (Eventually.of_forall fun q => by
      dsimp only [Pi.mul_apply]; conv_lhs => rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases hy' : q.1 ∈ (c i).target
      · simp only [chartScalarR, hy', ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_bd i _).1]
        exact (hχ_bd i _).2
      · simp [chartScalarR, hy'])
    refine hmul.congr (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.mul_apply]
    by_cases hy' : q.1 ∈ (c i).target
    · simp only [hy', ↓reduceDIte, chartScalarR, chartPullbackFn]; rfl
    · simp [hy', chartScalarR]
  rw [integral_prod _ hiL_pb, integral_prod _ hiR_pb, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (c i).isOpen_target.measurableSet] with y' hy'
  simp only [hy', ↓reduceDIte]
  have hproj_eq : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
      utProj M (utChartInv M (c i) (hc i) y' hy' v) =
        ⟨(c i).invFun y', Set.disjoint_left.mp (c i).disjoint_sigma ((c i).invMapsTo hy')⟩ := fun _ => rfl
  simp_rw [hproj_eq, integral_const_mul, ← mul_neg]
  congr 1
  -- Apply `SphereHarmonics.integral_sphere_gradV_eq_neg_divV` at fixed `y' ∈ (c i).target`!
  have hopen_i : IsOpen ((c i).target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := (c i).isOpen_target.prod isOpen_compl_singleton
  have hu_sm : ContDiffOn ℝ 2 (fun w => chartExtScalar M (c i) (hc i) u_rep y' w) ({0}ᶜ) :=
    ((hu.2 (c i) (hc i)).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun w hw => ⟨hy', hw⟩)
  have hZ_sm : ∀ a : Fin d, ContDiffOn ℝ 2 (fun w => chartExtVec M (c i) (hc i) Z_rep y' w a) ({0}ᶜ) := fun a =>
    ((hZ.2.2 (c i) (hc i) a).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun w hw => ⟨hy', hw⟩)
  have hZ_tan : ∀ w : EuclideanVec d, w ≠ 0 → ∑ a : Fin d, (w a : ℂ) * chartExtVec M (c i) (hc i) Z_rep y' w a = 0 := by
    intro w hw0
    set z' := utChartInv M (c i) (hc i) y' hy' (normSphere w hw0)
    have hrot_v : orthApply (frameToChartRot M (c i) z') (frameVel M z').1 = (normSphere w hw0).1 :=
      chart_vel_from_frame M (hc i) hy' hw0
    have hw_eq : w = ‖w‖ • (normSphere w hw0).1 := by
      change w = ‖w‖ • (‖w‖⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
    have hsum : ∑ a : Fin d, (w a : ℂ) * chartExtVec M (c i) (hc i) Z_rep y' w a =
        (‖w‖ : ℂ) * ∑ a : Fin d, (((normSphere w hw0).1 a : ℝ) : ℂ) *
          orthApplyC (frameToChartRot M (c i) z') (Z_rep z') a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      simp only [chartExtVec, hy', hw0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hwa : (w a : ℂ) = (‖w‖ : ℂ) * (((normSphere w hw0).1 a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (congrArg (fun u : EuclideanVec d => u a) hw_eq)
      rw [hwa]; ring
    rw [hsum, ← hrot_v, sum_orthSphere_orthApplyC, hZ.2.1 z', mul_zero]
  have hsph := integral_sphere_gradV_eq_neg_divV hd
    (fun w => chartExtScalar M (c i) (hc i) u_rep y' w)
    (fun w a => chartExtVec M (c i) (hc i) Z_rep y' w a)
    (fun w hw r hr => isHomogZeroV_chartExtScalar M (c i) (hc i) u_rep y' w hw r hr)
    (fun w hw r hr a => isHomogZeroV_chartExtVec M (c i) (hc i) Z_rep a y' w hw r hr)
    hZ_tan hu_sm hZ_sm y'
  have hlhs_sph : ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        ⟪Z_rep (utChartInv M (c i) (hc i) y' hy' v), rawGradV M u_rep (utChartInv M (c i) (hc i) y' hy' v)⟫_ℂ
        ∂(sphereProbMeasure d) =
      ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (∑ a : Fin d, gradV (fun _ w => chartExtScalar M (c i) (hc i) u_rep y' w) y' v.1 a *
          conj (chartExtVec M (c i) (hc i) Z_rep y' v.1 a)) ∂(sphereProbMeasure d) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
    set z' := utChartInv M (c i) (hc i) y' hy' v
    rw [← orthApplyC_inner (frameToChartRot M (c i) z'), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply, ← chartExtVec_unit M (c i) (hc i) Z_rep hy' v a,
      ← chartExtVec_unit M (c i) (hc i) (rawGradV M u_rep) hy' v a,
      chartExtVec_rawGradV M hu (hc i) hy' hv0 a, gradV0_of_norm_eq_one _ (mem_sphere_zero_iff_norm.mp v.2)]
    rfl
  have hrhs_sph : ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        u_rep (utChartInv M (c i) (hc i) y' hy' v) * conj (rawDivV M Z_rep (utChartInv M (c i) (hc i) y' hy' v))
        ∂(sphereProbMeasure d) =
      ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (chartExtScalar M (c i) (hc i) u_rep y' v.1 *
          conj (divV (fun _ w a => chartExtVec M (c i) (hc i) Z_rep y' w a) y' v.1)) ∂(sphereProbMeasure d) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
    rw [← chartExtScalar_unit M (c i) (hc i) u_rep hy' v,
      ← chartExtScalar_unit M (c i) (hc i) (rawDivV M Z_rep) hy' v,
      chartExtScalar_rawDivV M hZ (hc i) hy' hv0, divV0_of_norm_eq_one _ (mem_sphere_zero_iff_norm.mp v.2)]
    rfl
  rw [hlhs_sph, hrhs_sph, hsph]

/-! ### Instantiation of `FlatPestovSystem` on `C_c^∞(SM°)` -/

/-- **Main Section 3 Instantiation:**
    `mfdPestovSystem` packages `SmoothScalarSubmodule M ν` and `SmoothTanVecSubmodule M ν`
    with the six chart-independent operators into `FlatPestovSystem d`! -/
noncomputable def mfdPestovSystem :
    FlatPestovSystem d (SmoothScalarSubmodule M ν) (SmoothTanVecSubmodule M ν) where
  X := smX M hne hν_chart
  X_vec := smXVec M hne hν_chart
  gradPerp := smGradPerp M hne hν_chart
  gradV := smGradV M hne hν_chart
  divV := smDivV M hne hν_chart
  lapV := smLapV M hne hν_chart
  lapV_eq _ := rfl
  X_skew := smX_skew M hne hν_chart
  X_vec_skew := smXVec_skew M hne hν_chart
  gradV_adj := smGradV_adj M hne hν_chart
  commutator_eq34 u := by
    apply smoothTanVec_ext M
    rw [sub_eq_add_neg, smVecRep_add M hne hν_chart, ← neg_one_smul ℂ (smXVec M hne hν_chart _),
      smVecRep_smul M hne hν_chart]
    simp only [smGradV, smX, smXVec, smGradPerp, LinearMap.coe_mk, AddHom.coe_mk,
      smRep_mkSmoothScalar M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z a
    set u_rep := smRep M u; have hu := smRep_smooth M u
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv1 : ‖(frameVel M z).1‖ = 1 := mem_sphere_zero_iff_norm.mp (frameVel M z).2
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hcd2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry (chartExtScalar M c hc u_rep))
        (c.toFun (utProj M z).1, (frameVel M z).1) :=
      ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0))).of_le (WithTop.coe_le_coe.mpr le_top)
    -- Term 1: `rawGradV (rawX u_rep) z a = gradV (geodesicX (chartExtScalar c u_rep)) (c x) v a`
    have ht1 : rawGradV M (rawX M u_rep) z a = gradV (geodesicX (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 a := by
      simp only [rawGradV, PiLp.toLp_apply, gradV0_of_norm_eq_one _ hv1, gradV]
      have hev : (fun w => chartExtScalar M c hc (rawX M u_rep) (c.toFun (utProj M z).1) w) =ᶠ[𝓝 (frameVel M z).1]
          fun w => geodesicX (chartExtScalar M c hc u_rep) (c.toFun (utProj M z).1) w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
        exact chartExtScalar_rawX M hu hc (c.mapsTo hx) hw
      rw [hev.fderiv_eq]
    -- Term 2: `rawXVec (rawGradV u_rep) z a = geodesicX_vec (gradV (chartExtScalar c u_rep)) (c x) v a`
    have ht2 : rawXVec M (rawGradV M u_rep) z a = geodesicX_vec (gradV (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 a := by
      simp only [rawXVec, PiLp.toLp_apply]
      have hev : (fun y => chartExtVec M c hc (rawGradV M u_rep) y (frameVel M z).1 a) =ᶠ[𝓝 (c.toFun (utProj M z).1)]
          fun y => gradV0 (chartExtScalar M c hc u_rep) y (frameVel M z).1 a := by
        filter_upwards [c.isOpen_target.mem_nhds (c.mapsTo hx)] with y hy
        exact chartExtVec_rawGradV M hu hc hy hv0 a
      have hX_eq : geodesicX_vec (chartExtVec M c hc (rawGradV M u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 a =
          geodesicX_vec (gradV0 (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 a := by
        unfold geodesicX_vec geodesicX gradX dX
        exact Finset.sum_congr rfl fun b _ => by rw [hev.fderiv_eq]
      rw [hX_eq]
      change geodesicX_vec (fun y w b => (‖w‖ : ℂ) * gradV (chartExtScalar M c hc u_rep) y w b) (c.toFun (utProj M z).1) (frameVel M z).1 a = _
      rw [geodesicX_vec_norm_mul (fun b => differentiableAt_first (fun y w => gradV (chartExtScalar M c hc u_rep) y w b)
        ((contDiffAt_gradV (n := 1) hcd2 b).differentiableAt one_ne_zero)) a, hv1, Complex.ofReal_one, one_mul]
    have h34 := congrFun (flat_commutator_eq34 (chartExtScalar M c hc u_rep) hv1 hcd2) a
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_one_mul, ht1, ht2]
    change gradV (geodesicX (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 a +
      -geodesicX_vec (gradV (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 a =
      gradPerp (chartExtScalar M c hc u_rep) (c.toFun (utProj M z).1) (frameVel M z).1 a
    rw [← sub_eq_add_neg]; exact h34
  divV_gradPerp_eq35 u := by
    apply smoothScalar_ext M
    rw [sub_eq_add_neg, sub_eq_add_neg,
      ← neg_one_smul ℂ (smX M hne hν_chart (smLapV M hne hν_chart u)),
      ← neg_one_smul ℂ (((d - 1 : ℕ) : ℂ) • smX M hne hν_chart u)]
    simp only [smRep_smul M hne hν_chart, smRep_add M hne hν_chart]
    simp only [smDivV, smGradPerp, smLapV, smX, smGradV, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smRep_mkSmoothScalar M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z
    set u_rep := smRep M u; have hu := smRep_smooth M u
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv1 : ‖(frameVel M z).1‖ = 1 := mem_sphere_zero_iff_norm.mp (frameVel M z).2
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hcd3 : ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry (chartExtScalar M c hc u_rep))
        (c.toFun (utProj M z).1, (frameVel M z).1) :=
      ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0))).of_le (WithTop.coe_le_coe.mpr le_top)
    have htL : rawDivV M (rawGradPerp M u_rep) z = divV (gradPerp (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 := by
      unfold rawDivV; rw [divV0_of_norm_eq_one _ hv1]; unfold divV
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev : (fun w => chartExtVec M c hc (rawGradPerp M u_rep) (c.toFun (utProj M z).1) w a) =ᶠ[𝓝 (frameVel M z).1]
          fun w => gradPerp (chartExtScalar M c hc u_rep) (c.toFun (utProj M z).1) w a := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
        exact chartExtVec_rawGradPerp M hu hc (c.mapsTo hx) hw a
      rw [hev.fderiv_eq]
    have htR1 : rawDivV M (rawGradV M (rawX M u_rep)) z = lapV (geodesicX (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 := by
      change rawLapV M (rawX M u_rep) z = _
      have hz_inv : utChartInv M c hc (c.toFun (utProj M z).1) (c.mapsTo hx) (frameVel M z) = z :=
        utChartInv_utChartFwd M c hc z hx
      have h1 := chartExtScalar_rawLapV_unit M (isSmoothCompactScalar_rawX M hu) hc (c.mapsTo hx) hv1
      rw [chartExtScalar_unit M c hc (rawLapV M (rawX M u_rep)) (c.mapsTo hx) (frameVel M z), hz_inv] at h1
      rw [h1]
      -- On a neighborhood of `(c x, v)`, `chartExtScalar c (rawX u_rep) = geodesicX (chartExtScalar c u_rep)`!
      have hev_p : Function.uncurry (chartExtScalar M c hc (rawX M u_rep)) =ᶠ[𝓝 (c.toFun (utProj M z).1, (frameVel M z).1)]
          Function.uncurry (geodesicX (chartExtScalar M c hc u_rep)) := by
        filter_upwards [hopen.mem_nhds ⟨c.mapsTo hx, hv0⟩] with ⟨y', w'⟩ ⟨hy', hw'⟩
        exact chartExtScalar_rawX M hu hc hy' hw'
      unfold lapV divV gradV
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev_v : (fun w => fderiv ℝ (fun w' => chartExtScalar M c hc (rawX M u_rep) (c.toFun (utProj M z).1) w') w (eVec d a)) =ᶠ[𝓝 (frameVel M z).1]
          fun w => fderiv ℝ (fun w' => geodesicX (chartExtScalar M c hc u_rep) (c.toFun (utProj M z).1) w') w (eVec d a) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
        have hev_w : (fun w' => chartExtScalar M c hc (rawX M u_rep) (c.toFun (utProj M z).1) w') =ᶠ[𝓝 w]
            fun w' => geodesicX (chartExtScalar M c hc u_rep) (c.toFun (utProj M z).1) w' := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w' hw'
          exact chartExtScalar_rawX M hu hc (c.mapsTo hx) hw'
        rw [hev_w.fderiv_eq]
      rw [hev_v.fderiv_eq]
    have htR2 : rawX M (rawDivV M (rawGradV M u_rep)) z = geodesicX (lapV (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 := by
      change rawX M (rawLapV M u_rep) z = _
      unfold rawX geodesicX gradX dX
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev_x : (fun y => chartExtScalar M c hc (rawLapV M u_rep) y (frameVel M z).1) =ᶠ[𝓝 (c.toFun (utProj M z).1)]
          fun y => lapV (chartExtScalar M c hc u_rep) y (frameVel M z).1 := by
        filter_upwards [c.isOpen_target.mem_nhds (c.mapsTo hx)] with y hy
        exact chartExtScalar_rawLapV_unit M hu hc hy hv1
      rw [hev_x.fderiv_eq]
    have h35 := flat_divV_gradPerp_eq35 (chartExtScalar M c hc u_rep) (isHomogZeroV_chartExtScalar M c hc u_rep) hv1 hcd3
    rw [htL, htR1, htR2]
    change divV (gradPerp (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 =
      (1 / 2 : ℂ) * ((lapV (geodesicX (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 +
        (-1 : ℂ) * geodesicX (lapV (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1) +
        (-1 : ℂ) * (((d - 1 : ℕ) : ℂ) * geodesicX (chartExtScalar M c hc u_rep) (c.toFun (utProj M z).1) (frameVel M z).1))
    rw [h35]; ring
  pestov_op_eq36 u := by
    apply smoothScalar_ext M
    rw [sub_eq_add_neg,
      ← neg_one_smul ℂ (smDivV M hne hν_chart (smXVec M hne hν_chart (smXVec M hne hν_chart (smGradV M hne hν_chart u))))]
    simp only [smRep_add M hne hν_chart, smRep_smul M hne hν_chart]
    simp only [smX, smLapV, smDivV, smXVec, smGradV, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smRep_mkSmoothScalar M hne hν_chart, smVecRep_mkSmoothTanVec M hne hν_chart]
    ext z
    set u_rep := smRep M u; have hu := smRep_smooth M u
    set c := frameChart M (utProj M z); have hc := frameChart_mem M (utProj M z); have hx := mem_frameChart_source M (utProj M z)
    have hv1 : ‖(frameVel M z).1‖ = 1 := mem_sphere_zero_iff_norm.mp (frameVel M z).2
    have hv0 : (frameVel M z).1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    have hopen : IsOpen (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) := c.isOpen_target.prod isOpen_compl_singleton
    have hcd4 : ContDiffAt ℝ (4 : WithTop ℕ∞) (Function.uncurry (chartExtScalar M c hc u_rep))
        (c.toFun (utProj M z).1, (frameVel M z).1) :=
      ((hu.2 c hc).contDiffAt (hopen.mem_nhds (Set.mk_mem_prod (c.mapsTo hx) hv0))).of_le (WithTop.coe_le_coe.mpr le_top)
    have ht1 : rawX M (rawDivV M (rawGradV M (rawX M u_rep))) z =
        geodesicX (lapV (geodesicX (chartExtScalar M c hc u_rep))) (c.toFun (utProj M z).1) (frameVel M z).1 := by
      change ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
          fderiv ℝ (fun y => chartExtScalar M c hc (rawLapV M (rawX M u_rep)) y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a) =
        ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
          fderiv ℝ (fun y => lapV (geodesicX (chartExtScalar M c hc u_rep)) y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a)
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev_x : (fun y => chartExtScalar M c hc (rawLapV M (rawX M u_rep)) y (frameVel M z).1) =ᶠ[𝓝 (c.toFun (utProj M z).1)]
          fun y => lapV (geodesicX (chartExtScalar M c hc u_rep)) y (frameVel M z).1 := by
        filter_upwards [c.isOpen_target.mem_nhds (c.mapsTo hx)] with y hy
        rw [chartExtScalar_rawLapV_unit M (isSmoothCompactScalar_rawX M hu) hc hy hv1]
        unfold lapV divV gradV
        refine Finset.sum_congr rfl fun b _ => ?_
        have hev_v : (fun w => fderiv ℝ (fun w' => chartExtScalar M c hc (rawX M u_rep) y w') w (eVec d b)) =ᶠ[𝓝 (frameVel M z).1]
            fun w => fderiv ℝ (fun w' => geodesicX (chartExtScalar M c hc u_rep) y w') w (eVec d b) := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
          have hev_w : (fun w' => chartExtScalar M c hc (rawX M u_rep) y w') =ᶠ[𝓝 w]
              fun w' => geodesicX (chartExtScalar M c hc u_rep) y w' := by
            filter_upwards [isOpen_compl_singleton.mem_nhds hw] with w' hw'
            exact chartExtScalar_rawX M hu hc hy hw'
          rw [hev_w.fderiv_eq]
        rw [hev_v.fderiv_eq]
      rw [hev_x.fderiv_eq]
    have ht2 : rawDivV M (rawXVec M (rawXVec M (rawGradV M u_rep))) z =
        divV (geodesicX_vec (geodesicX_vec (gradV (chartExtScalar M c hc u_rep)))) (c.toFun (utProj M z).1) (frameVel M z).1 := by
      rw [← divV_XX_gradV0_eq (isHomogZeroV_chartExtScalar M c hc u_rep) hv1 hcd4]
      unfold rawDivV; rw [divV0_of_norm_eq_one _ hv1]; unfold divV
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev_v : (fun w => chartExtVec M c hc (rawXVec M (rawXVec M (rawGradV M u_rep))) (c.toFun (utProj M z).1) w a) =ᶠ[𝓝 (frameVel M z).1]
          fun w => geodesicX_vec (geodesicX_vec (gradV0 (chartExtScalar M c hc u_rep))) (c.toFun (utProj M z).1) w a := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
        rw [chartExtVec_rawXVec M (isSmoothCompactTanVec_rawXVec M (isSmoothCompactTanVec_rawGradV M hu)) hc (c.mapsTo hx) hw a]
        have hev_x1 : (fun y => chartExtVec M c hc (rawXVec M (rawGradV M u_rep)) y w a) =ᶠ[𝓝 (c.toFun (utProj M z).1)]
            fun y => geodesicX_vec (gradV0 (chartExtScalar M c hc u_rep)) y w a := by
          filter_upwards [c.isOpen_target.mem_nhds (c.mapsTo hx)] with y hy
          rw [chartExtVec_rawXVec M (isSmoothCompactTanVec_rawGradV M hu) hc hy hw a]
          have hev_x0 : (fun y' => chartExtVec M c hc (rawGradV M u_rep) y' w a) =ᶠ[𝓝 y]
              fun y' => gradV0 (chartExtScalar M c hc u_rep) y' w a := by
            filter_upwards [c.isOpen_target.mem_nhds hy] with y' hy'
            exact chartExtVec_rawGradV M hu hc hy' hw a
          change ∑ b : Fin d, (unitCoord w b : ℂ) * fderiv ℝ (fun y' => chartExtVec M c hc (rawGradV M u_rep) y' w a) y (eVec d b) =
            ∑ b : Fin d, (unitCoord w b : ℂ) * fderiv ℝ (fun y' => gradV0 (chartExtScalar M c hc u_rep) y' w a) y (eVec d b)
          exact Finset.sum_congr rfl fun b _ => by rw [hev_x0.fderiv_eq]
        change ∑ b : Fin d, (unitCoord w b : ℂ) * fderiv ℝ (fun y => chartExtVec M c hc (rawXVec M (rawGradV M u_rep)) y w a) (c.toFun (utProj M z).1) (eVec d b) =
          ∑ b : Fin d, (unitCoord w b : ℂ) * fderiv ℝ (fun y => geodesicX_vec (gradV0 (chartExtScalar M c hc u_rep)) y w a) (c.toFun (utProj M z).1) (eVec d b)
        exact Finset.sum_congr rfl fun b _ => by rw [hev_x1.fderiv_eq]
      rw [hev_v.fderiv_eq]
    have ht3 : rawX M (rawX M u_rep) z = geodesicX (geodesicX (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1 := by
      change ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
          fderiv ℝ (fun y => chartExtScalar M c hc (rawX M u_rep) y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a) =
        ∑ a : Fin d, (unitCoord (frameVel M z).1 a : ℂ) *
          fderiv ℝ (fun y => geodesicX (chartExtScalar M c hc u_rep) y (frameVel M z).1) (c.toFun (utProj M z).1) (eVec d a)
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev_x : (fun y => chartExtScalar M c hc (rawX M u_rep) y (frameVel M z).1) =ᶠ[𝓝 (c.toFun (utProj M z).1)]
          fun y => geodesicX (chartExtScalar M c hc u_rep) y (frameVel M z).1 := by
        filter_upwards [c.isOpen_target.mem_nhds (c.mapsTo hx)] with y hy
        exact chartExtScalar_rawX M hu hc hy hv0
      rw [hev_x.fderiv_eq]
    have h36 := flat_pestov_operator_eq36 (chartExtScalar M c hc u_rep) (isHomogZeroV_chartExtScalar M c hc u_rep) hv1 hcd4
    rw [ht1, ht2, ht3]
    change geodesicX (lapV (geodesicX (chartExtScalar M c hc u_rep))) (c.toFun (utProj M z).1) (frameVel M z).1 +
      (-1 : ℂ) * divV (geodesicX_vec (geodesicX_vec (gradV (chartExtScalar M c hc u_rep)))) (c.toFun (utProj M z).1) (frameVel M z).1 =
      -((d - 1 : ℕ) : ℂ) * geodesicX (geodesicX (chartExtScalar M c hc u_rep)) (c.toFun (utProj M z).1) (frameVel M z).1
    linear_combination h36

end SmoothOperators

end SmoothPestovInst

end PolyhedralBilliards

end


