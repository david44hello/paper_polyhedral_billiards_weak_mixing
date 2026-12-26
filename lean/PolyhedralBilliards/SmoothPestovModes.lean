-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovSystem

/-!
# Smooth Flat Pestov System & Harmonic Mode Identities on `SM°` (Section 3, Lemma 3.1)

Constructs on any compact oriented flat polyhedral cone `d`-manifold `M : FlatConeMfd d hd`
(`d ≥ 2`):
1. Degree-0 homogeneous spherical gradient `gradV0 u x w a := (‖w‖ : ℂ) * gradV u x w a`,
   satisfying `divV (gradV0 u) = lapV u` and `divV (X_vec (X_vec (gradV0 u))) = divV (X_vec (X_vec (gradV u)))`
   on `‖v‖ = 1`, together with `O(d)` covariance of all six differential operators on `ℝ^d × (ℝ^d \ {0})`.
2. Smooth compactly supported scalar and tangential vector-field submodules
   `SmoothScalarSubmodule M ν` and `SmoothTanVecSubmodule M ν` inside `Lp`, with canonical
   representatives and well-defined chart-independent operators instantiating
   `mfdPestovSystem : FlatPestovSystem d (SmoothScalarSubmodule M ν) (SmoothTanVecSubmodule M ν)`.
3. Exact mode Pestov identities `(P1)`, `(P2)`, `(P3)`, `(P3-d3)`, `(P2-d2)` (for `d = 2` via
   `SO(2)` Wirtinger integration by parts), pairwise adjointness `(X_+)^* = -X_-`, and
   `HasWeakGrad` for every smooth compactly supported section and every `chartTensorLp`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

/-! ## Section 1: Degree-0 Spherical Gradient `gradV0` and `O(d)` Covariance on `ℝ^d × (ℝ^d \ {0})` -/

section FlatCovariance

variable {d : ℕ}

/-- Degree-0 homogeneous extension of the spherical gradient: `gradV0 u x w a = ‖w‖ * gradV u x w a`.
    Equals `gradV u x v a` on `S^{d-1}` (`‖v‖ = 1`), is tangential and degree-0 homogeneous in `w`,
    and satisfies `divV (gradV0 u) = lapV u` on `S^{d-1}`. -/
noncomputable def gradV0 (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x w : EuclideanVec d) (a : Fin d) : ℂ :=
  (‖w‖ : ℂ) * gradV u x w a

lemma gradV0_of_norm_eq_one (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hv : ‖v‖ = 1) (a : Fin d) :
    gradV0 u x v a = gradV u x v a := by
  simp [gradV0, hv]

lemma isHomogZeroV_gradV0 {u : EuclideanVec d → EuclideanVec d → ℂ}
    (hh : IsHomogZeroV u) (a : Fin d) :
    IsHomogZeroV (fun x w => gradV0 u x w a) := by
  intro x v hv0 r hr
  dsimp only [gradV0]
  have hr_ne : r ≠ 0 := hr.ne'
  -- `u x (r • w) = u x w` near `v` implies `r • fderiv (u x) (r • v) = fderiv (u x) v`
  have hev : (fun w : EuclideanVec d => u x (r • w)) =ᶠ[𝓝 v] (fun w => u x w) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv0] with w hw
    exact hh x w hw r hr
  have h1 : fderiv ℝ (fun w => u x w) v = fderiv ℝ (fun w => u x (r • w)) v := hev.fderiv_eq.symm
  have hcomp : fderiv ℝ (fun w => u x (r • w)) v =
      (fderiv ℝ (fun w => u x w) (r • v)).comp (r • ContinuousLinearMap.id ℝ (EuclideanVec d)) := by
    by_cases hdiff : DifferentiableAt ℝ (fun w => u x w) (r • v)
    · exact (hdiff.hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul r)).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (fun w => u x (r • w)) v := fun hd => by
        have hinv : HasFDerivAt (fun w : EuclideanVec d => r⁻¹ • w)
            (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanVec d)) (r • v) :=
          (hasFDerivAt_id (r • v)).const_smul r⁻¹
        have hinv_v : r⁻¹ • (r • v) = v := by rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
        have hback : DifferentiableAt ℝ (fun w => u x (r • (r⁻¹ • w))) (r • v) :=
          ((hinv_v ▸ hd.hasFDerivAt).comp (r • v) hinv).differentiableAt
        have heq_f : (fun w : EuclideanVec d => u x (r • (r⁻¹ • w))) = fun w => u x w := by
          ext w; rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
        rw [heq_f] at hback; exact hdiff hback
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hdiff]
      ext w; simp
  have heval := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) (h1.trans hcomp)
  have hcomp_ev : ((fderiv ℝ (fun w => u x w) (r • v)).comp (r • ContinuousLinearMap.id ℝ (EuclideanVec d))) (eVec d a) =
      (r : ℂ) * fderiv ℝ (fun w => u x w) (r • v) (eVec d a) := by
    change fderiv ℝ (fun w => u x w) (r • v) (r • eVec d a) = _
    rw [map_smul, Complex.real_smul]
  rw [hcomp_ev] at heval
  rw [norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul]
  change ((r : ℂ) * (‖v‖ : ℂ)) * fderiv ℝ (fun w => u x w) (r • v) (eVec d a) =
    (‖v‖ : ℂ) * fderiv ℝ (fun w => u x w) v (eVec d a)
  rw [heval]; ring

lemma gradV0_tangential {u : EuclideanVec d → EuclideanVec d → ℂ}
    (hh : IsHomogZeroV u) {x v : EuclideanVec d} (hv0 : v ≠ 0)
    (hu : DifferentiableAt ℝ (fun w => u x w) v) :
    ∑ a : Fin d, (v a : ℂ) * gradV0 u x v a = 0 := by
  have h1 : ∑ a : Fin d, (v a : ℂ) * gradV0 u x v a =
      (‖v‖ : ℂ) * ∑ a : Fin d, (v a : ℂ) * gradV u x v a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp [gradV0]; ring
  rw [h1, gradV_tangential hh hv0 hu, mul_zero]

lemma divV_norm_mul_eq_divV {Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ}
    {x v : EuclideanVec d} (hv : ‖v‖ = 1)
    (hZ_diff : ∀ a, DifferentiableAt ℝ (fun w => Z x w a) v)
    (hZ_tan : ∑ a : Fin d, (v a : ℂ) * Z x v a = 0) :
    divV (fun y w a => (‖w‖ : ℂ) * Z y w a) x v = divV Z x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  unfold divV
  have hnormC_d : HasFDerivAt (fun w : EuclideanVec d => (‖w‖ : ℂ))
      (Complex.ofRealCLM.comp (‖v‖⁻¹ • innerSL ℝ v)) v :=
    Complex.ofRealCLM.hasFDerivAt.comp v (hasFDerivAt_norm_vec hv0)
  have hterm : ∀ a : Fin d,
      fderiv ℝ (fun w => (‖w‖ : ℂ) * Z x w a) v (eVec d a) =
        (v a : ℂ) * Z x v a + fderiv ℝ (fun w => Z x w a) v (eVec d a) := fun a => by
    have hmul := (hnormC_d.fun_mul (hZ_diff a).hasFDerivAt).fderiv
    have hev := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) hmul
    have hsimp : ((‖v‖ : ℂ) • fderiv ℝ (fun w => Z x w a) v +
        Z x v a • (Complex.ofRealCLM.comp (‖v‖⁻¹ • innerSL ℝ v))) (eVec d a) =
        (‖v‖ : ℂ) * fderiv ℝ (fun w => Z x w a) v (eVec d a) + Z x v a * ((‖v‖⁻¹ * v a : ℝ) : ℂ) := by
      change (‖v‖ : ℂ) * fderiv ℝ (fun w => Z x w a) v (eVec d a) +
        Z x v a * (((‖v‖⁻¹ : ℝ) * ⟪v, eVec d a⟫_ℝ : ℝ) : ℂ) = _
      rw [inner_eVec_right]
    rw [hev, hsimp, hv]
    simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, hZ_tan, zero_add]

lemma divV_gradV0_eq_lapV {u : EuclideanVec d → EuclideanVec d → ℂ}
    (hh : IsHomogZeroV u) {x v : EuclideanVec d} (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    divV (gradV0 u) x v = lapV u x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hdiff : ∀ a, DifferentiableAt ℝ (fun w => gradV u x w a) v := fun a =>
    differentiableAt_second (fun y w => gradV u y w a)
      ((contDiffAt_gradV (n := 1) hu a).differentiableAt one_ne_zero)
  have htan : ∑ a : Fin d, (v a : ℂ) * gradV u x v a = 0 :=
    gradV_tangential hh hv0 (differentiableAt_second u (hu.differentiableAt two_ne_zero))
  exact divV_norm_mul_eq_divV hv hdiff htan

lemma geodesicX_vec_norm_mul {Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ}
    {x w : EuclideanVec d} (hZ : ∀ a, DifferentiableAt ℝ (fun y => Z y w a) x) (a : Fin d) :
    geodesicX_vec (fun y z b => (‖z‖ : ℂ) * Z y z b) x w a = (‖w‖ : ℂ) * geodesicX_vec Z x w a := by
  unfold geodesicX_vec geodesicX gradX dX
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := ((hasFDerivAt_const (‖w‖ : ℂ) x).fun_mul (hZ a).hasFDerivAt).fderiv
  have h2 := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d b)) h1
  have h3 : ((‖w‖ : ℂ) • fderiv ℝ (fun y => Z y w a) x + Z x w a • (0 : EuclideanVec d →L[ℝ] ℂ)) (eVec d b) =
      (‖w‖ : ℂ) * fderiv ℝ (fun y => Z y w a) x (eVec d b) := by
    change (‖w‖ : ℂ) * fderiv ℝ (fun y => Z y w a) x (eVec d b) + Z x w a * 0 = _
    ring
  rw [h2, h3]; ring

lemma divV_XX_gradV0_eq {u : EuclideanVec d → EuclideanVec d → ℂ}
    (hh : IsHomogZeroV u) {x v : EuclideanVec d} (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (4 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    divV (geodesicX_vec (geodesicX_vec (gradV0 u))) x v =
      divV (geodesicX_vec (geodesicX_vec (gradV u))) x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hgv_cd3 : ∀ a, ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry (fun y w => gradV u y w a)) (x, v) :=
    fun a => contDiffAt_gradV (n := 3) hu a
  have hXgv_cd2 : ∀ a, ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry (fun y w => geodesicX_vec (gradV u) y w a)) (x, v) :=
    fun a => contDiffAt_geodesicX (n := 2) hv0 (hgv_cd3 a)
  have hXXgv_cd1 : ∀ a, ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry (fun y w => geodesicX_vec (geodesicX_vec (gradV u)) y w a)) (x, v) :=
    fun a => contDiffAt_geodesicX (n := 1) hv0 (hXgv_cd2 a)
  -- Near `v`, `geodesicX_vec (geodesicX_vec (gradV0 u)) x w a = ‖w‖ * geodesicX_vec (geodesicX_vec (gradV u)) x w a`!
  have hev_a : ∀ a, (fun w => geodesicX_vec (geodesicX_vec (gradV0 u)) x w a) =ᶠ[𝓝 v]
      fun w => (‖w‖ : ℂ) * geodesicX_vec (geodesicX_vec (gradV u)) x w a := fun a => by
    have hev_p : ∀ᶠ p in 𝓝 (x, v), ∀ b,
        ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry (fun y z => gradV u y z b)) p ∧
        ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry (fun y z => geodesicX_vec (gradV u) y z b)) p := by
      have h1 : ∀ b, ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry (fun y z => gradV u y z b)) p :=
        fun b => ((hgv_cd3 b).of_le (by norm_num)).eventually (by simp)
      have h2 : ∀ b, ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry (fun y z => geodesicX_vec (gradV u) y z b)) p :=
        fun b => ((hXgv_cd2 b).of_le (by norm_num)).eventually (by simp)
      have hall := eventually_all.mpr fun b => (h1 b).and (h2 b)
      exact hall
    have hev_w : ∀ᶠ w in 𝓝 v, ∀ᶠ y in 𝓝 x, ∀ b,
        DifferentiableAt ℝ (fun y' => gradV u y' w b) y ∧
        DifferentiableAt ℝ (fun y' => geodesicX_vec (gradV u) y' w b) y := by
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hev_p
      filter_upwards [hV] with w hw
      filter_upwards [hU] with y hy
      intro b
      have hpb := hUV (Set.mk_mem_prod hy hw) b
      exact ⟨differentiableAt_first (fun y z => gradV u y z b) (hpb.1.differentiableAt two_ne_zero),
        differentiableAt_first (fun y z => geodesicX_vec (gradV u) y z b) (hpb.2.differentiableAt one_ne_zero)⟩
    filter_upwards [hev_w] with w hw
    have hX1_ev : (fun y => geodesicX_vec (gradV0 u) y w a) =ᶠ[𝓝 x]
        fun y => (‖w‖ : ℂ) * geodesicX_vec (gradV u) y w a := by
      filter_upwards [hw] with y hy
      exact geodesicX_vec_norm_mul (fun b => (hy b).1) a
    have hX2_eq : geodesicX_vec (geodesicX_vec (gradV0 u)) x w a =
        geodesicX_vec (fun y z b => (‖z‖ : ℂ) * geodesicX_vec (gradV u) y z b) x w a := by
      change ∑ b : Fin d, (unitCoord w b : ℂ) * fderiv ℝ (fun y => geodesicX_vec (gradV0 u) y w a) x (eVec d b) =
        ∑ b : Fin d, (unitCoord w b : ℂ) * fderiv ℝ (fun y => (‖w‖ : ℂ) * geodesicX_vec (gradV u) y w a) x (eVec d b)
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hX1_ev.fderiv_eq]
    rw [hX2_eq]
    exact geodesicX_vec_norm_mul (fun b => (mem_of_mem_nhds hw b).2) a
  have hdiv_eq : divV (geodesicX_vec (geodesicX_vec (gradV0 u))) x v =
      divV (fun y w a => (‖w‖ : ℂ) * geodesicX_vec (geodesicX_vec (gradV u)) y w a) x v := by
    unfold divV
    refine Finset.sum_congr rfl fun a _ => by rw [(hev_a a).fderiv_eq]
  rw [hdiv_eq]
  -- Check tangency of `geodesicX_vec (geodesicX_vec (gradV u))` at `(x, v)`
  have htan_X : (fun y => ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (gradV u) y v a) =ᶠ[𝓝 x] fun _ => 0 := by
    have hev_u : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) p :=
      (hu.of_le (by norm_num)).eventually (by simp)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hev_u
    have hU' : ∀ᶠ y in 𝓝 x, ∀ᶠ y' in 𝓝 y, y' ∈ U := by
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)] with y hy
      exact Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
    filter_upwards [hU'] with y hyU
    have htan_y : (fun y' => ∑ a : Fin d, (v a : ℂ) * gradV u y' v a) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hyU] with y' hy'
      have hcd3 : ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) (y', v) :=
        hUV (Set.mk_mem_prod hy' (mem_of_mem_nhds hV))
      exact gradV_tangential hh hv0 (differentiableAt_second u (hcd3.differentiableAt (by norm_num)))
    have hcd3_y : ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) (y, v) :=
      hUV (Set.mk_mem_prod (mem_of_mem_nhds hyU) (mem_of_mem_nhds hV))
    have hdiff_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y' => (v a : ℂ) * gradV u y' v a) y := fun a _ =>
      (differentiableAt_const _).fun_mul (differentiableAt_first (fun y' w => gradV u y' w a)
        ((contDiffAt_gradV (n := 1) (hcd3_y.of_le (by norm_num)) a).differentiableAt one_ne_zero))
    have hswap : ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (gradV u) y v a =
        ∑ b : Fin d, (unitCoord v b : ℂ) *
          fderiv ℝ (fun y' => ∑ a : Fin d, (v a : ℂ) * gradV u y' v a) y (eVec d b) := by
      calc ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (gradV u) y v a
          = ∑ a : Fin d, ∑ b : Fin d, (v a : ℂ) * ((unitCoord v b : ℂ) * gradX (fun y' w => gradV u y' w a) y v b) :=
            Finset.sum_congr rfl fun a _ => by rw [geodesicX_vec, geodesicX, Finset.mul_sum]
        _ = ∑ b : Fin d, ∑ a : Fin d, (v a : ℂ) * ((unitCoord v b : ℂ) * gradX (fun y' w => gradV u y' w a) y v b) :=
            Finset.sum_comm
        _ = ∑ b : Fin d, (unitCoord v b : ℂ) *
              fderiv ℝ (fun y' => ∑ a : Fin d, (v a : ℂ) * gradV u y' v a) y (eVec d b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [fderiv_fun_sum hdiff_a]
            have hsum_ev : (∑ a : Fin d, fderiv ℝ (fun y' => (v a : ℂ) * gradV u y' v a) y) (eVec d b) =
                ∑ a : Fin d, fderiv ℝ (fun y' => (v a : ℂ) * gradV u y' v a) y (eVec d b) := by simp
            rw [hsum_ev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hd_a : DifferentiableAt ℝ (fun y' => gradV u y' v a) y :=
              differentiableAt_first (fun y' w => gradV u y' w a)
                ((contDiffAt_gradV (n := 1) (hcd3_y.of_le (by norm_num)) a).differentiableAt one_ne_zero)
            rw [fderiv_const_mul hd_a]; simp [gradX, dX]; ring
    rw [hswap]
    refine Finset.sum_eq_zero fun b _ => by rw [htan_y.fderiv_eq]; simp
  have htan_XX : ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (geodesicX_vec (gradV u)) x v a = 0 := by
    have hdiff_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y => (v a : ℂ) * geodesicX_vec (gradV u) y v a) x := fun a _ =>
      (differentiableAt_const _).fun_mul (differentiableAt_first _ ((hXgv_cd2 a).differentiableAt two_ne_zero))
    have hswap : ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (geodesicX_vec (gradV u)) x v a =
        ∑ b : Fin d, (unitCoord v b : ℂ) *
          fderiv ℝ (fun y => ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (gradV u) y v a) x (eVec d b) := by
      calc ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (geodesicX_vec (gradV u)) x v a
          = ∑ a : Fin d, ∑ b : Fin d, (v a : ℂ) * ((unitCoord v b : ℂ) * gradX (fun y w => geodesicX_vec (gradV u) y w a) x v b) :=
            Finset.sum_congr rfl fun a _ => by rw [geodesicX_vec, geodesicX, Finset.mul_sum]
        _ = ∑ b : Fin d, ∑ a : Fin d, (v a : ℂ) * ((unitCoord v b : ℂ) * gradX (fun y w => geodesicX_vec (gradV u) y w a) x v b) :=
            Finset.sum_comm
        _ = ∑ b : Fin d, (unitCoord v b : ℂ) *
              fderiv ℝ (fun y => ∑ a : Fin d, (v a : ℂ) * geodesicX_vec (gradV u) y v a) x (eVec d b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [fderiv_fun_sum hdiff_a]
            have hsum_ev : (∑ a : Fin d, fderiv ℝ (fun y => (v a : ℂ) * geodesicX_vec (gradV u) y v a) x) (eVec d b) =
                ∑ a : Fin d, fderiv ℝ (fun y => (v a : ℂ) * geodesicX_vec (gradV u) y v a) x (eVec d b) := by simp
            rw [hsum_ev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hd_a : DifferentiableAt ℝ (fun y => geodesicX_vec (gradV u) y v a) x :=
              differentiableAt_first _ ((hXgv_cd2 a).differentiableAt two_ne_zero)
            rw [fderiv_const_mul hd_a]; simp [gradX, dX]; ring
    rw [hswap]
    refine Finset.sum_eq_zero fun b _ => by rw [htan_X.fderiv_eq]; simp
  exact divV_norm_mul_eq_divV hv (fun a => differentiableAt_second _ ((hXXgv_cd1 a).differentiableAt one_ne_zero)) htan_XX

/-! ### `O(d)` Covariance of Flat Operators on `ℝ^d × (ℝ^d \ {0})` -/

lemma orthApply_inv_eVec_eq {R : OrthGroup (EuclideanVec d)} (a : Fin d) :
    orthApply R⁻¹ (eVec d a) = ∑ b : Fin d, (orthApply R (eVec d b) a) • eVec d b := by
  ext k
  have hcoord : (∑ b : Fin d, (orthApply R (eVec d b) a) • eVec d b) k = orthApply R (eVec d k) a := by
    change EuclideanSpace.proj k (∑ b : Fin d, (orthApply R (eVec d b) a) • eVec d b) = _
    rw [map_sum, Finset.sum_eq_single k]
    · simp [EuclideanSpace.proj, eVec_apply]
    · intro b _ hbk; simp [EuclideanSpace.proj, eVec_apply, Ne.symm hbk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hcoord]
  have hip1 : orthApply R⁻¹ (eVec d a) k = ⟪orthApply R⁻¹ (eVec d a), eVec d k⟫_ℝ := (inner_eVec_right _ k).symm
  have hip2 : orthApply R (eVec d k) a = ⟪eVec d a, orthApply R (eVec d k)⟫_ℝ := by
    rw [real_inner_comm, inner_eVec_right]
  rw [hip1, hip2, ← haar_orthApply_inner R (orthApply R⁻¹ (eVec d a)) (eVec d k),
    ← haar_orthApply_mul, mul_inv_cancel, haar_orthApply_one]

lemma fderiv_orth_affine_eVec {f₁ f₂ : EuclideanVec d → ℂ} {R : OrthGroup (EuclideanVec d)}
    {t x : EuclideanVec d}
    (hf₂ : DifferentiableAt ℝ f₂ (orthApply R x + t))
    (hev : (fun y => f₂ (orthApply R y + t)) =ᶠ[𝓝 x] f₁) (a : Fin d) :
    fderiv ℝ f₂ (orthApply R x + t) (eVec d a) =
      orthApplyC R (WithLp.toLp 2 (fun b => fderiv ℝ f₁ x (eVec d b))) a := by
  have hlin : HasFDerivAt (fun y : EuclideanVec d => orthApply R y + t) R.1.val.toContinuousLinearMap x :=
    (R.1.val.toContinuousLinearMap.hasFDerivAt (x := x)).add_const t
  have hcomp := (hf₂.hasFDerivAt.comp x hlin).fderiv
  have hfd : fderiv ℝ f₁ x = (fderiv ℝ f₂ (orthApply R x + t)).comp R.1.val.toContinuousLinearMap :=
    hev.fderiv_eq.symm.trans hcomp
  have heval := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (orthApply R⁻¹ (eVec d a))) hfd
  have hRR : orthApply R (orthApply R⁻¹ (eVec d a)) = eVec d a := by
    rw [← haar_orthApply_mul, mul_inv_cancel, haar_orthApply_one]
  change fderiv ℝ f₁ x (orthApply R⁻¹ (eVec d a)) = fderiv ℝ f₂ (orthApply R x + t) (orthApply R (orthApply R⁻¹ (eVec d a))) at heval
  rw [hRR, orthApply_inv_eVec_eq, map_sum] at heval
  rw [← heval, orthApplyC_apply, orthApplyCLinear_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, Complex.real_smul]

lemma gradX_orth_conj {u₁ u₂ : EuclideanVec d → EuclideanVec d → ℂ} {R : OrthGroup (EuclideanVec d)}
    {t x w : EuclideanVec d}
    (hu₂ : DifferentiableAt ℝ (fun y => u₂ y (orthApply R w)) (orthApply R x + t))
    (hev : (fun y => u₂ (orthApply R y + t) (orthApply R w)) =ᶠ[𝓝 x] fun y => u₁ y w) (a : Fin d) :
    gradX u₂ (orthApply R x + t) (orthApply R w) a =
      orthApplyC R (WithLp.toLp 2 (fun b => gradX u₁ x w b)) a :=
  fderiv_orth_affine_eVec hu₂ hev a

lemma gradV_orth_conj {u₁ u₂ : EuclideanVec d → EuclideanVec d → ℂ} {R : OrthGroup (EuclideanVec d)}
    {t x w : EuclideanVec d}
    (hu₂ : DifferentiableAt ℝ (fun z => u₂ (orthApply R x + t) z) (orthApply R w))
    (hev : (fun z => u₂ (orthApply R x + t) (orthApply R z)) =ᶠ[𝓝 w] fun z => u₁ x z) (a : Fin d) :
    gradV u₂ (orthApply R x + t) (orthApply R w) a =
      orthApplyC R (WithLp.toLp 2 (fun b => gradV u₁ x w b)) a := by
  unfold gradV
  have hev' : (fun z => u₂ (orthApply R x + t) (orthApply R z + 0)) =ᶠ[𝓝 w] fun z => u₁ x z := by
    simpa only [add_zero] using hev
  simpa only [add_zero] using fderiv_orth_affine_eVec (t := 0) (by simpa only [add_zero] using hu₂) hev' a

lemma gradV0_orth_conj {u₁ u₂ : EuclideanVec d → EuclideanVec d → ℂ} {R : OrthGroup (EuclideanVec d)}
    {t x w : EuclideanVec d}
    (hu₂ : DifferentiableAt ℝ (fun z => u₂ (orthApply R x + t) z) (orthApply R w))
    (hev : (fun z => u₂ (orthApply R x + t) (orthApply R z)) =ᶠ[𝓝 w] fun z => u₁ x z) (a : Fin d) :
    gradV0 u₂ (orthApply R x + t) (orthApply R w) a =
      orthApplyC R (WithLp.toLp 2 (fun b => gradV0 u₁ x w b)) a := by
  unfold gradV0
  rw [haar_orthApply_norm, gradV_orth_conj hu₂ hev a]
  have hsm : WithLp.toLp 2 (fun b => (‖w‖ : ℂ) * gradV u₁ x w b) =
      (‖w‖ : ℂ) • WithLp.toLp 2 (fun b => gradV u₁ x w b) := by ext b; simp
  rw [hsm, map_smul]; rfl

lemma geodesicX_orth_conj {u₁ u₂ : EuclideanVec d → EuclideanVec d → ℂ} {R : OrthGroup (EuclideanVec d)}
    {t x w : EuclideanVec d}
    (hu₂ : DifferentiableAt ℝ (fun y => u₂ y (orthApply R w)) (orthApply R x + t))
    (hev : (fun y => u₂ (orthApply R y + t) (orthApply R w)) =ᶠ[𝓝 x] fun y => u₁ y w) :
    geodesicX u₂ (orthApply R x + t) (orthApply R w) = geodesicX u₁ x w := by
  unfold geodesicX unitCoord
  rw [haar_orthApply_norm]
  have h1 : ∀ a : Fin d, ((‖w‖⁻¹ * orthApply R w a : ℝ) : ℂ) * gradX u₂ (orthApply R x + t) (orthApply R w) a =
      ((‖w‖⁻¹ : ℝ) : ℂ) * (((orthApply R w a : ℝ) : ℂ) *
        orthApplyC R (WithLp.toLp 2 (fun b => gradX u₁ x w b)) a) := fun a => by
    rw [gradX_orth_conj hu₂ hev a, Complex.ofReal_mul]; ring
  simp_rw [h1, ← Finset.mul_sum, sum_orthSphere_orthApplyC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by simp [Complex.ofReal_mul]; ring

lemma gradPerp_orth_conj {u₁ u₂ : EuclideanVec d → EuclideanVec d → ℂ} {R : OrthGroup (EuclideanVec d)}
    {t x w : EuclideanVec d}
    (hu₂ : DifferentiableAt ℝ (fun y => u₂ y (orthApply R w)) (orthApply R x + t))
    (hev : (fun y => u₂ (orthApply R y + t) (orthApply R w)) =ᶠ[𝓝 x] fun y => u₁ y w) (a : Fin d) :
    gradPerp u₂ (orthApply R x + t) (orthApply R w) a =
      orthApplyC R (WithLp.toLp 2 (fun b => gradPerp u₁ x w b)) a := by
  unfold gradPerp
  rw [gradX_orth_conj hu₂ hev a, geodesicX_orth_conj hu₂ hev]
  have hvec : WithLp.toLp 2 (fun b => gradX u₁ x w b - geodesicX u₁ x w * (unitCoord w b : ℂ)) =
      WithLp.toLp 2 (fun b => gradX u₁ x w b) -
        (geodesicX u₁ x w * ((‖w‖⁻¹ : ℝ) : ℂ)) • WithLp.toLp 2 (fun b => (w b : ℂ)) := by
    ext b; simp [unitCoord, Complex.ofReal_mul]; ring
  rw [hvec, map_sub, map_smul]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitCoord, haar_orthApply_norm,
    Complex.ofReal_mul, orthApplyC_apply, orthApplyCLinear_realVec, PiLp.toLp_apply]
  ring

lemma geodesicX_vec_orth_conj {Z₁ Z₂ : EuclideanVec d → EuclideanVec d → Fin d → ℂ}
    {R : OrthGroup (EuclideanVec d)} {t x w : EuclideanVec d}
    (hZ₁ : ∀ b, DifferentiableAt ℝ (fun y => Z₁ y w b) x)
    (hZ₂ : ∀ a, DifferentiableAt ℝ (fun y => Z₂ y (orthApply R w) a) (orthApply R x + t))
    (hev : ∀ a, (fun y => Z₂ (orthApply R y + t) (orthApply R w) a) =ᶠ[𝓝 x]
      fun y => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ y w b)) a) (a : Fin d) :
    geodesicX_vec Z₂ (orthApply R x + t) (orthApply R w) a =
      orthApplyC R (WithLp.toLp 2 (fun b => geodesicX_vec Z₁ x w b)) a := by
  have hlin_X : geodesicX_vec Z₂ (orthApply R x + t) (orthApply R w) a =
      geodesicX (fun y z => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ y z b)) a) x w :=
    geodesicX_orth_conj (hZ₂ a) (hev a)
  rw [hlin_X, orthApplyC_apply, orthApplyCLinear_apply]
  simp only [geodesicX_vec, geodesicX, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum_fn : (fun y => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ y w b)) a) =
      fun y => ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * Z₁ y w b := by
    ext y; rw [orthApplyC_apply, orthApplyCLinear_apply]
  change (unitCoord w c : ℂ) *
      fderiv ℝ (fun y => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ y w b)) a) x (eVec d c) = _
  rw [hsum_fn, fderiv_fun_sum (fun b _ => (differentiableAt_const _).fun_mul (hZ₁ b))]
  have hsum_ev : (∑ b : Fin d, fderiv ℝ (fun y => ((orthApply R (eVec d b) a : ℝ) : ℂ) * Z₁ y w b) x) (eVec d c) =
      ∑ b : Fin d, fderiv ℝ (fun y => ((orthApply R (eVec d b) a : ℝ) : ℂ) * Z₁ y w b) x (eVec d c) := by simp
  rw [hsum_ev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fderiv_const_mul (hZ₁ b)]; simp [gradX, dX]; ring

lemma divV_orth_conj {Z₁ Z₂ : EuclideanVec d → EuclideanVec d → Fin d → ℂ}
    {R : OrthGroup (EuclideanVec d)} {t x w : EuclideanVec d}
    (hZ₁ : ∀ b, DifferentiableAt ℝ (fun z => Z₁ x z b) w)
    (hZ₂ : ∀ a, DifferentiableAt ℝ (fun z => Z₂ (orthApply R x + t) z a) (orthApply R w))
    (hev : ∀ a, (fun z => Z₂ (orthApply R x + t) (orthApply R z) a) =ᶠ[𝓝 w]
      fun z => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ x z b)) a) :
    divV Z₂ (orthApply R x + t) (orthApply R w) = divV Z₁ x w := by
  unfold divV
  have hterm : ∀ a : Fin d,
      fderiv ℝ (fun z => Z₂ (orthApply R x + t) z a) (orthApply R w) (eVec d a) =
        ∑ c : Fin d, ∑ b : Fin d,
          (((orthApply R (eVec d c) a : ℝ) : ℂ) * ((orthApply R (eVec d b) a : ℝ) : ℂ)) *
            fderiv ℝ (fun z => Z₁ x z b) w (eVec d c) := fun a => by
    have h1 := gradV_orth_conj (u₁ := fun _ z => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ x z b)) a)
      (u₂ := fun _ z => Z₂ (orthApply R x + t) z a) (t := 0) (x := x) (w := w)
      (hZ₂ a) (hev a) a
    change fderiv ℝ (fun z => Z₂ (orthApply R x + t) z a) (orthApply R w) (eVec d a) =
      orthApplyC R (WithLp.toLp 2 (fun c => fderiv ℝ (fun z => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ x z b)) a) w (eVec d c))) a at h1
    rw [h1, orthApplyC_apply, orthApplyCLinear_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsum_fn : (fun z => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ x z b)) a) =
        fun z => ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * Z₁ x z b := by
      ext z; rw [orthApplyC_apply, orthApplyCLinear_apply]
    change ((orthApply R (eVec d c) a : ℝ) : ℂ) *
        fderiv ℝ (fun z => orthApplyC R (WithLp.toLp 2 (fun b => Z₁ x z b)) a) w (eVec d c) = _
    rw [hsum_fn, fderiv_fun_sum (fun b _ => (differentiableAt_const _).fun_mul (hZ₁ b))]
    have hsum_ev : (∑ b : Fin d, fderiv ℝ (fun z => ((orthApply R (eVec d b) a : ℝ) : ℂ) * Z₁ x z b) w) (eVec d c) =
        ∑ b : Fin d, fderiv ℝ (fun z => ((orthApply R (eVec d b) a : ℝ) : ℂ) * Z₁ x z b) w (eVec d c) := by simp
    rw [hsum_ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_const_mul (hZ₁ b)]; simp [mul_assoc]
  have hcol : ∀ c b : Fin d,
      ∑ a : Fin d, ((orthApply R (eVec d c) a : ℝ) : ℂ) * ((orthApply R (eVec d b) a : ℝ) : ℂ) =
      if c = b then 1 else 0 := fun c b => by
    have hcast : ∑ a : Fin d, ((orthApply R (eVec d c) a : ℝ) : ℂ) * ((orthApply R (eVec d b) a : ℝ) : ℂ) =
        ((∑ a : Fin d, orthApply R (eVec d c) a * orthApply R (eVec d b) a : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun a _ => (Complex.ofReal_mul _ _).symm
    rw [hcast]
    have hreal : ∑ a : Fin d, orthApply R (eVec d c) a * orthApply R (eVec d b) a =
        ⟪orthApply R (eVec d c), orthApply R (eVec d b)⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hreal, haar_orthApply_inner]
    have hcb : ⟪eVec d c, eVec d b⟫_ℝ = if c = b then 1 else 0 := by
      rw [eVec, eVec, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]
      split_ifs with h <;> simp [h]
    rw [hcb]; split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (((orthApply R (eVec d c) a : ℝ) : ℂ) * ((orthApply R (eVec d b) a : ℝ) : ℂ)) *
            fderiv ℝ (fun z => Z₁ x z b) w (eVec d c)
      = ∑ c : Fin d, ∑ b : Fin d,
          (∑ a : Fin d, ((orthApply R (eVec d c) a : ℝ) : ℂ) * ((orthApply R (eVec d b) a : ℝ) : ℂ)) *
            fderiv ℝ (fun z => Z₁ x z b) w (eVec d c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ c : Fin d, ∑ b : Fin d, (if c = b then (1 : ℂ) else 0) * fderiv ℝ (fun z => Z₁ x z b) w (eVec d c) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [hcol c b]
    _ = ∑ c : Fin d, fderiv ℝ (fun z => Z₁ x z c) w (eVec d c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [Ne.symm hbc]
        · intro h; exact absurd (Finset.mem_univ c) h

end FlatCovariance

/-! ## Section 2: Smooth Compactly Supported Sections and `FlatPestovSystem` on `SM°` -/

section SmoothMfdSystem

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Smoothness (`ContDiffAt ℝ ⊤`) closure helpers on `ℝ^d × (ℝ^d \ {0})`. -/
lemma contDiffAt_gradX_top {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun y w => gradX u y w a)) (x, v) := by
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v) :=
    hu.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry u)) (x, v) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℂ (Dx d a)).contDiff.contDiffAt.comp (x, v) hfd).congr_of_eventuallyEq
    (gradX_eventuallyEq_dirDeriv h1 a)

lemma contDiffAt_gradV_top {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun y w => gradV u y w a)) (x, v) := by
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v) :=
    hu.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry u)) (x, v) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℂ (Dv d a)).contDiff.contDiffAt.comp (x, v) hfd).congr_of_eventuallyEq
    (gradV_eventuallyEq_dirDeriv h1 a)

lemma contDiffAt_unitCoord_top {x v : EuclideanVec d} (hv0 : v ≠ 0) (a : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => (unitCoord p.2 a : ℂ)) (x, v) := by
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => ‖p.2‖) (x, v) :=
    (contDiffAt_norm ℝ hv0).comp (x, v) contDiffAt_snd
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => ‖p.2‖⁻¹) (x, v) :=
    hnorm.inv (norm_ne_zero_iff.mpr hv0)
  have hcoord : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => p.2 a) (x, v) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) a).contDiff.contDiffAt).comp (x, v) contDiffAt_snd
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp (x, v) (hinv.mul hcoord)

lemma contDiffAt_geodesicX_top {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hv0 : v ≠ 0) (hu : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry u) (x, v)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (geodesicX u)) (x, v) := by
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d =>
    ∑ a : Fin d, (unitCoord p.2 a : ℂ) * gradX u p.1 p.2 a) (x, v)
  exact ContDiffAt.sum fun a _ => (contDiffAt_unitCoord_top hv0 a).mul (contDiffAt_gradX_top hu a)

lemma contDiffAt_gradPerp_top {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hv0 : v ≠ 0) (hu : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun y w => gradPerp u y w a)) (x, v) :=
  (contDiffAt_gradX_top hu a).sub ((contDiffAt_geodesicX_top hv0 hu).mul (contDiffAt_unitCoord_top hv0 a))

lemma contDiffAt_gradV0_top {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hv0 : v ≠ 0) (hu : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun y w => gradV0 u y w a)) (x, v) := by
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d => (‖p.2‖ : ℂ)) (x, v) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (x, v) ((contDiffAt_norm ℝ hv0).comp (x, v) contDiffAt_snd)
  exact hnorm.mul (contDiffAt_gradV_top hu a)

lemma contDiffAt_divV_top {Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ} {x v : EuclideanVec d}
    (hZ : ∀ a, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun y w => Z y w a)) (x, v)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (divV Z)) (x, v) := by
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun p : EuclideanVec d × EuclideanVec d =>
    ∑ a : Fin d, gradV (fun y w => Z y w a) p.1 p.2 a) (x, v)
  exact ContDiffAt.sum fun a _ => contDiffAt_gradV_top (hZ a) a

/-- Normalize a nonzero vector `w ∈ ℝ^d \ {0}` onto `S^{d-1}`. -/
noncomputable def normSphere {d : ℕ} (w : EuclideanVec d) (hw : w ≠ 0) :
    Metric.sphere (0 : EuclideanVec d) 1 :=
  ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

lemma normSphere_smul {d : ℕ} {w : EuclideanVec d} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    normSphere (r • w) (smul_ne_zero hr.ne' hw) = normSphere w hw := by
  apply Subtype.ext
  change ‖r • w‖⁻¹ • (r • w) = ‖w‖⁻¹ • w
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
  congr 1; field_simp [hr.ne']

lemma normSphere_of_norm_eq_one {d : ℕ} {v : Metric.sphere (0 : EuclideanVec d) 1}
    (hv0 : v.1 ≠ 0) : normSphere v.1 hv0 = v := by
  apply Subtype.ext
  change ‖v.1‖⁻¹ • v.1 = v.1
  rw [mem_sphere_zero_iff_norm.mp v.2, inv_one, one_smul]

lemma normSphere_orthApply {d : ℕ} (R : OrthGroup (EuclideanVec d)) {w : EuclideanVec d} (hw : w ≠ 0) :
    normSphere (orthApply R w) (fun h => hw (by
      have := haar_orthApply_norm R w; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)) =
    orthSphereMap R (normSphere w hw) := by
  apply Subtype.ext
  change ‖orthApply R w‖⁻¹ • orthApply R w = orthApply R (‖w‖⁻¹ • w)
  rw [haar_orthApply_norm]
  exact (map_smul R.1.val ‖w‖⁻¹ w).symm

/-- Degree-0 homogeneous velocity extension of a scalar section `u : SM° → ℂ` in chart `c`. -/
noncomputable def chartExtScalar (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (u : UnitTangent M → ℂ) (y w : EuclideanVec d) : ℂ :=
  if h : y ∈ c.target ∧ w ≠ 0 then
    u (utChartInv M c hc y h.1 (normSphere w h.2))
  else 0

lemma isHomogZeroV_chartExtScalar (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (u : UnitTangent M → ℂ) : IsHomogZeroV (chartExtScalar M c hc u) := by
  intro y w hw0 r hr
  by_cases hy : y ∈ c.target
  · have hrw : r • w ≠ 0 := smul_ne_zero hr.ne' hw0
    simp only [chartExtScalar, hy, hw0, hrw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    rw [normSphere_smul hw0 hr]
  · simp [chartExtScalar, hy]

lemma chartExtScalar_unit (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (u : UnitTangent M → ℂ) {y : EuclideanVec d} (hy : y ∈ c.target)
    (v : Metric.sphere (0 : EuclideanVec d) 1) :
    chartExtScalar M c hc u y v.1 = u (utChartInv M c hc y hy v) := by
  have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
  simp only [chartExtScalar, hy, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte,
    normSphere_of_norm_eq_one hv0]

/-- Smooth compactly supported scalar section on `SM°`. -/
def IsSmoothCompactScalar (u : UnitTangent M → ℂ) : Prop :=
  (∃ δ > 0, ∀ z : UnitTangent M, distToSigma M (utProj M z) < δ → u z = 0) ∧
  ∀ c (hc : c ∈ M.charts), ContDiffOn ℝ (⊤ : ℕ∞)
    (Function.uncurry (chartExtScalar M c hc u)) (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))

/-- Degree-0 homogeneous velocity extension of a covariant vector section `Z : SM° → ℂ^d` in chart `c`. -/
noncomputable def chartExtVec (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) (y w : EuclideanVec d) (a : Fin d) : ℂ :=
  if h : y ∈ c.target ∧ w ≠ 0 then
    let z := utChartInv M c hc y h.1 (normSphere w h.2)
    orthApplyC (frameToChartRot M c z) (Z z) a
  else 0

lemma isHomogZeroV_chartExtVec (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) (a : Fin d) :
    IsHomogZeroV (fun y w => chartExtVec M c hc Z y w a) := by
  intro y w hw0 r hr
  by_cases hy : y ∈ c.target
  · have hrw : r • w ≠ 0 := smul_ne_zero hr.ne' hw0
    simp only [chartExtVec, hy, hw0, hrw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    rw [normSphere_smul hw0 hr]
  · simp [chartExtVec, hy]

lemma chartExtVec_unit (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) {y : EuclideanVec d} (hy : y ∈ c.target)
    (v : Metric.sphere (0 : EuclideanVec d) 1) (a : Fin d) :
    chartExtVec M c hc Z y v.1 a =
      orthApplyC (frameToChartRot M c (utChartInv M c hc y hy v)) (Z (utChartInv M c hc y hy v)) a := by
  have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
  simp only [chartExtVec, hy, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte,
    normSphere_of_norm_eq_one hv0]

/-- Smooth compactly supported tangential covariant vector section on `SM°`. -/
def IsSmoothCompactTanVec (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∃ δ > 0, ∀ z : UnitTangent M, distToSigma M (utProj M z) < δ → Z z = 0) ∧
  (∀ z : UnitTangent M, ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * Z z a = 0) ∧
  ∀ c (hc : c ∈ M.charts) (a : Fin d), ContDiffOn ℝ (⊤ : ℕ∞)
    (Function.uncurry (fun y w => chartExtVec M c hc Z y w a))
    (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))

/-- Local chart transition data between two charts `c₁, c₂ ∈ M.charts` at `x ∈ c₁.source ∩ c₂.source`. -/
lemma chartExt_transition_nhds {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : MReg M} (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source) :
    ∃ t : EuclideanVec d,
      c₂.toFun x.1 = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun x.1) + t ∧
      ∀ᶠ y in 𝓝 (c₁.toFun x.1),
        ∃ (hy₁ : y ∈ c₁.target) (hy₂ : orthApply (chartRot M c₁ c₂ x.1) y + t ∈ c₂.target),
          ∀ (w : EuclideanVec d) (hw : w ≠ 0),
            let R := chartRot M c₁ c₂ x.1
            have hRw : orthApply R w ≠ 0 := fun h => hw (by
              have := haar_orthApply_norm R w; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
            utChartInv M c₂ hc₂ (orthApply R y + t) hy₂ (normSphere (orthApply R w) hRw) =
              utChartInv M c₁ hc₁ y hy₁ (normSphere w hw) ∧
            chartRot M c₁ c₂ (c₁.invFun y) = R := by
  set R := chartRot M c₁ c₂ x.1
  have huniq := flatChart_transition_unique M hc₁ hc₂ ⟨hx₁, hx₂⟩
  have hR_spec : R ∈ SpecialOrthGroup (EuclideanVec d) ∧
      ∃ (r : ℝ) (t : EuclideanVec d), 0 < r ∧ Metric.ball x.1 r ⊆ c₁.source ∩ c₂.source ∧
        ∀ z ∈ Metric.ball x.1 r, c₂.toFun z = orthApply R (c₁.toFun z) + t := by
    have : R = Classical.choose huniq.exists := by
      simp only [R, chartRot, hc₁, hc₂, Set.mem_inter_iff, hx₁, hx₂, and_self, ↓reduceDIte]
    rw [this]; exact Classical.choose_spec huniq.exists
  rcases hR_spec.2 with ⟨r₁, t, hr₁, hsub₁, haff⟩
  obtain ⟨r₂, hr₂, hsub₂, hconst⟩ := chartRot_locally_const M hc₁ hc₂ ⟨hx₁, hx₂⟩
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨t, haff x.1 (Metric.mem_ball_self hr₁), ?_⟩
  have hopen : IsOpen (c₁.target ∩ c₁.invFun ⁻¹' Metric.ball x.1 r) :=
    c₁.continuousOn_invFun.isOpen_inter_preimage c₁.isOpen_target Metric.isOpen_ball
  have hmem : c₁.toFun x.1 ∈ c₁.target ∩ c₁.invFun ⁻¹' Metric.ball x.1 r := by
    refine ⟨c₁.mapsTo hx₁, ?_⟩
    rw [Set.mem_preimage, c₁.left_inv x.1 hx₁]; exact Metric.mem_ball_self hr
  filter_upwards [hopen.mem_nhds hmem] with y ⟨hy₁, hyb⟩
  have hyb1 : c₁.invFun y ∈ Metric.ball x.1 r₁ := Metric.ball_subset_ball (min_le_left _ _) hyb
  have hyb2 : c₁.invFun y ∈ Metric.ball x.1 r₂ := Metric.ball_subset_ball (min_le_right _ _) hyb
  have hsrc1 : c₁.invFun y ∈ c₁.source := (hsub₁ hyb1).1
  have hsrc2 : c₁.invFun y ∈ c₂.source := (hsub₁ hyb1).2
  have haff_y : c₂.toFun (c₁.invFun y) = orthApply R y + t := by
    have := haff (c₁.invFun y) hyb1; rwa [c₁.right_inv y hy₁] at this
  have hy₂ : orthApply R y + t ∈ c₂.target := by rw [← haff_y]; exact c₂.mapsTo hsrc2
  refine ⟨hy₁, hy₂, fun w hw => ?_⟩
  have hrot_y : chartRot M c₁ c₂ (c₁.invFun y) = R := hconst (c₁.invFun y) hyb2
  refine ⟨?_, hrot_y⟩
  have hinv_eq : c₂.invFun (orthApply R y + t) = c₁.invFun y := by
    rw [← haff_y, c₂.left_inv _ hsrc2]
  set z₁ := utChartInv M c₁ hc₁ y hy₁ (normSphere w hw)
  have hz₁_src1 : (utProj M z₁).1 ∈ c₁.source := utChartInv_mem_domain M c₁ hc₁ y hy₁ _
  have hz₁_pt : (utProj M z₁).1 = c₁.invFun y := rfl
  have hz₁_src2 : (utProj M z₁).1 ∈ c₂.source := hz₁_pt ▸ hsrc2
  have htr := utChartEquiv_transition M c₁ c₂ hc₁ hc₂ z₁ hz₁_src1 hz₁_src2
  have hvel1 : (utChartEquiv M c₁ hc₁ ⟨z₁, hz₁_src1⟩).2 = normSphere w hw := by
    unfold z₁ utChartInv; rw [utChartEquiv_utMk_self]
  rw [hvel1, hz₁_pt, hrot_y] at htr
  -- `htr : (utChartEquiv M c₂ hc₂ ⟨z₁, hz₁_src2⟩).2 = orthSphereMap R (normSphere w hw)`
  have hRw : orthApply R w ≠ 0 := fun h => hw (by
    have := haar_orthApply_norm R w; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
  have hfwd_eq : utChartInv M c₂ hc₂ (orthApply R y + t) hy₂ (normSphere (orthApply R w) hRw) = z₁ := by
    have h1 := utChartInv_utChartFwd M c₂ hc₂ z₁ hz₁_src2
    have hto2 : c₂.toFun (utProj M z₁).1 = orthApply R y + t := by rw [hz₁_pt, haff_y]
    have hvel2 : (utChartEquiv M c₂ hc₂ ⟨z₁, hz₁_src2⟩).2 = normSphere (orthApply R w) hRw := by
      rw [htr, normSphere_orthApply]
    have hEq : utChartInv M c₂ hc₂ (c₂.toFun (utProj M z₁).1) (c₂.mapsTo hz₁_src2)
        (utChartEquiv M c₂ hc₂ ⟨z₁, hz₁_src2⟩).2 =
        utChartInv M c₂ hc₂ (orthApply R y + t) hy₂ (normSphere (orthApply R w) hRw) := by
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ c₂.target) (h₂ : a₂ ∈ c₂.target)
          (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1), a₁ = a₂ → v₁ = v₂ →
          utChartInv M c₂ hc₂ a₁ h₁ v₁ = utChartInv M c₂ hc₂ a₂ h₂ v₂ := by
        rintro a₁ _ h₁ h₂ v₁ _ rfl rfl; rfl
      exact hcongr _ _ _ _ _ _ hto2 hvel2
    exact hEq.symm.trans h1
  exact hfwd_eq

lemma chartExtScalar_transition {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : MReg M} (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source)
    (u : UnitTangent M → ℂ) :
    ∃ t : EuclideanVec d,
      c₂.toFun x.1 = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun x.1) + t ∧
      (∀ w ≠ 0,
        (fun y => chartExtScalar M c₂ hc₂ u (orthApply (chartRot M c₁ c₂ x.1) y + t)
          (orthApply (chartRot M c₁ c₂ x.1) w)) =ᶠ[𝓝 (c₁.toFun x.1)]
        fun y => chartExtScalar M c₁ hc₁ u y w) ∧
      (∀ w ≠ 0,
        (fun z => chartExtScalar M c₂ hc₂ u (c₂.toFun x.1) (orthApply (chartRot M c₁ c₂ x.1) z)) =ᶠ[𝓝 w]
        fun z => chartExtScalar M c₁ hc₁ u (c₁.toFun x.1) z) := by
  obtain ⟨t, haff_x, hev⟩ := chartExt_transition_nhds M hc₁ hc₂ hx₁ hx₂
  refine ⟨t, haff_x, ?_, ?_⟩
  · intro w hw
    have hRw : orthApply (chartRot M c₁ c₂ x.1) w ≠ 0 := fun h => hw (by
      have := haar_orthApply_norm (chartRot M c₁ c₂ x.1) w; rw [h, norm_zero] at this
      exact norm_eq_zero.mp this.symm)
    filter_upwards [hev] with y ⟨hy₁, hy₂, hinv⟩
    simp only [chartExtScalar, hy₁, hy₂, hw, hRw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    rw [(hinv w hw).1]
  · intro w hw
    obtain ⟨hy₁, hy₂, hinv⟩ := mem_of_mem_nhds hev
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
    have hRz : orthApply (chartRot M c₁ c₂ x.1) z ≠ 0 := fun h => hz (by
      have := haar_orthApply_norm (chartRot M c₁ c₂ x.1) z; rw [h, norm_zero] at this
      exact norm_eq_zero.mp this.symm)
    have hz0 : z ≠ 0 := hz
    have hy₂' : c₂.toFun x.1 ∈ c₂.target := c₂.mapsTo hx₂
    simp only [chartExtScalar, hy₁, hy₂', hz0, hRz, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    have hinv_eq : utChartInv M c₂ hc₂ (c₂.toFun x.1) hy₂' (normSphere (orthApply (chartRot M c₁ c₂ x.1) z) hRz) =
        utChartInv M c₁ hc₁ (c₁.toFun x.1) hy₁ (normSphere z hz) := by
      have h := (hinv z hz).1
      have hcongr : ∀ (y₁ y₂ : EuclideanVec d) (h₁ : y₁ ∈ c₂.target) (h₂ : y₂ ∈ c₂.target), y₁ = y₂ →
          utChartInv M c₂ hc₂ y₁ h₁ (normSphere (orthApply (chartRot M c₁ c₂ x.1) z) hRz) =
          utChartInv M c₂ hc₂ y₂ h₂ (normSphere (orthApply (chartRot M c₁ c₂ x.1) z) hRz) := by
        rintro y₁ _ h₁ h₂ rfl; rfl
      exact (hcongr _ _ hy₂' hy₂ haff_x).trans h
    rw [hinv_eq]

lemma chartExtVec_transition {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : MReg M} (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source)
    (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) :
    ∃ t : EuclideanVec d,
      c₂.toFun x.1 = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun x.1) + t ∧
      (∀ w ≠ 0, ∀ a : Fin d,
        (fun y => chartExtVec M c₂ hc₂ Z (orthApply (chartRot M c₁ c₂ x.1) y + t)
          (orthApply (chartRot M c₁ c₂ x.1) w) a) =ᶠ[𝓝 (c₁.toFun x.1)]
        fun y => orthApplyC (chartRot M c₁ c₂ x.1)
          (WithLp.toLp 2 (fun b => chartExtVec M c₁ hc₁ Z y w b)) a) ∧
      (∀ w ≠ 0, ∀ a : Fin d,
        (fun z => chartExtVec M c₂ hc₂ Z (c₂.toFun x.1) (orthApply (chartRot M c₁ c₂ x.1) z) a) =ᶠ[𝓝 w]
        fun z => orthApplyC (chartRot M c₁ c₂ x.1)
          (WithLp.toLp 2 (fun b => chartExtVec M c₁ hc₁ Z (c₁.toFun x.1) z b)) a) := by
  obtain ⟨t, haff_x, hev⟩ := chartExt_transition_nhds M hc₁ hc₂ hx₁ hx₂
  set R := chartRot M c₁ c₂ x.1
  have hrot_step : ∀ (y : EuclideanVec d) (hy₁ : y ∈ c₁.target) (hy₂ : orthApply R y + t ∈ c₂.target)
      (w : EuclideanVec d) (hw : w ≠ 0) (hRw : orthApply R w ≠ 0),
      utChartInv M c₂ hc₂ (orthApply R y + t) hy₂ (normSphere (orthApply R w) hRw) =
        utChartInv M c₁ hc₁ y hy₁ (normSphere w hw) →
      chartRot M c₁ c₂ (c₁.invFun y) = R →
      ∀ a : Fin d,
        chartExtVec M c₂ hc₂ Z (orthApply R y + t) (orthApply R w) a =
          orthApplyC R (WithLp.toLp 2 (fun b => chartExtVec M c₁ hc₁ Z y w b)) a := by
    intro y hy₁ hy₂ w hw hRw hinv hrot_y a
    simp only [chartExtVec, hy₁, hy₂, hw, hRw, and_self, ne_eq, not_false_eq_true, ↓reduceDIte, hinv]
    set z₁ := utChartInv M c₁ hc₁ y hy₁ (normSphere w hw)
    have hpt : (utProj M z₁).1 = c₁.invFun y := rfl
    have hsrc1 : (utProj M z₁).1 ∈ c₁.source := utChartInv_mem_domain M c₁ hc₁ y hy₁ _
    have hsrc2 : (utProj M z₁).1 ∈ c₂.source := by
      have : z₁ = utChartInv M c₂ hc₂ (orthApply R y + t) hy₂ (normSphere (orthApply R w) hRw) := hinv.symm
      rw [this]; exact utChartInv_mem_domain M c₂ hc₂ _ hy₂ _
    have hmul : frameToChartRot M c₂ z₁ = R * frameToChartRot M c₁ z₁ := by
      unfold frameToChartRot
      rw [← hrot_y, ← hpt]
      exact (chartRot_mul M (frameChart_mem M (utProj M z₁)) hc₁ hc₂
        (mem_frameChart_source M (utProj M z₁)) hsrc1 hsrc2).symm
    have hvec_eq : WithLp.toLp 2 (fun b => orthApplyC (frameToChartRot M c₁ z₁) (Z z₁) b) =
        orthApplyC (frameToChartRot M c₁ z₁) (Z z₁) := by ext b; rfl
    rw [hvec_eq, ← orthApplyC_mul, ← hmul]
  refine ⟨t, haff_x, ?_, ?_⟩
  · intro w hw a
    have hRw : orthApply R w ≠ 0 := fun h => hw (by
      have := haar_orthApply_norm R w; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
    filter_upwards [hev] with y ⟨hy₁, hy₂, hinv⟩
    exact hrot_step y hy₁ hy₂ w hw hRw (hinv w hw).1 (hinv w hw).2 a
  · intro w hw a
    obtain ⟨hy₁, hy₂, hinv⟩ := mem_of_mem_nhds hev
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
    have hRz : orthApply R z ≠ 0 := fun h => hz (by
      have := haar_orthApply_norm R z; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
    rw [haff_x]
    exact hrot_step (c₁.toFun x.1) hy₁ hy₂ z hz hRz (hinv z hz).1 (hinv z hz).2 a

/-- Every `IsSmoothCompactScalar` is continuous on `UnitTangent M` and bounded, hence `MemLp`! -/
lemma continuous_of_isSmoothCompactScalar {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨c, hc, hz⟩ := M.oriented_atlas.1 (utProj M z).1 (utProj M z).2
  have hopen := isOpen_utChartDomain M c
  let Φ : utChartDomain M c → EuclideanVec d × EuclideanVec d := fun w =>
    ((utChartHomeomorph M c hc w).1.1, (utChartHomeomorph M c hc w).2.1)
  have hΦ_cont : Continuous Φ :=
    (continuous_subtypeVal.comp (continuous_fst.comp (utChartHomeomorph M c hc).continuous)).prodMk
      (continuous_subtypeVal.comp (continuous_snd.comp (utChartHomeomorph M c hc).continuous))
  have hcd := (hu.2 c hc).continuousOn
  have hΦ_mem : ∀ w : utChartDomain M c, Φ w ∈ c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)) := fun w => by
    refine ⟨(utChartHomeomorph M c hc w).1.2, ?_⟩
    intro h0
    have hv := mem_sphere_zero_iff_norm.mp (utChartHomeomorph M c hc w).2.2
    change (utChartHomeomorph M c hc w).2.1 = 0 at h0
    rw [h0, norm_zero] at hv; norm_num at hv
  have hcomp_cont : Continuous (fun w : utChartDomain M c => Function.uncurry (chartExtScalar M c hc u) (Φ w)) :=
    hcd.comp_continuous hΦ_cont hΦ_mem
  have heq_dom : ∀ w : utChartDomain M c, Function.uncurry (chartExtScalar M c hc u) (Φ w) = u w.1 := fun w => by
    dsimp only [Function.uncurry, Φ]
    have hyt : (utChartHomeomorph M c hc w).1.1 ∈ c.target := (utChartHomeomorph M c hc w).1.2
    rw [chartExtScalar_unit M c hc u hyt (utChartHomeomorph M c hc w).2]
    exact congrArg u (utChartInv_utChartFwd M c hc w.1 w.2)
  have hcont_sub : Continuous (fun w : utChartDomain M c => u w.1) := by
    simpa only [heq_dom] using hcomp_cont
  exact (continuousOn_iff_continuous_restrict.mpr hcont_sub).continuousAt (hopen.mem_nhds hz)

lemma memLp_of_isSmoothCompactScalar {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    {u : UnitTangent M → ℂ} (hu : IsSmoothCompactScalar M u) : MemLp u 2 ν := by
  obtain ⟨δ, hδ, hsupp⟩ := hu.1
  have hK : IsCompact { z : UnitTangent M | δ ≤ distToSigma M (utProj M z) } := by
    -- Compactness of `utProj⁻¹({x | δ ≤ distToSigma x})` via finite cover by `S(c_i)` or `isCompact_preimage`!
    -- Even simpler: use `exists_finite_smooth_partition_of_unity` to cover `{x | δ ≤ distToSigma x}` by finitely many compact balls `closedBall y_i r_i ⊆ c_i.target`,
    -- and each `utChartHomeomorph⁻¹(closedBall × S^{d-1})` is compact!
    have hK_M : IsCompact { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } :=
      isCompact_infDist_ge M δ
    -- Cover `K_M` by finitely many flat chart balls `ball y_i r_i` with `closedBall y_i r_i ⊆ c_i.target`!
    have hcov : ∀ x ∈ { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma },
        ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) (r : ℝ),
          0 < r ∧ Metric.closedBall (c.toFun x) r ⊆ c.target ∧ x ∈ c.source := by
      intro x hx
      have hnot : x ∉ M.core.Sigma := fun hmem => by
        have hx' : δ ≤ regularScale x M.core.Sigma := hx
        rw [regularScale_zero_of_mem hmem] at hx'; linarith
      obtain ⟨c, hc, hxs⟩ := M.oriented_atlas.1 x hnot
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp c.isOpen_target (c.toFun x) (c.mapsTo hxs)
      exact ⟨c, hc, ε / 2, half_pos hε,
        Metric.closedBall_subset_ball (half_lt_self hε) |>.trans hball, hxs⟩
    -- Use `IsCompact.elim_finite_subcover` on the open cover `U_x = c_x.invFun '' ball (c_x x) (r_x / 2)`
    let fam : { x : M.core.Carrier // δ ≤ regularScale x M.core.Sigma } → Set M.core.Carrier :=
      fun p =>
        let c := Classical.choose (hcov p.1 p.2)
        let r := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov p.1 p.2)))
        c.invFun '' Metric.ball (c.toFun p.1) r
    have hfam_open : ∀ p, IsOpen (fam p) := fun p => by
      dsimp only [fam]
      set c := Classical.choose (hcov p.1 p.2)
      have hsp := Classical.choose_spec (hcov p.1 p.2)
      set r := Classical.choose (Classical.choose_spec hsp)
      have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
      exact c.isOpen_inv_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hr_sp.2.1)
    have hfam_cov : { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } ⊆ ⋃ p, fam p := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      dsimp only [fam]
      set c := Classical.choose (hcov x hx)
      have hsp := Classical.choose_spec (hcov x hx)
      set r := Classical.choose (Classical.choose_spec hsp)
      have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
      exact ⟨c.toFun x, Metric.mem_ball_self hr_sp.1, c.left_inv x hr_sp.2.2⟩
    obtain ⟨t, ht⟩ := hK_M.elim_finite_subcover fam hfam_open hfam_cov
    -- Each `p ∈ t` contributes a compact set `K_p = utChartHomeomorph⁻¹(closedBall × S^{d-1})` in `UnitTangent M`!
    let K_p : { x : M.core.Carrier // δ ≤ regularScale x M.core.Sigma } → Set (UnitTangent M) :=
      fun p =>
        let c := Classical.choose (hcov p.1 p.2)
        let hc := Classical.choose (Classical.choose_spec (hcov p.1 p.2))
        let r := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov p.1 p.2)))
        Subtype.val '' ((utChartHomeomorph M c hc).symm ''
          ({ y : { y : EuclideanVec d // y ∈ c.target } | y.1 ∈ Metric.closedBall (c.toFun p.1) r } ×ˢ Set.univ))
    have hK_p_comp : ∀ p, IsCompact (K_p p) := fun p => by
      dsimp only [K_p]
      set c := Classical.choose (hcov p.1 p.2)
      have hsp := Classical.choose_spec (hcov p.1 p.2)
      set hc := Classical.choose hsp
      set r := Classical.choose (Classical.choose_spec hsp)
      have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
      have hcb_comp : IsCompact { y : { y : EuclideanVec d // y ∈ c.target } | y.1 ∈ Metric.closedBall (c.toFun p.1) r } := by
        have hind : Topology.IsInducing (Subtype.val : { y : EuclideanVec d // y ∈ c.target } → EuclideanVec d) := ⟨rfl⟩
        refine hind.isCompact_iff.mpr ?_
        have himg : Subtype.val '' { y : { y : EuclideanVec d // y ∈ c.target } | y.1 ∈ Metric.closedBall (c.toFun p.1) r } =
            Metric.closedBall (c.toFun p.1) r := by
          ext y; constructor
          · rintro ⟨⟨y', _⟩, hy', rfl⟩; exact hy'
          · intro hy; exact ⟨⟨y, hr_sp.2.1 hy⟩, hy, rfl⟩
        rw [himg]; exact isCompact_closedBall _ _
      exact ((hcb_comp.prod isCompact_univ).image (utChartHomeomorph M c hc).symm.continuous).image continuous_subtypeVal
    have hK_union_comp : IsCompact (⋃ p ∈ t, K_p p) := t.isCompact_biUnion fun p _ => hK_p_comp p
    have hK_closed : IsClosed { z : UnitTangent M | δ ≤ distToSigma M (utProj M z) } :=
      isClosed_le continuous_const ((continuous_distToSigma M).comp (continuous_utProj M))
    have hK_sub : { z : UnitTangent M | δ ≤ distToSigma M (utProj M z) } ⊆ ⋃ p ∈ t, K_p p := by
      intro z hz
      have hcov_z := ht hz
      simp only [Set.mem_iUnion] at hcov_z ⊢
      obtain ⟨p, hpt, hmem⟩ := hcov_z
      refine ⟨p, hpt, ?_⟩
      dsimp only [fam] at hmem
      dsimp only [K_p]
      set c := Classical.choose (hcov p.1 p.2)
      have hsp := Classical.choose_spec (hcov p.1 p.2)
      set hc := Classical.choose hsp
      set r := Classical.choose (Classical.choose_spec hsp)
      have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
      rcases hmem with ⟨y, hyb, hy_inv⟩
      have hyt : y ∈ c.target := hr_sp.2.1 (Metric.ball_subset_closedBall hyb)
      have hz_dom : (utProj M z).1 ∈ c.source := by rw [← hy_inv]; exact c.invMapsTo hyt
      refine ⟨⟨z, hz_dom⟩, ?_, rfl⟩
      refine ⟨utChartHomeomorph M c hc ⟨z, hz_dom⟩, ⟨?_, Set.mem_univ _⟩, (utChartHomeomorph M c hc).symm_apply_apply _⟩
      show c.toFun (utProj M z).1 ∈ Metric.closedBall (c.toFun p.1) r
      rw [← hy_inv, c.right_inv y hyt]
      exact Metric.ball_subset_closedBall hyb
    exact hK_union_comp.of_isClosed_subset hK_closed hK_sub
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (continuous_of_isSmoothCompactScalar M hu).continuousOn
  set C := max C₀ 0
  have hle : ∀ z : UnitTangent M, ‖u z‖ ≤ C := fun z => by
    by_cases hz : δ ≤ distToSigma M (utProj M z)
    · exact (hC₀ z hz).trans (le_max_left C₀ 0)
    · rw [hsupp z (not_le.mp hz), norm_zero]; exact le_max_right C₀ 0
  exact MemLp.of_bound (continuous_of_isSmoothCompactScalar M hu).aestronglyMeasurable C (Eventually.of_forall hle)

/-- Uniqueness of `IsSmoothCompactScalar` from its a.e. equivalence class! -/
lemma eq_of_isSmoothCompactScalar_ae_eq {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {u₁ u₂ : UnitTangent M → ℂ} (h₁ : IsSmoothCompactScalar M u₁) (h₂ : IsSmoothCompactScalar M u₂)
    (hae : u₁ =ᵐ[ν] u₂) : u₁ = u₂ := by
  have hdiff : ∀ z : UnitTangent M, u₁ z - u₂ z = 0 :=
    eq_zero_of_continuous_of_ae_zero M hne hν_chart
      ((continuous_of_isSmoothCompactScalar M h₁).sub (continuous_of_isSmoothCompactScalar M h₂))
      (by filter_upwards [hae] with z hz; simp [hz])
  ext z; exact sub_eq_zero.mp (hdiff z)

/-- Norm of `IsSmoothCompactTanVec` is globally continuous on `UnitTangent M` (by `O(d)` invariance)! -/
lemma continuous_norm_of_isSmoothCompactTanVec {Z : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (hZ : IsSmoothCompactTanVec M Z) : Continuous (fun z => ‖Z z‖) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨c, hc, hz⟩ := M.oriented_atlas.1 (utProj M z).1 (utProj M z).2
  let Φ : utChartDomain M c → EuclideanVec d × EuclideanVec d := fun w =>
    ((utChartHomeomorph M c hc w).1.1, (utChartHomeomorph M c hc w).2.1)
  have hΦ_cont : Continuous Φ :=
    (continuous_subtypeVal.comp (continuous_fst.comp (utChartHomeomorph M c hc).continuous)).prodMk
      (continuous_subtypeVal.comp (continuous_snd.comp (utChartHomeomorph M c hc).continuous))
  have hΦ_mem : ∀ w : utChartDomain M c, Φ w ∈ c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)) := fun w => by
    refine ⟨(utChartHomeomorph M c hc w).1.2, fun h0 => ?_⟩
    have hv := mem_sphere_zero_iff_norm.mp (utChartHomeomorph M c hc w).2.2
    change (utChartHomeomorph M c hc w).2.1 = 0 at h0
    rw [h0, norm_zero] at hv; norm_num at hv
  have hvec_cont : Continuous (fun w : utChartDomain M c =>
      WithLp.toLp 2 (fun a : Fin d => Function.uncurry (fun y v => chartExtVec M c hc Z y v a) (Φ w))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
      (hZ.2.2 c hc a).continuousOn.comp_continuous hΦ_cont hΦ_mem)
  have hnorm_eq : ∀ w : utChartDomain M c,
      ‖WithLp.toLp 2 (fun a : Fin d => Function.uncurry (fun y v => chartExtVec M c hc Z y v a) (Φ w))‖ =
      ‖Z w.1‖ := fun w => by
    dsimp only [Function.uncurry, Φ]
    have hyt : (utChartHomeomorph M c hc w).1.1 ∈ c.target := (utChartHomeomorph M c hc w).1.2
    have hinv_eq : utChartInv M c hc (utChartHomeomorph M c hc w).1.1 hyt (utChartHomeomorph M c hc w).2 = w.1 :=
      utChartInv_utChartFwd M c hc w.1 w.2
    have hcoord : WithLp.toLp 2 (fun a : Fin d => chartExtVec M c hc Z (utChartHomeomorph M c hc w).1.1
        (utChartHomeomorph M c hc w).2.1 a) =
        orthApplyC (frameToChartRot M c w.1) (Z w.1) := by
      ext a
      rw [PiLp.toLp_apply, chartExtVec_unit M c hc Z hyt (utChartHomeomorph M c hc w).2 a, hinv_eq]
    rw [hcoord, (orthApplyC _).norm_map]
  have hcont_sub : Continuous (fun w : utChartDomain M c => ‖Z w.1‖) := by
    simpa only [hnorm_eq] using hvec_cont.norm
  exact (continuousOn_iff_continuous_restrict.mpr hcont_sub).continuousAt ((isOpen_utChartDomain M c).mem_nhds hz)

lemma memLp_of_isSmoothCompactTanVec {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    {Z : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hZ : IsSmoothCompactTanVec M Z) :
    MemLp Z 2 ν := by
  -- Measurability via `framePiece M n` where `Z z = orthApplyC (frameToChartRot M cₙ z)⁻¹ (chartExtVec cₙ Z)` = `chartExtVec cₙ Z`!
  have hmeas : Measurable Z := by
    have hpiece : ∀ n : ℕ, Measurable (fun z : UnitTangent M =>
        if hz : (utProj M z).1 ∈ (atlasSeq M n).source then
          WithLp.toLp 2 (fun a : Fin d =>
            chartExtVec M (atlasSeq M n) (atlasSeq_mem M n) Z
              ((atlasSeq M n).toFun (utProj M z).1) (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) ⟨z, hz⟩).2.1 a)
        else 0) := by
      intro n
      set cₙ := atlasSeq M n
      have hcₙ := atlasSeq_mem M n
      let Φ : utChartDomain M cₙ → EuclideanVec d × EuclideanVec d := fun w =>
        ((utChartHomeomorph M cₙ hcₙ w).1.1, (utChartHomeomorph M cₙ hcₙ w).2.1)
      have hΦ_cont : Continuous Φ :=
        (continuous_subtypeVal.comp (continuous_fst.comp (utChartHomeomorph M cₙ hcₙ).continuous)).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp (utChartHomeomorph M cₙ hcₙ).continuous))
      have hΦ_mem : ∀ w : utChartDomain M cₙ, Φ w ∈ cₙ.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)) := fun w => by
        refine ⟨(utChartHomeomorph M cₙ hcₙ w).1.2, fun h0 => ?_⟩
        have hv := mem_sphere_zero_iff_norm.mp (utChartHomeomorph M cₙ hcₙ w).2.2
        change (utChartHomeomorph M cₙ hcₙ w).2.1 = 0 at h0
        rw [h0, norm_zero] at hv; norm_num at hv
      let g_dom : utChartDomain M cₙ → EuclideanSpace ℂ (Fin d) := fun w =>
        WithLp.toLp 2 (fun a : Fin d => Function.uncurry (fun y v => chartExtVec M cₙ hcₙ Z y v a) (Φ w))
      have hg_cont : Continuous g_dom :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a =>
          (hZ.2.2 cₙ hcₙ a).continuousOn.comp_continuous hΦ_cont hΦ_mem)
      have hemb := MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M cₙ).measurableSet
      intro s hs
      by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
      · have heq : (fun z : UnitTangent M => if hz : (utProj M z).1 ∈ cₙ.source then
              WithLp.toLp 2 (fun a : Fin d => chartExtVec M cₙ hcₙ Z (cₙ.toFun (utProj M z).1)
                (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2.1 a) else 0) ⁻¹' s =
            (utChartDomain M cₙ)ᶜ ∪ Subtype.val '' (g_dom ⁻¹' s) := by
          ext z; by_cases hz : (utProj M z).1 ∈ cₙ.source
          · simp only [Set.mem_preimage, hz, ↓reduceDIte, Set.mem_union, Set.mem_compl_iff,
              utChartDomain, Set.mem_ofPred_eq, not_true_eq_false, false_or, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp [hz, h0, utChartDomain]
        rw [heq]; exact (isOpen_utChartDomain M cₙ).measurableSet.compl.union
          (hemb.measurableSet_image.mpr (hg_cont.measurable hs))
      · have heq : (fun z : UnitTangent M => if hz : (utProj M z).1 ∈ cₙ.source then
              WithLp.toLp 2 (fun a : Fin d => chartExtVec M cₙ hcₙ Z (cₙ.toFun (utProj M z).1)
                (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2.1 a) else 0) ⁻¹' s =
            Subtype.val '' (g_dom ⁻¹' s) := by
          ext z; by_cases hz : (utProj M z).1 ∈ cₙ.source
          · simp only [Set.mem_preimage, hz, ↓reduceDIte, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp only [Set.mem_preimage, hz, ↓reduceDIte, h0, Set.mem_image, Subtype.exists,
              false_iff, not_exists]
            rintro w hw ⟨_, he⟩; subst he; exact hz hw
        rw [heq]; exact hemb.measurableSet_image.mpr (hg_cont.measurable hs)
    intro s hs
    have heq : Z ⁻¹' s = ⋃ n : ℕ, ({ z : UnitTangent M | utProj M z ∈ framePiece M n } ∩
        (fun z : UnitTangent M => if hz : (utProj M z).1 ∈ (atlasSeq M n).source then
          WithLp.toLp 2 (fun a : Fin d =>
            chartExtVec M (atlasSeq M n) (atlasSeq_mem M n) Z
              ((atlasSeq M n).toFun (utProj M z).1) (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) ⟨z, hz⟩).2.1 a)
        else 0) ⁻¹' s) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hval_eq : ∀ n, frameIdx M (utProj M z) = n →
          ∀ (hz : (utProj M z).1 ∈ (atlasSeq M n).source),
            WithLp.toLp 2 (fun a : Fin d =>
              chartExtVec M (atlasSeq M n) (atlasSeq_mem M n) Z
                ((atlasSeq M n).toFun (utProj M z).1)
                (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) ⟨z, hz⟩).2.1 a) = Z z := by
        intro n hidx hz
        ext a
        have hinv_eq : utChartInv M (atlasSeq M n) (atlasSeq_mem M n) ((atlasSeq M n).toFun (utProj M z).1)
            ((atlasSeq M n).mapsTo hz) (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) ⟨z, hz⟩).2 = z :=
          utChartInv_utChartFwd M (atlasSeq M n) (atlasSeq_mem M n) z hz
        rw [PiLp.toLp_apply, chartExtVec_unit M (atlasSeq M n) (atlasSeq_mem M n) Z ((atlasSeq M n).mapsTo hz) _ a,
          hinv_eq]
        have hfc : frameChart M (utProj M z) = atlasSeq M n := by unfold frameChart; rw [hidx]
        have hrot : frameToChartRot M (atlasSeq M n) z = 1 := by
          unfold frameToChartRot; rw [hfc]; exact chartRot_self M (atlasSeq_mem M n) hz
        rw [hrot, orthApplyC_one]
      constructor
      · intro hz
        refine ⟨frameIdx M (utProj M z), rfl, ?_⟩
        have hsrc : (utProj M z).1 ∈ (atlasSeq M (frameIdx M (utProj M z))).source :=
          mem_frameChart_source M (utProj M z)
        simp only [hsrc, ↓reduceDIte, hval_eq _ rfl hsrc]
        exact hz
      · rintro ⟨n, hn, hzn⟩
        have hidx : frameIdx M (utProj M z) = n := hn
        have hsrc : (utProj M z).1 ∈ (atlasSeq M n).source := by
          rw [← hidx]; exact mem_frameChart_source M (utProj M z)
        simp only [hsrc, ↓reduceDIte, hval_eq n hidx hsrc] at hzn
        exact hzn
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable).inter (hpiece n hs)
  -- Boundedness via `memLp_of_isSmoothCompactScalar` applied to `‖Z z‖` (or directly via compact support!)
  obtain ⟨δ, hδ, hsupp⟩ := hZ.1
  -- Reuse the same scalar norm trick: `fun z => ((‖Z z‖ : ℝ) : ℂ)` is continuous and vanishes on `{distToSigma < δ}`!
  -- Actually `MemLp.of_bound` only needs `∃ C, ∀ z, ‖Z z‖ ≤ C`!
  -- Wait: we already proved `{z | δ ≤ distToSigma (utProj z)}` is compact inside `memLp_of_isSmoothCompactScalar`!
  -- A finite cover away from the singular set gives a uniform bound.
  have hbdd : ∃ C : ℝ, ∀ z : UnitTangent M, ‖Z z‖ ≤ C := by
    have hK_M : IsCompact { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma } := isCompact_infDist_ge M δ
    have hcov : ∀ x ∈ { x : M.core.Carrier | δ ≤ regularScale x M.core.Sigma },
        ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts) (r : ℝ),
          0 < r ∧ Metric.closedBall (c.toFun x) r ⊆ c.target ∧ x ∈ c.source := by
      intro x hx
      have hnot : x ∉ M.core.Sigma := fun hmem => by
        have hx' : δ ≤ regularScale x M.core.Sigma := hx
        rw [regularScale_zero_of_mem hmem] at hx'; linarith
      obtain ⟨c, hc, hxs⟩ := M.oriented_atlas.1 x hnot
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp c.isOpen_target (c.toFun x) (c.mapsTo hxs)
      exact ⟨c, hc, ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball, hxs⟩
    let fam : { x : M.core.Carrier // δ ≤ regularScale x M.core.Sigma } → Set M.core.Carrier := fun p =>
      let c := Classical.choose (hcov p.1 p.2)
      let r := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov p.1 p.2)))
      c.invFun '' Metric.ball (c.toFun p.1) r
    obtain ⟨t, ht⟩ := hK_M.elim_finite_subcover fam
      (fun p => by
        dsimp only [fam]; set c := Classical.choose (hcov p.1 p.2)
        have hsp := Classical.choose_spec (hcov p.1 p.2)
        have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
        exact c.isOpen_inv_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hr_sp.2.1))
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
        dsimp only [fam]; set c := Classical.choose (hcov x hx)
        have hsp := Classical.choose_spec (hcov x hx)
        have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
        exact ⟨c.toFun x, Metric.mem_ball_self hr_sp.1, c.left_inv x hr_sp.2.2⟩⟩)
    let K_p : { x : M.core.Carrier // δ ≤ regularScale x M.core.Sigma } → Set (UnitTangent M) := fun p =>
      let c := Classical.choose (hcov p.1 p.2)
      let hc := Classical.choose (Classical.choose_spec (hcov p.1 p.2))
      let r := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov p.1 p.2)))
      Subtype.val '' ((utChartHomeomorph M c hc).symm ''
        ({ y : { y : EuclideanVec d // y ∈ c.target } | y.1 ∈ Metric.closedBall (c.toFun p.1) r } ×ˢ Set.univ))
    have hK_comp : IsCompact (⋃ p ∈ t, K_p p) := t.isCompact_biUnion fun p _ => by
      dsimp only [K_p]; set c := Classical.choose (hcov p.1 p.2)
      have hsp := Classical.choose_spec (hcov p.1 p.2); set hc := Classical.choose hsp
      set r := Classical.choose (Classical.choose_spec hsp); have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
      have hcb : IsCompact { y : { y : EuclideanVec d // y ∈ c.target } | y.1 ∈ Metric.closedBall (c.toFun p.1) r } := by
        have hind : Topology.IsInducing (Subtype.val : { y : EuclideanVec d // y ∈ c.target } → EuclideanVec d) := ⟨rfl⟩
        refine hind.isCompact_iff.mpr ?_
        have himg : Subtype.val '' { y : { y : EuclideanVec d // y ∈ c.target } | y.1 ∈ Metric.closedBall (c.toFun p.1) r } =
            Metric.closedBall (c.toFun p.1) r := by
          ext y; exact ⟨fun ⟨⟨_, _⟩, hy', he⟩ => he ▸ hy', fun hy => ⟨⟨y, hr_sp.2.1 hy⟩, hy, rfl⟩⟩
        rw [himg]; exact isCompact_closedBall _ _
      exact ((hcb.prod isCompact_univ).image (utChartHomeomorph M c hc).symm.continuous).image continuous_subtypeVal
    obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn (continuous_norm_of_isSmoothCompactTanVec M hZ).continuousOn
    refine ⟨max C₀ 0, fun z => ?_⟩
    by_cases hz : δ ≤ distToSigma M (utProj M z)
    · have hzU : z ∈ ⋃ p ∈ t, K_p p := by
        have hcov_z := ht hz; simp only [Set.mem_iUnion] at hcov_z ⊢
        obtain ⟨p, hpt, hmem⟩ := hcov_z; refine ⟨p, hpt, ?_⟩
        dsimp only [fam] at hmem; dsimp only [K_p]
        set c := Classical.choose (hcov p.1 p.2); have hsp := Classical.choose_spec (hcov p.1 p.2)
        set hc := Classical.choose hsp; set r := Classical.choose (Classical.choose_spec hsp)
        have hr_sp := Classical.choose_spec (Classical.choose_spec hsp)
        rcases hmem with ⟨y, hyb, hy_inv⟩
        have hyt : y ∈ c.target := hr_sp.2.1 (Metric.ball_subset_closedBall hyb)
        have hz_dom : (utProj M z).1 ∈ c.source := by rw [← hy_inv]; exact c.invMapsTo hyt
        refine ⟨⟨z, hz_dom⟩, ⟨utChartHomeomorph M c hc ⟨z, hz_dom⟩, ⟨?_, Set.mem_univ _⟩,
          (utChartHomeomorph M c hc).symm_apply_apply _⟩, rfl⟩
        show c.toFun (utProj M z).1 ∈ Metric.closedBall (c.toFun p.1) r
        rw [← hy_inv, c.right_inv y hyt]; exact Metric.ball_subset_closedBall hyb
      have := hC₀ z hzU; rw [Real.norm_of_nonneg (norm_nonneg _)] at this; exact this.trans (le_max_left C₀ 0)
    · rw [hsupp z (not_le.mp hz), norm_zero]; exact le_max_right C₀ 0
  obtain ⟨C, hC⟩ := hbdd
  exact MemLp.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall hC)

lemma isSmoothCompactTanVec_sub {Z₁ Z₂ : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (h₁ : IsSmoothCompactTanVec M Z₁) (h₂ : IsSmoothCompactTanVec M Z₂) :
    IsSmoothCompactTanVec M (fun z => Z₁ z - Z₂ z) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨δ₁, hδ₁, hs₁⟩ := h₁.1; obtain ⟨δ₂, hδ₂, hs₂⟩ := h₂.1
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => by
      dsimp only; rw [hs₁ z (lt_of_lt_of_le hz (min_le_left _ _)), hs₂ z (lt_of_lt_of_le hz (min_le_right _ _)), sub_self]⟩
  · intro z
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, h₁.2.1 z, h₂.2.1 z, sub_self]
  · intro c hc a
    have heq : Function.uncurry (fun y w => chartExtVec M c hc (fun z => Z₁ z - Z₂ z) y w a) =
        fun p => Function.uncurry (fun y w => chartExtVec M c hc Z₁ y w a) p -
                 Function.uncurry (fun y w => chartExtVec M c hc Z₂ y w a) p := by
      ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h, map_sub]
    rw [heq]; exact (h₁.2.2 c hc a).sub (h₂.2.2 c hc a)

/-- Uniqueness of `IsSmoothCompactTanVec` from its a.e. equivalence class! -/
lemma eq_of_isSmoothCompactTanVec_ae_eq {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {Z₁ Z₂ : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (h₁ : IsSmoothCompactTanVec M Z₁) (h₂ : IsSmoothCompactTanVec M Z₂)
    (hae : Z₁ =ᵐ[ν] Z₂) : Z₁ = Z₂ := by
  have hcont : Continuous (fun z : UnitTangent M => ((‖Z₁ z - Z₂ z‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_norm_of_isSmoothCompactTanVec M (isSmoothCompactTanVec_sub M h₁ h₂))
  have hzero := eq_zero_of_continuous_of_ae_zero M hne hν_chart hcont
    (by filter_upwards [hae] with z hz; simp [hz])
  ext z
  have hz0 : ‖Z₁ z - Z₂ z‖ = 0 := Complex.ofReal_eq_zero.mp (hzero z)
  exact congrArg (fun w : EuclideanSpace ℂ (Fin d) => w _) (sub_eq_zero.mp (norm_eq_zero.mp hz0))

/-! ### Submodules `SmoothScalarSubmodule` and `SmoothTanVecSubmodule` -/

/-- Submodule of `Lp ℂ 2 ν` admitting a smooth compactly supported representative on `SM°`. -/
noncomputable def SmoothScalarSubmodule (ν : Measure (UnitTangent M)) [IsProbabilityMeasure ν] :
    Submodule ℂ (Lp ℂ 2 ν) where
  carrier := { u : Lp ℂ 2 ν | ∃ u_rep : UnitTangent M → ℂ, IsSmoothCompactScalar M u_rep ∧ (u : UnitTangent M → ℂ) =ᵐ[ν] u_rep }
  zero_mem' := ⟨fun _ => 0, ⟨⟨1, one_pos, fun _ _ => rfl⟩, fun c hc => by
      have : Function.uncurry (chartExtScalar M c hc (fun _ => 0)) = fun _ => 0 := by ext ⟨y, w⟩; simp [chartExtScalar]
      rw [this]; exact contDiffOn_const⟩, Lp.coeFn_zero ℂ 2 ν⟩
  add_mem' := by
    rintro u v ⟨u_rep, hu, hue⟩ ⟨v_rep, hv, hve⟩
    refine ⟨fun z => u_rep z + v_rep z, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨δ₁, hδ₁, hs₁⟩ := hu.1; obtain ⟨δ₂, hδ₂, hs₂⟩ := hv.1
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => by
        dsimp only; rw [hs₁ z (lt_of_lt_of_le hz (min_le_left _ _)), hs₂ z (lt_of_lt_of_le hz (min_le_right _ _)), add_zero]⟩
    · intro c hc
      have heq : Function.uncurry (chartExtScalar M c hc (fun z => u_rep z + v_rep z)) =
          fun p => Function.uncurry (chartExtScalar M c hc u_rep) p + Function.uncurry (chartExtScalar M c hc v_rep) p := by
        ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
      rw [heq]; exact (hu.2 c hc).add (hv.2 c hc)
    · filter_upwards [Lp.coeFn_add u v, hue, hve] with z h1 h2 h3; rw [h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro a u ⟨u_rep, hu, hue⟩
    refine ⟨fun z => a * u_rep z, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := hu.1
      exact ⟨δ, hδ, fun z hz => by dsimp only; rw [hs z hz, mul_zero]⟩
    · intro c hc
      have heq : Function.uncurry (chartExtScalar M c hc (fun z => a * u_rep z)) =
          fun p => a * Function.uncurry (chartExtScalar M c hc u_rep) p := by
        ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtScalar, h]
      rw [heq]; exact contDiffOn_const.mul (hu.2 c hc)
    · filter_upwards [Lp.coeFn_smul a u, hue] with z h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul, h2]

/-- Submodule of `Lp (EuclideanSpace ℂ (Fin d)) 2 ν` admitting a smooth compactly supported tangential representative. -/
noncomputable def SmoothTanVecSubmodule (ν : Measure (UnitTangent M)) [IsProbabilityMeasure ν] :
    Submodule ℂ (Lp (EuclideanSpace ℂ (Fin d)) 2 ν) where
  carrier := { Z : Lp (EuclideanSpace ℂ (Fin d)) 2 ν | ∃ Z_rep : UnitTangent M → EuclideanSpace ℂ (Fin d),
      IsSmoothCompactTanVec M Z_rep ∧ (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] Z_rep }
  zero_mem' := ⟨fun _ => 0, ⟨⟨1, one_pos, fun _ _ => rfl⟩, fun z => by simp, fun c hc a => by
      have : Function.uncurry (fun y w => chartExtVec M c hc (fun _ => 0) y w a) = fun _ => 0 := by
        ext ⟨y, w⟩; simp [chartExtVec]
      rw [this]; exact contDiffOn_const⟩, Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 ν⟩
  add_mem' := by
    rintro Z₁ Z₂ ⟨r₁, h₁, he₁⟩ ⟨r₂, h₂, he₂⟩
    refine ⟨fun z => r₁ z + r₂ z, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨δ₁, hδ₁, hs₁⟩ := h₁.1; obtain ⟨δ₂, hδ₂, hs₂⟩ := h₂.1
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => by
        dsimp only; rw [hs₁ z (lt_of_lt_of_le hz (min_le_left _ _)), hs₂ z (lt_of_lt_of_le hz (min_le_right _ _)), add_zero]⟩
    · intro z; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, h₁.2.1 z, h₂.2.1 z, add_zero]
    · intro c hc a
      have heq : Function.uncurry (fun y w => chartExtVec M c hc (fun z => r₁ z + r₂ z) y w a) =
          fun p => Function.uncurry (fun y w => chartExtVec M c hc r₁ y w a) p +
                   Function.uncurry (fun y w => chartExtVec M c hc r₂ y w a) p := by
        ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h, map_add]
      rw [heq]; exact (h₁.2.2 c hc a).add (h₂.2.2 c hc a)
    · filter_upwards [Lp.coeFn_add Z₁ Z₂, he₁, he₂] with z h1 h2 h3; rw [h1, Pi.add_apply, h2, h3]
  smul_mem' := by
    rintro α Z ⟨r, h, he⟩
    refine ⟨fun z => α • r z, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := h.1; exact ⟨δ, hδ, fun z hz => by dsimp only; rw [hs z hz, smul_zero]⟩
    · intro z
      have : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (α • r z) a =
          α * ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * r z a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by simp [PiLp.smul_apply]; ring
      rw [this, h.2.1 z, mul_zero]
    · intro c hc a
      have heq : Function.uncurry (fun y w => chartExtVec M c hc (fun z => α • r z) y w a) =
          fun p => α * Function.uncurry (fun y w => chartExtVec M c hc r y w a) p := by
        ext ⟨y, w⟩; by_cases h' : y ∈ c.target ∧ w ≠ 0 <;> simp [chartExtVec, h', map_smul]
      rw [heq]; exact contDiffOn_const.mul (h.2.2 c hc a)
    · filter_upwards [Lp.coeFn_smul α Z, he] with z h1 h2; rw [h1, Pi.smul_apply, h2]

/-- Canonical smooth representative of `u : SmoothScalarSubmodule M ν`. -/
noncomputable def smRep {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (u : SmoothScalarSubmodule M ν) : UnitTangent M → ℂ :=
  Classical.choose u.2

lemma smRep_smooth {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (u : SmoothScalarSubmodule M ν) : IsSmoothCompactScalar M (smRep M u) :=
  (Classical.choose_spec u.2).1

lemma smRep_ae_eq {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (u : SmoothScalarSubmodule M ν) : (u.1 : UnitTangent M → ℂ) =ᵐ[ν] smRep M u :=
  (Classical.choose_spec u.2).2

/-- Embed a smooth compactly supported scalar function into `SmoothScalarSubmodule M ν`. -/
noncomputable def mkSmoothScalar {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (u : UnitTangent M → ℂ) (hu : IsSmoothCompactScalar M u) : SmoothScalarSubmodule M ν :=
  ⟨(memLp_of_isSmoothCompactScalar M hu).toLp u, ⟨u, hu, MemLp.coeFn_toLp _⟩⟩

lemma smRep_mkSmoothScalar {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (u : UnitTangent M → ℂ) (hu : IsSmoothCompactScalar M u) :
    smRep M (mkSmoothScalar M u hu : SmoothScalarSubmodule M ν) = u :=
  eq_of_isSmoothCompactScalar_ae_eq M hne hν_chart (smRep_smooth M _) hu
    ((smRep_ae_eq M (mkSmoothScalar M u hu : SmoothScalarSubmodule M ν)).symm.trans
      (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M hu)))

/-- Canonical smooth representative of `Z : SmoothTanVecSubmodule M ν`. -/
noncomputable def smVecRep {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Z : SmoothTanVecSubmodule M ν) : UnitTangent M → EuclideanSpace ℂ (Fin d) :=
  Classical.choose Z.2

lemma smVecRep_smooth {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Z : SmoothTanVecSubmodule M ν) : IsSmoothCompactTanVec M (smVecRep M Z) :=
  (Classical.choose_spec Z.2).1

lemma smVecRep_ae_eq {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Z : SmoothTanVecSubmodule M ν) : (Z.1 : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] smVecRep M Z :=
  (Classical.choose_spec Z.2).2

/-- Embed a smooth compactly supported tangential vector field into `SmoothTanVecSubmodule M ν`. -/
noncomputable def mkSmoothTanVec {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) (hZ : IsSmoothCompactTanVec M Z) :
    SmoothTanVecSubmodule M ν :=
  ⟨(memLp_of_isSmoothCompactTanVec M hZ).toLp Z, ⟨Z, hZ, MemLp.coeFn_toLp _⟩⟩

lemma smVecRep_mkSmoothTanVec {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (Z : UnitTangent M → EuclideanSpace ℂ (Fin d)) (hZ : IsSmoothCompactTanVec M Z) :
    smVecRep M (mkSmoothTanVec M Z hZ : SmoothTanVecSubmodule M ν) = Z :=
  eq_of_isSmoothCompactTanVec_ae_eq M hne hν_chart (smVecRep_smooth M _) hZ
    ((smVecRep_ae_eq M (mkSmoothTanVec M Z hZ : SmoothTanVecSubmodule M ν)).symm.trans
      (MemLp.coeFn_toLp (memLp_of_isSmoothCompactTanVec M hZ)))

end SmoothMfdSystem

end PolyhedralBilliards

end
