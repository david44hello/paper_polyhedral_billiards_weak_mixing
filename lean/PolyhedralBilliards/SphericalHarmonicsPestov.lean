-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.PestovCore
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 3: Spherical Harmonics, Local Flat Pestov Identities (Lemma 3.1), and Bilinear Shift Operator `L_m^(γ)` (Lemma 3.3)

Formalizes Section 3:
*Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension,
Classifying 1D Hard-Point Gases*

1. **Part 1 (Lemma 3.1(a))**: Pointwise flat commutator, divergence, Pythagorean, and Pestov
   operator identities `(3.2)`, `(3.4)`, `(3.5)`, `(3.6)` on `ℝ^d × S^{d-1}`, working on smooth
   functions extended homogeneously of degree `0` in `v` off `0`.
2. **Part 2 (Lemma 3.1(b)–(d))**: Integrated flat Pestov identity `(3.8)`, mode divergence identity
   `(3.7)`, mode identity `(P1)` `(3.9)`, explicit fiberwise Hodge splitting `(3.10)` with
   orthogonality and norm formula, `(P2)` `(3.11)`, `(P3)` `(3.12)`, `(P3-d3)` `(3.13)`, and the
   dimension `d = 2` mode identities `(P2-d2)` `(3.14)`.
3. **Part 3 (Lemma 3.3(a)–(b))**: Boundedness of the bilinear shift operator `L_m^{(γ)}` and the
   exact infinite-series bilinear identity `(B1)` obtained by passing `N → ∞` in
   `PolyhedralBilliards.PestovCore.bilinear_B1_finite`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ComplexConjugate Topology
open Filter PolyhedralBilliards.PestovCore

/-! ## Part 1: Pointwise Flat Commutator & Pestov Operator Identities on `ℝ^d × S^{d-1}` (Lemma 3.1(a)) -/

section FlatPointwise

variable {d : ℕ}

/-- Standard `a`-th orthonormal basis vector `e_a` in `EuclideanVec d`. -/
noncomputable def eVec (d : ℕ) (a : Fin d) : EuclideanVec d :=
  EuclideanSpace.single a (1 : ℝ)

lemma eVec_apply (a b : Fin d) : eVec d a b = if b = a then 1 else 0 := by
  simp [eVec, EuclideanSpace.single, PiLp.single_apply]

lemma inner_eVec_right (v : EuclideanVec d) (a : Fin d) :
    ⟪v, eVec d a⟫_ℝ = v a := by
  simp [PiLp.inner_apply, eVec_apply]

lemma sum_coord_sq_eq_norm_sq (v : EuclideanVec d) :
    ∑ a : Fin d, (v a) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma sum_coord_smul_eVec (v : EuclideanVec d) :
    ∑ a : Fin d, v a • eVec d a = v := by
  ext b
  simp [eVec_apply]

/-- Degree-0 homogeneity in the velocity variable `v` away from `0`:
    canonical extension of functions on `V × S^{d-1}` to `V × (ℝ^d \ {0})`. -/
def IsHomogZeroV (u : EuclideanVec d → EuclideanVec d → ℂ) : Prop :=
  ∀ x v, v ≠ 0 → ∀ r : ℝ, 0 < r → u x (r • v) = u x v

/-- Radial unit-vector coordinate `v_a / ‖v‖` (degree-0 homogeneous extension of `v_a` from `S^{d-1}`). -/
noncomputable def unitCoord (v : EuclideanVec d) (a : Fin d) : ℝ :=
  ‖v‖⁻¹ * v a

lemma unitCoord_of_norm_eq_one {v : EuclideanVec d} (hv : ‖v‖ = 1) (a : Fin d) :
    unitCoord v a = v a := by
  simp [unitCoord, hv]

lemma unitCoord_smul {v : EuclideanVec d} {r : ℝ} (hr : 0 < r) (a : Fin d) :
    unitCoord (r • v) a = unitCoord v a := by
  unfold unitCoord
  rw [norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply, smul_eq_mul, mul_inv]
  field_simp [hr.ne']

/-- Spatial directional derivative `d_x u (x, v) (w) := fderiv ℝ (fun y => u y v) x w`. -/
noncomputable def dX (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x v w : EuclideanVec d) : ℂ :=
  fderiv ℝ (fun y => u y v) x w

/-- Spatial gradient `gradX u (x, v) a := ∂_{x_a} u (x, v)`. -/
noncomputable def gradX (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x v : EuclideanVec d) (a : Fin d) : ℂ :=
  dX u x v (eVec d a)

/-- Geodesic vector field `X u (x, v) = ∑_a (v_a / ‖v‖) ∂_{x_a} u (x, v)`.
    On `S^{d-1}` (`‖v‖ = 1`), this equals `∑_a v_a ∂_{x_a} u (x, v)` identically, and off `0`
    it preserves degree-0 homogeneity in `v`. -/
noncomputable def geodesicX (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x v : EuclideanVec d) : ℂ :=
  ∑ a : Fin d, (unitCoord v a : ℂ) * gradX u x v a

lemma geodesicX_of_norm_eq_one (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hv : ‖v‖ = 1) :
    geodesicX u x v = ∑ a : Fin d, (v a : ℂ) * gradX u x v a := by
  simp [geodesicX, unitCoord_of_norm_eq_one hv]

/-- Transverse spatial gradient `∇^⊥ u (x, v) a = ∂_{x_a} u - (X u) (v_a / ‖v‖)`.
    On `S^{d-1}` (`‖v‖ = 1`), this equals `gradX u x v a - geodesicX u x v * (v a : ℂ)`. -/
noncomputable def gradPerp (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x v : EuclideanVec d) (a : Fin d) : ℂ :=
  gradX u x v a - geodesicX u x v * (unitCoord v a : ℂ)

lemma gradPerp_of_norm_eq_one (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hv : ‖v‖ = 1) (a : Fin d) :
    gradPerp u x v a = gradX u x v a - geodesicX u x v * (v a : ℂ) := by
  simp [gradPerp, unitCoord_of_norm_eq_one hv]

/-- Vertical (spherical) gradient `∇^v u (x, v) a = ∂_{v_a} u (x, v)`. -/
noncomputable def gradV (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x v : EuclideanVec d) (a : Fin d) : ℂ :=
  fderiv ℝ (fun w => u x w) v (eVec d a)

/-- Geodesic derivative acting componentwise on vector fields `Z : ℝ^d × ℝ^d → (Fin d → ℂ)`. -/
noncomputable def geodesicX_vec (Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ)
    (x v : EuclideanVec d) (a : Fin d) : ℂ :=
  geodesicX (fun y w => Z y w a) x v

/-- Spherical divergence `div_v Z (x, v) = ∑_a ∂_{v_a} (Z_a) (x, v)`. -/
noncomputable def divV (Z : EuclideanVec d → EuclideanVec d → Fin d → ℂ)
    (x v : EuclideanVec d) : ℂ :=
  ∑ a : Fin d, fderiv ℝ (fun w => Z x w a) v (eVec d a)

/-- Spherical Laplacian `Δ_v u (x, v) = div_v (∇^v u) (x, v)`. -/
noncomputable def lapV (u : EuclideanVec d → EuclideanVec d → ℂ)
    (x v : EuclideanVec d) : ℂ :=
  divV (gradV u) x v

/-- `gradPerp u` is everywhere tangential to spheres (`∑_a v_a (∇^⊥ u)_a = 0` for `v ≠ 0`). -/
lemma gradPerp_tangential (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hv : v ≠ 0) :
    ∑ a : Fin d, (v a : ℂ) * gradPerp u x v a = 0 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsum_sq : (∑ a : Fin d, ((v a : ℂ) * (unitCoord v a : ℂ))) = (‖v‖ : ℂ) := by
    have h1 : ∀ a : Fin d, (v a : ℂ) * (unitCoord v a : ℂ) = ((‖v‖⁻¹ * (v a) ^ 2 : ℝ) : ℂ) := by
      intro a; simp [unitCoord]; ring
    simp_rw [h1, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_coord_sq_eq_norm_sq]
    congr 1
    field_simp [hnorm]
  have hsum_g : ∑ a : Fin d, (v a : ℂ) * gradX u x v a = (‖v‖ : ℂ) * geodesicX u x v := by
    rw [geodesicX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [unitCoord, Complex.ofReal_mul, Complex.ofReal_inv]
    have hnormC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
    field_simp [hnormC]
  calc
    ∑ a : Fin d, (v a : ℂ) * gradPerp u x v a
      = (∑ a : Fin d, (v a : ℂ) * gradX u x v a) -
          geodesicX u x v * (∑ a : Fin d, (v a : ℂ) * (unitCoord v a : ℂ)) := by
        simp_rw [gradPerp, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = (‖v‖ : ℂ) * geodesicX u x v - geodesicX u x v * (‖v‖ : ℂ) := by rw [hsum_g, hsum_sq]
    _ = 0 := by ring

/-- **Lemma 3.1(a), Pythagorean identity eq. (3.2)**:
    For any `v ∈ S^{d-1}` (`‖v‖ = 1`), `∑_a ‖∂_{x_a} u‖^2 = ‖X u‖^2 + ∑_a ‖(∇^⊥ u)_a‖^2`. -/
theorem flat_pythagorean_eq32 (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hv : ‖v‖ = 1) :
    ∑ a : Fin d, ‖gradX u x v a‖ ^ 2 =
      ‖geodesicX u x v‖ ^ 2 + ∑ a : Fin d, ‖gradPerp u x v a‖ ^ 2 := by
  set X : ℂ := geodesicX u x v
  have hX : X = ∑ a : Fin d, (v a : ℂ) * gradX u x v a := geodesicX_of_norm_eq_one u hv
  have hv_sq : ∑ a : Fin d, (v a) ^ 2 = 1 := by
    rw [sum_coord_sq_eq_norm_sq, hv, one_pow]
  have hterm : ∀ a : Fin d,
      ‖gradPerp u x v a‖ ^ 2 =
        ‖gradX u x v a‖ ^ 2 -
          2 * (gradX u x v a * star (X * (v a : ℂ))).re +
          ‖X‖ ^ 2 * (v a) ^ 2 := by
    intro a
    rw [gradPerp_of_norm_eq_one u hv a]
    have hnorm := norm_sub_sq_real (gradX u x v a) (X * (v a : ℂ))
    have hre : @inner ℝ ℂ _ (gradX u x v a) (X * (v a : ℂ)) =
        (gradX u x v a * star (X * (v a : ℂ))).re := by
      rw [Complex.inner, ← Complex.conj_re]
      simp [mul_comm]
    have hnorm2 : ‖X * (v a : ℂ)‖ ^ 2 = ‖X‖ ^ 2 * (v a) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  have hcross : ∑ a : Fin d, (gradX u x v a * star (X * (v a : ℂ))).re = ‖X‖ ^ 2 := by
    rw [← Complex.re_sum]
    have hsum : ∑ a : Fin d, gradX u x v a * star (X * (v a : ℂ)) = X * star X := by
      rw [hX, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
      ring
    rw [hsum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum_perp : ∑ a : Fin d, ‖gradPerp u x v a‖ ^ 2 =
      (∑ a : Fin d, ‖gradX u x v a‖ ^ 2) - ‖X‖ ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hcross, hv_sq, mul_one]
    ring
  linarith

/-! ### Helper calculus infrastructure for `(3.4)`, `(3.5)`, `(3.6)` -/

section CalcHelpers

private lemma clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f + g) x = f x + g x := rfl

private lemma clm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f - g) x = f x - g x := rfl

private lemma clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E →L[ℝ] F) (x : E) :
    (c • f) x = c • f x := rfl

private lemma clm_smulC_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (f : E →L[ℝ] ℂ) (x : E) :
    (c • f) x = c * f x := rfl

private lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E →L[ℝ] F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simp

/-- Product-space directional derivative `dirDeriv F ξ p = D F(p)[ξ]`. -/
noncomputable def dirDeriv (F : EuclideanVec d × EuclideanVec d → ℂ)
    (ξ p : EuclideanVec d × EuclideanVec d) : ℂ :=
  fderiv ℝ F p ξ

/-- Coordinate direction `(e_a, 0)` in `ℝ^d × ℝ^d`. -/
noncomputable def Dx (d : ℕ) (a : Fin d) : EuclideanVec d × EuclideanVec d :=
  (eVec d a, 0)

/-- Coordinate direction `(0, e_a)` in `ℝ^d × ℝ^d`. -/
noncomputable def Dv (d : ℕ) (a : Fin d) : EuclideanVec d × EuclideanVec d :=
  (0, eVec d a)

lemma dirDeriv_contDiffAt {n : ℕ} {F : EuclideanVec d × EuclideanVec d → ℂ}
    {ξ p : EuclideanVec d × EuclideanVec d}
    (hF : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (dirDeriv F ξ) p := by
  have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ F) p :=
    hF.fderiv_right_succ
  exact (ContinuousLinearMap.apply ℝ ℂ ξ).contDiff.contDiffAt.comp p h1

lemma dirDeriv_comm {F : EuclideanVec d × EuclideanVec d → ℂ}
    {ξ η p : EuclideanVec d × EuclideanVec d}
    (hF : ContDiffAt ℝ (2 : WithTop ℕ∞) F p) :
    dirDeriv (dirDeriv F ξ) η p = dirDeriv (dirDeriv F η) ξ p := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happly : ∀ ζ, dirDeriv (dirDeriv F ζ) η p = fderiv ℝ (fderiv ℝ F) p η ζ := by
    intro ζ
    have hcomp : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℂ ζ) (fderiv ℝ F q))
        ((ContinuousLinearMap.apply ℝ ℂ ζ).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      (ContinuousLinearMap.apply ℝ ℂ ζ).hasFDerivAt.comp p hdf.hasFDerivAt
    exact congrArg (fun L => L η) hcomp.fderiv
  have hsymm : IsSymmSndFDerivAt ℝ F p := hF.isSymmSndFDerivAt (by simp)
  rw [happly ξ, hsymm.eq η ξ]
  have hcomp2 : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℂ η) (fderiv ℝ F q))
      ((ContinuousLinearMap.apply ℝ ℂ η).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ ℂ η).hasFDerivAt.comp p hdf.hasFDerivAt
  exact (congrArg (fun L => L ξ) hcomp2.fderiv).symm

lemma gradX_eq_dirDeriv {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, v)) (a : Fin d) :
    gradX u x v a = dirDeriv (Function.uncurry u) (Dx d a) (x, v) := by
  have hpair : HasFDerivAt (fun y : EuclideanVec d => (y, v))
      (ContinuousLinearMap.inl ℝ (EuclideanVec d) (EuclideanVec d)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have hcomp : HasFDerivAt (fun y => u y v)
      ((fderiv ℝ (Function.uncurry u) (x, v)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanVec d) (EuclideanVec d))) x := by
    simpa [Function.comp_def] using hu.hasFDerivAt.comp x hpair
  change fderiv ℝ (fun y => u y v) x (eVec d a) = fderiv ℝ (Function.uncurry u) (x, v) (eVec d a, 0)
  rw [hcomp.fderiv]
  rfl

lemma gradV_eq_dirDeriv {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, v)) (a : Fin d) :
    gradV u x v a = dirDeriv (Function.uncurry u) (Dv d a) (x, v) := by
  have hpair : HasFDerivAt (fun w : EuclideanVec d => (x, w))
      (ContinuousLinearMap.inr ℝ (EuclideanVec d) (EuclideanVec d)) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hcomp : HasFDerivAt (fun w => u x w)
      ((fderiv ℝ (Function.uncurry u) (x, v)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanVec d) (EuclideanVec d))) v := by
    simpa [Function.comp_def] using hu.hasFDerivAt.comp v hpair
  change fderiv ℝ (fun w => u x w) v (eVec d a) = fderiv ℝ (Function.uncurry u) (x, v) (0, eVec d a)
  rw [hcomp.fderiv]
  rfl

lemma gradX_eventuallyEq_dirDeriv {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    Function.uncurry (fun y w => gradX u y w a) =ᶠ[𝓝 (x, v)]
      dirDeriv (Function.uncurry u) (Dx d a) := by
  have hev : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) p :=
    hu.eventually (by simp)
  filter_upwards [hev] with p hp
  rcases p with ⟨y, w⟩
  exact gradX_eq_dirDeriv (hp.differentiableAt one_ne_zero) a

lemma gradV_eventuallyEq_dirDeriv {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    Function.uncurry (fun y w => gradV u y w a) =ᶠ[𝓝 (x, v)]
      dirDeriv (Function.uncurry u) (Dv d a) := by
  have hev : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) p :=
    hu.eventually (by simp)
  filter_upwards [hev] with p hp
  rcases p with ⟨y, w⟩
  exact gradV_eq_dirDeriv (hp.differentiableAt one_ne_zero) a

lemma contDiffAt_gradX {n : ℕ} {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry (fun y w => gradX u y w a)) (x, v) := by
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v) :=
    hu.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  exact (dirDeriv_contDiffAt hu).congr_of_eventuallyEq (gradX_eventuallyEq_dirDeriv h1 a)

lemma contDiffAt_gradV {n : ℕ} {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (x, v)) (a : Fin d) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry (fun y w => gradV u y w a)) (x, v) := by
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v) :=
    hu.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  exact (dirDeriv_contDiffAt hu).congr_of_eventuallyEq (gradV_eventuallyEq_dirDeriv h1 a)

lemma differentiableAt_second (u : EuclideanVec d → EuclideanVec d → ℂ) {x v : EuclideanVec d}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, v)) :
    DifferentiableAt ℝ (fun w => u x w) v :=
  hu.comp v ((differentiableAt_const x).prodMk differentiableAt_id)

lemma differentiableAt_first (u : EuclideanVec d → EuclideanVec d → ℂ) {x v : EuclideanVec d}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, v)) :
    DifferentiableAt ℝ (fun y => u y v) x :=
  hu.comp x (differentiableAt_id.prodMk (differentiableAt_const v))

lemma gradV_gradX_eq_gradX_gradV {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v)) (a b : Fin d) :
    gradV (fun y w => gradX u y w b) x v a = gradX (fun y w => gradV u y w a) x v b := by
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry u) (x, v) :=
    hu.of_le (by norm_num)
  have hgx_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry (fun y w => gradX u y w b)) (x, v) :=
    contDiffAt_gradX (n := 1) hu b
  have hgv_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) (Function.uncurry (fun y w => gradV u y w a)) (x, v) :=
    contDiffAt_gradV (n := 1) hu a
  rw [gradV_eq_dirDeriv (hgx_cd.differentiableAt one_ne_zero) a,
      gradX_eq_dirDeriv (hgv_cd.differentiableAt one_ne_zero) b]
  have heq1 : dirDeriv (Function.uncurry (fun y w => gradX u y w b)) (Dv d a) (x, v) =
      dirDeriv (dirDeriv (Function.uncurry u) (Dx d b)) (Dv d a) (x, v) := by
    unfold dirDeriv
    rw [(gradX_eventuallyEq_dirDeriv h1 b).fderiv_eq]
    rfl
  have heq2 : dirDeriv (Function.uncurry (fun y w => gradV u y w a)) (Dx d b) (x, v) =
      dirDeriv (dirDeriv (Function.uncurry u) (Dv d a)) (Dx d b) (x, v) := by
    unfold dirDeriv
    rw [(gradV_eventuallyEq_dirDeriv h1 a).fderiv_eq]
    rfl
  rw [heq1, heq2, dirDeriv_comm hu]

lemma isHomogZeroV_gradX {u : EuclideanVec d → EuclideanVec d → ℂ}
    (hh : IsHomogZeroV u) (a : Fin d) :
    IsHomogZeroV (fun y w => gradX u y w a) := by
  intro x v hv r hr
  have hfun : (fun y => u y (r • v)) = (fun y => u y v) := by
    funext y
    exact hh y v hv r hr
  simp [gradX, dX, hfun]

lemma isHomogZeroV_geodesicX {u : EuclideanVec d → EuclideanVec d → ℂ}
    (hh : IsHomogZeroV u) :
    IsHomogZeroV (geodesicX u) := by
  intro x v hv r hr
  simp only [geodesicX]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hg : gradX u x (r • v) a = gradX u x v a := isHomogZeroV_gradX hh a x v hv r hr
  rw [unitCoord_smul hr a, hg]

/-- Euler's theorem for degree-0 homogeneous functions: `∑_a v_a ∂_{v_a} u (x, v) = 0`. -/
lemma gradV_tangential {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hh : IsHomogZeroV u) (hv : v ≠ 0) (hu : DifferentiableAt ℝ (fun w => u x w) v) :
    ∑ a : Fin d, (v a : ℂ) * gradV u x v a = 0 := by
  have hlin : ∑ a : Fin d, (v a : ℂ) * gradV u x v a = fderiv ℝ (fun w => u x w) v v := by
    calc
      ∑ a : Fin d, (v a : ℂ) * gradV u x v a
        = ∑ a : Fin d, (v a : ℝ) • fderiv ℝ (fun w => u x w) v (eVec d a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [gradV, Complex.real_smul]
      _ = fderiv ℝ (fun w => u x w) v (∑ a : Fin d, v a • eVec d a) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
      _ = fderiv ℝ (fun w => u x w) v v := by rw [sum_coord_smul_eVec]
  rw [hlin]
  have hcurve : HasDerivAt (fun r : ℝ => r • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hfu : HasFDerivAt (fun w => u x w) (fderiv ℝ (fun w => u x w) v) ((1 : ℝ) • v) := by
    simpa using hu.hasFDerivAt
  have hcomp : HasDerivAt (fun r : ℝ => u x (r • v)) (fderiv ℝ (fun w => u x w) v v) 1 := by
    simpa [Function.comp_def] using hfu.comp_hasDerivAt (1 : ℝ) hcurve
  have hconst : (fun r : ℝ => u x (r • v)) =ᶠ[𝓝 (1 : ℝ)] (fun _ => u x v) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hh x v hv r hr
  have hzero : HasDerivAt (fun r : ℝ => u x (r • v)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (u x v)).congr_of_eventuallyEq hconst
  exact hcomp.unique hzero

/-! ### Derivatives of `‖w‖`, `‖w‖⁻¹`, `(‖w‖^2)⁻¹ * w_a`, and `unitCoord w b` -/

lemma hasFDerivAt_norm_vec {v : EuclideanVec d} (hv : v ≠ 0) :
    HasFDerivAt (fun w : EuclideanVec d => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : HasFDerivAt (fun w : EuclideanVec d => ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖v‖ ^ 2))) (‖v‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')
  have hcomp := hsqrt.comp_hasFDerivAt v hsq
  have heq : (Real.sqrt ∘ fun w : EuclideanVec d => ‖w‖ ^ 2) = (fun w => ‖w‖) := by
    funext w; exact Real.sqrt_sq (norm_nonneg w)
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext w
  rw [Real.sqrt_sq (norm_nonneg v)]
  simp only [clm_smul_apply, two_smul, clm_add_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hnorm_pos.ne']
  ring

lemma hasFDerivAt_inv_norm {v : EuclideanVec d} (hv : v ≠ 0) :
    HasFDerivAt (fun w : EuclideanVec d => ‖w‖⁻¹)
      ((-(‖v‖⁻¹ ^ 3) : ℝ) • innerSL ℝ v) v := by
  have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hinv := (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt v (hasFDerivAt_norm_vec hv)
  refine hinv.congr_fderiv ?_
  ext w
  simp only [clm_smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp [hnorm_ne]

lemma hasFDerivAt_inv_norm_sq {v : EuclideanVec d} (hv : v ≠ 0) :
    HasFDerivAt (fun w : EuclideanVec d => (‖w‖ ^ 2)⁻¹)
      ((-2 * (‖v‖ ^ 2)⁻¹ ^ 2 : ℝ) • innerSL ℝ v) v := by
  have hsq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hcomp := (hasDerivAt_inv hsq_ne).comp_hasFDerivAt v
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [clm_smul_apply, two_smul, clm_add_apply, smul_eq_mul, innerSL_apply_apply]
  ring

lemma hasFDerivAt_coord (b : Fin d) (v : EuclideanVec d) :
    HasFDerivAt (fun w : EuclideanVec d => w b) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) b) v :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) b).hasFDerivAt

lemma hasFDerivAt_unitCoord {v : EuclideanVec d} (hv : v ≠ 0) (b : Fin d) :
    HasFDerivAt (fun w : EuclideanVec d => unitCoord w b)
      (‖v‖⁻¹ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) b +
        (-(‖v‖⁻¹ ^ 3) * v b) • innerSL ℝ v) v := by
  have hmul := (hasFDerivAt_inv_norm hv).mul (hasFDerivAt_coord b v)
  refine hmul.congr_fderiv ?_
  ext w
  simp only [clm_add_apply, clm_smul_apply, smul_eq_mul, PiLp.proj_apply, innerSL_apply_apply]
  ring

lemma fderiv_unitCoord_eVec {v : EuclideanVec d} (hv : v ≠ 0) (a b : Fin d) :
    fderiv ℝ (fun w : EuclideanVec d => unitCoord w b) v (eVec d a) =
      ‖v‖⁻¹ * (if b = a then 1 else 0) - ‖v‖⁻¹ ^ 3 * v b * v a := by
  rw [(hasFDerivAt_unitCoord hv b).fderiv]
  simp only [clm_add_apply, clm_smul_apply, smul_eq_mul,
    PiLp.proj_apply, eVec_apply, innerSL_apply_apply, inner_eVec_right]
  ring

lemma fderiv_unitCoord_eVec_unit {v : EuclideanVec d} (hv : ‖v‖ = 1) (a b : Fin d) :
    fderiv ℝ (fun w : EuclideanVec d => unitCoord w b) v (eVec d a) =
      (if b = a then 1 else 0) - v b * v a := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  rw [fderiv_unitCoord_eVec hv0 a b, hv]
  ring

lemma fderiv_inv_norm_eVec_unit {v : EuclideanVec d} (hv : ‖v‖ = 1) (a : Fin d) :
    fderiv ℝ (fun w : EuclideanVec d => ‖w‖⁻¹) v (eVec d a) = -v a := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  rw [(hasFDerivAt_inv_norm hv0).fderiv]
  simp only [clm_smul_apply, smul_eq_mul, innerSL_apply_apply, inner_eVec_right,
    hv, inv_one, one_pow]
  ring

lemma fderiv_inv_norm_sq_mul_coord_unit {v : EuclideanVec d} (hv : ‖v‖ = 1) (a : Fin d) :
    fderiv ℝ (fun w : EuclideanVec d => (‖w‖ ^ 2)⁻¹ * w a) v (eVec d a) = 1 - 2 * (v a) ^ 2 := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hmul := (hasFDerivAt_inv_norm_sq hv0).mul (hasFDerivAt_coord a v)
  have hf : fderiv ℝ (fun w : EuclideanVec d => (‖w‖ ^ 2)⁻¹ * w a) v = _ := hmul.fderiv
  rw [hf]
  simp only [clm_add_apply, clm_smul_apply, smul_eq_mul,
    PiLp.proj_apply, eVec_apply, ite_true, innerSL_apply_apply, inner_eVec_right, hv]
  ring

lemma contDiffAt_unitCoord_complex {n : WithTop ℕ∞} {v : EuclideanVec d} (hv : v ≠ 0) (b : Fin d) :
    ContDiffAt ℝ n (fun w : EuclideanVec d => (unitCoord w b : ℂ)) v := by
  have hnorm : ContDiffAt ℝ n (fun w : EuclideanVec d => ‖w‖) v := contDiffAt_norm ℝ hv
  have hinv : ContDiffAt ℝ n (fun w : EuclideanVec d => ‖w‖⁻¹) v :=
    hnorm.inv (norm_ne_zero_iff.mpr hv)
  have hcoord : ContDiffAt ℝ n (fun w : EuclideanVec d => w b) v :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) b).contDiff.contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp v (hinv.mul hcoord)

lemma contDiffAt_geodesicX {n : ℕ} {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hv : v ≠ 0) (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry (geodesicX u)) (x, v) := by
  have hfun : Function.uncurry (geodesicX u) =
      fun p : EuclideanVec d × EuclideanVec d =>
        ∑ a : Fin d, (unitCoord p.2 a : ℂ) * Function.uncurry (fun y w => gradX u y w a) p := by
    funext ⟨y, w⟩; rfl
  rw [hfun]
  refine ContDiffAt.sum fun a _ => ?_
  have hc : ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun p : EuclideanVec d × EuclideanVec d => (unitCoord p.2 a : ℂ)) (x, v) :=
    (contDiffAt_unitCoord_complex hv a).comp (x, v) contDiffAt_snd
  exact hc.mul (contDiffAt_gradX hu a)

lemma contDiffAt_lapV {n : ℕ} {u : EuclideanVec d → EuclideanVec d → ℂ} {x v : EuclideanVec d}
    (hu : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (Function.uncurry (lapV u)) (x, v) := by
  have hfun : Function.uncurry (lapV u) =
      fun p : EuclideanVec d × EuclideanVec d =>
        ∑ a : Fin d, Function.uncurry (fun y w => gradV (fun y' w' => gradV u y' w' a) y w a) p := by
    funext ⟨y, w⟩; rfl
  rw [hfun]
  refine ContDiffAt.sum fun a _ => ?_
  have h1 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
      (Function.uncurry (fun y w => gradV u y w a)) (x, v) :=
    contDiffAt_gradV (n := n + 1) hu a
  exact contDiffAt_gradV (n := n) h1 a

/-- Product-rule helper for `fderiv ℝ (fun w => (c w : ℂ) * g w) v h`. -/
lemma fderiv_ofReal_mul {c : EuclideanVec d → ℝ} {g : EuclideanVec d → ℂ}
    {v h : EuclideanVec d} (hc : DifferentiableAt ℝ c v) (hg : DifferentiableAt ℝ g v) :
    fderiv ℝ (fun w => (c w : ℂ) * g w) v h =
      (fderiv ℝ c v h : ℂ) * g v + (c v : ℂ) * fderiv ℝ g v h := by
  have hcC : HasFDerivAt (fun w => (c w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ c v)) v :=
    Complex.ofRealCLM.hasFDerivAt.comp v hc.hasFDerivAt
  have hmul := hcC.mul hg.hasFDerivAt
  have hf : fderiv ℝ (fun w => (c w : ℂ) * g w) v = _ := hmul.fderiv
  rw [hf]
  simp only [clm_add_apply, clm_smulC_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  ring

/-- General formula for `gradV (geodesicX u) x w a` at ANY `w ≠ 0` (not just `‖w‖ = 1`). -/
lemma gradV_geodesicX_general {u : EuclideanVec d → EuclideanVec d → ℂ} {x w : EuclideanVec d}
    (hw : w ≠ 0) (hu : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, w)) (a : Fin d) :
    gradV (geodesicX u) x w a =
      ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a -
        (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w +
        geodesicX_vec (gradV u) x w a := by
  have hdiff_c : ∀ b : Fin d, DifferentiableAt ℝ (fun z => unitCoord z b) w :=
    fun b => (hasFDerivAt_unitCoord hw b).differentiableAt
  have hdiff_g : ∀ b : Fin d, DifferentiableAt ℝ (fun z => gradX u x z b) w := fun b =>
    differentiableAt_second (fun y z => gradX u y z b)
      ((contDiffAt_gradX (n := 1) hu b).differentiableAt one_ne_zero)
  have hdiff_term : ∀ b ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun z => (unitCoord z b : ℂ) * gradX u x z b) w := fun b _ =>
    (Complex.ofRealCLM.differentiableAt.comp w (hdiff_c b)).mul (hdiff_g b)
  have hsum_fderiv : gradV (geodesicX u) x w a =
      ∑ b : Fin d, fderiv ℝ (fun z => (unitCoord z b : ℂ) * gradX u x z b) w (eVec d a) := by
    unfold gradV geodesicX
    have h1 := fderiv_fun_sum hdiff_term
    have h2 := congrArg (fun L => L (eVec d a)) h1
    simpa [clm_sum_apply] using h2
  rw [hsum_fderiv]
  have hterm : ∀ b : Fin d,
      fderiv ℝ (fun z => (unitCoord z b : ℂ) * gradX u x z b) w (eVec d a) =
        ((‖w‖⁻¹ * (if b = a then 1 else 0) - ‖w‖⁻¹ ^ 3 * w b * w a : ℝ) : ℂ) * gradX u x w b +
        (unitCoord w b : ℂ) * gradX (fun y z => gradV u y z a) x w b := by
    intro b
    rw [fderiv_ofReal_mul (hdiff_c b) (hdiff_g b), fderiv_unitCoord_eVec hw a b]
    congr 2
    exact gradV_gradX_eq_gradX_gradV hu a b
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpart2 : ∑ b : Fin d, (unitCoord w b : ℂ) * gradX (fun y z => gradV u y z a) x w b =
      geodesicX_vec (gradV u) x w a := rfl
  rw [hpart2]
  congr 1
  have hpart1 : ∑ b : Fin d,
      ((‖w‖⁻¹ * (if b = a then 1 else 0) - ‖w‖⁻¹ ^ 3 * w b * w a : ℝ) : ℂ) * gradX u x w b =
      ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a - (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w := by
    have hsplit : ∀ b : Fin d,
        ((‖w‖⁻¹ * (if b = a then 1 else 0) - ‖w‖⁻¹ ^ 3 * w b * w a : ℝ) : ℂ) * gradX u x w b =
        (if b = a then ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w b else 0) -
        (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * ((unitCoord w b : ℂ) * gradX u x w b) := by
      intro b
      by_cases hba : b = a
      · subst hba
        simp only [ite_true, unitCoord, mul_one, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_pow]
        ring
      · simp only [hba, ite_false, mul_zero, zero_sub, unitCoord, Complex.ofReal_neg,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
        ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    rfl
  exact hpart1

end CalcHelpers

/-- **Lemma 3.1(a), Commutator identity eq. (3.4)**:
    For `ContDiffAt ℝ 2 (Function.uncurry u) (x, v)` and `‖v‖ = 1`:
    `∇^v (X u) (x, v) - X_vec (∇^v u) (x, v) = ∇^⊥ u (x, v)`. -/
theorem flat_commutator_eq34 (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    gradV (geodesicX u) x v - geodesicX_vec (gradV u) x v = gradPerp u x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  funext a
  simp only [Pi.sub_apply]
  rw [gradV_geodesicX_general hv0 hu a, gradPerp_of_norm_eq_one u hv a, hv]
  simp only [inv_one, one_pow, one_mul, Complex.ofReal_one]
  ring

/-- Helper: explicit formula for `divV (gradPerp u) x v` on `S^{d-1}`. -/
lemma divV_gradPerp_formula (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hh : IsHomogZeroV u) (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    divV (gradPerp u) x v =
      (∑ a : Fin d, gradV (fun y w => gradX u y w a) x v a) -
        ((d - 1 : ℕ) : ℂ) * geodesicX u x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hd_pos : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    exact hv0 (Subsingleton.elim v 0)
  have hXu_diff : DifferentiableAt ℝ (fun w => geodesicX u x w) v :=
    differentiableAt_second (geodesicX u)
      ((contDiffAt_geodesicX (n := 1) hv0 hu).differentiableAt one_ne_zero)
  have hterm : ∀ a : Fin d,
      fderiv ℝ (fun w => gradPerp u x w a) v (eVec d a) =
        gradV (fun y w => gradX u y w a) x v a -
          ((v a : ℂ) * gradV (geodesicX u) x v a +
            ((1 - (v a) ^ 2 : ℝ) : ℂ) * geodesicX u x v) := by
    intro a
    have hg_diff : DifferentiableAt ℝ (fun w => gradX u x w a) v :=
      differentiableAt_second (fun y w => gradX u y w a)
        ((contDiffAt_gradX (n := 1) hu a).differentiableAt one_ne_zero)
    have hc_diff : DifferentiableAt ℝ (fun w => unitCoord w a) v :=
      (hasFDerivAt_unitCoord hv0 a).differentiableAt
    have hprod_diff : DifferentiableAt ℝ (fun w => (unitCoord w a : ℂ) * geodesicX u x w) v :=
      (Complex.ofRealCLM.differentiableAt.comp v hc_diff).mul hXu_diff
    have hfun_eq : (fun w => gradPerp u x w a) =
        (fun w => gradX u x w a - (unitCoord w a : ℂ) * geodesicX u x w) := by
      funext w; simp [gradPerp, mul_comm]
    rw [hfun_eq]
    have hsub_fd : HasFDerivAt (fun w => gradX u x w a - (unitCoord w a : ℂ) * geodesicX u x w)
        (fderiv ℝ (fun w => gradX u x w a) v -
          fderiv ℝ (fun w => (unitCoord w a : ℂ) * geodesicX u x w) v) v :=
      hg_diff.hasFDerivAt.sub hprod_diff.hasFDerivAt
    have hsub : fderiv ℝ (fun w => gradX u x w a - (unitCoord w a : ℂ) * geodesicX u x w) v (eVec d a) =
        fderiv ℝ (fun w => gradX u x w a) v (eVec d a) -
          fderiv ℝ (fun w => (unitCoord w a : ℂ) * geodesicX u x w) v (eVec d a) := by
      rw [hsub_fd.fderiv]; rfl
    rw [hsub, fderiv_ofReal_mul hc_diff hXu_diff, fderiv_unitCoord_eVec_unit hv a a,
      unitCoord_of_norm_eq_one hv a]
    simp only [ite_true]
    unfold gradV
    push_cast
    ring
  unfold divV
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hXu_tang : ∑ a : Fin d, (v a : ℂ) * gradV (geodesicX u) x v a = 0 :=
    gradV_tangential (isHomogZeroV_geodesicX hh) hv0 hXu_diff
  have hsum_coeff : ∑ a : Fin d, ((1 - (v a) ^ 2 : ℝ) : ℂ) * geodesicX u x v =
      ((d - 1 : ℕ) : ℂ) * geodesicX u x v := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_coord_sq_eq_norm_sq, hv, one_pow, Nat.cast_sub hd_pos,
      Nat.cast_one]
    push_cast
    rfl
  rw [hXu_tang, zero_add, hsum_coeff]

/-- Helper: explicit formula for `lapV (geodesicX u) x v` on `S^{d-1}` (used for both (3.5) and (3.6)). -/
lemma lapV_geodesicX_formula (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hh : IsHomogZeroV u) (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    lapV (geodesicX u) x v =
      2 * (∑ a : Fin d, gradV (fun y w => gradX u y w a) x v a) -
        ((d - 1 : ℕ) : ℂ) * geodesicX u x v + geodesicX (lapV u) x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hd_pos : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    exact hv0 (Subsingleton.elim v 0)
  have hu2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v) := hu.of_le (by norm_num)
  have hXu_diff : DifferentiableAt ℝ (fun w => geodesicX u x w) v :=
    differentiableAt_second (geodesicX u)
      ((contDiffAt_geodesicX (n := 1) hv0 hu2).differentiableAt one_ne_zero)
  -- Local equality of `gradV (geodesicX u) x · a` around `v`
  have hev_a : ∀ a : Fin d,
      (fun w => gradV (geodesicX u) x w a) =ᶠ[𝓝 v]
        (fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a -
          (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w +
          geodesicX_vec (gradV u) x w a) := by
    intro a
    have hne : ∀ᶠ w in 𝓝 v, w ≠ 0 := isOpen_ne.mem_nhds hv0
    have hcd : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, w) := by
      have h1 : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) p :=
        hu2.eventually (by simp)
      exact (continuous_const.prodMk continuous_id).continuousAt.eventually h1
    filter_upwards [hne, hcd] with w hw hwu
    exact gradV_geodesicX_general hw hwu a
  -- Differentiate each of the 3 pieces in direction `eVec d a` at `v`
  have hterm : ∀ a : Fin d,
      fderiv ℝ (fun w => gradV (geodesicX u) x w a) v (eVec d a) =
        (-(v a : ℂ) * gradX u x v a + gradV (fun y w => gradX u y w a) x v a) -
        (((1 - 2 * (v a) ^ 2 : ℝ) : ℂ) * geodesicX u x v + (v a : ℂ) * gradV (geodesicX u) x v a) +
        (gradV (fun y w => gradX u y w a) x v a -
          (v a : ℂ) * (∑ b : Fin d, (v b : ℂ) * gradV (fun y w => gradX u y w b) x v a) +
          ∑ b : Fin d, (v b : ℂ) * gradX (fun y w => gradV (fun y' z => gradV u y' z a) y w a) x v b) := by
    intro a
    rw [(hev_a a).fderiv_eq]
    have hinv_d : DifferentiableAt ℝ (fun w : EuclideanVec d => ‖w‖⁻¹) v :=
      (hasFDerivAt_inv_norm hv0).differentiableAt
    have hg_d : DifferentiableAt ℝ (fun w => gradX u x w a) v :=
      differentiableAt_second (fun y w => gradX u y w a)
        ((contDiffAt_gradX (n := 1) hu2 a).differentiableAt one_ne_zero)
    have hsqc_d : DifferentiableAt ℝ (fun w : EuclideanVec d => (‖w‖ ^ 2)⁻¹ * w a) v :=
      ((hasFDerivAt_inv_norm_sq hv0).mul (hasFDerivAt_coord a v)).differentiableAt
    have hp1_d : DifferentiableAt ℝ (fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a) v :=
      (Complex.ofRealCLM.differentiableAt.comp v hinv_d).mul hg_d
    have hp2_d : DifferentiableAt ℝ (fun w => (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w) v :=
      (Complex.ofRealCLM.differentiableAt.comp v hsqc_d).mul hXu_diff
    have hgv_cd2 : ContDiffAt ℝ (2 : WithTop ℕ∞)
        (Function.uncurry (fun y w => gradV u y w a)) (x, v) :=
      contDiffAt_gradV (n := 2) hu a
    have hp3_d : DifferentiableAt ℝ (fun w => geodesicX_vec (gradV u) x w a) v :=
      differentiableAt_second (fun y w => geodesicX_vec (gradV u) y w a)
        ((contDiffAt_geodesicX (n := 1) hv0 hgv_cd2).differentiableAt one_ne_zero)
    have hsplit_fd := (hp1_d.hasFDerivAt.sub hp2_d.hasFDerivAt).add hp3_d.hasFDerivAt
    have hsplit : fderiv ℝ (fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a -
        (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w + geodesicX_vec (gradV u) x w a) v (eVec d a) =
        fderiv ℝ (fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a) v (eVec d a) -
        fderiv ℝ (fun w => (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w) v (eVec d a) +
        fderiv ℝ (fun w => geodesicX_vec (gradV u) x w a) v (eVec d a) := by
      have hf : fderiv ℝ (fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a -
          (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w + geodesicX_vec (gradV u) x w a) v = _ :=
        hsplit_fd.fderiv
      rw [hf]
      rfl
    rw [hsplit]
    -- Term 1
    have hp1 : fderiv ℝ (fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * gradX u x w a) v (eVec d a) =
        -(v a : ℂ) * gradX u x v a + gradV (fun y w => gradX u y w a) x v a := by
      rw [fderiv_ofReal_mul hinv_d hg_d, fderiv_inv_norm_eVec_unit hv a, hv]
      simp [gradV]
    -- Term 2
    have hp2 : fderiv ℝ (fun w => (((‖w‖ ^ 2)⁻¹ * w a : ℝ) : ℂ) * geodesicX u x w) v (eVec d a) =
        ((1 - 2 * (v a) ^ 2 : ℝ) : ℂ) * geodesicX u x v + (v a : ℂ) * gradV (geodesicX u) x v a := by
      rw [fderiv_ofReal_mul hsqc_d hXu_diff, fderiv_inv_norm_sq_mul_coord_unit hv a, hv]
      simp [gradV]
    -- Term 3
    have hp3 : fderiv ℝ (fun w => geodesicX_vec (gradV u) x w a) v (eVec d a) =
        gradV (fun y w => gradX u y w a) x v a -
          (v a : ℂ) * (∑ b : Fin d, (v b : ℂ) * gradV (fun y w => gradX u y w b) x v a) +
          ∑ b : Fin d, (v b : ℂ) * gradX (fun y w => gradV (fun y' z => gradV u y' z a) y w a) x v b := by
      change gradV (geodesicX (fun y w => gradV u y w a)) x v a = _
      rw [gradV_geodesicX_general hv0 hgv_cd2 a, hv]
      simp only [inv_one, one_pow, one_mul, Complex.ofReal_one]
      rw [geodesicX_of_norm_eq_one _ hv, geodesicX_vec, geodesicX_of_norm_eq_one _ hv]
      have hcomm1 : gradX (fun y w => gradV u y w a) x v a = gradV (fun y w => gradX u y w a) x v a :=
        (gradV_gradX_eq_gradX_gradV hu2 a a).symm
      have hcomm2 : ∀ b : Fin d, gradX (fun y w => gradV u y w a) x v b =
          gradV (fun y w => gradX u y w b) x v a := fun b =>
        (gradV_gradX_eq_gradX_gradV hu2 a b).symm
      rw [hcomm1]
      simp_rw [hcomm2]
    rw [hp1, hp2, hp3]
  -- Now sum over a : Fin d
  have hsum1 : ∑ a : Fin d, (-(v a : ℂ) * gradX u x v a) = -geodesicX u x v := by
    rw [geodesicX_of_norm_eq_one u hv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsum2 : ∑ a : Fin d, ((1 - 2 * (v a) ^ 2 : ℝ) : ℂ) * geodesicX u x v =
      (((d : ℝ) - 2 : ℝ) : ℂ) * geodesicX u x v := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, sum_coord_sq_eq_norm_sq, hv, one_pow, mul_one]
  have hsum3 : ∑ a : Fin d, (v a : ℂ) * gradV (geodesicX u) x v a = 0 :=
    gradV_tangential (isHomogZeroV_geodesicX hh) hv0 hXu_diff
  have hsum4 : ∑ a : Fin d, (v a : ℂ) *
      (∑ b : Fin d, (v b : ℂ) * gradV (fun y w => gradX u y w b) x v a) = 0 := by
    have hswap : ∑ a : Fin d, (v a : ℂ) *
        (∑ b : Fin d, (v b : ℂ) * gradV (fun y w => gradX u y w b) x v a) =
        ∑ b : Fin d, (v b : ℂ) *
          (∑ a : Fin d, (v a : ℂ) * gradV (fun y w => gradX u y w b) x v a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hdb : DifferentiableAt ℝ (fun w => gradX u x w b) v :=
      differentiableAt_second (fun y w => gradX u y w b)
        ((contDiffAt_gradX (n := 1) hu2 b).differentiableAt one_ne_zero)
    rw [gradV_tangential (isHomogZeroV_gradX hh b) hv0 hdb, mul_zero]
  have hsum5 : ∑ a : Fin d, ∑ b : Fin d,
      (v b : ℂ) * gradX (fun y w => gradV (fun y' z => gradV u y' z a) y w a) x v b =
      geodesicX (lapV u) x v := by
    rw [Finset.sum_comm, geodesicX_of_norm_eq_one _ hv]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hdiff_vv : ∀ a ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y => gradV (fun y' z => gradV u y' z a) y v a) x := fun a _ =>
      differentiableAt_first (fun y w => gradV (fun y' z => gradV u y' z a) y w a)
        ((contDiffAt_gradV (n := 1) (contDiffAt_gradV (n := 2) hu a) a).differentiableAt one_ne_zero)
    have hsum_dx : gradX (lapV u) x v b =
        ∑ a : Fin d, gradX (fun y w => gradV (fun y' z => gradV u y' z a) y w a) x v b := by
      change fderiv ℝ (fun y => ∑ a : Fin d, gradV (fun y' z => gradV u y' z a) y v a) x (eVec d b) =
        ∑ a : Fin d, fderiv ℝ (fun y => gradV (fun y' z => gradV u y' z a) y v a) x (eVec d b)
      have h1 := fderiv_fun_sum hdiff_vv
      have h2 := congrArg (fun L => L (eVec d b)) h1
      simpa [clm_sum_apply] using h2
    exact hsum_dx.symm
  have hcast : ((d - 1 : ℕ) : ℂ) = (1 : ℂ) + (((d : ℝ) - 2 : ℝ) : ℂ) := by
    rw [Nat.cast_sub hd_pos, Nat.cast_one]
    push_cast
    ring
  conv_lhs => unfold lapV divV
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum1, hsum2, hsum3, hsum4, hsum5, hcast]
  ring

/-- **Lemma 3.1(a), Divergence identity eq. (3.5)**:
    For degree-0 homogeneous `u` with `ContDiffAt ℝ 3 (Function.uncurry u) (x, v)` and `‖v‖ = 1`:
    `div_v (∇^⊥ u) = (1/2) (Δ_v (X u) - X (Δ_v u) - (d - 1) X u)`. -/
theorem flat_divV_gradPerp_eq35 (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hh : IsHomogZeroV u) (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    divV (gradPerp u) x v =
      (1 / 2 : ℂ) * (lapV (geodesicX u) x v - geodesicX (lapV u) x v -
        ((d - 1 : ℕ) : ℂ) * geodesicX u x v) := by
  have hu2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v) := hu.of_le (by norm_num)
  rw [divV_gradPerp_formula u hh hv hu2, lapV_geodesicX_formula u hh hv hu]
  ring

/-- **Lemma 3.1(a), Flat Pestov operator identity eq. (3.6)**:
    For degree-0 homogeneous `u` with `ContDiffAt ℝ 4 (Function.uncurry u) (x, v)` and `‖v‖ = 1`:
    `X (Δ_v (X u)) - div_v (X_vec (X_vec (∇^v u))) = -(d - 1) X (X u)`. -/
theorem flat_pestov_operator_eq36 (u : EuclideanVec d → EuclideanVec d → ℂ)
    {x v : EuclideanVec d} (hh : IsHomogZeroV u) (hv : ‖v‖ = 1)
    (hu : ContDiffAt ℝ (4 : WithTop ℕ∞) (Function.uncurry u) (x, v)) :
    geodesicX (lapV (geodesicX u)) x v -
      divV (geodesicX_vec (geodesicX_vec (gradV u))) x v =
      -((d - 1 : ℕ) : ℂ) * geodesicX (geodesicX u) x v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hu3 : ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) (x, v) := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) (x, v) := hu.of_le (by norm_num)
  -- Step 1: Differentiate `lapV_geodesicX_formula` in `x` (holding `v` fixed with `‖v‖ = 1`)
  have hev_x : (fun y => lapV (geodesicX u) y v) =ᶠ[𝓝 x]
      (fun y => 2 * (∑ a : Fin d, gradV (fun y' w => gradX u y' w a) y v a) -
        ((d - 1 : ℕ) : ℂ) * geodesicX u y v + geodesicX (lapV u) y v) := by
    have h1 : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) p :=
      hu3.eventually (by simp)
    have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) (y, v) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually h1
    filter_upwards [h2] with y hy
    exact lapV_geodesicX_formula u hh hv hy
  have hgv_gx_cd2 : ∀ a : Fin d, ContDiffAt ℝ (2 : WithTop ℕ∞)
      (Function.uncurry (fun y w => gradV (fun y' z => gradX u y' z a) y w a)) (x, v) :=
    fun a => contDiffAt_gradV (n := 2) (contDiffAt_gradX (n := 3) hu a) a
  have hX_lapX : geodesicX (lapV (geodesicX u)) x v =
      2 * (∑ a : Fin d, geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v) -
        ((d - 1 : ℕ) : ℂ) * geodesicX (geodesicX u) x v + geodesicX (geodesicX (lapV u)) x v := by
    rw [geodesicX_of_norm_eq_one _ hv]
    have hgrad_eq : ∀ b : Fin d,
        gradX (lapV (geodesicX u)) x v b =
          2 * (∑ a : Fin d, gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b) -
          ((d - 1 : ℕ) : ℂ) * gradX (geodesicX u) x v b +
          gradX (geodesicX (lapV u)) x v b := by
      intro b
      change fderiv ℝ (fun y => lapV (geodesicX u) y v) x (eVec d b) = _
      rw [hev_x.fderiv_eq]
      have hd1_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ (fun y => gradV (fun y' w => gradX u y' w a) y v a) x := fun a _ =>
        differentiableAt_first (fun y w => gradV (fun y' z => gradX u y' z a) y w a)
          ((hgv_gx_cd2 a).differentiableAt two_ne_zero)
      have hd1 : DifferentiableAt ℝ (fun y => ∑ a : Fin d, gradV (fun y' w => gradX u y' w a) y v a) x :=
        DifferentiableAt.fun_sum hd1_a
      have hd1s : DifferentiableAt ℝ (fun y => (2 : ℂ) * ∑ a : Fin d, gradV (fun y' w => gradX u y' w a) y v a) x :=
        (differentiableAt_const (2 : ℂ)).mul hd1
      have hd2 : DifferentiableAt ℝ (fun y => geodesicX u y v) x :=
        differentiableAt_first (geodesicX u)
          ((contDiffAt_geodesicX (n := 2) hv0 hu3).differentiableAt two_ne_zero)
      have hd2s : DifferentiableAt ℝ (fun y => ((d - 1 : ℕ) : ℂ) * geodesicX u y v) x :=
        (differentiableAt_const _).mul hd2
      have hd3 : DifferentiableAt ℝ (fun y => geodesicX (lapV u) y v) x :=
        differentiableAt_first (geodesicX (lapV u))
          ((contDiffAt_geodesicX (n := 1) hv0 (contDiffAt_lapV (n := 2) hu)).differentiableAt one_ne_zero)
      have hfd := (hd1s.hasFDerivAt.sub hd2s.hasFDerivAt).add hd3.hasFDerivAt
      have hf : fderiv ℝ (fun y => (2 : ℂ) * (∑ a : Fin d, gradV (fun y' w => gradX u y' w a) y v a) -
          ((d - 1 : ℕ) : ℂ) * geodesicX u y v + geodesicX (lapV u) y v) x = _ := hfd.fderiv
      rw [hf]
      simp only [clm_add_apply, clm_sub_apply, fderiv_const_mul hd1, fderiv_const_mul hd2,
        clm_smulC_apply]
      have hsum_d := fderiv_fun_sum hd1_a
      have hsum_de := congrArg (fun L => L (eVec d b)) hsum_d
      simp only [clm_sum_apply] at hsum_de
      rw [hsum_de]
      rfl
    simp_rw [hgrad_eq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hp1 : ∑ b : Fin d, (v b : ℂ) *
        (2 * ∑ a : Fin d, gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b) =
        2 * ∑ a : Fin d, geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v := by
      calc
        ∑ b : Fin d, (v b : ℂ) *
            (2 * ∑ a : Fin d, gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b)
          = ∑ b : Fin d, 2 * ∑ a : Fin d,
              (v b : ℂ) * gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← mul_assoc, mul_comm (v b : ℂ) 2, mul_assoc, Finset.mul_sum]
        _ = 2 * ∑ b : Fin d, ∑ a : Fin d,
              (v b : ℂ) * gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b := by
              rw [← Finset.mul_sum]
        _ = 2 * ∑ a : Fin d, geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => (geodesicX_of_norm_eq_one _ hv).symm
    have hp2 : ∑ b : Fin d, (v b : ℂ) * (((d - 1 : ℕ) : ℂ) * gradX (geodesicX u) x v b) =
        ((d - 1 : ℕ) : ℂ) * geodesicX (geodesicX u) x v := by
      rw [geodesicX_of_norm_eq_one _ hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hp3 : ∑ b : Fin d, (v b : ℂ) * gradX (geodesicX (lapV u)) x v b =
        geodesicX (geodesicX (lapV u)) x v :=
      (geodesicX_of_norm_eq_one _ hv).symm
    rw [hp1, hp2, hp3]
  -- Step 2: Compute `divV (geodesicX_vec (geodesicX_vec (gradV u))) x v`
  have hdiv_XX : divV (geodesicX_vec (geodesicX_vec (gradV u))) x v =
      2 * (∑ a : Fin d, geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v) +
        geodesicX (geodesicX (lapV u)) x v := by
    have hgv_cd3 : ∀ a : Fin d, ContDiffAt ℝ (3 : WithTop ℕ∞)
        (Function.uncurry (fun y w => gradV u y w a)) (x, v) :=
      fun a => contDiffAt_gradV (n := 3) hu a
    have hXgv_cd2 : ∀ a : Fin d, ContDiffAt ℝ (2 : WithTop ℕ∞)
        (Function.uncurry (fun y w => geodesicX_vec (gradV u) y w a)) (x, v) :=
      fun a => contDiffAt_geodesicX (n := 2) hv0 (hgv_cd3 a)
    -- Apply `gradV_geodesicX_general` to `geodesicX_vec (gradV u) · · a`
    have hterm_a : ∀ a : Fin d,
        fderiv ℝ (fun w => geodesicX_vec (geodesicX_vec (gradV u)) x w a) v (eVec d a) =
          gradX (fun y w => geodesicX_vec (gradV u) y w a) x v a -
          (v a : ℂ) * geodesicX (fun y w => geodesicX_vec (gradV u) y w a) x v +
          geodesicX (fun y w => gradV (fun y' z => geodesicX_vec (gradV u) y' z a) y w a) x v := by
      intro a
      change gradV (geodesicX (fun y w => geodesicX_vec (gradV u) y w a)) x v a = _
      rw [gradV_geodesicX_general hv0 (hXgv_cd2 a) a, hv]
      simp only [inv_one, one_pow, one_mul, Complex.ofReal_one]
      rfl
    have hgradX_X : ∀ (f : EuclideanVec d → EuclideanVec d → ℂ),
        ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry f) (x, v) →
        ∀ c : Fin d, gradX (geodesicX f) x v c =
          ∑ b : Fin d, (v b : ℂ) * gradX (fun y w => gradX f y w b) x v c := by
      intro f hf c
      change fderiv ℝ (fun y => ∑ b : Fin d, (unitCoord v b : ℂ) * gradX f y v b) x (eVec d c) = _
      have hdiff_b : ∀ b ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ (fun y => (unitCoord v b : ℂ) * gradX f y v b) x := fun b _ =>
        (differentiableAt_const _).mul
          (differentiableAt_first (fun y w => gradX f y w b)
            ((contDiffAt_gradX (n := 1) hf b).differentiableAt one_ne_zero))
      have h1 := fderiv_fun_sum hdiff_b
      have h2 := congrArg (fun L => L (eVec d c)) h1
      simp only [clm_sum_apply] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hd_b : DifferentiableAt ℝ (fun y => gradX f y v b) x :=
        differentiableAt_first (fun y w => gradX f y w b)
          ((contDiffAt_gradX (n := 1) hf b).differentiableAt one_ne_zero)
      rw [fderiv_const_mul hd_b, clm_smulC_apply, unitCoord_of_norm_eq_one hv b]
      rfl
    have hcomm_xxv : ∀ a b c : Fin d,
        gradX (fun y w => gradX (fun y' z => gradV u y' z a) y w b) x v c =
          gradV (fun y w => gradX (fun y' z => gradX u y' z b) y w c) x v a := by
      intro a b c
      have hgx_b_cd2 : ContDiffAt ℝ (2 : WithTop ℕ∞)
          (Function.uncurry (fun y w => gradX u y w b)) (x, v) :=
        contDiffAt_gradX (n := 2) hu3 b
      have h1 : (fun y => gradX (fun y' z => gradV u y' z a) y v b) =ᶠ[𝓝 x]
          (fun y => gradV (fun y' z => gradX u y' z b) y v a) := by
        have hev : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) p :=
          hu2.eventually (by simp)
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hev] with y hy
        dsimp only [id_eq] at hy
        exact (gradV_gradX_eq_gradX_gradV hy a b).symm
      have hdx_eq : gradX (fun y w => gradX (fun y' z => gradV u y' z a) y w b) x v c =
          gradX (fun y w => gradV (fun y' z => gradX u y' z b) y w a) x v c := by
        change fderiv ℝ (fun y => gradX (fun y' z => gradV u y' z a) y v b) x (eVec d c) =
          fderiv ℝ (fun y => gradV (fun y' z => gradX u y' z b) y v a) x (eVec d c)
        rw [h1.fderiv_eq]
      rw [hdx_eq, ← gradV_gradX_eq_gradX_gradV hgx_b_cd2 a c]
    have hcomm_xvx : ∀ a b : Fin d,
        gradX (fun y w => gradX (fun y' z => gradV u y' z a) y w b) x v a =
          gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b := by
      intro a b
      have hgv_cd2 := contDiffAt_gradV (n := 2) hu3 a
      have hev_gx : Function.uncurry (fun y w => gradX (fun y' z => gradV u y' z a) y w b) =ᶠ[𝓝 (x, v)]
          dirDeriv (Function.uncurry (fun y' z => gradV u y' z a)) (Dx d b) :=
        gradX_eventuallyEq_dirDeriv (hgv_cd2.of_le (by norm_num)) b
      have hlhs : gradX (fun y w => gradX (fun y' z => gradV u y' z a) y w b) x v a =
          dirDeriv (dirDeriv (Function.uncurry (fun y' z => gradV u y' z a)) (Dx d b)) (Dx d a) (x, v) := by
        rw [gradX_eq_dirDeriv ((contDiffAt_gradX (n := 1) hgv_cd2 b).differentiableAt one_ne_zero) a]
        unfold dirDeriv
        rw [hev_gx.fderiv_eq]
        rfl
      rw [hlhs, dirDeriv_comm hgv_cd2]
      have hev_gxa : Function.uncurry (fun y w => gradX (fun y' z => gradV u y' z a) y w a) =ᶠ[𝓝 (x, v)]
          dirDeriv (Function.uncurry (fun y' z => gradV u y' z a)) (Dx d a) :=
        gradX_eventuallyEq_dirDeriv (hgv_cd2.of_le (by norm_num)) a
      have hrhs1 : dirDeriv (dirDeriv (Function.uncurry (fun y' z => gradV u y' z a)) (Dx d a)) (Dx d b) (x, v) =
          gradX (fun y w => gradX (fun y' z => gradV u y' z a) y w a) x v b := by
        rw [gradX_eq_dirDeriv ((contDiffAt_gradX (n := 1) hgv_cd2 a).differentiableAt one_ne_zero) b]
        unfold dirDeriv
        rw [hev_gxa.fderiv_eq]
        rfl
      rw [hrhs1]
      have h1a : (fun y => gradX (fun y' z => gradV u y' z a) y v a) =ᶠ[𝓝 x]
          (fun y => gradV (fun y' z => gradX u y' z a) y v a) := by
        have hev : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (2 : WithTop ℕ∞) (Function.uncurry u) p :=
          hu2.eventually (by simp)
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hev] with y hy
        dsimp only [id_eq] at hy
        exact (gradV_gradX_eq_gradX_gradV hy a a).symm
      change fderiv ℝ (fun y => gradX (fun y' z => gradV u y' z a) y v a) x (eVec d b) =
        fderiv ℝ (fun y => gradV (fun y' z => gradX u y' z a) y v a) x (eVec d b)
      rw [h1a.fderiv_eq]
    -- Term 1 summed over a:
    have hS1 : ∑ a : Fin d, gradX (fun y w => geodesicX_vec (gradV u) y w a) x v a =
        ∑ a : Fin d, geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [geodesicX_of_norm_eq_one _ hv]
      change gradX (geodesicX (fun y w => gradV u y w a)) x v a = _
      rw [hgradX_X _ ((hgv_cd3 a).of_le (by norm_num)) a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcomm_xvx a b]
    -- Term 2 summed over a = 0 by Euler homogeneity of `gradX (gradX u · · b) · · c`
    have hS2 : ∑ a : Fin d, (v a : ℂ) *
        geodesicX (fun y w => geodesicX_vec (gradV u) y w a) x v = 0 := by
      have hexp : ∀ a : Fin d,
          geodesicX (fun y w => geodesicX_vec (gradV u) y w a) x v =
            ∑ c : Fin d, (v c : ℂ) * ∑ b : Fin d, (v b : ℂ) *
              gradV (fun y w => gradX (fun y' z => gradX u y' z b) y w c) x v a := by
        intro a
        rw [geodesicX_of_norm_eq_one _ hv]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        change gradX (geodesicX (fun y w => gradV u y w a)) x v c = _
        rw [hgradX_X _ ((hgv_cd3 a).of_le (by norm_num)) c]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hcomm_xxv a b c]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hinner : ∑ a : Fin d, ∑ b : Fin d, (v a : ℂ) * ((v c : ℂ) * ((v b : ℂ) *
          gradV (fun y w => gradX (fun y' z => gradX u y' z b) y w c) x v a)) =
          (v c : ℂ) * ∑ b : Fin d, (v b : ℂ) * ∑ a : Fin d, (v a : ℂ) *
            gradV (fun y w => gradX (fun y' z => gradX u y' z b) y w c) x v a := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hinner]
      have hzero : ∀ b ∈ (Finset.univ : Finset (Fin d)),
          (v b : ℂ) * ∑ a : Fin d, (v a : ℂ) *
            gradV (fun y w => gradX (fun y' z => gradX u y' z b) y w c) x v a = 0 := by
        intro b _
        have hhom : IsHomogZeroV (fun y w => gradX (fun y' z => gradX u y' z b) y w c) :=
          isHomogZeroV_gradX (isHomogZeroV_gradX hh b) c
        have hdiff : DifferentiableAt ℝ (fun w => gradX (fun y' z => gradX u y' z b) x w c) v :=
          differentiableAt_second (fun y w => gradX (fun y' z => gradX u y' z b) y w c)
            ((contDiffAt_gradX (n := 1) (contDiffAt_gradX (n := 2) hu3 b) c).differentiableAt one_ne_zero)
        rw [gradV_tangential hhom hv0 hdiff, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]
    -- Term 3: expand `gradV (geodesicX_vec (gradV u) · · a) y v a` for `y` near `x`
    have hS3 : ∑ a : Fin d,
        geodesicX (fun y w => gradV (fun y' z => geodesicX_vec (gradV u) y' z a) y w a) x v =
        (∑ a : Fin d, geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v) +
        geodesicX (geodesicX (lapV u)) x v := by
      have hev_p3 : ∀ a : Fin d,
          (fun y => gradV (fun y' z => geodesicX_vec (gradV u) y' z a) y v a) =ᶠ[𝓝 x]
            (fun y => gradV (fun y' z => gradX u y' z a) y v a -
              (v a : ℂ) * geodesicX_vec (gradV u) y v a +
              geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a) y v) := by
        intro a
        have h1 : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) p :=
          hu3.eventually (by simp)
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually h1] with y hy
        dsimp only [id_eq] at hy
        have hgv_y2 : ContDiffAt ℝ (2 : WithTop ℕ∞)
            (Function.uncurry (fun y' z => gradV u y' z a)) (y, v) :=
          contDiffAt_gradV (n := 2) hy a
        change gradV (geodesicX (fun y' z => gradV u y' z a)) y v a = _
        rw [gradV_geodesicX_general hv0 hgv_y2 a, hv]
        simp only [inv_one, one_pow, one_mul, Complex.ofReal_one]
        rw [(gradV_gradX_eq_gradX_gradV (hy.of_le (by norm_num)) a a).symm]
        rfl
      have hterm3 : ∀ a : Fin d,
          geodesicX (fun y w => gradV (fun y' z => geodesicX_vec (gradV u) y' z a) y w a) x v =
            geodesicX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v -
            (v a : ℂ) * geodesicX (fun y w => geodesicX_vec (gradV u) y w a) x v +
            geodesicX (geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a)) x v := by
        intro a
        rw [geodesicX_of_norm_eq_one _ hv, geodesicX_of_norm_eq_one _ hv,
            geodesicX_of_norm_eq_one _ hv, geodesicX_of_norm_eq_one _ hv]
        have hgx3 : ∀ b : Fin d,
            gradX (fun y w => gradV (fun y' z => geodesicX_vec (gradV u) y' z a) y w a) x v b =
              gradX (fun y w => gradV (fun y' z => gradX u y' z a) y w a) x v b -
              (v a : ℂ) * gradX (fun y w => geodesicX_vec (gradV u) y w a) x v b +
              gradX (geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a)) x v b := by
          intro b
          change fderiv ℝ (fun y => gradV (fun y' z => geodesicX_vec (gradV u) y' z a) y v a) x (eVec d b) = _
          rw [(hev_p3 a).fderiv_eq]
          have hd1 : DifferentiableAt ℝ (fun y => gradV (fun y' z => gradX u y' z a) y v a) x :=
            differentiableAt_first (fun y w => gradV (fun y' z => gradX u y' z a) y w a)
              ((hgv_gx_cd2 a).differentiableAt two_ne_zero)
          have hd2 : DifferentiableAt ℝ (fun y => geodesicX_vec (gradV u) y v a) x :=
            differentiableAt_first (fun y w => geodesicX_vec (gradV u) y w a)
              ((hXgv_cd2 a).differentiableAt two_ne_zero)
          have hd2s : DifferentiableAt ℝ (fun y => (v a : ℂ) * geodesicX_vec (gradV u) y v a) x :=
            (differentiableAt_const _).mul hd2
          have hvv_cd2 : ContDiffAt ℝ (2 : WithTop ℕ∞)
              (Function.uncurry (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a)) (x, v) :=
            contDiffAt_gradV (n := 2) (hgv_cd3 a) a
          have hd3 : DifferentiableAt ℝ (fun y => geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a) y v) x :=
            differentiableAt_first (geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a))
              ((contDiffAt_geodesicX (n := 1) hv0 hvv_cd2).differentiableAt one_ne_zero)
          have hfd := (hd1.hasFDerivAt.sub hd2s.hasFDerivAt).add hd3.hasFDerivAt
          have hf : fderiv ℝ (fun y => gradV (fun y' z => gradX u y' z a) y v a -
              (v a : ℂ) * geodesicX_vec (gradV u) y v a +
              geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a) y v) x = _ :=
            hfd.fderiv
          rw [hf]
          simp only [clm_add_apply, clm_sub_apply, fderiv_const_mul hd2, clm_smulC_apply]
          rfl
        simp_rw [hgx3, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hterm3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hS2, sub_zero]
      congr 1
      have hXX_sum : ∑ a : Fin d,
          geodesicX (geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a)) x v =
          geodesicX (geodesicX (lapV u)) x v := by
        have hvv_cd2 : ∀ a : Fin d, ContDiffAt ℝ (2 : WithTop ℕ∞)
            (Function.uncurry (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a)) (x, v) :=
          fun a => contDiffAt_gradV (n := 2) (hgv_cd3 a) a
        have hX_eq_sum : (fun y => geodesicX (lapV u) y v) =ᶠ[𝓝 x]
            (fun y => ∑ a : Fin d, geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a) y v) := by
          have h1 : ∀ᶠ p in 𝓝 (x, v), ContDiffAt ℝ (3 : WithTop ℕ∞) (Function.uncurry u) p :=
            hu3.eventually (by simp)
          filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually h1] with y hy
          dsimp only [id_eq] at hy
          rw [geodesicX_of_norm_eq_one _ hv]
          simp_rw [geodesicX_of_norm_eq_one _ hv]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          have hdiff_a : ∀ a ∈ (Finset.univ : Finset (Fin d)),
              DifferentiableAt ℝ (fun y' => gradV (fun y'' w => gradV u y'' w a) y' v a) y := fun a _ =>
            differentiableAt_first (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a)
              ((contDiffAt_gradV (n := 1) (contDiffAt_gradV (n := 2) hy a) a).differentiableAt one_ne_zero)
          change fderiv ℝ (fun y' => ∑ a : Fin d, gradV (fun y'' w => gradV u y'' w a) y' v a) y (eVec d b) =
            ∑ a : Fin d, fderiv ℝ (fun y' => gradV (fun y'' w => gradV u y'' w a) y' v a) y (eVec d b)
          have h1s := fderiv_fun_sum hdiff_a
          have h2s := congrArg (fun L => L (eVec d b)) h1s
          simpa [clm_sum_apply] using h2s
        rw [geodesicX_of_norm_eq_one _ hv]
        simp_rw [geodesicX_of_norm_eq_one _ hv]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        change ∑ a : Fin d, fderiv ℝ (fun y => geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a) y v) x (eVec d b) =
          fderiv ℝ (fun y => geodesicX (lapV u) y v) x (eVec d b)
        rw [hX_eq_sum.fderiv_eq]
        have hdiff_Xa : ∀ a ∈ (Finset.univ : Finset (Fin d)),
            DifferentiableAt ℝ (fun y => geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a) y v) x :=
          fun a _ => differentiableAt_first (geodesicX (fun y' z => gradV (fun y'' w => gradV u y'' w a) y' z a))
            ((contDiffAt_geodesicX (n := 1) hv0 (hvv_cd2 a)).differentiableAt one_ne_zero)
        have h1s := fderiv_fun_sum hdiff_Xa
        have h2s := congrArg (fun L => L (eVec d b)) h1s
        simpa [clm_sum_apply] using h2s.symm
      exact hXX_sum
    unfold divV
    simp_rw [hterm_a, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hS1, hS2, hS3]
    ring
  rw [hX_lapX, hdiv_XX]
  ring

end FlatPointwise

/-! ## Part 2: Integrated Mode Pestov & Explicit Fiberwise Hodge Identities (Lemma 3.1(b)–(d)) -/

section IntegratedModePestov

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Abstract flat Pestov operator system on a scalar Hilbert space `H` and tangential vector-field
    Hilbert space `V`, encoding formal skew-adjointness and the pointwise identities `(3.4)–(3.6)`
    proved in Part 1. -/
structure FlatPestovSystem (d : ℕ) (H V : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  X : H →ₗ[ℂ] H
  X_vec : V →ₗ[ℂ] V
  gradPerp : H →ₗ[ℂ] V
  gradV : H →ₗ[ℂ] V
  divV : V →ₗ[ℂ] H
  lapV : H →ₗ[ℂ] H
  lapV_eq : ∀ u, lapV u = divV (gradV u)
  X_skew : ∀ u w, ip (X u) w = -ip u (X w)
  X_vec_skew : ∀ Z W, ip (X_vec Z) W = -ip Z (X_vec W)
  gradV_adj : ∀ u Z, ip (gradV u) Z = -ip u (divV Z)
  commutator_eq34 : ∀ u, gradV (X u) - X_vec (gradV u) = gradPerp u
  divV_gradPerp_eq35 : ∀ u,
    divV (gradPerp u) =
      (1 / 2 : ℂ) • (lapV (X u) - X (lapV u) - ((d - 1 : ℕ) : ℂ) • X u)
  pestov_op_eq36 : ∀ u,
    X (lapV (X u)) - divV (X_vec (X_vec (gradV u))) =
      -((d - 1 : ℕ) : ℂ) • X (X u)

/-- A degree-`j` spherical-harmonic mode `u_j` in `H` together with its raising/lowering parts
    `X_+ u_j ∈ Ω_{j+1}` and `X_- u_j ∈ Ω_{j-1}` (with `X_- u_0 = 0`). -/
structure HarmonicMode {d : ℕ} (S : FlatPestovSystem d H V) (j : ℕ) where
  u : H
  Xp : H
  Xm : H
  X_split : S.X u = Xp + Xm
  Xm_zero : j = 0 → Xm = 0
  orth : ip Xp Xm = 0
  lap_u : S.lapV u = -(kappa (d : ℝ) (j : ℝ) : ℂ) • u
  lap_Xp : S.lapV Xp = -(kappa (d : ℝ) ((j : ℝ) + 1) : ℂ) • Xp
  lap_Xm : S.lapV Xm = -(kappa (d : ℝ) ((j : ℝ) - 1) : ℂ) • Xm

lemma norm_sq_add_of_ip_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : ip x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 : ip (x + y) (x + y) = ip x x + ip x y + ip y x + ip y y := by
    simp [ip_add_left, ip_add_right]
    ring
  have hyx : ip y x = 0 := by
    rw [← ip_conj_symm, h, star_zero]
  rw [h, hyx, add_zero, add_zero] at h1
  have h2 := congrArg Complex.re h1
  simp only [ip_self_eq_norm_sq, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at h2
  exact h2

lemma norm_sq_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (ip x y).re + ‖y‖ ^ 2 := by
  have h1 : ip (x - y) (x - y) = ip x x - (ip x y + star (ip x y)) + ip y y := by
    rw [ip_conj_symm]
    simp [ip_sub_left, ip_sub_right]
    ring
  have hsum : ip x y + star (ip x y) = ((2 * (ip x y).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [hsum] at h1
  have h2 := congrArg Complex.re h1
  simp only [ip_self_eq_norm_sq, Complex.add_re, Complex.sub_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] at h2
  exact h2

/-- **Lemma 3.1(b), Integrated flat Pestov identity eq. (3.8)**:
    `‖∇^v (X u)‖^2 - ‖X_vec (∇^v u)‖^2 = (d - 1) ‖X u‖^2`. -/
theorem integrated_flat_pestov_eq38 {d : ℕ} (S : FlatPestovSystem d H V) (u : H) :
    ‖S.gradV (S.X u)‖ ^ 2 - ‖S.X_vec (S.gradV u)‖ ^ 2 =
      ((d - 1 : ℕ) : ℝ) * ‖S.X u‖ ^ 2 := by
  have h0 := congrArg (fun w => ip w u) (S.pestov_op_eq36 u)
  simp only [ip_sub_left, ip_smul_left] at h0
  have ht1 : ip (S.X (S.lapV (S.X u))) u = ((‖S.gradV (S.X u)‖ ^ 2 : ℝ) : ℂ) := by
    rw [S.X_skew, S.lapV_eq]
    have hadj : ip (S.divV (S.gradV (S.X u))) (S.X u) = -ip (S.gradV (S.X u)) (S.gradV (S.X u)) := by
      have h := congrArg star (S.gradV_adj (S.X u) (S.gradV (S.X u)))
      simp only [star_neg, ip_conj_symm] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [hadj, neg_neg, ip_self_eq_norm_sq, Complex.ofReal_pow]
  have ht2 : ip (S.divV (S.X_vec (S.X_vec (S.gradV u)))) u =
      ((‖S.X_vec (S.gradV u)‖ ^ 2 : ℝ) : ℂ) := by
    have hadj : ip (S.divV (S.X_vec (S.X_vec (S.gradV u)))) u =
        -ip (S.X_vec (S.X_vec (S.gradV u))) (S.gradV u) := by
      have h := congrArg star (S.gradV_adj u (S.X_vec (S.X_vec (S.gradV u))))
      simp only [star_neg, ip_conj_symm] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [hadj, S.X_vec_skew, neg_neg, ip_self_eq_norm_sq, Complex.ofReal_pow]
  have ht3 : ip (S.X (S.X u)) u = -((‖S.X u‖ ^ 2 : ℝ) : ℂ) := by
    rw [S.X_skew, ip_self_eq_norm_sq, Complex.ofReal_pow]
  rw [ht1, ht2, ht3] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.ofReal_re, mul_neg, neg_mul, neg_neg,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at hre
  exact hre

/-- **Lemma 3.1(a), Mode divergence identity eq. (3.7)**:
    `div_v (∇^⊥ u_j) = -(j + d - 1) X_+ u_j + (j - 1) X_- u_j`. -/
theorem divV_gradPerp_mode_eq37 {d j : ℕ} (hd : 1 ≤ d)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    S.divV (S.gradPerp M.u) =
      ((-((j : ℝ) + d - 1) : ℝ) : ℂ) • M.Xp + ((((j : ℝ) - 1) : ℝ) : ℂ) • M.Xm := by
  have hd_cast : ((d - 1 : ℕ) : ℂ) = (((d : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    push_cast
    rfl
  rw [S.divV_gradPerp_eq35 M.u, M.X_split, map_add, M.lap_Xp, M.lap_Xm, M.lap_u,
      map_smul, M.X_split, hd_cast]
  have hcp := congrArg (fun r : ℝ => (r : ℂ)) (divperp_mode_coeff_plus (d : ℝ) (j : ℝ))
  have hcm := congrArg (fun r : ℝ => (r : ℂ)) (divperp_mode_coeff_minus (d : ℝ) (j : ℝ))
  push_cast at hcp hcm
  have hcollect :
      (1 / 2 : ℂ) • (-(kappa (d : ℝ) ((j : ℝ) + 1) : ℂ) • M.Xp +
          -(kappa (d : ℝ) ((j : ℝ) - 1) : ℂ) • M.Xm -
          -(kappa (d : ℝ) (j : ℝ) : ℂ) • (M.Xp + M.Xm) -
          (((d : ℝ) - 1 : ℝ) : ℂ) • (M.Xp + M.Xm)) =
      ((1 / 2 : ℂ) * (-(kappa (d : ℝ) ((j : ℝ) + 1) : ℂ) + (kappa (d : ℝ) (j : ℝ) : ℂ) -
          ((d : ℂ) - 1))) • M.Xp +
      ((1 / 2 : ℂ) * (-(kappa (d : ℝ) ((j : ℝ) - 1) : ℂ) + (kappa (d : ℝ) (j : ℝ) : ℂ) -
          ((d : ℂ) - 1))) • M.Xm := by
    push_cast
    module
  rw [hcollect, hcp, hcm]
  push_cast
  rfl

/-- **Lemma 3.1(b), Mode Pestov identity `(P1)` eq. (3.9)**:
    `‖∇^⊥ u_j‖^2 = (2j + d - 1) ‖X_+ u_j‖^2 - (2j + d - 3) ‖X_- u_j‖^2`. -/
theorem pestov_mode_P1_eq39 {d j : ℕ} (hd : 1 ≤ d)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    ‖S.gradPerp M.u‖ ^ 2 =
      (2 * (j : ℝ) + d - 1) * ‖M.Xp‖ ^ 2 - (2 * (j : ℝ) + d - 3) * ‖M.Xm‖ ^ 2 := by
  have hXvec : S.X_vec (S.gradV M.u) = S.gradV (S.X M.u) - S.gradPerp M.u := by
    have h := S.commutator_eq34 M.u
    exact eq_sub_of_add_eq (by rw [← h]; abel)
  have hsub := norm_sq_sub_eq (S.gradV (S.X M.u)) (S.gradPerp M.u)
  rw [← hXvec] at hsub
  have hpestov := integrated_flat_pestov_eq38 S M.u
  have hXnorm : ‖S.X M.u‖ ^ 2 = ‖M.Xp‖ ^ 2 + ‖M.Xm‖ ^ 2 := by
    rw [M.X_split]
    exact norm_sq_add_of_ip_zero M.orth
  have hip_cross : (ip (S.gradV (S.X M.u)) (S.gradPerp M.u)).re =
      ((j : ℝ) + d - 1) * ‖M.Xp‖ ^ 2 - ((j : ℝ) - 1) * ‖M.Xm‖ ^ 2 := by
    rw [S.gradV_adj, M.X_split, divV_gradPerp_mode_eq37 hd S M]
    have horth2 : ip M.Xm M.Xp = 0 := by
      rw [← ip_conj_symm, M.orth, star_zero]
    simp only [ip_add_left, ip_add_right, ip_smul_right, M.orth, horth2,
      add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
      ip_self_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_neg, Complex.ofReal_re]
    ring
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hd_cast, hXnorm] at hpestov
  have ⟨hc1, hc2⟩ := pestov_P1_coeffs (d : ℝ) (j : ℝ)
  linarith

/-! ### Explicit Fiberwise Hodge Splitting (Lemma 3.1(c), eqs. (3.10)–(3.13)) -/

/-- Explicit Hodge potential `φ` of eq. (3.10) for `d ≥ 3` and `j ≥ 1`. -/
noncomputable def hodgePhi {d j : ℕ} (S : FlatPestovSystem d H V) (M : HarmonicMode S j) : H :=
  ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) • M.Xp -
    (if 2 ≤ j then ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • M.Xm else 0)

/-- Gradient component `Π_grad = ∇^v φ` of `∇^⊥ u_j` (eq. 3.10). -/
noncomputable def hodgeGrad {d j : ℕ} (S : FlatPestovSystem d H V) (M : HarmonicMode S j) : V :=
  S.gradV (hodgePhi S M)

/-- Divergence-free component `Π_div0 = ∇^⊥ u_j - ∇^v φ` of `∇^⊥ u_j` (eq. 3.10). -/
noncomputable def hodgeDiv0 {d j : ℕ} (S : FlatPestovSystem d H V) (M : HarmonicMode S j) : V :=
  S.gradPerp M.u - hodgeGrad S M

/-- Exact formula `Δ_v φ = div_v (∇^⊥ u_j)` for `d ≥ 3` and `j ≥ 1`. -/
lemma lapV_hodgePhi {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    S.lapV (hodgePhi S M) = S.divV (S.gradPerp M.u) := by
  have hd1 : 1 ≤ d := by omega
  rw [divV_gradPerp_mode_eq37 hd1 S M]
  unfold hodgePhi
  rw [map_sub, map_smul, M.lap_Xp]
  have h1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hkp : ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * -(kappa (d : ℝ) ((j : ℝ) + 1) : ℂ) =
      ((-((j : ℝ) + d - 1) : ℝ) : ℂ) := by
    unfold kappa
    push_cast
    have h1C : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast h1
    field_simp [h1C]
    ring
  rw [smul_smul, hkp]
  by_cases hj2 : 2 ≤ j
  · simp only [hj2, ↓reduceIte, map_smul, M.lap_Xm, smul_smul]
    have hjd_sub : ((j + d - 3 : ℕ) : ℝ) = (j : ℝ) + d - 3 := by
      have h3 : 3 ≤ j + d := by omega
      rw [Nat.cast_sub h3, Nat.cast_add]; norm_num
    have hjd_ne : (j : ℝ) + d - 3 ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      linarith
    have hkm : -(((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * -(kappa (d : ℝ) ((j : ℝ) - 1) : ℂ)) =
        ((((j : ℝ) - 1) : ℝ) : ℂ) := by
      rw [hjd_sub]
      unfold kappa
      have hreal : -(((j : ℝ) + d - 3)⁻¹ * -(((j : ℝ) - 1) * ((j : ℝ) - 1 + d - 2))) =
          (j : ℝ) - 1 := by
        field_simp [hjd_ne]
        ring
      exact_mod_cast hreal
    rw [sub_eq_add_neg, ← neg_smul, hkm]
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [hj2, ↓reduceIte, map_zero, sub_zero, Nat.cast_one, sub_self, Complex.ofReal_zero,
      zero_smul, add_zero]

/-- **Lemma 3.1(c), Divergence-free check**: `div_v Π_div0 = 0` for `d ≥ 3`, `j ≥ 1`. -/
theorem hodgeDiv0_div_zero {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    S.divV (hodgeDiv0 S M) = 0 := by
  unfold hodgeDiv0 hodgeGrad
  rw [map_sub, ← S.lapV_eq, lapV_hodgePhi hd hj S M, sub_self]

/-- **Lemma 3.1(c), Orthogonality of the Hodge splitting**: `ip Π_grad Π_div0 = 0` and
    `⟪Π_grad, Π_div0⟫_ℂ = 0`. -/
theorem hodge_orth {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    ip (hodgeGrad S M) (hodgeDiv0 S M) = 0 ∧
      ⟪hodgeGrad S M, hodgeDiv0 S M⟫_ℂ = 0 := by
  have hip : ip (hodgeGrad S M) (hodgeDiv0 S M) = 0 := by
    unfold hodgeGrad
    rw [S.gradV_adj, hodgeDiv0_div_zero hd hj S M]
    simp [ip]
  have hinner : ⟪hodgeGrad S M, hodgeDiv0 S M⟫_ℂ = 0 := by
    have h := congrArg star hip
    simpa [ip_conj_symm, ip] using h
  exact ⟨hip, hinner⟩

/-- Pythagorean identity for the Hodge splitting: `‖∇^⊥ u_j‖^2 = ‖Π_grad‖^2 + ‖Π_div0‖^2`. -/
theorem hodge_pythag {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    ‖S.gradPerp M.u‖ ^ 2 = ‖hodgeGrad S M‖ ^ 2 + ‖hodgeDiv0 S M‖ ^ 2 := by
  have hsplit : S.gradPerp M.u = hodgeGrad S M + hodgeDiv0 S M := by
    unfold hodgeDiv0; abel
  rw [hsplit]
  exact norm_sq_add_of_ip_zero (hodge_orth hd hj S M).1

/-- **Lemma 3.1(c), Norm of the gradient Hodge component**:
    `‖Π_grad‖^2 = ((j + d - 1)/(j + 1)) ‖X_+ u_j‖^2 + ((j - 1)/(j + d - 3)) ‖X_- u_j‖^2`. -/
theorem hodgeGrad_norm_sq {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    ‖hodgeGrad S M‖ ^ 2 =
      (((j : ℝ) + d - 1) / ((j : ℝ) + 1)) * ‖M.Xp‖ ^ 2 +
        (((j : ℝ) - 1) / ((j : ℝ) + d - 3)) * ‖M.Xm‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hnorm : ((‖hodgeGrad S M‖ ^ 2 : ℝ) : ℂ) =
      -ip (hodgePhi S M) (S.divV (S.gradPerp M.u)) := by
    rw [Complex.ofReal_pow, ← ip_self_eq_norm_sq]
    unfold hodgeGrad
    rw [S.gradV_adj, ← S.lapV_eq, lapV_hodgePhi hd hj S M]
  rw [divV_gradPerp_mode_eq37 hd1 S M] at hnorm
  have horth2 : ip M.Xm M.Xp = 0 := by
    rw [← ip_conj_symm, M.orth, star_zero]
  unfold hodgePhi at hnorm
  by_cases hj2 : 2 ≤ j
  · simp only [hj2, ↓reduceIte, ip_sub_left, ip_add_right, ip_smul_left, ip_smul_right,
      M.orth, horth2, mul_zero, Complex.star_def, Complex.conj_ofReal,
      ip_self_eq_norm_sq] at hnorm
    have hjd_sub : ((j + d - 3 : ℕ) : ℝ) = (j : ℝ) + d - 3 := by
      have h3 : 3 ≤ j + d := by omega
      rw [Nat.cast_sub h3, Nat.cast_add]; norm_num
    have hre := congrArg Complex.re hnorm
    simp only [sub_zero, zero_sub, mul_neg, neg_mul, hjd_sub,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_neg, Complex.ofReal_re] at hre
    rw [hre]
    ring
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [hj2, ↓reduceIte, sub_zero, Nat.cast_one, sub_self, Complex.ofReal_zero,
      zero_smul, add_zero, ip_smul_left, ip_smul_right, Complex.star_def, Complex.conj_ofReal,
      ip_self_eq_norm_sq] at hnorm
    have hre := congrArg Complex.re hnorm
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.ofReal_re] at hre
    rw [hre]
    ring

/-- **Lemma 3.1(c), Mode identity `(P2)` eq. (3.11)** for `d ≥ 3` and `j ≥ 1`. -/
theorem pestov_mode_P2_eq311 {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    ‖hodgeDiv0 S M‖ ^ 2 =
      ((j : ℝ) * (2 * j + d) / ((j : ℝ) + 1)) * ‖M.Xp‖ ^ 2 -
        (((j : ℝ) + d - 2) * (2 * j + d - 4) / ((j : ℝ) + d - 3)) * ‖M.Xm‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hP1 := pestov_mode_P1_eq39 hd1 S M
  have hpyth := hodge_pythag hd hj S M
  have hgrad := hodgeGrad_norm_sq hd hj S M
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hjd : (j : ℝ) + d - 3 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hsubp := pestov_hodge_sub_plus (d : ℝ) (j : ℝ) hj1
  have hsubm := pestov_hodge_sub_minus (d : ℝ) (j : ℝ) hjd
  linear_combination hP1 - hpyth - hgrad + hsubp * ‖M.Xp‖ ^ 2 - hsubm * ‖M.Xm‖ ^ 2

/-- **Lemma 3.1(c), Mode identity `(P3)` eq. (3.12)** for `d ≥ 3` and `j ≥ 1`, obtained by invoking
    `PolyhedralBilliards.PestovCore.pestov_P2_to_P3`. -/
theorem pestov_mode_P3_eq312 {d j : ℕ} (hd : 3 ≤ d) (hj : 1 ≤ j)
    (S : FlatPestovSystem d H V) (M : HarmonicMode S j) :
    (1 - ((d : ℝ) - 4) * ((d : ℝ) - 2) /
          (((j : ℝ) + 1) * ((j : ℝ) + d - 2) * (2 * j + d - 4))) * ‖M.Xp‖ ^ 2 - ‖M.Xm‖ ^ 2 =
      (((j : ℝ) + d - 3) / (((j : ℝ) + d - 2) * (2 * j + d - 4))) * ‖hodgeDiv0 S M‖ ^ 2 :=
  pestov_P2_to_P3 d j hd hj (‖M.Xp‖ ^ 2) (‖M.Xm‖ ^ 2) (‖hodgeDiv0 S M‖ ^ 2)
    (pestov_mode_P2_eq311 hd hj S M)

/-- **Lemma 3.1(c) & Remark 3.2, `d = 3` identity `(P3-d3)` eq. (3.13)** for `j ≥ 1`, obtained by
    invoking `PolyhedralBilliards.PestovCore.pestov_P3_d3`. -/
theorem pestov_mode_P3_d3_eq313 {j : ℕ} (hj : 1 ≤ j)
    (S : FlatPestovSystem 3 H V) (M : HarmonicMode S j) :
    (1 + 1 / (2 * (j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2 - 1)) * ‖M.Xp‖ ^ 2 - ‖M.Xm‖ ^ 2 =
      ((j : ℝ) / (((j : ℝ) + 1) * (2 * j - 1))) * ‖hodgeDiv0 S M‖ ^ 2 := by
  have hP2 := pestov_mode_P2_eq311 (le_refl 3) hj S M
  refine pestov_P3_d3 j hj (‖M.Xp‖ ^ 2) (‖M.Xm‖ ^ 2) (‖hodgeDiv0 S M‖ ^ 2) ?_
  convert hP2 using 1
  push_cast
  ring_nf

/-! ### Dimension `d = 2` Mode Identities `(P2-d2)` (Lemma 3.1(d), eq. (3.14)) -/

/-- Wirtinger derivative norm identity in `d = 2`: if `ip (∂_1 s) (∂_2 s) = ip (∂_2 s) (∂_1 s)`
    (from integration by parts and `[∂_1, ∂_2] = 0`), then
    `‖(1/2)(∂_1 s - i ∂_2 s)‖^2 = ‖(1/2)(∂_1 s + i ∂_2 s)‖^2 = (1/4)(‖∂_1 s‖^2 + ‖∂_2 s‖^2)`. -/
theorem wirtinger_norm_sq {Hx : Type*} [NormedAddCommGroup Hx] [InnerProductSpace ℂ Hx]
    {d1s d2s : Hx} (hsymm : ip d1s d2s = ip d2s d1s) :
    ‖(1 / 2 : ℂ) • (d1s - Complex.I • d2s)‖ ^ 2 = (1 / 4 : ℝ) * (‖d1s‖ ^ 2 + ‖d2s‖ ^ 2) ∧
    ‖(1 / 2 : ℂ) • (d1s + Complex.I • d2s)‖ ^ 2 = (1 / 4 : ℝ) * (‖d1s‖ ^ 2 + ‖d2s‖ ^ 2) := by
  have him : (ip d1s d2s).im = 0 := by
    have hconj : star (ip d1s d2s) = ip d1s d2s := by rw [ip_conj_symm, hsymm]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hI_re : (ip d1s (Complex.I • d2s)).re = 0 := by
    rw [ip_smul_right, Complex.star_def, Complex.conj_I]
    simp [him]
  have hnorm_half : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    norm_num
  have hnorm_I : ‖Complex.I • d2s‖ ^ 2 = ‖d2s‖ ^ 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
  constructor
  · rw [norm_smul, mul_pow, hnorm_half, norm_sq_sub_eq, hI_re, hnorm_I]
    ring
  · have hadd : d1s + Complex.I • d2s = d1s - (-Complex.I) • d2s := by
      rw [neg_smul, sub_neg_eq_add]
    rw [norm_smul, mul_pow, hnorm_half, hadd, norm_sq_sub_eq]
    have hneg_re : (ip d1s ((-Complex.I) • d2s)).re = 0 := by
      rw [neg_smul, ip, inner_neg_left, ← ip, Complex.neg_re, hI_re, neg_zero]
    have hneg_norm : ‖(-Complex.I) • d2s‖ ^ 2 = ‖d2s‖ ^ 2 := by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [hneg_re, hneg_norm]
    ring

/-- **Lemma 3.1(d), Dimension `d = 2` identities `(P2-d2)` eq. (3.14)**:
    For orthogonal Fourier-mode isometric embeddings `e : ℤ → Hx →ₗᵢ[ℂ] H` (`s ↦ s(x) e^{i n θ}`)
    and Wirtinger operators `dhol, dbar : Hx → Hx` satisfying
    `‖dhol s‖^2 = ‖dbar s‖^2 = (1/4) ‖∇_x s‖^2`:
    1. `‖X_+ u_0‖^2 = (1/2) ‖∇_x u_0‖^2` for `u_0 = e 0 c_0`,
    2. `‖X_+ u_j‖^2 = (1/4) ‖∇_x u_j‖^2` for `j ≥ 1` (`u_j = e j a_j + e (-j) b_j`),
    3. `‖X_+ u_j‖^2 = ‖X_- u_j‖^2` for `j ≥ 2`. -/
theorem pestov_d2_mode_identities_eq314 {Hx : Type*}
    [NormedAddCommGroup Hx] [InnerProductSpace ℂ Hx]
    (e : ℤ → Hx →ₗᵢ[ℂ] H)
    (he_orth : ∀ m n : ℤ, m ≠ n → ∀ s t : Hx, ip (e m s) (e n t) = 0)
    (dhol dbar : Hx → Hx) (gradX_norm_sq : Hx → ℝ)
    (hdhol : ∀ s, ‖dhol s‖ ^ 2 = (1 / 4 : ℝ) * gradX_norm_sq s)
    (hdbar : ∀ s, ‖dbar s‖ ^ 2 = (1 / 4 : ℝ) * gradX_norm_sq s) :
    (∀ c0 : Hx,
      ‖e 1 (dhol c0) + e (-1) (dbar c0)‖ ^ 2 = (1 / 2 : ℝ) * gradX_norm_sq c0) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ a b : Hx,
      ‖e ((j : ℤ) + 1) (dhol a) + e (-((j : ℤ) + 1)) (dbar b)‖ ^ 2 =
        (1 / 4 : ℝ) * (gradX_norm_sq a + gradX_norm_sq b)) ∧
    (∀ j : ℕ, 2 ≤ j → ∀ a b : Hx,
      ‖e ((j : ℤ) + 1) (dhol a) + e (-((j : ℤ) + 1)) (dbar b)‖ ^ 2 =
        ‖e ((j : ℤ) - 1) (dbar a) + e (-((j : ℤ) - 1)) (dhol b)‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c0
    rw [norm_sq_add_of_ip_zero (he_orth 1 (-1) (by omega) _ _),
        (e 1).norm_map, (e (-1)).norm_map, hdhol, hdbar]
    ring
  · intro j hj a b
    have hne : ((j : ℤ) + 1) ≠ -((j : ℤ) + 1) := by omega
    rw [norm_sq_add_of_ip_zero (he_orth _ _ hne _ _),
        (e _).norm_map, (e _).norm_map, hdhol, hdbar]
    ring
  · intro j hj a b
    have hne1 : ((j : ℤ) + 1) ≠ -((j : ℤ) + 1) := by omega
    have hne2 : ((j : ℤ) - 1) ≠ -((j : ℤ) - 1) := by omega
    rw [norm_sq_add_of_ip_zero (he_orth _ _ hne1 _ _),
        norm_sq_add_of_ip_zero (he_orth _ _ hne2 _ _),
        (e _).norm_map, (e _).norm_map, (e _).norm_map, (e _).norm_map,
        hdhol, hdbar, hdbar, hdhol]

end IntegratedModePestov

/-! ## Part 3: Bilinear Shift Operator `L_m^{(γ)}` and Infinite-Series `(B1)` (Lemma 3.3(a)–(b)) -/

section BilinearShiftOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Modewise bilinear shift operator `L_m^{(γ)}` of Lemma 3.3:
    `(L_m^{(γ)} u)_{j+1} = γ_j (X_+ u_j - X_- u_{j+2})` for `j ≥ m`, and `0` for `k ≤ m`. -/
noncomputable def shiftOp (m : ℕ) (γ : ℕ → ℝ) (Xp_u Xm_u : ℕ → H) (k : ℕ) : H :=
  if m < k then ((γ (k - 1) : ℝ) : ℂ) • (Xp_u (k - 1) - Xm_u (k + 1)) else 0

@[simp] lemma shiftOp_succ_of_le (m : ℕ) (γ : ℕ → ℝ) (Xp_u Xm_u : ℕ → H) {j : ℕ} (hj : m ≤ j) :
    shiftOp m γ Xp_u Xm_u (j + 1) = ((γ j : ℝ) : ℂ) • (Xp_u j - Xm_u (j + 2)) := by
  have hlt : m < j + 1 := by omega
  simp [shiftOp, hlt]

@[simp] lemma shiftOp_of_le (m : ℕ) (γ : ℕ → ℝ) (Xp_u Xm_u : ℕ → H) {k : ℕ} (hk : k ≤ m) :
    shiftOp m γ Xp_u Xm_u k = 0 := by
  have hnot : ¬ m < k := by omega
  simp [shiftOp, hnot]

omit [InnerProductSpace ℂ H] in
lemma norm_sub_sq_le_two_mul_add (x y : H) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma norm_ip_le_half_sum_sq (x y : H) :
    ‖ip x y‖ ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hcs : ‖ip x y‖ ≤ ‖x‖ * ‖y‖ := by
    unfold ip
    simpa [mul_comm] using norm_inner_le_norm y x
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Lemma 3.3(a), Boundedness of `L_m^{(γ)}`**:
    If `|γ_j| ≤ C_0` for all `j` and `∑' j, (‖X_+ u_j‖^2 + ‖X_- u_j‖^2) < ∞`, then
    `L_m^{(γ)} u` is square-summable and
    `∑' k, ‖(L_m^{(γ)} u)_k‖^2 ≤ 2 C_0^2 ∑' j, (‖X_+ u_j‖^2 + ‖X_- u_j‖^2)`. -/
theorem shiftOp_summable_and_bound (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ)
    (Xp_u Xm_u : ℕ → H)
    (hγ : ∀ j, |γ j| ≤ C₀)
    (hsum : Summable (fun j => ‖Xp_u j‖ ^ 2 + ‖Xm_u j‖ ^ 2)) :
    Summable (fun k => ‖shiftOp m γ Xp_u Xm_u k‖ ^ 2) ∧
      (∑' k, ‖shiftOp m γ Xp_u Xm_u k‖ ^ 2) ≤
        2 * C₀ ^ 2 * ∑' j, (‖Xp_u j‖ ^ 2 + ‖Xm_u j‖ ^ 2) := by
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg (γ 0)) (hγ 0)
  have hsum_p : Summable (fun j => ‖Xp_u j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => by linarith [sq_nonneg ‖Xm_u j‖]) hsum
  have hsum_m : Summable (fun j => ‖Xm_u j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => by linarith [sq_nonneg ‖Xp_u j‖]) hsum
  have hsum_m2 : Summable (fun j => ‖Xm_u (j + 2)‖ ^ 2) :=
    (summable_nat_add_iff 2).mpr hsum_m
  have hmaj_sum : Summable (fun j => 2 * C₀ ^ 2 * (‖Xp_u j‖ ^ 2 + ‖Xm_u (j + 2)‖ ^ 2)) :=
    (hsum_p.add hsum_m2).mul_left (2 * C₀ ^ 2)
  have hpt : ∀ j : ℕ,
      ‖shiftOp m γ Xp_u Xm_u (j + 1)‖ ^ 2 ≤
        2 * C₀ ^ 2 * (‖Xp_u j‖ ^ 2 + ‖Xm_u (j + 2)‖ ^ 2) := by
    intro j
    by_cases hj : m ≤ j
    · rw [shiftOp_succ_of_le m γ Xp_u Xm_u hj, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow]
      have hγsq : |γ j| ^ 2 ≤ C₀ ^ 2 := by nlinarith [abs_nonneg (γ j), hγ j]
      have hsub := norm_sub_sq_le_two_mul_add (Xp_u j) (Xm_u (j + 2))
      nlinarith [sq_nonneg ‖Xp_u j - Xm_u (j + 2)‖, sq_nonneg |γ j|]
    · rw [shiftOp_of_le m γ Xp_u Xm_u (by omega), norm_zero, zero_pow two_ne_zero]
      positivity
  have hsum_succ : Summable (fun j => ‖shiftOp m γ Xp_u Xm_u (j + 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hpt hmaj_sum
  have hsum_all : Summable (fun k => ‖shiftOp m γ Xp_u Xm_u k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_succ
  refine ⟨hsum_all, ?_⟩
  have htsum_eq : ∑' k, ‖shiftOp m γ Xp_u Xm_u k‖ ^ 2 =
      ∑' j, ‖shiftOp m γ Xp_u Xm_u (j + 1)‖ ^ 2 := by
    have hsplit := hsum_all.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, shiftOp_of_le m γ Xp_u Xm_u (Nat.zero_le m),
      norm_zero, zero_pow two_ne_zero, zero_add] at hsplit
    exact hsplit.symm
  have htsum_m2 : ∑' j, ‖Xm_u (j + 2)‖ ^ 2 ≤ ∑' j, ‖Xm_u j‖ ^ 2 := by
    have hsplit := hsum_m.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
    nlinarith [sq_nonneg ‖Xm_u 0‖, sq_nonneg ‖Xm_u 1‖]
  calc
    ∑' k, ‖shiftOp m γ Xp_u Xm_u k‖ ^ 2
      = ∑' j, ‖shiftOp m γ Xp_u Xm_u (j + 1)‖ ^ 2 := htsum_eq
    _ ≤ ∑' j, 2 * C₀ ^ 2 * (‖Xp_u j‖ ^ 2 + ‖Xm_u (j + 2)‖ ^ 2) :=
        hsum_succ.tsum_le_tsum hpt hmaj_sum
    _ = 2 * C₀ ^ 2 * ((∑' j, ‖Xp_u j‖ ^ 2) + (∑' j, ‖Xm_u (j + 2)‖ ^ 2)) := by
        rw [tsum_mul_left, hsum_p.tsum_add hsum_m2]
    _ ≤ 2 * C₀ ^ 2 * ((∑' j, ‖Xp_u j‖ ^ 2) + (∑' j, ‖Xm_u j‖ ^ 2)) := by
        nlinarith [sq_nonneg C₀]
    _ = 2 * C₀ ^ 2 * ∑' j, (‖Xp_u j‖ ^ 2 + ‖Xm_u j‖ ^ 2) := by
        rw [hsum_p.tsum_add hsum_m]

/-- Spatial sesquilinear form `Q_m^{(γ)}(u, v)` of Lemma 3.3(b):
    `γ_m ⟨X_+ u_m, X_+ v_m⟩ + γ_{m+1} ⟨X_+ u_{m+1}, X_+ v_{m+1}⟩ +
     ∑'_{j ≥ 0} (γ_{j+m+2} ⟨X_+ u_{j+m+2}, X_+ v_{j+m+2}⟩ - γ_{j+m} ⟨X_- u_{j+m+2}, X_- v_{j+m+2}⟩)`. -/
noncomputable def spatialFormQ (m : ℕ) (γ : ℕ → ℝ)
    (Xp_u Xm_u Xp_v Xm_v : ℕ → H) : ℂ :=
  ((γ m : ℝ) : ℂ) * ip (Xp_u m) (Xp_v m) +
  ((γ (m + 1) : ℝ) : ℂ) * ip (Xp_u (m + 1)) (Xp_v (m + 1)) +
  ∑' j, (((γ (j + m + 2) : ℝ) : ℂ) * ip (Xp_u (j + m + 2)) (Xp_v (j + m + 2)) -
         ((γ (j + m) : ℝ) : ℂ) * ip (Xm_u (j + m + 2)) (Xm_v (j + m + 2)))

/-- Helper: `∑ j ∈ Finset.Ico a N, f j = ∑ k ∈ Finset.range (N - a), f (k + a)`. -/
lemma sum_Ico_eq_sum_range_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a N : ℕ) :
    ∑ j ∈ Finset.Ico a N, f j = ∑ k ∈ Finset.range (N - a), f (k + a) := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => by ring_nf

/-- Helper: `Tendsto` of partial sums `∑ j ∈ Finset.Ico a N, f j` to `∑' k, f (k + a)`. -/
lemma tendsto_sum_Ico_tsum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → E) (a : ℕ) (hf : Summable (fun k => f (k + a))) :
    Tendsto (fun N => ∑ j ∈ Finset.Ico a N, f j) atTop (𝓝 (∑' k, f (k + a))) := by
  have h1 : Tendsto (fun n => ∑ k ∈ Finset.range n, f (k + a)) atTop (𝓝 (∑' k, f (k + a))) :=
    hf.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun N : ℕ => N - a) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_rfl) (tendsto_sub_atTop_nat a)
  have h2 := h1.comp hsub
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop a] with N _
  exact (sum_Ico_eq_sum_range_add f a N).symm

/-- **Lemma 3.3(b), Infinite-series bilinear identity `(B1)`**:
    Passing `N → ∞` in `PolyhedralBilliards.PestovCore.bilinear_B1_finite` under square-summability of the
    modes `u, v, X_± u, X_± v` and uniform boundedness `|γ_j| ≤ C_0`. -/
theorem bilinear_B1_infinite (lam : ℝ) (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ)
    (u Xp_u Xm_u v Xp_v Xm_v : ℕ → H)
    (hγ : ∀ j, |γ j| ≤ C₀)
    (hu : Summable (fun j => ‖u j‖ ^ 2))
    (hv : Summable (fun j => ‖v j‖ ^ 2))
    (hXu : Summable (fun j => ‖Xp_u j‖ ^ 2 + ‖Xm_u j‖ ^ 2))
    (hXv : Summable (fun j => ‖Xp_v j‖ ^ 2 + ‖Xm_v j‖ ^ 2))
    (hadj1 : ∀ j, ip (u (j + 1)) (Xm_v (j + 2)) = -ip (Xp_u (j + 1)) (v (j + 2)))
    (hadj2 : ∀ j, ip (Xm_u (j + 2)) (v (j + 1)) = -ip (u (j + 2)) (Xp_v (j + 1))) :
    2 * spatialFormQ m γ Xp_u Xm_u Xp_v Xm_v =
      (∑' j, (ip (Xp_u (j + m) + Xm_u (j + m + 2) - (Complex.I * (lam : ℂ)) • u (j + m + 1))
                 (shiftOp m γ Xp_v Xm_v (j + m + 1)) +
              ip (shiftOp m γ Xp_u Xm_u (j + m + 1))
                 (Xp_v (j + m) + Xm_v (j + m + 2) - (Complex.I * (lam : ℂ)) • v (j + m + 1)))) -
      ((γ m : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v m -
      ∑' j, (((γ (j + m + 1) : ℝ) : ℂ) - ((γ (j + m) : ℝ) : ℂ)) *
            CForm lam u Xp_u v Xp_v (j + m + 1) := by
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg (γ 0)) (hγ 0)
  have hXp_u : Summable (fun j => ‖Xp_u j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by linarith [sq_nonneg ‖Xm_u j‖]) hXu
  have hXm_u : Summable (fun j => ‖Xm_u j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by linarith [sq_nonneg ‖Xp_u j‖]) hXu
  have hXp_v : Summable (fun j => ‖Xp_v j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by linarith [sq_nonneg ‖Xm_v j‖]) hXv
  have hXm_v : Summable (fun j => ‖Xm_v j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by linarith [sq_nonneg ‖Xp_v j‖]) hXv
  have hsum_ip_p : Summable (fun j => ‖ip (Xp_u j) (Xp_v j)‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => norm_ip_le_half_sum_sq _ _) ((hXp_u.add hXp_v).mul_left (1 / 2))
  have hsum_ip_m : Summable (fun j => ‖ip (Xm_u j) (Xm_v j)‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => norm_ip_le_half_sum_sq _ _) ((hXm_u.add hXm_v).mul_left (1 / 2))
  have hsum_C_norm : Summable (fun j => ‖CForm lam u Xp_u v Xp_v j‖) := by
    have hmaj : Summable (fun j => |lam| * ((1 / 2 : ℝ) * (‖Xp_u j‖ ^ 2 + ‖v (j + 1)‖ ^ 2) +
        (1 / 2 : ℝ) * (‖u (j + 1)‖ ^ 2 + ‖Xp_v j‖ ^ 2))) :=
      (((hXp_u.add ((summable_nat_add_iff 1).mpr hv)).mul_left (1 / 2)).add
        ((((summable_nat_add_iff 1).mpr hu).add hXp_v).mul_left (1 / 2))).mul_left |lam|
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hmaj
    unfold CForm
    have hIlam : ‖Complex.I * (lam : ℂ)‖ = |lam| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖(Complex.I * (lam : ℂ)) * ip (Xp_u j) (v (j + 1)) -
          (Complex.I * (lam : ℂ)) * ip (u (j + 1)) (Xp_v j)‖
        ≤ ‖(Complex.I * (lam : ℂ)) * ip (Xp_u j) (v (j + 1))‖ +
            ‖(Complex.I * (lam : ℂ)) * ip (u (j + 1)) (Xp_v j)‖ := norm_sub_le _ _
      _ = |lam| * ‖ip (Xp_u j) (v (j + 1))‖ + |lam| * ‖ip (u (j + 1)) (Xp_v j)‖ := by
            rw [norm_mul (Complex.I * (lam : ℂ)), norm_mul (Complex.I * (lam : ℂ)), hIlam]
      _ ≤ |lam| * ((1 / 2 : ℝ) * (‖Xp_u j‖ ^ 2 + ‖v (j + 1)‖ ^ 2) +
            (1 / 2 : ℝ) * (‖u (j + 1)‖ ^ 2 + ‖Xp_v j‖ ^ 2)) := by
            have h1 := norm_ip_le_half_sum_sq (Xp_u j) (v (j + 1))
            have h2 := norm_ip_le_half_sum_sq (u (j + 1)) (Xp_v j)
            nlinarith [abs_nonneg lam]
  let lhsTerm : ℕ → ℂ := fun j =>
    ip (Xp_u j + Xm_u (j + 2) - (Complex.I * (lam : ℂ)) • u (j + 1))
       (((γ j : ℝ) : ℂ) • (Xp_v j - Xm_v (j + 2))) +
    ip (((γ j : ℝ) : ℂ) • (Xp_u j - Xm_u (j + 2)))
       (Xp_v j + Xm_v (j + 2) - (Complex.I * (lam : ℂ)) • v (j + 1))
  have hAu_sq : Summable (fun j => ‖Xp_u j + Xm_u (j + 2) - (Complex.I * (lam : ℂ)) • u (j + 1)‖ ^ 2) := by
    have hmaj : Summable (fun j => 4 * (‖Xp_u j‖ ^ 2 + ‖Xm_u (j + 2)‖ ^ 2) + 2 * (lam ^ 2 * ‖u (j + 1)‖ ^ 2)) :=
      ((hXp_u.add ((summable_nat_add_iff 2).mpr hXm_u)).mul_left 4).add
        ((((summable_nat_add_iff 1).mpr hu).mul_left (lam ^ 2)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) hmaj
    have h1 := norm_sub_sq_le_two_mul_add (Xp_u j + Xm_u (j + 2)) ((Complex.I * (lam : ℂ)) • u (j + 1))
    have h2 : ‖Xp_u j + Xm_u (j + 2)‖ ^ 2 ≤ 2 * (‖Xp_u j‖ ^ 2 + ‖Xm_u (j + 2)‖ ^ 2) := by
      have := norm_sub_sq_le_two_mul_add (Xp_u j) (-Xm_u (j + 2))
      simpa [sub_neg_eq_add, norm_neg] using this
    have h3 : ‖(Complex.I * (lam : ℂ)) • u (j + 1)‖ ^ 2 = lam ^ 2 * ‖u (j + 1)‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    linarith
  have hAv_sq : Summable (fun j => ‖Xp_v j + Xm_v (j + 2) - (Complex.I * (lam : ℂ)) • v (j + 1)‖ ^ 2) := by
    have hmaj : Summable (fun j => 4 * (‖Xp_v j‖ ^ 2 + ‖Xm_v (j + 2)‖ ^ 2) + 2 * (lam ^ 2 * ‖v (j + 1)‖ ^ 2)) :=
      ((hXp_v.add ((summable_nat_add_iff 2).mpr hXm_v)).mul_left 4).add
        ((((summable_nat_add_iff 1).mpr hv).mul_left (lam ^ 2)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) hmaj
    have h1 := norm_sub_sq_le_two_mul_add (Xp_v j + Xm_v (j + 2)) ((Complex.I * (lam : ℂ)) • v (j + 1))
    have h2 : ‖Xp_v j + Xm_v (j + 2)‖ ^ 2 ≤ 2 * (‖Xp_v j‖ ^ 2 + ‖Xm_v (j + 2)‖ ^ 2) := by
      have := norm_sub_sq_le_two_mul_add (Xp_v j) (-Xm_v (j + 2))
      simpa [sub_neg_eq_add, norm_neg] using this
    have h3 : ‖(Complex.I * (lam : ℂ)) • v (j + 1)‖ ^ 2 = lam ^ 2 * ‖v (j + 1)‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    linarith
  have hLu_sq : Summable (fun j => ‖((γ j : ℝ) : ℂ) • (Xp_u j - Xm_u (j + 2))‖ ^ 2) := by
    have hmaj : Summable (fun j => 2 * C₀ ^ 2 * (‖Xp_u j‖ ^ 2 + ‖Xm_u (j + 2)‖ ^ 2)) :=
      (hXp_u.add ((summable_nat_add_iff 2).mpr hXm_u)).mul_left (2 * C₀ ^ 2)
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) hmaj
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hγsq : |γ j| ^ 2 ≤ C₀ ^ 2 := by nlinarith [abs_nonneg (γ j), hγ j]
    have hsub := norm_sub_sq_le_two_mul_add (Xp_u j) (Xm_u (j + 2))
    nlinarith [sq_nonneg ‖Xp_u j - Xm_u (j + 2)‖, sq_nonneg |γ j|]
  have hLv_sq : Summable (fun j => ‖((γ j : ℝ) : ℂ) • (Xp_v j - Xm_v (j + 2))‖ ^ 2) := by
    have hmaj : Summable (fun j => 2 * C₀ ^ 2 * (‖Xp_v j‖ ^ 2 + ‖Xm_v (j + 2)‖ ^ 2)) :=
      (hXp_v.add ((summable_nat_add_iff 2).mpr hXm_v)).mul_left (2 * C₀ ^ 2)
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) hmaj
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hγsq : |γ j| ^ 2 ≤ C₀ ^ 2 := by nlinarith [abs_nonneg (γ j), hγ j]
    have hsub := norm_sub_sq_le_two_mul_add (Xp_v j) (Xm_v (j + 2))
    nlinarith [sq_nonneg ‖Xp_v j - Xm_v (j + 2)‖, sq_nonneg |γ j|]
  have hsum_lhs : Summable lhsTerm := by
    refine Summable.of_norm ?_
    have hmaj := ((hAu_sq.add hLv_sq).mul_left (1 / 2)).add ((hLu_sq.add hAv_sq).mul_left (1 / 2))
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hmaj
    refine le_trans (norm_add_le _ _) ?_
    exact add_le_add (norm_ip_le_half_sum_sq _ _) (norm_ip_le_half_sum_sq _ _)
  let qTerm : ℕ → ℂ := fun j =>
    ((γ j : ℝ) : ℂ) * ip (Xp_u j) (Xp_v j) - ((γ (j - 2) : ℝ) : ℂ) * ip (Xm_u j) (Xm_v j)
  have hsum_q : Summable qTerm := by
    refine Summable.of_norm ?_
    have hmaj : Summable (fun j => C₀ * ‖ip (Xp_u j) (Xp_v j)‖ + C₀ * ‖ip (Xm_u j) (Xm_v j)‖) :=
      (hsum_ip_p.mul_left C₀).add (hsum_ip_m.mul_left C₀)
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hmaj
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hγ j) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hγ (j - 2)) (norm_nonneg _))
  let cDiffTerm : ℕ → ℂ := fun j =>
    (((γ j : ℝ) : ℂ) - ((γ (j - 1) : ℝ) : ℂ)) * CForm lam u Xp_u v Xp_v j
  have hsum_cDiff : Summable cDiffTerm := by
    refine Summable.of_norm ?_
    have hmaj : Summable (fun j => (2 * C₀) * ‖CForm lam u Xp_u v Xp_v j‖) :=
      hsum_C_norm.mul_left (2 * C₀)
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hmaj
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : |γ j - γ (j - 1)| ≤ 2 * C₀ := by
      calc
        |γ j - γ (j - 1)| ≤ |γ j| + |γ (j - 1)| := abs_sub _ _
        _ ≤ C₀ + C₀ := add_le_add (hγ j) (hγ (j - 1))
        _ = 2 * C₀ := by ring
    exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
  have htend_tail1 : Tendsto (fun N => ((γ (N - 2) : ℝ) : ℂ) * ip (Xm_u N) (Xm_v N)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using hsum_ip_m.tendsto_atTop_zero.const_mul C₀)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hγ (N - 2)) (norm_nonneg _)
  have htend_tail2 : Tendsto (fun N => ((γ (N - 1) : ℝ) : ℂ) * ip (Xm_u (N + 1)) (Xm_v (N + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hshift : Tendsto (fun N => ‖ip (Xm_u (N + 1)) (Xm_v (N + 1))‖) atTop (𝓝 0) :=
      ((summable_nat_add_iff 1).mpr hsum_ip_m).tendsto_atTop_zero
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using hshift.const_mul C₀)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hγ (N - 1)) (norm_nonneg _)
  have htend_tailC : Tendsto (fun N => ((γ (N - 1) : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using hsum_C_norm.tendsto_atTop_zero.const_mul C₀)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hγ (N - 1)) (norm_nonneg _)
  have htend_lhs : Tendsto (fun N => ∑ j ∈ Finset.Ico m N, lhsTerm j) atTop
      (𝓝 (∑' j, lhsTerm (j + m))) :=
    tendsto_sum_Ico_tsum lhsTerm m ((summable_nat_add_iff m).mpr hsum_lhs)
  have htend_q : Tendsto (fun N => ∑ j ∈ Finset.Ico (m + 2) N, qTerm j) atTop
      (𝓝 (∑' j, qTerm (j + (m + 2)))) :=
    tendsto_sum_Ico_tsum qTerm (m + 2) ((summable_nat_add_iff (m + 2)).mpr hsum_q)
  have htend_cDiff : Tendsto (fun N => ∑ j ∈ Finset.Ico (m + 1) N, cDiffTerm j) atTop
      (𝓝 (∑' j, cDiffTerm (j + (m + 1)))) :=
    tendsto_sum_Ico_tsum cDiffTerm (m + 1) ((summable_nat_add_iff (m + 1)).mpr hsum_cDiff)
  have htend_rhs : Tendsto (fun N =>
      2 * (((γ m : ℝ) : ℂ) * ip (Xp_u m) (Xp_v m) +
           ((γ (m + 1) : ℝ) : ℂ) * ip (Xp_u (m + 1)) (Xp_v (m + 1)) +
           (∑ j ∈ Finset.Ico (m + 2) N, qTerm j) -
           ((γ (N - 2) : ℝ) : ℂ) * ip (Xm_u N) (Xm_v N) -
           ((γ (N - 1) : ℝ) : ℂ) * ip (Xm_u (N + 1)) (Xm_v (N + 1))) +
      ((γ m : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v m +
      (∑ j ∈ Finset.Ico (m + 1) N, cDiffTerm j) -
      ((γ (N - 1) : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v N) atTop
      (𝓝 (2 * (((γ m : ℝ) : ℂ) * ip (Xp_u m) (Xp_v m) +
                ((γ (m + 1) : ℝ) : ℂ) * ip (Xp_u (m + 1)) (Xp_v (m + 1)) +
                (∑' j, qTerm (j + (m + 2))) - 0 - 0) +
           ((γ m : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v m +
           (∑' j, cDiffTerm (j + (m + 1))) - 0)) := by
    refine ((((((tendsto_const_nhds.add htend_q).sub htend_tail1).sub htend_tail2).const_mul (2 : ℂ)).add
      tendsto_const_nhds).add htend_cDiff).sub htend_tailC
  have hev_eq : (fun N => ∑ j ∈ Finset.Ico m N, lhsTerm j) =ᶠ[atTop]
      (fun N =>
        2 * (((γ m : ℝ) : ℂ) * ip (Xp_u m) (Xp_v m) +
             ((γ (m + 1) : ℝ) : ℂ) * ip (Xp_u (m + 1)) (Xp_v (m + 1)) +
             (∑ j ∈ Finset.Ico (m + 2) N, qTerm j) -
             ((γ (N - 2) : ℝ) : ℂ) * ip (Xm_u N) (Xm_v N) -
             ((γ (N - 1) : ℝ) : ℂ) * ip (Xm_u (N + 1)) (Xm_v (N + 1))) +
        ((γ m : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v m +
        (∑ j ∈ Finset.Ico (m + 1) N, cDiffTerm j) -
        ((γ (N - 1) : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v N) := by
    filter_upwards [eventually_ge_atTop (m + 2)] with N hN
    exact bilinear_B1_finite lam γ u Xp_u Xm_u v Xp_v Xm_v m N hN hadj1 hadj2
  have hlim : ∑' j, lhsTerm (j + m) =
      2 * (((γ m : ℝ) : ℂ) * ip (Xp_u m) (Xp_v m) +
           ((γ (m + 1) : ℝ) : ℂ) * ip (Xp_u (m + 1)) (Xp_v (m + 1)) +
           (∑' j, qTerm (j + (m + 2))) - 0 - 0) +
      ((γ m : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v m +
      (∑' j, cDiffTerm (j + (m + 1))) - 0 :=
    tendsto_nhds_unique htend_lhs (htend_rhs.congr' hev_eq.symm)
  have hlhs_match : ∑' j, lhsTerm (j + m) =
      ∑' j, (ip (Xp_u (j + m) + Xm_u (j + m + 2) - (Complex.I * (lam : ℂ)) • u (j + m + 1))
                (shiftOp m γ Xp_v Xm_v (j + m + 1)) +
             ip (shiftOp m γ Xp_u Xm_u (j + m + 1))
                (Xp_v (j + m) + Xm_v (j + m + 2) - (Complex.I * (lam : ℂ)) • v (j + m + 1))) := by
    refine tsum_congr fun j => ?_
    have hmj : m ≤ j + m := Nat.le_add_left m j
    simp only [lhsTerm, shiftOp_succ_of_le m γ Xp_u Xm_u hmj, shiftOp_succ_of_le m γ Xp_v Xm_v hmj]
  have hq_match : (∑' j, qTerm (j + (m + 2))) =
      ∑' j, (((γ (j + m + 2) : ℝ) : ℂ) * ip (Xp_u (j + m + 2)) (Xp_v (j + m + 2)) -
             ((γ (j + m) : ℝ) : ℂ) * ip (Xm_u (j + m + 2)) (Xm_v (j + m + 2))) := by
    refine tsum_congr fun j => ?_
    have ha1 : j + (m + 2) = j + m + 2 := by omega
    have ha2 : j + m + 2 - 2 = j + m := by omega
    simp only [qTerm, ha1, ha2]
  have hc_match : (∑' j, cDiffTerm (j + (m + 1))) =
      ∑' j, (((γ (j + m + 1) : ℝ) : ℂ) - ((γ (j + m) : ℝ) : ℂ)) *
            CForm lam u Xp_u v Xp_v (j + m + 1) := by
    refine tsum_congr fun j => ?_
    have ha1 : j + (m + 1) = j + m + 1 := by omega
    have ha2 : j + m + 1 - 1 = j + m := by omega
    simp only [cDiffTerm, ha1, ha2]
  rw [hlhs_match, hq_match, hc_match] at hlim
  unfold spatialFormQ
  linear_combination -hlim

/-- Diagonal real specialization of Lemma 3.3(b) (`v = u`) for an eigenmode sequence
    `X_+ u_j + X_- u_{j+2} = iλ u_{j+1}` (`j ≥ m`):
    invokes `bilinear_B1_infinite` and `PolyhedralBilliards.PestovCore.CForm_diag`. -/
theorem bilinear_B1_infinite_eigenmode (lam : ℝ) (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ)
    (u Xp_u Xm_u : ℕ → H)
    (hγ : ∀ j, |γ j| ≤ C₀)
    (hu : Summable (fun j => ‖u j‖ ^ 2))
    (hXu : Summable (fun j => ‖Xp_u j‖ ^ 2 + ‖Xm_u j‖ ^ 2))
    (hadj1 : ∀ j, ip (u (j + 1)) (Xm_u (j + 2)) = -ip (Xp_u (j + 1)) (u (j + 2)))
    (hadj2 : ∀ j, ip (Xm_u (j + 2)) (u (j + 1)) = -ip (u (j + 2)) (Xp_u (j + 1)))
    (heig : ∀ j ≥ m, Xp_u j + Xm_u (j + 2) = (Complex.I * (lam : ℂ)) • u (j + 1)) :
    2 * (spatialFormQ m γ Xp_u Xm_u Xp_u Xm_u).re =
      2 * γ m * (ip ((Complex.I * (lam : ℂ)) • u (m + 1)) (Xp_u m)).re +
      2 * ∑' j, (γ (j + m + 1) - γ (j + m)) *
        (ip ((Complex.I * (lam : ℂ)) • u (j + m + 2)) (Xp_u (j + m + 1))).re := by
  have hB1 := bilinear_B1_infinite lam m γ C₀ u Xp_u Xm_u u Xp_u Xm_u
    hγ hu hu hXu hXu hadj1 hadj2
  have hlhs_zero : (∑' j, (ip (Xp_u (j + m) + Xm_u (j + m + 2) - (Complex.I * (lam : ℂ)) • u (j + m + 1))
        (shiftOp m γ Xp_u Xm_u (j + m + 1)) +
      ip (shiftOp m γ Xp_u Xm_u (j + m + 1))
        (Xp_u (j + m) + Xm_u (j + m + 2) - (Complex.I * (lam : ℂ)) • u (j + m + 1)))) = 0 := by
    have hzero : ∀ j,
        ip (Xp_u (j + m) + Xm_u (j + m + 2) - (Complex.I * (lam : ℂ)) • u (j + m + 1))
          (shiftOp m γ Xp_u Xm_u (j + m + 1)) +
        ip (shiftOp m γ Xp_u Xm_u (j + m + 1))
          (Xp_u (j + m) + Xm_u (j + m + 2) - (Complex.I * (lam : ℂ)) • u (j + m + 1)) = 0 := by
      intro j
      rw [heig (j + m) (Nat.le_add_left m j), sub_self]
      simp [ip]
    simp only [hzero, tsum_zero]
  rw [hlhs_zero, zero_sub] at hB1
  have hdiag : ∀ k, CForm lam u Xp_u u Xp_u k =
      ((-2 * (ip ((Complex.I * (lam : ℂ)) • u (k + 1)) (Xp_u k)).re : ℝ) : ℂ) :=
    CForm_diag lam u Xp_u
  simp_rw [hdiag] at hB1
  have hre := congrArg Complex.re hB1
  have htsum_re : (∑' j, (((γ (j + m + 1) : ℝ) : ℂ) - ((γ (j + m) : ℝ) : ℂ)) *
      ((-2 * (ip ((Complex.I * (lam : ℂ)) • u (j + m + 1 + 1)) (Xp_u (j + m + 1))).re : ℝ) : ℂ)).re =
      ∑' j, -2 * ((γ (j + m + 1) - γ (j + m)) *
        (ip ((Complex.I * (lam : ℂ)) • u (j + m + 2)) (Xp_u (j + m + 1))).re) := by
    have heq : (fun j => (((γ (j + m + 1) : ℝ) : ℂ) - ((γ (j + m) : ℝ) : ℂ)) *
        ((-2 * (ip ((Complex.I * (lam : ℂ)) • u (j + m + 1 + 1)) (Xp_u (j + m + 1))).re : ℝ) : ℂ)) =
        (fun j => ((-2 * ((γ (j + m + 1) - γ (j + m)) *
          (ip ((Complex.I * (lam : ℂ)) • u (j + m + 2)) (Xp_u (j + m + 1))).re) : ℝ) : ℂ)) := by
      funext j
      push_cast
      ring
    rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [Complex.mul_re, Complex.sub_re, Complex.neg_re, htsum_re] at hre
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, ← Complex.ofReal_mul,
    Complex.ofReal_re, tsum_mul_left] at hre
  linarith

end BilinearShiftOperator

end PolyhedralBilliards

end
