-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovHarmonic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dimension `d = 2` Smooth Mode Pestov Identities `(P2-d2)` (Lemma 3.1(d), eq. (3.14))

Proves the exact dimension `d = 2` smooth mode identities on any compact oriented flat polyhedral
cone `2`-manifold `M : FlatConeMfd 2 (le_refl 2)`:
- For `j = 0`: `‖smGradX M u‖² = 2 ‖vecXp M 0 (smGradX M u)‖²`.
- For `1 ≤ j`: `‖smGradX M u‖² = 4 ‖vecXp M j (smGradX M u)‖²`.
- For `2 ≤ j`: `‖vecXp M j (smGradX M u)‖² = ‖vecXm M j (smGradX M u)‖²`.

The proof decomposes every degree-`j` harmonic mode (`j ≥ 1`) in charts via the orthonormal
Fourier basis `(v₀ ± i v₁)^j` of `homogHarmonicPoly 2 j`, uses `SO(2)` covariance (`det R = 1`)
to form the globally invariant skew-form `∂₀ f · conj(∂₁ f) - ∂₁ f · conj(∂₀ f)`, and proves its
integral over `M°` vanishes via a finite smooth partition of unity, Euclidean IBP (`ibp_euclidean`),
and symmetry of mixed second derivatives.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section SmoothPestovD2

/-! ### Part 1: Explicit `SO(2)` Matrix Form, Rotations, and Fourier Orthonormality on `S¹` -/

/-- Explicit planar rotation by angle `θ : ℝ` as an element of `OrthGroup (EuclideanVec 2)`. -/
noncomputable def rot2Linear (θ : ℝ) : EuclideanVec 2 →ₗ[ℝ] EuclideanVec 2 where
  toFun v := WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]
  map_add' u v := by
    ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' r v := by
    ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring

lemma rot2Linear_norm (θ : ℝ) (v : EuclideanVec 2) : ‖rot2Linear θ v‖ = ‖v‖ := by
  have hsq : ‖rot2Linear θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rot2Linear, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [hcs]
  nlinarith [norm_nonneg (rot2Linear θ v), norm_nonneg v]

noncomputable def orthSphereMeasurableEquiv (R : OrthGroup (EuclideanVec 2)) :
    Metric.sphere (0 : EuclideanVec 2) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec 2) 1 where
  toFun := orthSphereMap R
  invFun := orthSphereMap R⁻¹
  left_inv v := by
    apply Subtype.ext
    change (R⁻¹.1 * R.1).val v.1 = v.1
    simp
  right_inv v := by
    apply Subtype.ext
    change (R.1 * R⁻¹.1).val v.1 = v.1
    simp
  measurable_toFun := ((R.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
  measurable_invFun := ((R⁻¹.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable

noncomputable def rot2 (θ : ℝ) : OrthGroup (EuclideanVec 2) :=
  ⟨{ val := (rot2Linear θ).toContinuousLinearMap
     inv := (rot2Linear (-θ)).toContinuousLinearMap
     val_inv := by
       ext v i; fin_cases i
       · change Real.cos θ * (Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1) -
           Real.sin θ * (Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1) = v 0
         rw [Real.cos_neg, Real.sin_neg]
         linear_combination v 0 * Real.cos_sq_add_sin_sq θ
       · change Real.sin θ * (Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1) +
           Real.cos θ * (Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1) = v 1
         rw [Real.cos_neg, Real.sin_neg]
         linear_combination v 1 * Real.cos_sq_add_sin_sq θ
     inv_val := by
       ext v i; fin_cases i
       · change Real.cos (-θ) * (Real.cos θ * v 0 - Real.sin θ * v 1) -
           Real.sin (-θ) * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 0
         rw [Real.cos_neg, Real.sin_neg]
         linear_combination v 0 * Real.cos_sq_add_sin_sq θ
       · change Real.sin (-θ) * (Real.cos θ * v 0 - Real.sin θ * v 1) +
           Real.cos (-θ) * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 1
         rw [Real.cos_neg, Real.sin_neg]
         linear_combination v 1 * Real.cos_sq_add_sin_sq θ },
   rot2Linear_norm θ⟩

lemma orthApply_rot2_zPlus (θ : ℝ) (v : EuclideanVec 2) :
    ((orthApply (rot2 θ) v 0 : ℝ) : ℂ) + Complex.I * ((orthApply (rot2 θ) v 1 : ℝ) : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) * (((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) := by
  have h0 : orthApply (rot2 θ) v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl
  have h1 : orthApply (rot2 θ) v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl
  rw [h0, h1]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For every `m ≥ 1`, `∫_{S¹} (v₀ + i v₁)^m ∂σ = 0` by rotation invariance of `sphereProbMeasure 2`. -/
lemma integral_sphere2_zPlus_pow_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
      (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m ∂(sphereProbMeasure 2) = 0 := by
  let θ : ℝ := Real.pi / (m : ℝ)
  have hmp : MeasurePreserving (orthSphereMeasurableEquiv (rot2 θ)) (sphereProbMeasure 2) (sphereProbMeasure 2) :=
    haar_measurePreserving_orthSphereMap (rot2 θ)
  have hcomp : ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m ∂(sphereProbMeasure 2) =
      ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        ((((orthSphereMap (rot2 θ) v).1 0 : ℝ) : ℂ) + Complex.I * (((orthSphereMap (rot2 θ) v).1 1 : ℝ) : ℂ)) ^ m
        ∂(sphereProbMeasure 2) := by
    have h1 := hmp.integral_comp' (g := fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
      (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m)
    exact h1.symm
  have hfac : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
      ((((orthSphereMap (rot2 θ) v).1 0 : ℝ) : ℂ) + Complex.I * (((orthSphereMap (rot2 θ) v).1 1 : ℝ) : ℂ)) ^ m =
        (-1 : ℂ) * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m := fun v => by
    change (((orthApply (rot2 θ) v.1 0 : ℝ) : ℂ) + Complex.I * ((orthApply (rot2 θ) v.1 1 : ℝ) : ℂ)) ^ m = _
    rw [orthApply_rot2_zPlus, mul_pow, ← Complex.exp_natCast_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (m : ℂ) * (Complex.I * (θ : ℂ)) = (Real.pi : ℂ) * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hm_ne]
    rw [harg, Complex.exp_pi_mul_I]
  simp_rw [hfac, integral_const_mul] at hcomp
  linear_combination (1 / 2 : ℂ) * hcomp

lemma integral_sphere2_zMinus_pow_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
      (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m ∂(sphereProbMeasure 2) = 0 := by
  have hconj : (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
      (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m) =
      fun v => conj ((((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ m) := by
    ext v; simp [map_pow, map_add, map_mul, Complex.conj_I, sub_eq_add_neg]
  rw [hconj, integral_conj, integral_sphere2_zPlus_pow_eq_zero hm, map_zero]

lemma sphere2_zPlus_mul_zMinus (v : Metric.sphere (0 : EuclideanVec 2) 1) :
    (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) *
      (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) = 1 := by
  have hn : ‖v.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp v.2]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  have h1 : (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) *
      (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) =
      (((v.1 0) ^ 2 + (v.1 1) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, hn, Complex.ofReal_one]

lemma sphere2_conj_zPlus (v : Metric.sphere (0 : EuclideanVec 2) 1) :
    conj (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) =
      ((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ) := by
  simp [Complex.conj_I, sub_eq_add_neg]

lemma sphere2_conj_zMinus (v : Metric.sphere (0 : EuclideanVec 2) 1) :
    conj (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) =
      ((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ) := by
  simp [Complex.conj_I, sub_eq_add_neg]

/-! ### Part 2: Complete Classification of `homogHarmonicPoly 2 j` (`j ≥ 1`) -/

noncomputable def zPlusPoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 + Complex.I • MvPolynomial.X 1

noncomputable def zMinusPoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 - Complex.I • MvPolynomial.X 1

lemma evalPolyVec_zPlusPoly_pow (j : ℕ) (v : EuclideanVec 2) :
    evalPolyVec (zPlusPoly ^ j) v = (((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) ^ j := by
  simp [evalPolyVec, zPlusPoly, MvPolynomial.smul_eq_C_mul]

lemma evalPolyVec_zMinusPoly_pow (j : ℕ) (v : EuclideanVec 2) :
    evalPolyVec (zMinusPoly ^ j) v = (((v 0 : ℝ) : ℂ) - Complex.I * ((v 1 : ℝ) : ℂ)) ^ j := by
  simp [evalPolyVec, zMinusPoly, MvPolynomial.smul_eq_C_mul]

lemma zPlusPoly_pow_mem_homogHarmonicPoly (j : ℕ) :
    zPlusPoly ^ j ∈ homogHarmonicPoly 2 j := by
  refine ⟨?_, ?_⟩
  · have h1 : MvPolynomial.IsHomogeneous zPlusPoly 1 := by
      unfold zPlusPoly
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).add
        ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).C_mul Complex.I)
    simpa [mul_one] using h1.pow j
  · change polyLaplacian 2 (zPlusPoly ^ j) = 0
    have hd0 : ∀ k : ℕ, MvPolynomial.pderiv (0 : Fin 2) (zPlusPoly ^ k) =
        MvPolynomial.C (k : ℂ) * zPlusPoly ^ (k - 1) := fun k => by
      rw [MvPolynomial.pderiv_pow]
      have hzp : MvPolynomial.pderiv (0 : Fin 2) zPlusPoly = 1 := by
        simp [zPlusPoly, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hzp, mul_one, map_natCast]
    have hd1 : ∀ k : ℕ, MvPolynomial.pderiv (1 : Fin 2) (zPlusPoly ^ k) =
        MvPolynomial.C ((k : ℂ) * Complex.I) * zPlusPoly ^ (k - 1) := fun k => by
      rw [MvPolynomial.pderiv_pow]
      have hzp : MvPolynomial.pderiv (1 : Fin 2) zPlusPoly = MvPolynomial.C Complex.I := by
        simp [zPlusPoly, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.smul_eq_C_mul]
      rw [hzp, map_mul, map_natCast]; ring
    unfold polyLaplacian
    rw [Fin.sum_univ_two]
    change (MvPolynomial.pderiv (0 : Fin 2)) ((MvPolynomial.pderiv (0 : Fin 2)) (zPlusPoly ^ j)) +
      (MvPolynomial.pderiv (1 : Fin 2)) ((MvPolynomial.pderiv (1 : Fin 2)) (zPlusPoly ^ j)) = 0
    rw [hd0 j, hd1 j, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, hd0 (j - 1), hd1 (j - 1)]
    calc MvPolynomial.C (j : ℂ) * (MvPolynomial.C ((j - 1 : ℕ) : ℂ) * zPlusPoly ^ (j - 1 - 1)) +
          MvPolynomial.C ((j : ℂ) * Complex.I) * (MvPolynomial.C (((j - 1 : ℕ) : ℂ) * Complex.I) * zPlusPoly ^ (j - 1 - 1))
        = MvPolynomial.C ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (1 + Complex.I ^ 2)) * zPlusPoly ^ (j - 1 - 1) := by
          simp only [map_mul, map_add, map_one, map_pow]; ring
      _ = 0 := by rw [Complex.I_sq]; simp

lemma zMinusPoly_pow_mem_homogHarmonicPoly (j : ℕ) :
    zMinusPoly ^ j ∈ homogHarmonicPoly 2 j := by
  refine ⟨?_, ?_⟩
  · have h1 : MvPolynomial.IsHomogeneous zMinusPoly 1 := by
      unfold zMinusPoly
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).sub
        ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).C_mul Complex.I)
    simpa [mul_one] using h1.pow j
  · change polyLaplacian 2 (zMinusPoly ^ j) = 0
    have hd0 : ∀ k : ℕ, MvPolynomial.pderiv (0 : Fin 2) (zMinusPoly ^ k) =
        MvPolynomial.C (k : ℂ) * zMinusPoly ^ (k - 1) := fun k => by
      rw [MvPolynomial.pderiv_pow]
      have hzm : MvPolynomial.pderiv (0 : Fin 2) zMinusPoly = 1 := by
        simp [zMinusPoly, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hzm, mul_one, map_natCast]
    have hd1 : ∀ k : ℕ, MvPolynomial.pderiv (1 : Fin 2) (zMinusPoly ^ k) =
        MvPolynomial.C (-((k : ℂ) * Complex.I)) * zMinusPoly ^ (k - 1) := fun k => by
      rw [MvPolynomial.pderiv_pow]
      have hzm : MvPolynomial.pderiv (1 : Fin 2) zMinusPoly = -MvPolynomial.C Complex.I := by
        simp [zMinusPoly, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.smul_eq_C_mul]
      rw [hzm, map_neg, map_mul, map_natCast]; ring
    unfold polyLaplacian
    rw [Fin.sum_univ_two]
    change (MvPolynomial.pderiv (0 : Fin 2)) ((MvPolynomial.pderiv (0 : Fin 2)) (zMinusPoly ^ j)) +
      (MvPolynomial.pderiv (1 : Fin 2)) ((MvPolynomial.pderiv (1 : Fin 2)) (zMinusPoly ^ j)) = 0
    rw [hd0 j, hd1 j, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul, hd0 (j - 1), hd1 (j - 1)]
    calc MvPolynomial.C (j : ℂ) * (MvPolynomial.C ((j - 1 : ℕ) : ℂ) * zMinusPoly ^ (j - 1 - 1)) +
          MvPolynomial.C (-((j : ℂ) * Complex.I)) * (MvPolynomial.C (-(((j - 1 : ℕ) : ℂ) * Complex.I)) * zMinusPoly ^ (j - 1 - 1))
        = MvPolynomial.C ((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (1 + Complex.I ^ 2)) * zMinusPoly ^ (j - 1 - 1) := by
          simp only [map_neg, map_mul, map_add, map_one, map_pow]; ring
      _ = 0 := by rw [Complex.I_sq]; simp

/-- Uniqueness of harmonic homogeneous polynomials in 2 variables from their first two coefficients! -/
lemma eq_zero_of_homogHarmonicPoly_two {j : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ∈ homogHarmonicPoly 2 j)
    (hc0 : p.coeff (Finsupp.single (1 : Fin 2) j) = 0)
    (hc1 : 1 ≤ j → p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (j - 1)) = 0) :
    p = 0 := by
  let mon : ℕ → Fin 2 →₀ ℕ := fun k => Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (j - k)
  have hrec : ∀ k : ℕ, k + 2 ≤ j → p.coeff (mon k) = 0 → p.coeff (mon (k + 2)) = 0 := by
    intro k hk hck
    set d₀ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (j - k - 2)
    have hlap : (polyLaplacian 2 p).coeff d₀ = 0 := by
      have hker : polyLaplacian 2 p = 0 := hp.2
      rw [hker, AddMonoidAlgebra.coeff_zero]; rfl
    have hlap_eq : polyLaplacian 2 p =
        MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv (0 : Fin 2) p) +
        MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv (1 : Fin 2) p) := by
      unfold polyLaplacian; rw [Fin.sum_univ_two]; rfl
    rw [hlap_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hlap
    have h1 : d₀ + Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 = mon (k + 2) := by
      ext i; fin_cases i <;> simp [d₀, mon] <;> omega
    have h2 : d₀ + Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 = mon k := by
      ext i; fin_cases i <;> simp [d₀, mon] <;> omega
    rw [h1, h2, hck, zero_mul, zero_mul, add_zero] at hlap
    have hne1 : ((d₀ (0 : Fin 2) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d₀ (0 : Fin 2))
    have hne2 : (((d₀ + Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) (0 : Fin 2) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((d₀ + Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) (0 : Fin 2))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hlap).resolve_right hne1)).resolve_right hne2
  have hall : ∀ k : ℕ, k ≤ j → p.coeff (mon k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | _ | k'
      · simpa [mon] using hc0
      · exact hc1 hk
      · exact hrec k' hk (ih k' (by omega) (by omega))
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hdeg : ∑ i : Fin 2, m i = j
  · rw [Fin.sum_univ_two] at hdeg
    have hm_eq : m = mon (m 0) := by
      ext i; fin_cases i <;> simp [mon] <;> omega
    rw [hm_eq]
    exact hall (m 0) (by omega)
  · by_contra hne
    have hhom : Finsupp.weight 1 m = j := hp.1 hne
    apply hdeg
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom

/-- Every `p ∈ homogHarmonicPoly 2 j` (`1 ≤ j`) is a linear combination of `zPlusPoly ^ j` and `zMinusPoly ^ j`! -/
lemma homogHarmonicPoly_two_span {j : ℕ} (hj : 1 ≤ j) {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ∈ homogHarmonicPoly 2 j) :
    ∃ a b : ℂ, p = a • zPlusPoly ^ j + b • zMinusPoly ^ j := by
  have hpow_c0 : ∀ (ζ : ℂ) (n : ℕ),
      ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ n).coeff (Finsupp.single (1 : Fin 2) n) =
        ζ ^ n := by
    intro ζ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hzero : ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ n * MvPolynomial.X 0).coeff
          (Finsupp.single (1 : Fin 2) (n + 1)) = 0 := by
        rw [MvPolynomial.coeff_mul_X']; simp
      have hone : ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ n * (ζ • MvPolynomial.X 1)).coeff
          (Finsupp.single (1 : Fin 2) (n + 1)) = ζ ^ n * ζ := by
        rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul_X']
        have hmem : (1 : Fin 2) ∈ (Finsupp.single (1 : Fin 2) (n + 1)).support := by simp
        rw [if_pos hmem]
        have hdiff : Finsupp.single (1 : Fin 2) (n + 1) - Finsupp.single (1 : Fin 2) 1 = Finsupp.single (1 : Fin 2) n := by
          ext i; fin_cases i <;> simp
        rw [hdiff, ih, mul_comm]
      rw [hzero, zero_add, hone, pow_succ]
  have hpow_c1 : ∀ (ζ : ℂ) (n : ℕ), 1 ≤ n →
      ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ n).coeff
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (n - 1)) =
        (n : ℂ) * ζ ^ (n - 1) := by
    intro ζ n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      rw [Nat.add_sub_cancel, pow_succ, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h0 : ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ n * MvPolynomial.X 0).coeff
          (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) n) = ζ ^ n := by
        rw [MvPolynomial.coeff_mul_X']
        have hmem : (0 : Fin 2) ∈ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) n).support := by
          rw [Finsupp.mem_support_iff]; simp
        rw [if_pos hmem]
        have hdiff : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) n - Finsupp.single (0 : Fin 2) 1 =
            Finsupp.single (1 : Fin 2) n := by ext i; fin_cases i <;> simp
        rw [hdiff, hpow_c0]
      rcases n with _ | n'
      · have h1 : ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 0 * (ζ • MvPolynomial.X 1)).coeff
            (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 0) = 0 := by
          rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul_X']; simp
        rw [h0, h1]; simp
      · have h1 : ((MvPolynomial.X 0 + ζ • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ (n' + 1) * (ζ • MvPolynomial.X 1)).coeff
            (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (n' + 1)) =
            ((n' + 1 : ℕ) : ℂ) * ζ ^ (n' + 1) := by
          rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul_X']
          have hmem : (1 : Fin 2) ∈ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (n' + 1)).support := by
            rw [Finsupp.mem_support_iff]; simp
          rw [if_pos hmem]
          have hdiff : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (n' + 1) - Finsupp.single (1 : Fin 2) 1 =
              Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) n' := by ext i; fin_cases i <;> simp
          have hih := ih (by omega)
          simp only [Nat.add_sub_cancel] at hih
          rw [hdiff, hih]
          simp [pow_succ]; ring
        rw [h0, h1]; push_cast; ring
  have hzM : zMinusPoly = MvPolynomial.X 0 + (-Complex.I) • MvPolynomial.X 1 := by
    unfold zMinusPoly; rw [neg_smul, sub_eq_add_neg]
  set c0 : ℂ := p.coeff (Finsupp.single (1 : Fin 2) j)
  set c1 : ℂ := p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) (j - 1))
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℂ := (c0 / Complex.I ^ j + c1 / ((j : ℂ) * Complex.I ^ (j - 1))) / 2
  let b : ℂ := (c0 / (-Complex.I) ^ j + c1 / ((j : ℂ) * (-Complex.I) ^ (j - 1))) / 2
  refine ⟨a, b, ?_⟩
  have hmem_sub : p - (a • zPlusPoly ^ j + b • zMinusPoly ^ j) ∈ homogHarmonicPoly 2 j :=
    Submodule.sub_mem _ hp (Submodule.add_mem _
      (Submodule.smul_mem _ a (zPlusPoly_pow_mem_homogHarmonicPoly j))
      (Submodule.smul_mem _ b (zMinusPoly_pow_mem_homogHarmonicPoly j)))
  have hpow_I : Complex.I ^ j = Complex.I * Complex.I ^ (j - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ, mul_comm]
  have hpow_nI : (-Complex.I) ^ j = (-Complex.I) * (-Complex.I) ^ (j - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ, mul_comm]
  have hzero := eq_zero_of_homogHarmonicPoly_two hmem_sub
    (by
      simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, zPlusPoly, hzM, hpow_c0]
      change c0 - (a * Complex.I ^ j + b * (-Complex.I) ^ j) = 0
      simp only [a, b]
      have h1 : Complex.I ^ (j - 1) ≠ 0 := pow_ne_zero _ hI_ne
      have h2 : (-Complex.I) ^ (j - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hI_ne)
      rw [hpow_I, hpow_nI]
      field_simp [hI_ne, hj_ne, h1, h2]
      ring)
    (fun _ => by
      simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, zPlusPoly, hzM, hpow_c1 _ j hj]
      change c1 - (a * ((j : ℂ) * Complex.I ^ (j - 1)) + b * ((j : ℂ) * (-Complex.I) ^ (j - 1))) = 0
      simp only [a, b]
      have h1 : Complex.I ^ (j - 1) ≠ 0 := pow_ne_zero _ hI_ne
      have h2 : (-Complex.I) ^ (j - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hI_ne)
      rw [hpow_I, hpow_nI]
      field_simp [hI_ne, hj_ne, h1, h2]
      ring)
  exact sub_eq_zero.mp hzero

/-! ### Part 3: `SO(2)` Matrix Form and Chart Transitions -/

lemma chartRot_mem_SO {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d}
    (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    {x : M.core.Carrier} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    chartRot M c₁ c₂ x ∈ SpecialOrthGroup (EuclideanVec d) := by
  unfold chartRot
  rw [dif_pos ⟨hc₁, hc₂, hx₁, hx₂⟩]
  exact (Classical.choose_spec (flatChart_transition_unique M hc₁ hc₂ ⟨hx₁, hx₂⟩).exists).1

/-- Every `R ∈ SpecialOrthGroup (EuclideanVec 2)` has the standard planar rotation matrix
    `[[a, -b], [b, a]]` with `a² + b² = 1`! -/
lemma so2_matrix_form {R : OrthGroup (EuclideanVec 2)} (hR : R ∈ SpecialOrthGroup (EuclideanVec 2)) :
    let a := orthApply R (eVec 2 0) 0
    let b := orthApply R (eVec 2 0) 1
    a ^ 2 + b ^ 2 = 1 ∧
    (∀ v : EuclideanVec 2, orthApply R v 0 = a * v 0 - b * v 1 ∧ orthApply R v 1 = b * v 0 + a * v 1) := by
  set a := orthApply R (eVec 2 0) 0
  set b := orthApply R (eVec 2 0) 1
  set c := orthApply R (eVec 2 1) 0
  set e := orthApply R (eVec 2 1) 1
  have hn0 : a ^ 2 + b ^ 2 = 1 := by
    have h1 : ‖orthApply R (eVec 2 0)‖ ^ 2 = 1 := by
      rw [haar_orthApply_norm]; simp [eVec]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hn1 : c ^ 2 + e ^ 2 = 1 := by
    have h1 : ‖orthApply R (eVec 2 1)‖ ^ 2 = 1 := by
      rw [haar_orthApply_norm]; simp [eVec]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hdet : a * e - c * b = 1 := by
    have hdet1 : LinearMap.det R.1.val.toLinearMap = 1 := hR
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two] at hdet1
    have hM : ∀ i j : Fin 2, LinearMap.toMatrix b2 b2 R.1.val.toLinearMap i j = orthApply R (eVec 2 j) i := by
      intro i j
      rw [LinearMap.toMatrix_apply]
      have hbj : b2 j = eVec 2 j := by ext k; simp [b2, eVec, PiLp.basisFun_apply]
      rw [hbj]; simp [b2, orthApply]
    simpa [hM, a, b, c, e] using hdet1
  have he : e = a := by nlinarith [sq_nonneg (e - a), sq_nonneg (c + b)]
  have hc : c = -b := by nlinarith [sq_nonneg (e - a), sq_nonneg (c + b)]
  refine ⟨hn0, fun v => ?_⟩
  have hv : v = v 0 • eVec 2 0 + v 1 • eVec 2 1 := by
    have h := sum_coord_smul_eVec v
    rw [Fin.sum_univ_two] at h; exact h.symm
  have hRv : orthApply R v = v 0 • orthApply R (eVec 2 0) + v 1 • orthApply R (eVec 2 1) := by
    conv_lhs => rw [hv]
    rw [orthApply_add, orthApply_smul, orthApply_smul]
  constructor
  · have h0 := congrArg (fun w : EuclideanVec 2 => w 0) hRv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    change orthApply R v 0 = _; rw [h0]; change v 0 * a + v 1 * c = a * v 0 - b * v 1; rw [hc]; ring
  · have h1 := congrArg (fun w : EuclideanVec 2 => w 1) hRv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    change orthApply R v 1 = _; rw [h1]; change v 0 * b + v 1 * e = b * v 0 + a * v 1; rw [he]; ring

/-! ### Part 4: Global `SO(2)`-Invariant Skew-Form Vanishing (Stokes / Wirtinger IBP) -/

section WirtingerStokes

variable (M : FlatConeMfd 2 (le_refl 2))

/-- For any family of smooth compactly supported chart sections `f_c : EuclideanVec 2 → ℂ`
    transforming by a locally constant unit-modulus phase `|μ| = 1` under `SO(2)` transitions,
    the `SO(2)`-invariant skew-form `∂₀ f · conj(∂₁ f) - ∂₁ f · conj(∂₀ f)` integrates to `0` on `M°`! -/
theorem integral_so2_skew_grad_eq_zero
    {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma 2) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec 2 × Metric.sphere (0 : EuclideanVec 2) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure 2)) A))
    (F : ∀ c : FlatChart M.core.Carrier M.core.Sigma 2, c ∈ M.charts → EuclideanVec 2 → ℂ)
    (hF_cd : ∀ c hc, ContDiffOn ℝ (⊤ : ℕ∞) (F c hc) c.target)
    (hF_supp : ∃ δ > 0, ∀ c hc, ∀ y ∈ c.target,
      regularScale (c.invFun y) M.core.Sigma < δ → F c hc y = 0)
    (hF_tr : ∀ c₁ hc₁ c₂ hc₂, ∀ (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source),
      ∃ (t : EuclideanVec 2) (μ : ℂ), ‖μ‖ = 1 ∧
        c₂.toFun x.1 = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun x.1) + t ∧
        (fun y => F c₂ hc₂ (orthApply (chartRot M c₁ c₂ x.1) y + t)) =ᶠ[𝓝 (c₁.toFun x.1)]
          fun y => μ * F c₁ hc₁ y) :
    IsSmoothCompactScalar M (fun z : UnitTangent M =>
      let c := frameChart M (utProj M z)
      let hc := frameChart_mem M (utProj M z)
      let y := c.toFun (utProj M z).1
      fderiv ℝ (F c hc) y (eVec 2 0) * conj (fderiv ℝ (F c hc) y (eVec 2 1)) -
        fderiv ℝ (F c hc) y (eVec 2 1) * conj (fderiv ℝ (F c hc) y (eVec 2 0))) ∧
    ∫ z : UnitTangent M,
      (let c := frameChart M (utProj M z)
       let hc := frameChart_mem M (utProj M z)
       let y := c.toFun (utProj M z).1
       fderiv ℝ (F c hc) y (eVec 2 0) * conj (fderiv ℝ (F c hc) y (eVec 2 1)) -
         fderiv ℝ (F c hc) y (eVec 2 1) * conj (fderiv ℝ (F c hc) y (eVec 2 0))) ∂ν = 0 := by
  -- Define the global `SO(2)`-invariant skew-form `S : MReg M → ℂ`
  let skewChart : ∀ c ∈ M.charts, EuclideanVec 2 → ℂ := fun c hc y =>
    fderiv ℝ (F c hc) y (eVec 2 0) * conj (fderiv ℝ (F c hc) y (eVec 2 1)) -
      fderiv ℝ (F c hc) y (eVec 2 1) * conj (fderiv ℝ (F c hc) y (eVec 2 0))
  let S : UnitTangent M → ℂ := fun z =>
    skewChart (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
      ((frameChart M (utProj M z)).toFun (utProj M z).1)
  -- Chart invariance of `skewChart`: for any `c₁, c₂` overlapping at `x`, `skewChart c₂ (c₂ x) = skewChart c₁ (c₁ x)`!
  have hskew_inv : ∀ c₁ hc₁ c₂ hc₂ (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source),
      skewChart c₂ hc₂ (c₂.toFun x.1) = skewChart c₁ hc₁ (c₁.toFun x.1) := by
    intro c₁ hc₁ c₂ hc₂ x hx₁ hx₂
    obtain ⟨t, μ, hμ_norm, haff, hev⟩ := hF_tr c₁ hc₁ c₂ hc₂ x hx₁ hx₂
    set R := chartRot M c₁ c₂ x.1
    have hSO := chartRot_mem_SO M hc₁ hc₂ hx₁ hx₂
    obtain ⟨hab, hRform⟩ := so2_matrix_form hSO
    set a := orthApply R (eVec 2 0) 0
    set b := orthApply R (eVec 2 0) 1
    have hdiff₁ : DifferentiableAt ℝ (F c₁ hc₁) (c₁.toFun x.1) :=
      ((hF_cd c₁ hc₁).contDiffAt (c₁.isOpen_target.mem_nhds (c₁.mapsTo hx₁))).differentiableAt (by simp)
    have hdiff₂ : DifferentiableAt ℝ (F c₂ hc₂) (c₂.toFun x.1) :=
      ((hF_cd c₂ hc₂).contDiffAt (c₂.isOpen_target.mem_nhds (c₂.mapsTo hx₂))).differentiableAt (by simp)
    have hchain : ∀ v : EuclideanVec 2,
        fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (orthApply R v) = μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) v := fun v => by
      have hfd1 := hev.fderiv_eq (𝕜 := ℝ)
      have hL : HasFDerivAt (fun y => F c₂ hc₂ (orthApply R y + t))
          ((fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1)).comp R.1.val) (c₁.toFun x.1) := by
        have h2 : HasFDerivAt (fun y => orthApply R y + t) R.1.val (c₁.toFun x.1) :=
          (R.1.val.hasFDerivAt).add_const t
        have hdiff₂' : HasFDerivAt (F c₂ hc₂) (fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1)) (orthApply R (c₁.toFun x.1) + t) := by
          rw [← haff]; exact hdiff₂.hasFDerivAt
        exact hdiff₂'.comp (c₁.toFun x.1) h2
      have hR' : fderiv ℝ (fun y => μ * F c₁ hc₁ y) (c₁.toFun x.1) v = μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) v := by
        rw [((hasFDerivAt_const (𝕜 := ℝ) μ (c₁.toFun x.1)).fun_mul hdiff₁.hasFDerivAt).fderiv]; simp
      have hfdv := congrArg (fun L : EuclideanVec 2 →L[ℝ] ℂ => L v) hfd1
      rw [hL.fderiv] at hfdv
      exact hfdv.trans hR'
    have he0 : orthApply R (eVec 2 0) = a • eVec 2 0 + b • eVec 2 1 := by
      ext i; fin_cases i <;> simp [eVec, a, b]
    have he1 : orthApply R (eVec 2 1) = (-b) • eVec 2 0 + a • eVec 2 1 := by
      have h0 := (hRform (eVec 2 1)).1; have h1 := (hRform (eVec 2 1)).2
      simp only [eVec_apply, Fin.zero_ne_one, ↓reduceIte, mul_zero, mul_one, zero_sub, zero_add] at h0 h1
      ext i; fin_cases i
      · change orthApply (chartRot M c₁ c₂ x.1) (eVec 2 1) 0 = (-b) * (eVec 2 0 0) + a * (eVec 2 1 0)
        simp only [eVec_apply, ↓reduceIte, Fin.zero_ne_one, mul_one, mul_zero, add_zero]; exact h0
      · change orthApply (chartRot M c₁ c₂ x.1) (eVec 2 1) 1 = (-b) * (eVec 2 0 1) + a * (eVec 2 1 1)
        simp only [eVec_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_add]; exact h1
    have hd0 : μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0) =
        (a : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0) +
        (b : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1) := by
      rw [← hchain (eVec 2 0), he0, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hd1 : μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1) =
        ((-b : ℝ) : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0) +
        (a : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1) := by
      rw [← hchain (eVec 2 1), he1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hμ_mul : μ * conj μ = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hμ_norm]; norm_num
    have hμ_sq : skewChart c₁ hc₁ (c₁.toFun x.1) =
        (μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0)) * conj (μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1)) -
        (μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1)) * conj (μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0)) := by
      simp only [skewChart, map_mul]
      calc _ = (μ * conj μ) * (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0) * conj (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1)) -
            fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1) * conj (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0))) := by
            rw [hμ_mul, one_mul]
        _ = _ := by ring
    rw [hμ_sq, hd0, hd1]
    simp only [skewChart, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.ofReal_neg]
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    linear_combination -(fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0) *
        conj (fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1)) -
      fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1) *
        conj (fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0))) * habC
  -- Construct a finite smooth partition of unity `∑ i, χ_i = 1` on `K = {infDist ≥ δ / 2}`!
  obtain ⟨δ, hδ, hsupp⟩ := hF_supp
  set K : Set M.core.Carrier := { x : M.core.Carrier | δ / 2 ≤ regularScale x M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (δ / 2)
  have hK_reg : K ⊆ M.core.Sigmaᶜ := fun x hx hmem => by
    have hx' : δ / 2 ≤ regularScale x M.core.Sigma := hx
    rw [regularScale_zero_of_mem hmem] at hx'; linarith
  obtain ⟨N, c, hc, y, r, hr, hball, χ, hχ_sm, hχ_bd, hχ_supp, hχ_sum⟩ :=
    exists_finite_smooth_partition_of_unity M hne K hK_comp hK_reg
  -- Define the rotation-invariant cross term for a compactly supported smooth function.
  let crossChart : (MReg M → ℝ) → ∀ c' ∈ M.charts, EuclideanVec 2 → ℂ := fun ψ c' _ y' =>
    ((fderiv ℝ (chartScalarR M c' ψ) y' (eVec 2 1) : ℝ) : ℂ) *
      (F c' ‹_› y' * conj (fderiv ℝ (F c' ‹_›) y' (eVec 2 0))) -
    ((fderiv ℝ (chartScalarR M c' ψ) y' (eVec 2 0) : ℝ) : ℂ) *
      (F c' ‹_› y' * conj (fderiv ℝ (F c' ‹_›) y' (eVec 2 1)))
  have hcross_inv : ∀ (ψ : MReg M → ℝ), IsSmoothCompactOnM M ψ →
      ∀ c₁ hc₁ c₂ hc₂ (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source),
        crossChart ψ c₂ hc₂ (c₂.toFun x.1) = crossChart ψ c₁ hc₁ (c₁.toFun x.1) := by
    intro ψ hψ c₁ hc₁ c₂ hc₂ x hx₁ hx₂
    obtain ⟨t, μ, hμ_norm, haff, hev⟩ := hF_tr c₁ hc₁ c₂ hc₂ x hx₁ hx₂
    set R := chartRot M c₁ c₂ x.1
    have hSO := chartRot_mem_SO M hc₁ hc₂ hx₁ hx₂
    obtain ⟨hab, hRform⟩ := so2_matrix_form hSO
    set a := orthApply R (eVec 2 0) 0
    set b := orthApply R (eVec 2 0) 1
    have hdiff₁ : DifferentiableAt ℝ (F c₁ hc₁) (c₁.toFun x.1) :=
      ((hF_cd c₁ hc₁).contDiffAt (c₁.isOpen_target.mem_nhds (c₁.mapsTo hx₁))).differentiableAt (by simp)
    have hdiff₂ : DifferentiableAt ℝ (F c₂ hc₂) (c₂.toFun x.1) :=
      ((hF_cd c₂ hc₂).contDiffAt (c₂.isOpen_target.mem_nhds (c₂.mapsTo hx₂))).differentiableAt (by simp)
    have hF_at : F c₂ hc₂ (c₂.toFun x.1) = μ * F c₁ hc₁ (c₁.toFun x.1) := by
      have h1 : F c₂ hc₂ (orthApply R (c₁.toFun x.1) + t) = μ * F c₁ hc₁ (c₁.toFun x.1) := mem_of_mem_nhds hev
      rwa [← haff] at h1
    have hchainF : ∀ v : EuclideanVec 2,
        fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (orthApply R v) = μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) v := fun v => by
      have hfd1 := hev.fderiv_eq (𝕜 := ℝ)
      have hL : HasFDerivAt (fun y => F c₂ hc₂ (orthApply R y + t))
          ((fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1)).comp R.1.val) (c₁.toFun x.1) := by
        have hdiff₂' : HasFDerivAt (F c₂ hc₂) (fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1)) (orthApply R (c₁.toFun x.1) + t) := by
          rw [← haff]; exact hdiff₂.hasFDerivAt
        exact hdiff₂'.comp (c₁.toFun x.1) ((R.1.val.hasFDerivAt).add_const t)
      have hR' : fderiv ℝ (fun y => μ * F c₁ hc₁ y) (c₁.toFun x.1) v = μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) v := by
        rw [((hasFDerivAt_const (𝕜 := ℝ) μ (c₁.toFun x.1)).fun_mul hdiff₁.hasFDerivAt).fderiv]; simp
      have hfdv := congrArg (fun L : EuclideanVec 2 →L[ℝ] ℂ => L v) hfd1
      rw [hL.fderiv] at hfdv
      exact hfdv.trans hR'
    have hchainψ : ∀ v : EuclideanVec 2,
        fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (orthApply R v) =
          fderiv ℝ (chartScalarR M c₁ ψ) (c₁.toFun x.1) v := fun v =>
      fderiv_chartScalarR_transition M hψ hc₁ hc₂ hx₁ hx₂ v
    have he0 : orthApply R (eVec 2 0) = a • eVec 2 0 + b • eVec 2 1 := by
      ext i; fin_cases i <;> simp [eVec, a, b]
    have he1 : orthApply R (eVec 2 1) = (-b) • eVec 2 0 + a • eVec 2 1 := by
      have h0 := (hRform (eVec 2 1)).1; have h1 := (hRform (eVec 2 1)).2
      simp only [eVec_apply, Fin.zero_ne_one, ↓reduceIte, mul_zero, mul_one, zero_sub, zero_add] at h0 h1
      ext i; fin_cases i
      · change orthApply (chartRot M c₁ c₂ x.1) (eVec 2 1) 0 = (-b) * (eVec 2 0 0) + a * (eVec 2 1 0)
        simp only [eVec_apply, ↓reduceIte, Fin.zero_ne_one, mul_one, mul_zero, add_zero]; exact h0
      · change orthApply (chartRot M c₁ c₂ x.1) (eVec 2 1) 1 = (-b) * (eVec 2 0 1) + a * (eVec 2 1 1)
        simp only [eVec_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_add]; exact h1
    have hψ0 : fderiv ℝ (chartScalarR M c₁ ψ) (c₁.toFun x.1) (eVec 2 0) =
        a * fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (eVec 2 0) +
        b * fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (eVec 2 1) := by
      rw [← hchainψ (eVec 2 0), he0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hψ1 : fderiv ℝ (chartScalarR M c₁ ψ) (c₁.toFun x.1) (eVec 2 1) =
        (-b) * fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (eVec 2 0) +
        a * fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (eVec 2 1) := by
      rw [← hchainψ (eVec 2 1), he1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hd0 : μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0) =
        (a : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0) +
        (b : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1) := by
      rw [← hchainF (eVec 2 0), he0, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hd1 : μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1) =
        ((-b : ℝ) : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0) +
        (a : ℂ) * fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1) := by
      rw [← hchainF (eVec 2 1), he1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hμ_mul : μ * conj μ = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hμ_norm]; norm_num
    have hfac0 : F c₁ hc₁ (c₁.toFun x.1) * conj (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0)) =
        F c₂ hc₂ (c₂.toFun x.1) * conj (μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0)) := by
      rw [hF_at, map_mul]
      calc _ = (μ * conj μ) * (F c₁ hc₁ (c₁.toFun x.1) * conj (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 0))) := by
            rw [hμ_mul, one_mul]
        _ = _ := by ring
    have hfac1 : F c₁ hc₁ (c₁.toFun x.1) * conj (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1)) =
        F c₂ hc₂ (c₂.toFun x.1) * conj (μ * fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1)) := by
      rw [hF_at, map_mul]
      calc _ = (μ * conj μ) * (F c₁ hc₁ (c₁.toFun x.1) * conj (fderiv ℝ (F c₁ hc₁) (c₁.toFun x.1) (eVec 2 1))) := by
            rw [hμ_mul, one_mul]
        _ = _ := by ring
    simp only [crossChart, hψ0, hψ1, hfac0, hfac1, hd0, hd1, map_add, map_mul, map_neg, Complex.conj_ofReal,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    linear_combination -(((fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (eVec 2 1) : ℝ) : ℂ) *
        (F c₂ hc₂ (c₂.toFun x.1) * conj (fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 0))) -
      ((fderiv ℝ (chartScalarR M c₂ ψ) (c₂.toFun x.1) (eVec 2 0) : ℝ) : ℂ) *
        (F c₂ hc₂ (c₂.toFun x.1) * conj (fderiv ℝ (F c₂ hc₂) (c₂.toFun x.1) (eVec 2 1)))) * habC
  -- Smoothness and integrability of the two terms on `SM°`.
  have hS_sm : IsSmoothCompactScalar M S := by
    refine ⟨⟨δ / 2, half_pos hδ, fun z hz => ?_⟩, fun c' hc' => ?_⟩
    · set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
      have hop : IsOpen (c₀.target ∩ c₀.invFun ⁻¹' { x : M.core.Carrier | regularScale x M.core.Sigma < δ }) :=
        c₀.continuousOn_invFun.isOpen_inter_preimage c₀.isOpen_target
          (isOpen_lt (continuous_regularScale_pt M.core.Sigma) continuous_const)
      have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ c₀.invFun ⁻¹' { x | regularScale x M.core.Sigma < δ } := by
        refine ⟨c₀.mapsTo hx₀, ?_⟩
        rw [Set.mem_preimage, Set.mem_ofPred_eq, c₀.left_inv _ hx₀]
        unfold distToSigma at hz; linarith
      have hev0 : F c₀ hc₀ =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
        filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt, hyd⟩
        exact hsupp c₀ hc₀ y' hyt hyd
      change fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1)) -
        fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0)) = 0
      rw [hev0.fderiv_eq]; simp
    · have heq : Set.EqOn (Function.uncurry (chartExtScalar M c' hc' S))
          (fun q : EuclideanVec 2 × EuclideanVec 2 => skewChart c' hc' q.1)
          (c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) := by
        rintro ⟨y', w'⟩ ⟨hy', hw'⟩
        have hw0' : w' ≠ 0 := hw'
        simp only [Function.uncurry, chartExtScalar, hy', hw0', and_self, ne_eq, not_false_eq_true, ↓reduceDIte, S]
        set x' : MReg M := ⟨c'.invFun y', Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hy')⟩
        have hinv := hskew_inv (frameChart M x') (frameChart_mem M x') c' hc' x' (mem_frameChart_source M x') (c'.invMapsTo hy')
        rw [c'.right_inv y' hy'] at hinv
        exact hinv.symm
      refine ContDiffOn.congr ?_ heq
      have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (F c' hc')) c'.target :=
        (hF_cd c' hc').fderiv_of_isOpen c'.isOpen_target le_rfl
      have hd0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y' => fderiv ℝ (F c' hc') y' (eVec 2 0)) c'.target :=
        (ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).contDiff.contDiffOn.comp hfd_cd (Set.mapsTo_univ _ _)
      have hd1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y' => fderiv ℝ (F c' hc') y' (eVec 2 1)) c'.target :=
        (ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).contDiff.contDiffOn.comp hfd_cd (Set.mapsTo_univ _ _)
      have hsk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (skewChart c' hc') c'.target :=
        (hd0_cd.mul (Complex.conjCLE.contDiff.contDiffOn.comp hd1_cd (Set.mapsTo_univ _ _))).sub
          (hd1_cd.mul (Complex.conjCLE.contDiff.contDiffOn.comp hd0_cd (Set.mapsTo_univ _ _)))
      exact hsk_cd.comp (contDiffOn_fst (s := c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (fun _ hp => hp.1)
  let ω : Fin N → UnitTangent M → ℂ := fun i z =>
    crossChart (χ i) (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
      ((frameChart M (utProj M z)).toFun (utProj M z).1)
  have hω_sm : ∀ i : Fin N, IsSmoothCompactScalar M (ω i) := fun i => by
    refine ⟨⟨δ / 2, half_pos hδ, fun z hz => ?_⟩, fun c' hc' => ?_⟩
    · set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
      have h0 : F c₀ hc₀ (c₀.toFun (utProj M z).1) = 0 := by
        refine hsupp c₀ hc₀ _ (c₀.mapsTo hx₀) ?_
        rw [c₀.left_inv _ hx₀]; unfold distToSigma at hz; linarith
      change ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 1) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0))) -
        ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 0) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1))) = 0
      rw [h0]; simp
    · have heq : Set.EqOn (Function.uncurry (chartExtScalar M c' hc' (ω i)))
          (fun q : EuclideanVec 2 × EuclideanVec 2 => crossChart (χ i) c' hc' q.1)
          (c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) := by
        rintro ⟨y', w'⟩ ⟨hy', hw'⟩
        have hw0' : w' ≠ 0 := hw'
        simp only [Function.uncurry, chartExtScalar, hy', hw0', and_self, ne_eq, not_false_eq_true, ↓reduceDIte, ω]
        set x' : MReg M := ⟨c'.invFun y', Set.disjoint_left.mp c'.disjoint_sigma (c'.invMapsTo hy')⟩
        have hinv := hcross_inv (χ i) (hχ_sm i) (frameChart M x') (frameChart_mem M x') c' hc' x'
          (mem_frameChart_source M x') (c'.invMapsTo hy')
        rw [c'.right_inv y' hy'] at hinv
        exact hinv.symm
      refine ContDiffOn.congr ?_ heq
      have hfdF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (F c' hc')) c'.target :=
        (hF_cd c' hc').fderiv_of_isOpen c'.isOpen_target le_rfl
      have hfdχ : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (chartScalarR M c' (χ i))) c'.target :=
        ((hχ_sm i).2 c' hc').fderiv_of_isOpen c'.isOpen_target le_rfl
      have hχ0 := Complex.ofRealCLM.contDiff.contDiffOn.comp
        ((ContinuousLinearMap.apply ℝ ℝ (eVec 2 0)).contDiff.contDiffOn.comp hfdχ (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
      have hχ1 := Complex.ofRealCLM.contDiff.contDiffOn.comp
        ((ContinuousLinearMap.apply ℝ ℝ (eVec 2 1)).contDiff.contDiffOn.comp hfdχ (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
      have hF0 := Complex.conjCLE.contDiff.contDiffOn.comp
        ((ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).contDiff.contDiffOn.comp hfdF (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
      have hF1 := Complex.conjCLE.contDiff.contDiffOn.comp
        ((ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).contDiff.contDiffOn.comp hfdF (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
      have hcr : ContDiffOn ℝ (⊤ : ℕ∞) (crossChart (χ i) c' hc') c'.target :=
        (hχ1.mul ((hF_cd c' hc').mul hF0)).sub (hχ0.mul ((hF_cd c' hc').mul hF1))
      exact hcr.comp (contDiffOn_fst (s := c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (fun _ hp => hp.1)
  -- Step A: `S z = ∑ i, (χ i (utProj M z) : ℂ) * S z` and `∑ i, ω i z = 0` everywhere on `SM°`!
  have hS_split : S = fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * S z := by
    ext z
    by_cases hz : distToSigma M (utProj M z) < δ / 2
    · have hS0 : S z = 0 := by
        set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
        have hop : IsOpen (c₀.target ∩ c₀.invFun ⁻¹' { x : M.core.Carrier | regularScale x M.core.Sigma < δ }) :=
          c₀.continuousOn_invFun.isOpen_inter_preimage c₀.isOpen_target
            (isOpen_lt (continuous_regularScale_pt M.core.Sigma) continuous_const)
        have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ c₀.invFun ⁻¹' { x | regularScale x M.core.Sigma < δ } := by
          refine ⟨c₀.mapsTo hx₀, ?_⟩; rw [Set.mem_preimage, Set.mem_setOf_eq, c₀.left_inv _ hx₀]
          unfold distToSigma at hz; linarith
        have hev0 : F c₀ hc₀ =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
          filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt, hyd⟩; exact hsupp c₀ hc₀ y' hyt hyd
        change fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1)) -
          fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0)) = 0
        rw [hev0.fderiv_eq]; simp
      rw [hS0]; exact (Finset.sum_eq_zero fun i _ => by simp).symm
    · have hmemK : (utProj M z).1 ∈ K := by
        unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK, Complex.ofReal_one, one_mul]
  have hω_sum_zero : ∀ z : UnitTangent M, ∑ i : Fin N, ω i z = 0 := by
    intro z
    set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
    by_cases hz : distToSigma M (utProj M z) < 3 * δ / 4
    · refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : F c₀ hc₀ (c₀.toFun (utProj M z).1) = 0 := by
        refine hsupp c₀ hc₀ _ (c₀.mapsTo hx₀) ?_
        rw [c₀.left_inv _ hx₀]; unfold distToSigma at hz; linarith
      change ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 1) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0))) -
        ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 0) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1))) = 0
      rw [h0]; simp
    · -- On a neighborhood of `c₀ (utProj z)`, `∑ i, chartScalarR c₀ (χ i) y' = 1`, so its `fderiv` is `0`!
      have hop : IsOpen (c₀.target ∩ c₀.invFun ⁻¹' { x : M.core.Carrier | δ / 2 < regularScale x M.core.Sigma }) :=
        c₀.continuousOn_invFun.isOpen_inter_preimage c₀.isOpen_target
          (isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma))
      have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ c₀.invFun ⁻¹' { x | δ / 2 < regularScale x M.core.Sigma } := by
        refine ⟨c₀.mapsTo hx₀, ?_⟩; rw [Set.mem_preimage, Set.mem_ofPred_eq, c₀.left_inv _ hx₀]
        unfold distToSigma at hz; linarith [not_lt.mp hz]
      have hev1 : (fun y' => ∑ i : Fin N, chartScalarR M c₀ (χ i) y') =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => (1 : ℝ) := by
        filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt, hyd⟩
        simp only [chartScalarR, hyt, ↓reduceDIte]
        have hmemK' : (⟨c₀.invFun y', Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo hyt)⟩ : MReg M).1 ∈ K := by
          show δ / 2 ≤ regularScale (c₀.invFun y') M.core.Sigma
          exact le_of_lt hyd
        exact hχ_sum ⟨c₀.invFun y', Set.disjoint_left.mp c₀.disjoint_sigma (c₀.invMapsTo hyt)⟩ hmemK'
      have hdiff_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          DifferentiableAt ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) := fun i _ =>
        (((hχ_sm i).2 c₀ hc₀).contDiffAt (c₀.isOpen_target.mem_nhds (c₀.mapsTo hx₀))).differentiableAt (by simp)
      have hfd0 : ∀ a : Fin 2, ∑ i : Fin N, fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 a) = 0 := by
        intro a
        have h1 : (∑ i : Fin N, fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1)) (eVec 2 a) =
            ∑ i : Fin N, fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 a) :=
          map_sum (ContinuousLinearMap.apply ℝ ℝ (eVec 2 a)) _ _
        rw [← h1, ← fderiv_fun_sum hdiff_i, hev1.fderiv_eq]; simp
      change ∑ i : Fin N,
        (((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 1) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0))) -
         ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 0) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1)))) = 0
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
        hfd0 0, hfd0 1, Complex.ofReal_zero, zero_mul, sub_self]
  -- Step B: For each chart `c i`, `∫ z, (χ i (utProj z) : ℂ) * S z ∂ν = ∫ z, ω i z ∂ν` by `ibp_euclidean` + `∂₀∂₁ = ∂₁∂₀`!
  have hterm_eq : ∀ i : Fin N,
      ∫ z : UnitTangent M, (χ i (utProj M z) : ℂ) * S z ∂ν = ∫ z : UnitTangent M, ω i z ∂ν := by
    intro i
    have hsupp_χ : ∀ z : UnitTangent M, (utProj M z).1 ∉ (c i).source → χ i (utProj M z) = 0 := fun z hz =>
      hχ_supp i (utProj M z) (by rintro ⟨y', hy', heq⟩; exact hz (heq ▸ (c i).invMapsTo (hball i (Metric.ball_subset_closedBall hy'))))
    have hsupp_ω : ∀ z : UnitTangent M, (utProj M z).1 ∉ (c i).source → ω i z = 0 := by
      intro z hz_not
      set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
      have hK_i : IsCompact ((c i).invFun '' Metric.closedBall (y i) (r i)) :=
        (isCompact_closedBall (y i) (r i)).image_of_continuousOn ((c i).continuousOn_invFun.mono (hball i))
      have hnot_Ki : (utProj M z).1 ∉ (c i).invFun '' Metric.closedBall (y i) (r i) := by
        rintro ⟨y', hy', heq⟩; exact hz_not (heq ▸ (c i).invMapsTo (hball i hy'))
      have hop : IsOpen (c₀.target ∩ c₀.invFun ⁻¹' ((c i).invFun '' Metric.closedBall (y i) (r i))ᶜ) :=
        c₀.continuousOn_invFun.isOpen_inter_preimage c₀.isOpen_target hK_i.isClosed.isOpen_compl
      have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ c₀.invFun ⁻¹' ((c i).invFun '' Metric.closedBall (y i) (r i))ᶜ := by
        refine ⟨c₀.mapsTo hx₀, ?_⟩; rw [Set.mem_preimage, Set.mem_compl_iff, c₀.left_inv _ hx₀]; exact hnot_Ki
      have hev0 : chartScalarR M c₀ (χ i) =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
        filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt, hynot⟩
        simp only [chartScalarR, hyt, ↓reduceDIte]
        exact hχ_supp i _ fun hm => hynot (Set.image_mono Metric.ball_subset_closedBall hm)
      change ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 1) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 0))) -
        ((fderiv ℝ (chartScalarR M c₀ (χ i)) (c₀.toFun (utProj M z).1) (eVec 2 0) : ℝ) : ℂ) *
          (F c₀ hc₀ (c₀.toFun (utProj M z).1) * conj (fderiv ℝ (F c₀ hc₀) (c₀.toFun (utProj M z).1) (eVec 2 1))) = 0
      rw [hev0.fderiv_eq]; simp
    rw [integral_chart_domain M hne hν_chart (c i) (hc i) _ (fun z hz => by simp [hsupp_χ z hz]),
      integral_chart_domain M hne hν_chart (c i) (hc i) _ hsupp_ω]
    congr 1
    -- Both chart integrals reduce to Euclidean integrals over `ℝ²` (independent of `v ∈ S¹`)!
    have hvol_lt : volume (c i).target < ⊤ := by
      have hA : (c i).toFun '' (c i).source = (c i).target := Set.Subset.antisymm
        (by rintro _ ⟨x, hx, rfl⟩; exact (c i).mapsTo hx)
        (fun y' hy' => ⟨(c i).invFun y', (c i).invMapsTo hy', (c i).right_inv y' hy'⟩)
      rw [← hA, ← M.vol_chart (c i) (hc i) (c i).source (c i).isOpen_source.measurableSet Subset.rfl]
      exact (measure_mono (Set.subset_univ _)).trans_lt (vol_univ_lt_top M hne)
    haveI : IsFiniteMeasure (volume.restrict (c i).target) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
    haveI : IsFiniteMeasure (sphereProbMeasure 2) := isFiniteMeasure_sphereProbMeasure 2
    set μi := (volume.restrict (c i).target).prod (sphereProbMeasure 2)
    have hχS_sm : IsSmoothCompactScalar M (fun z => (χ i (utProj M z) : ℂ) * S z) := by
      refine ⟨?_, fun c' hc' => ?_⟩
      · obtain ⟨δ', hδ', hs'⟩ := hS_sm.1
        exact ⟨δ', hδ', fun z hz => by simp [hs' z hz]⟩
      · have heq : Function.uncurry (chartExtScalar M c' hc' (fun z => (χ i (utProj M z) : ℂ) * S z)) =
            fun p => (chartScalarR M c' (χ i) p.1 : ℂ) * Function.uncurry (chartExtScalar M c' hc' S) p := by
          ext ⟨y', w'⟩; by_cases h : y' ∈ c'.target ∧ w' ≠ 0
          · simp only [Function.uncurry, chartExtScalar, chartScalarR, h.1, h.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl
          · simp [Function.uncurry, chartExtScalar, h]
        rw [heq]
        exact (Complex.ofRealCLM.contDiff.contDiffOn.comp ((hχ_sm i).2 c' hc') (Set.mapsTo_univ _ _)).comp
          (contDiffOn_fst (s := c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (fun _ hp => hp.1) |>.mul (hS_sm.2 c' hc')
    have hiL : Integrable (fun q : EuclideanVec 2 × Metric.sphere (0 : EuclideanVec 2) 1 =>
        if hy : q.1 ∈ (c i).target then (χ i (utProj M (utChartInv M (c i) (hc i) q.1 hy q.2)) : ℂ) *
          S (utChartInv M (c i) (hc i) q.1 hy q.2) else 0) μi := by
      have hm := chartPullbackFn_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactScalar M hχS_sm).toLp _)
      have hae := chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M hχS_sm))
      exact (hm.integrable one_le_two).congr hae
    have hiR : Integrable (fun q : EuclideanVec 2 × Metric.sphere (0 : EuclideanVec 2) 1 =>
        if hy : q.1 ∈ (c i).target then ω i (utChartInv M (c i) (hc i) q.1 hy q.2) else 0) μi := by
      have hm := chartPullbackFn_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactScalar M (hω_sm i)).toLp _)
      have hae := chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (hω_sm i)))
      exact (hm.integrable one_le_two).congr hae
    rw [integral_prod_symm _ hiL, integral_prod_symm _ hiR]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    -- Now we have a pure Euclidean integral over `(c i).target`!
    -- Extend `χ_i` by `0` outside `(c i).target` and multiply `F` by a cutoff equal to `1` on `closedBall (y i) (r i)` —
    -- EVEN SIMPLER: define `h₁ y' := (chartScalarR c_i χ_i y' : ℂ) * F c_i y' * conj (∂₁ F c_i y')`
    -- and `h₀ y' := (chartScalarR c_i χ_i y' : ℂ) * F c_i y' * conj (∂₀ F c_i y')` on ALL of `ℝ²`!
    let χc : EuclideanVec 2 → ℝ := chartScalarR M (c i) (χ i)
    have hχc_supp : ∀ y', y' ∉ Metric.closedBall (y i) (r i) → χc y' = 0 := fun y' hy' => by
      by_cases hyt : y' ∈ (c i).target
      · simp only [χc, chartScalarR, hyt, ↓reduceDIte]
        refine hχ_supp i _ ?_
        rintro ⟨y'', hy'', heq⟩
        have : y'' = y' := by rw [← (c i).right_inv y'' (hball i (Metric.ball_subset_closedBall hy'')), heq, (c i).right_inv y' hyt]
        exact hy' (this ▸ Metric.ball_subset_closedBall hy'')
      · simp [χc, chartScalarR, hyt]
    have hχc_cd : ContDiff ℝ (⊤ : ℕ∞) χc := by
      rw [contDiff_iff_contDiffAt]; intro y'
      by_cases hyt : y' ∈ (c i).target
      · exact ((hχ_sm i).2 (c i) (hc i)).contDiffAt ((c i).isOpen_target.mem_nhds hyt)
      · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
        exact contDiffAt_const.congr_of_eventuallyEq
          (by filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hχc_supp z hz)
    let h0 : EuclideanVec 2 → ℂ := fun y' =>
      if y' ∈ (c i).target then (χc y' : ℂ) * F (c i) (hc i) y' * conj (fderiv ℝ (F (c i) (hc i)) y' (eVec 2 1)) else 0
    let h1 : EuclideanVec 2 → ℂ := fun y' =>
      if y' ∈ (c i).target then (χc y' : ℂ) * F (c i) (hc i) y' * conj (fderiv ℝ (F (c i) (hc i)) y' (eVec 2 0)) else 0
    have hh0_supp_cb : ∀ y', y' ∉ Metric.closedBall (y i) (r i) → h0 y' = 0 := fun y' hy' => by
      by_cases hyt : y' ∈ (c i).target <;> simp [h0, hyt, hχc_supp y' hy']
    have hh1_supp_cb : ∀ y', y' ∉ Metric.closedBall (y i) (r i) → h1 y' = 0 := fun y' hy' => by
      by_cases hyt : y' ∈ (c i).target <;> simp [h1, hyt, hχc_supp y' hy']
    have hh0_supp : HasCompactSupport h0 :=
      (isCompact_closedBall (y i) (r i)).of_isClosed_subset isClosed_closure
        (closure_minimal (fun y' hy' => by by_contra hn; exact hy' (hh0_supp_cb y' hn)) Metric.isClosed_closedBall)
    have hh1_supp : HasCompactSupport h1 :=
      (isCompact_closedBall (y i) (r i)).of_isClosed_subset isClosed_closure
        (closure_minimal (fun y' hy' => by by_contra hn; exact hy' (hh1_supp_cb y' hn)) Metric.isClosed_closedBall)
    have hh0_cd : ContDiff ℝ (1 : WithTop ℕ∞) h0 := by
      rw [contDiff_iff_contDiffAt]; intro y'
      by_cases hyt : y' ∈ (c i).target
      · have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (χc z : ℂ) * F (c i) (hc i) z *
            conj (fderiv ℝ (F (c i) (hc i)) z (eVec 2 1))) y' :=
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp y' hχc_cd.contDiffAt).mul
            ((hF_cd (c i) (hc i)).contDiffAt ((c i).isOpen_target.mem_nhds hyt))).mul
            (Complex.conjCLE.contDiff.contDiffAt.comp _
              (((ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).contDiff.contDiffOn.comp
                ((hF_cd (c i) (hc i)).fderiv_of_isOpen (c i).isOpen_target le_rfl) (Set.mapsTo_univ _ _)).contDiffAt
                ((c i).isOpen_target.mem_nhds hyt)))
        exact (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq
          (by filter_upwards [(c i).isOpen_target.mem_nhds hyt] with z hz; simp [h0, hz])
      · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
        exact contDiffAt_const.congr_of_eventuallyEq
          (by filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hh0_supp_cb z hz)
    have hh1_cd : ContDiff ℝ (1 : WithTop ℕ∞) h1 := by
      rw [contDiff_iff_contDiffAt]; intro y'
      by_cases hyt : y' ∈ (c i).target
      · have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (χc z : ℂ) * F (c i) (hc i) z *
            conj (fderiv ℝ (F (c i) (hc i)) z (eVec 2 0))) y' :=
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp y' hχc_cd.contDiffAt).mul
            ((hF_cd (c i) (hc i)).contDiffAt ((c i).isOpen_target.mem_nhds hyt))).mul
            (Complex.conjCLE.contDiff.contDiffAt.comp _
              (((ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).contDiff.contDiffOn.comp
                ((hF_cd (c i) (hc i)).fderiv_of_isOpen (c i).isOpen_target le_rfl) (Set.mapsTo_univ _ _)).contDiffAt
                ((c i).isOpen_target.mem_nhds hyt)))
        exact (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq
          (by filter_upwards [(c i).isOpen_target.mem_nhds hyt] with z hz; simp [h1, hz])
      · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
        exact contDiffAt_const.congr_of_eventuallyEq
          (by filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hh1_supp_cb z hz)
    have hz0 := integral_fderiv_eq_zero_of_hasCompactSupport hh0_cd hh0_supp (eVec 2 0)
    have hz1 := integral_fderiv_eq_zero_of_hasCompactSupport hh1_cd hh1_supp (eVec 2 1)
    -- Pointwise on `ℝ²`, `fderiv h0 (eVec 2 0) - fderiv h1 (eVec 2 1)` equals
    -- `indicator (c i).target (χc * skewChart - crossChart)` because the mixed second derivatives CANCEL!
    have hdiff_pt : ∀ y' : EuclideanVec 2,
        fderiv ℝ h0 y' (eVec 2 0) - fderiv ℝ h1 y' (eVec 2 1) =
          (c i).target.indicator (fun z => (χc z : ℂ) * skewChart (c i) (hc i) z - crossChart (χ i) (c i) (hc i) z) y' := by
      intro y'
      by_cases hyt : y' ∈ (c i).target
      · rw [Set.indicator_of_mem hyt]
        have hF_c2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (F (c i) (hc i)) y' :=
          ((hF_cd (c i) (hc i)).contDiffAt ((c i).isOpen_target.mem_nhds hyt)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hF_d : DifferentiableAt ℝ (F (c i) (hc i)) y' := hF_c2.differentiableAt (by norm_num)
        have hχ_d : DifferentiableAt ℝ χc y' := hχc_cd.contDiffAt.differentiableAt (by simp)
        have hχC_d : HasFDerivAt (fun z => (χc z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ χc y')) y' :=
          Complex.ofRealCLM.hasFDerivAt.comp y' hχ_d.hasFDerivAt
        have hFfd_d : DifferentiableAt ℝ (fderiv ℝ (F (c i) (hc i))) y' :=
          (hF_c2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
        have hFd0_d : DifferentiableAt ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)) y' :=
          (ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).differentiableAt.comp y' hFfd_d
        have hFd1_d : DifferentiableAt ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)) y' :=
          (ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).differentiableAt.comp y' hFfd_d
        have hFd0_conj : HasFDerivAt (fun z => conj (fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)) y')) y' :=
          Complex.conjCLE.hasFDerivAt.comp y' hFd0_d.hasFDerivAt
        have hFd1_conj : HasFDerivAt (fun z => conj (fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)) y')) y' :=
          Complex.conjCLE.hasFDerivAt.comp y' hFd1_d.hasFDerivAt
        -- Symmetry of mixed second derivatives: `∂₀ (∂₁ F) = ∂₁ (∂₀ F)`!
        have hsymm : fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)) y' (eVec 2 0) =
            fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)) y' (eVec 2 1) := by
          have hs := hF_c2.isSymmSndFDerivAt (by norm_num)
          have hL0 : fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)) y' (eVec 2 0) =
              fderiv ℝ (fderiv ℝ (F (c i) (hc i))) y' (eVec 2 0) (eVec 2 1) := by
            have h1 := ((ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).hasFDerivAt.comp y' hFfd_d.hasFDerivAt).fderiv
            exact congrArg (fun L : EuclideanVec 2 →L[ℝ] ℂ => L (eVec 2 0)) h1
          have hL1 : fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)) y' (eVec 2 1) =
              fderiv ℝ (fderiv ℝ (F (c i) (hc i))) y' (eVec 2 1) (eVec 2 0) := by
            have h1 := ((ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).hasFDerivAt.comp y' hFfd_d.hasFDerivAt).fderiv
            exact congrArg (fun L : EuclideanVec 2 →L[ℝ] ℂ => L (eVec 2 1)) h1
          rw [hL0, hL1]
          exact hs.eq (eVec 2 0) (eVec 2 1)
        have hev_h0 : h0 =ᶠ[𝓝 y'] fun z => ((χc z : ℂ) * F (c i) (hc i) z) * conj (fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)) := by
          filter_upwards [(c i).isOpen_target.mem_nhds hyt] with z hz; simp [h0, hz]
        have hev_h1 : h1 =ᶠ[𝓝 y'] fun z => ((χc z : ℂ) * F (c i) (hc i) z) * conj (fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)) := by
          filter_upwards [(c i).isOpen_target.mem_nhds hyt] with z hz; simp [h1, hz]
        have hprod_d := hχC_d.fun_mul hF_d.hasFDerivAt
        have hdh0 : fderiv ℝ h0 y' (eVec 2 0) =
            ((χc y' : ℂ) * F (c i) (hc i) y') * conj (fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 1)) y' (eVec 2 0)) +
            conj (fderiv ℝ (F (c i) (hc i)) y' (eVec 2 1)) *
              ((χc y' : ℂ) * fderiv ℝ (F (c i) (hc i)) y' (eVec 2 0) + F (c i) (hc i) y' * (fderiv ℝ χc y' (eVec 2 0) : ℂ)) := by
          rw [hev_h0.fderiv_eq, (hprod_d.fun_mul hFd1_conj).fderiv]; rfl
        have hdh1 : fderiv ℝ h1 y' (eVec 2 1) =
            ((χc y' : ℂ) * F (c i) (hc i) y') * conj (fderiv ℝ (fun z => fderiv ℝ (F (c i) (hc i)) z (eVec 2 0)) y' (eVec 2 1)) +
            conj (fderiv ℝ (F (c i) (hc i)) y' (eVec 2 0)) *
              ((χc y' : ℂ) * fderiv ℝ (F (c i) (hc i)) y' (eVec 2 1) + F (c i) (hc i) y' * (fderiv ℝ χc y' (eVec 2 1) : ℂ)) := by
          rw [hev_h1.fderiv_eq, (hprod_d.fun_mul hFd0_conj).fderiv]; rfl
        rw [hdh0, hdh1, hsymm]
        simp only [skewChart, crossChart, χc]
        ring
      · rw [Set.indicator_of_notMem hyt]
        have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
        have hev0 : h0 =ᶠ[𝓝 y'] fun _ => 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hh0_supp_cb z hz
        have hev1 : h1 =ᶠ[𝓝 y'] fun _ => 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hh1_supp_cb z hz
        rw [hev0.fderiv_eq, hev1.fderiv_eq]; simp
    -- Integrate `hdiff_pt` over `ℝ²` to get `∫ in (c i).target, χc * skewChart = ∫ in (c i).target, crossChart`!
    have hi_h0 : Integrable (fun y' => fderiv ℝ h0 y' (eVec 2 0)) volume :=
      ((ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).continuous.comp (hh0_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
        ((hh0_supp.fderiv ℝ).comp_left rfl)
    have hi_h1 : Integrable (fun y' => fderiv ℝ h1 y' (eVec 2 1)) volume :=
      ((ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).continuous.comp (hh1_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
        ((hh1_supp.fderiv ℝ).comp_left rfl)
    have hint_diff0 : ∫ y' in (c i).target, ((χc y' : ℂ) * skewChart (c i) (hc i) y' - crossChart (χ i) (c i) (hc i) y') ∂volume = 0 := by
      rw [← integral_indicator (c i).isOpen_target.measurableSet]
      have heq : (c i).target.indicator (fun z => (χc z : ℂ) * skewChart (c i) (hc i) z - crossChart (χ i) (c i) (hc i) z) =
          fun y' => fderiv ℝ h0 y' (eVec 2 0) - fderiv ℝ h1 y' (eVec 2 1) := (funext hdiff_pt).symm
      rw [heq, integral_sub hi_h0 hi_h1, hz0, hz1, sub_self]
    have hL_match : ∫ y' in (c i).target,
          (if hy : y' ∈ (c i).target then (χ i (utProj M (utChartInv M (c i) (hc i) y' hy v)) : ℂ) *
            S (utChartInv M (c i) (hc i) y' hy v) else 0) ∂volume =
        ∫ y' in (c i).target, (χc y' : ℂ) * skewChart (c i) (hc i) y' ∂volume := by
      refine setIntegral_congr_fun (c i).isOpen_target.measurableSet fun y' hy' => ?_
      simp only [hy', ↓reduceDIte, χc, chartScalarR, S]
      congr 1
      set x' : MReg M := ⟨(c i).invFun y', Set.disjoint_left.mp (c i).disjoint_sigma ((c i).invMapsTo hy')⟩
      have hinv := hskew_inv (frameChart M x') (frameChart_mem M x') (c i) (hc i) x'
        (mem_frameChart_source M x') ((c i).invMapsTo hy')
      rw [(c i).right_inv y' hy'] at hinv
      exact hinv.symm
    have hR_match : ∫ y' in (c i).target,
          (if hy : y' ∈ (c i).target then ω i (utChartInv M (c i) (hc i) y' hy v) else 0) ∂volume =
        ∫ y' in (c i).target, crossChart (χ i) (c i) (hc i) y' ∂volume := by
      refine setIntegral_congr_fun (c i).isOpen_target.measurableSet fun y' hy' => ?_
      simp only [hy', ↓reduceDIte, ω]
      set x' : MReg M := ⟨(c i).invFun y', Set.disjoint_left.mp (c i).disjoint_sigma ((c i).invMapsTo hy')⟩
      have hinv := hcross_inv (χ i) (hχ_sm i) (frameChart M x') (frameChart_mem M x') (c i) (hc i) x'
        (mem_frameChart_source M x') ((c i).invMapsTo hy')
      rw [(c i).right_inv y' hy'] at hinv
      exact hinv.symm
    rw [hL_match, hR_match]
    have hi_L : IntegrableOn (fun y' => (χc y' : ℂ) * skewChart (c i) (hc i) y') (c i).target volume := by
      have hcont : Continuous (fun y' : EuclideanVec 2 => (c i).target.indicator (fun z => (χc z : ℂ) * skewChart (c i) (hc i) z) y') := by
        rw [continuous_iff_continuousAt]; intro y'
        by_cases hyt : y' ∈ (c i).target
        · have hfd_on : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (F (c i) (hc i))) (c i).target :=
            (hF_cd (c i) (hc i)).fderiv_of_isOpen (c i).isOpen_target le_rfl
          have hfd := hfd_on.contDiffAt ((c i).isOpen_target.mem_nhds hyt)
          have hd0 := (ContinuousLinearMap.apply ℝ ℂ (eVec 2 0)).contDiff.contDiffAt.comp y' hfd
          have hd1 := (ContinuousLinearMap.apply ℝ ℂ (eVec 2 1)).contDiff.contDiffAt.comp y' hfd
          have hsk : ContDiffAt ℝ (⊤ : ℕ∞) (skewChart (c i) (hc i)) y' :=
            (hd0.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ hd1)).sub
              (hd1.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ hd0))
          exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp y' hχc_cd.contDiffAt).mul hsk).continuousAt.congr
            (by filter_upwards [(c i).isOpen_target.mem_nhds hyt] with z hz; simp [Set.indicator_of_mem hz])
        · have hnot : y' ∉ Metric.closedBall (y i) (r i) := fun hm => hyt (hball i hm)
          exact (continuousAt_const (y := (0 : ℂ))).congr
            (by filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
                by_cases hzt : z ∈ (c i).target
                · simp [Set.indicator_of_mem hzt, hχc_supp z hz]
                · simp [Set.indicator_of_notMem hzt])
      have hsupp_ind : HasCompactSupport (fun y' => (c i).target.indicator (fun z => (χc z : ℂ) * skewChart (c i) (hc i) z) y') :=
        (isCompact_closedBall (y i) (r i)).of_isClosed_subset isClosed_closure
          (closure_minimal (fun y' hy' => by
            by_contra hn; apply hy'
            by_cases hyt : y' ∈ (c i).target
            · simp [Set.indicator_of_mem hyt, hχc_supp y' hn]
            · simp [Set.indicator_of_notMem hyt]) Metric.isClosed_closedBall)
      exact (hcont.integrable_of_hasCompactSupport hsupp_ind).integrableOn.congr_fun
        (fun y' hy' => Set.indicator_of_mem hy' _) (c i).isOpen_target.measurableSet
    have hi_R : IntegrableOn (crossChart (χ i) (c i) (hc i)) (c i).target volume := by
      have hdiff_int : IntegrableOn (fun y' => (χc y' : ℂ) * skewChart (c i) (hc i) y' - crossChart (χ i) (c i) (hc i) y')
          (c i).target volume :=
        (hi_h0.sub hi_h1).integrableOn.congr_fun (fun y' hy' => by
          dsimp only [Pi.sub_apply]
          have := hdiff_pt y'; rwa [Set.indicator_of_mem hy'] at this) (c i).isOpen_target.measurableSet
      exact (hi_L.sub hdiff_int).congr_fun (fun y' _ => by dsimp only [Pi.sub_apply]; ring) (c i).isOpen_target.measurableSet
    rw [integral_sub hi_L hi_R] at hint_diff0
    exact sub_eq_zero.mp hint_diff0
  -- Combine Steps A and B: `∫ S = ∑ i, ∫ χ_i S = ∑ i, ∫ ω_i = ∫ ∑ i, ω_i = 0`!
  refine ⟨hS_sm, ?_⟩
  change ∫ z, S z ∂ν = 0
  have hχ_int : ∀ i : Fin N, Integrable (fun z => (χ i (utProj M z) : ℂ) * S z) ν := fun i => by
    have hS_int : Integrable S ν := (memLp_of_isSmoothCompactScalar (ν := ν) M hS_sm).integrable one_le_two
    have hcont : Continuous (fun z : UnitTangent M => (χ i (utProj M z) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_of_isSmoothCompactOnM M (hχ_sm i)).comp (continuous_utProj M))
    exact (hS_int.norm.mono' (hcont.aestronglyMeasurable.mul hS_int.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        dsimp only [Pi.mul_apply]; rw [norm_mul]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_bd i _).1]; exact (hχ_bd i _).2)).congr
      (Eventually.of_forall fun _ => rfl)
  have hω_int : ∀ i : Fin N, Integrable (ω i) ν := fun i =>
    (memLp_of_isSmoothCompactScalar M (hω_sm i)).integrable one_le_two
  calc ∫ z, S z ∂ν = ∫ z, (∑ i : Fin N, (χ i (utProj M z) : ℂ) * S z) ∂ν := by rw [← hS_split]
    _ = ∑ i : Fin N, ∫ z, (χ i (utProj M z) : ℂ) * S z ∂ν :=
        integral_sum_finset _ _ fun i _ => hχ_int i
    _ = ∑ i : Fin N, ∫ z, ω i z ∂ν := Finset.sum_congr rfl fun i _ => hterm_eq i
    _ = ∫ z, (∑ i : Fin N, ω i z) ∂ν :=
        (integral_sum_finset _ _ fun i _ => hω_int i).symm
    _ = 0 := by simp_rw [hω_sum_zero, integral_zero]

end WirtingerStokes

/-! ### Part 5: Dimension `d = 2` Smooth Mode Identities `(P2-d2)` -/

section ModeIdentitiesD2

variable (M : FlatConeMfd 2 (le_refl 2))
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma 2) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec 2 × Metric.sphere (0 : EuclideanVec 2) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure 2)) A))

include hne hν_chart

/-- **Dimension `d = 2`, degree `j = 0` identity:** `‖smGradX M u‖² = 2 ‖vecXp M 0 (smGradX M u)‖²`. -/
theorem smooth_mode_P2_d2_j0 (u : SmoothScalarSubmodule M ν) (hu : u.1 ∈ harmSubspace M 0) :
    ‖smGradX M u‖ ^ 2 = 2 * ‖vecXp M 0 (smGradX M u)‖ ^ 2 := by
  have hP1 := smooth_mode_P1 M hne hν_chart u hu
  have hpyth := norm_sq_eq_vecGeodesicX_add_vecGradPerp M (smGradX M u)
  set hmode := smoothHarmonicMode M hne hν_chart u hu
  have hXm0 : vecXm M 0 (smGradX M u) = 0 := by simp [vecXm]
  have hX_eq : vecGeodesicX M (smGradX M u) = vecXp M 0 (smGradX M u) := by
    rw [vecGeodesicX_smGradX M hne hν_chart u]
    have hsp := congrArg Subtype.val hmode.X_split
    rw [Submodule.coe_add] at hsp
    change (smX M hne hν_chart u).1 = hmode.Xp.1 + hmode.Xm.1 at hsp
    rw [smoothHarmonicMode_Xp_val M hne hν_chart u hu,
      smoothHarmonicMode_Xm_val M hne hν_chart u hu, hXm0, add_zero] at hsp
    exact hsp
  rw [hXm0, norm_zero, zero_pow two_ne_zero] at hP1
  rw [hX_eq] at hpyth
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_ofNat] at hP1
  linarith

/-- **Dimension `d = 2`, degree `j ≥ 1` identities `(P2-d2)` (Lemma 3.1(d), eq. (3.14)):**
    1. `‖smGradX M u‖² = 4 * ‖vecXp M j (smGradX M u)‖²` for all `j ≥ 1`, and
    2. `‖vecXp M j (smGradX M u)‖² = ‖vecXm M j (smGradX M u)‖²` for all `j ≥ 2`! -/
theorem smooth_mode_P2_d2 {j : ℕ} (hj : 1 ≤ j)
    (u : SmoothScalarSubmodule M ν) (hu : u.1 ∈ harmSubspace M j) :
    ‖smGradX M u‖ ^ 2 = 4 * ‖vecXp M j (smGradX M u)‖ ^ 2 ∧
    (2 ≤ j → ‖vecXp M j (smGradX M u)‖ ^ 2 = ‖vecXm M j (smGradX M u)‖ ^ 2) := by
  haveI : IsFiniteMeasure (sphereProbMeasure 2) := isFiniteMeasure_sphereProbMeasure 2
  haveI : (sphereProbMeasure 2).IsOpenPosMeasure := isOpenPosMeasure_sphereProbMeasure_of_neZero
  set u_rep := smRep M u
  have hu_sm := smRep_smooth M u
  have hrep_u := smRep_eq_rawProjHarmonic_of_mem M hne hν_chart hu
  -- Define chart Fourier coefficients `A c hc y` (for `(v₀ + i v₁)^j`) and `B c hc y` (for `(v₀ - i v₁)^j`)
  let A : ∀ c : FlatChart M.core.Carrier M.core.Sigma 2, c ∈ M.charts → EuclideanVec 2 → ℂ := fun c hc y =>
    ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
      (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j * chartExtScalar M c hc u_rep y v.1
      ∂(sphereProbMeasure 2)
  let B : ∀ c : FlatChart M.core.Carrier M.core.Sigma 2, c ∈ M.charts → EuclideanVec 2 → ℂ := fun c hc y =>
    ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
      (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j * chartExtScalar M c hc u_rep y v.1
      ∂(sphereProbMeasure 2)
  -- 1. Smoothness of `A` and `B` on `c.target` (by `contDiffOn_integral_sphere`)
  have hA_cd : ∀ c hc, ContDiffOn ℝ (⊤ : ℕ∞) (A c hc) c.target := fun c hc => by
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun y w => (((w 0 : ℝ) : ℂ) - Complex.I * ((w 1 : ℝ) : ℂ)) ^ j * chartExtScalar M c hc u_rep y w)
        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) := by
      have hp : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanVec 2 => (((w 0 : ℝ) : ℂ) - Complex.I * ((w 1 : ℝ) : ℂ)) ^ j) := by
        have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanVec 2 => ((w 0 : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanVec 2 => ((w 1 : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        exact (h0.sub (contDiff_const.mul h1)).pow j
      exact (hp.contDiffOn.comp (contDiffOn_snd (s := c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (Set.mapsTo_univ _ _)).mul
        (hu_sm.2 c hc)
    exact contDiffOn_integral_sphere c.isOpen_target hF_cd
  have hB_cd : ∀ c hc, ContDiffOn ℝ (⊤ : ℕ∞) (B c hc) c.target := fun c hc => by
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun y w => (((w 0 : ℝ) : ℂ) + Complex.I * ((w 1 : ℝ) : ℂ)) ^ j * chartExtScalar M c hc u_rep y w)
        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) := by
      have hp : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanVec 2 => (((w 0 : ℝ) : ℂ) + Complex.I * ((w 1 : ℝ) : ℂ)) ^ j) := by
        have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanVec 2 => ((w 0 : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanVec 2 => ((w 1 : ℝ) : ℂ)) :=
          Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        exact (h0.add (contDiff_const.mul h1)).pow j
      exact (hp.contDiffOn.comp (contDiffOn_snd (s := c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (Set.mapsTo_univ _ _)).mul
        (hu_sm.2 c hc)
    exact contDiffOn_integral_sphere c.isOpen_target hF_cd
  -- 2. Exact chart expansion: `chartExtScalar c u_rep y v = A c y * (v₀ + i v₁)^j + B c y * (v₀ - i v₁)^j`!
  have hu_expand : ∀ c hc, ∀ y ∈ c.target, ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
      chartExtScalar M c hc u_rep y v.1 =
        A c hc y * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
        B c hc y * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j := by
    intro c hc y hy v
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv0 : v.1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    -- Every `harmBasisPoly 2 j α` is a linear combination of `zPlusPoly ^ j` and `zMinusPoly ^ j`!
    have hex : ∃ a b : ℂ, ∀ w : Metric.sphere (0 : EuclideanVec 2) 1,
        chartExtScalar M c hc u_rep y w.1 =
          a * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j +
          b * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j := by
      let c_α : Fin (harmDim 2 j) → ℂ := fun α =>
        ∫ w : Metric.sphere (0 : EuclideanVec 2) 1,
          conj (evalPolyVec (harmBasisPoly 2 j α) w.1) * chartExtScalar M c hc u_rep y w.1 ∂(sphereProbMeasure 2)
      let a_α : Fin (harmDim 2 j) → ℂ := fun α =>
        Classical.choose (homogHarmonicPoly_two_span hj (harmBasisPoly_mem 2 j α))
      let b_α : Fin (harmDim 2 j) → ℂ := fun α =>
        Classical.choose (Classical.choose_spec (homogHarmonicPoly_two_span hj (harmBasisPoly_mem 2 j α)))
      have hab_eq : ∀ α, harmBasisPoly 2 j α = a_α α • zPlusPoly ^ j + b_α α • zMinusPoly ^ j :=
        fun α => Classical.choose_spec (Classical.choose_spec (homogHarmonicPoly_two_span hj (harmBasisPoly_mem 2 j α)))
      refine ⟨∑ α, c_α α * a_α α, ∑ α, c_α α * b_α α, fun w => ?_⟩
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hw0 : w.1 ≠ 0 := fun h => by rw [h, norm_zero] at hw1; norm_num at hw1
      conv_lhs => rw [show u_rep = rawProjHarmonic M j u_rep from hrep_u]
      rw [chartExtScalar_rawProjHarmonic M hu_sm hc hy hw0]
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hhom1 : homogZeroExt j (harmBasisPoly 2 j α) w.1 = evalPolyVec (harmBasisPoly 2 j α) w.1 := by
        simp [homogZeroExt, hw1]
      rw [hhom1]
      have hev_α : evalPolyVec (harmBasisPoly 2 j α) w.1 =
          a_α α * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j +
          b_α α * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j := by
        rw [hab_eq α]
        simp only [evalPolyVec, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
        change a_α α * evalPolyVec (zPlusPoly ^ j) w.1 + b_α α * evalPolyVec (zMinusPoly ^ j) w.1 = _
        rw [evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow]
      rw [hev_α]; change c_α α * _ = _; ring
    obtain ⟨a, b, hab⟩ := hex
    have hA_eq : A c hc y = a := by
      simp only [A, hab]
      have hmul : ∀ w : Metric.sphere (0 : EuclideanVec 2) 1,
          (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j *
            (a * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j +
             b * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j) =
          a + b * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j) := fun w => by
        have h1 : (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j *
            (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j = 1 := by
          rw [← mul_pow, mul_comm, sphere2_zPlus_mul_zMinus, one_pow]
        have h2 : (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j *
            (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j =
            (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j) := by
          rw [← pow_add, two_mul]
        linear_combination a * h1 + b * h2
      simp_rw [hmul]
      have hint_m : Integrable (fun w : Metric.sphere (0 : EuclideanVec 2) 1 =>
          b * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j)) (sphereProbMeasure 2) := by
        have hc_m : Continuous (fun w : Metric.sphere (0 : EuclideanVec 2) 1 =>
            b * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j)) :=
          continuous_const.mul ((polyToSphereC (zMinusPoly ^ (2 * j))).continuous.congr fun w =>
            by simp [polyToSphereC, evalPolyVec_zMinusPoly_pow])
        exact hc_m.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add (integrable_const a) hint_m, integral_const, integral_const_mul,
        integral_sphere2_zMinus_pow_eq_zero (by omega), mul_zero, add_zero]
      have hprob : (sphereProbMeasure 2).real Set.univ = 1 := by
        rw [Measure.real, measure_univ, ENNReal.toReal_one]
      rw [hprob, one_smul]
    have hB_eq : B c hc y = b := by
      simp only [B, hab]
      have hmul : ∀ w : Metric.sphere (0 : EuclideanVec 2) 1,
          (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j *
            (a * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j +
             b * (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j) =
          a * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j) + b := fun w => by
        have h1 : (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j *
            (((w.1 0 : ℝ) : ℂ) - Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j = 1 := by
          rw [← mul_pow, sphere2_zPlus_mul_zMinus, one_pow]
        have h2 : (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j *
            (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ j =
            (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j) := by
          rw [← pow_add, two_mul]
        linear_combination a * h2 + b * h1
      simp_rw [hmul]
      have hint_p : Integrable (fun w : Metric.sphere (0 : EuclideanVec 2) 1 =>
          a * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j)) (sphereProbMeasure 2) := by
        have hc_p : Continuous (fun w : Metric.sphere (0 : EuclideanVec 2) 1 =>
            a * (((w.1 0 : ℝ) : ℂ) + Complex.I * ((w.1 1 : ℝ) : ℂ)) ^ (2 * j)) :=
          continuous_const.mul ((polyToSphereC (zPlusPoly ^ (2 * j))).continuous.congr fun w =>
            by simp [polyToSphereC, evalPolyVec_zPlusPoly_pow])
        exact hc_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add hint_p (integrable_const b), integral_const, integral_const_mul,
        integral_sphere2_zPlus_pow_eq_zero (by omega), mul_zero, zero_add]
      have hprob : (sphereProbMeasure 2).real Set.univ = 1 := by
        rw [Measure.real, measure_univ, ENNReal.toReal_one]
      rw [hprob, one_smul]
    rw [hA_eq, hB_eq, hab v]
  -- 3. `SO(2)` phase transition for `A` and `B`, and compact support away from `Σ`!
  have hAB_supp : ∀ (sgn : Bool), ∃ δ > 0, ∀ c hc, ∀ y ∈ c.target,
      regularScale (c.invFun y) M.core.Sigma < δ →
        (if sgn then A c hc y else B c hc y) = 0 := fun sgn => by
    obtain ⟨δ, hδ, hs⟩ := hu_sm.1
    refine ⟨δ, hδ, fun c hc y hy hdist => ?_⟩
    have hzero_slice : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1, chartExtScalar M c hc u_rep y v.1 = 0 := fun v => by
      rw [chartExtScalar_unit M c hc u_rep hy v]
      exact hs _ hdist
    split_ifs <;> simp [A, B, hzero_slice]
  have hA_tr : ∀ c₁ hc₁ c₂ hc₂ (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source),
      ∃ (t : EuclideanVec 2) (μ : ℂ), ‖μ‖ = 1 ∧
        c₂.toFun x.1 = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun x.1) + t ∧
        (fun y => A c₂ hc₂ (orthApply (chartRot M c₁ c₂ x.1) y + t)) =ᶠ[𝓝 (c₁.toFun x.1)]
          fun y => μ * A c₁ hc₁ y := by
    intro c₁ hc₁ c₂ hc₂ x hx₁ hx₂
    set R := chartRot M c₁ c₂ x.1
    obtain ⟨t, haff, hev_nhds⟩ := chartExt_transition_nhds M hc₁ hc₂ hx₁ hx₂
    obtain ⟨hab, hRform⟩ := so2_matrix_form (chartRot_mem_SO M hc₁ hc₂ hx₁ hx₂)
    set a := orthApply R (eVec 2 0) 0; set b := orthApply R (eVec 2 0) 1
    set ζ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      have hsq : ‖ζ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [ζ]; nlinarith [hab]
      nlinarith [norm_nonneg ζ]
    refine ⟨t, conj ζ ^ j, by rw [norm_pow, Complex.norm_conj, hζ_norm, one_pow], haff, ?_⟩
    filter_upwards [hev_nhds] with y ⟨hy₁, hy₂, hinv⟩
    simp only [A]
    have hmp : MeasurePreserving (orthSphereMeasurableEquiv R) (sphereProbMeasure 2) (sphereProbMeasure 2) :=
      haar_measurePreserving_orthSphereMap R
    rw [← hmp.integral_comp' (g := fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
      (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j * chartExtScalar M c₂ hc₂ u_rep (orthApply R y + t) v.1),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
    have hRv0 : orthApply R v.1 ≠ 0 := fun h => hv0 (by
      have := haar_orthApply_norm R v.1; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
    have hu_eq : chartExtScalar M c₂ hc₂ u_rep (orthApply R y + t) (orthApply R v.1) =
        chartExtScalar M c₁ hc₁ u_rep y v.1 := by
      dsimp only [R] at hRv0 ⊢
      simp only [chartExtScalar, hy₁, hy₂, hv0, hRv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
      rw [(hinv v.1 hv0).1]
    have hrot_m : ((orthApply R v.1 0 : ℝ) : ℂ) - Complex.I * ((orthApply R v.1 1 : ℝ) : ℂ) =
        conj ζ * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) := by
      rw [(hRform v.1).1, (hRform v.1).2]
      simp only [ζ, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    change (((orthApply R v.1 0 : ℝ) : ℂ) - Complex.I * ((orthApply R v.1 1 : ℝ) : ℂ)) ^ j *
        chartExtScalar M c₂ hc₂ u_rep (orthApply R y + t) (orthApply R v.1) = _
    rw [hrot_m, mul_pow, hu_eq]; ring
  have hB_tr : ∀ c₁ hc₁ c₂ hc₂ (x : MReg M) (hx₁ : x.1 ∈ c₁.source) (hx₂ : x.1 ∈ c₂.source),
      ∃ (t : EuclideanVec 2) (μ : ℂ), ‖μ‖ = 1 ∧
        c₂.toFun x.1 = orthApply (chartRot M c₁ c₂ x.1) (c₁.toFun x.1) + t ∧
        (fun y => B c₂ hc₂ (orthApply (chartRot M c₁ c₂ x.1) y + t)) =ᶠ[𝓝 (c₁.toFun x.1)]
          fun y => μ * B c₁ hc₁ y := by
    intro c₁ hc₁ c₂ hc₂ x hx₁ hx₂
    set R := chartRot M c₁ c₂ x.1
    obtain ⟨t, haff, hev_nhds⟩ := chartExt_transition_nhds M hc₁ hc₂ hx₁ hx₂
    obtain ⟨hab, hRform⟩ := so2_matrix_form (chartRot_mem_SO M hc₁ hc₂ hx₁ hx₂)
    set a := orthApply R (eVec 2 0) 0; set b := orthApply R (eVec 2 0) 1
    set ζ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      have hsq : ‖ζ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [ζ]; nlinarith [hab]
      nlinarith [norm_nonneg ζ]
    refine ⟨t, ζ ^ j, by rw [norm_pow, hζ_norm, one_pow], haff, ?_⟩
    filter_upwards [hev_nhds] with y ⟨hy₁, hy₂, hinv⟩
    simp only [B]
    have hmp : MeasurePreserving (orthSphereMeasurableEquiv R) (sphereProbMeasure 2) (sphereProbMeasure 2) :=
      haar_measurePreserving_orthSphereMap R
    rw [← hmp.integral_comp' (g := fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
      (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j * chartExtScalar M c₂ hc₂ u_rep (orthApply R y + t) v.1),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
    have hRv0 : orthApply R v.1 ≠ 0 := fun h => hv0 (by
      have := haar_orthApply_norm R v.1; rw [h, norm_zero] at this; exact norm_eq_zero.mp this.symm)
    have hu_eq : chartExtScalar M c₂ hc₂ u_rep (orthApply R y + t) (orthApply R v.1) =
        chartExtScalar M c₁ hc₁ u_rep y v.1 := by
      dsimp only [R] at hRv0 ⊢
      simp only [chartExtScalar, hy₁, hy₂, hv0, hRv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
      rw [(hinv v.1 hv0).1]
    have hrot_p : ((orthApply R v.1 0 : ℝ) : ℂ) + Complex.I * ((orthApply R v.1 1 : ℝ) : ℂ) =
        ζ * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) := by
      rw [(hRform v.1).1, (hRform v.1).2]
      simp only [ζ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    change (((orthApply R v.1 0 : ℝ) : ℂ) + Complex.I * ((orthApply R v.1 1 : ℝ) : ℂ)) ^ j *
        chartExtScalar M c₂ hc₂ u_rep (orthApply R y + t) (orthApply R v.1) = _
    rw [hrot_p, mul_pow, hu_eq]; ring
  -- 4. Apply `integral_so2_skew_grad_eq_zero` to BOTH `A` and `B`!
  have hskewA := integral_so2_skew_grad_eq_zero M hne hν_chart A hA_cd (hAB_supp true) hA_tr
  have hskewB := integral_so2_skew_grad_eq_zero M hne hν_chart B hB_cd (hAB_supp false) hB_tr
  -- 5. Fiber-averaging identity: for any `IsSmoothCompactScalar M g`, `gavg` is `IsSmoothCompactScalar`
  --    and `∫ z, g z ∂ν = ∫ z, gavg z ∂ν`!
  have hfiber_avg : ∀ {g : UnitTangent M → ℂ}, IsSmoothCompactScalar M g →
      IsSmoothCompactScalar M (fun z : UnitTangent M =>
        ∫ w : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) g
            ((frameChart M (utProj M z)).toFun (utProj M z).1) w.1 ∂(sphereProbMeasure 2)) ∧
      ∫ z : UnitTangent M, g z ∂ν =
      ∫ z : UnitTangent M,
        (∫ w : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) g
            ((frameChart M (utProj M z)).toFun (utProj M z).1) w.1 ∂(sphereProbMeasure 2)) ∂ν := by
    intro g hg
    let gavg : UnitTangent M → ℂ := fun z =>
      ∫ w : Metric.sphere (0 : EuclideanVec 2) 1,
        chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) g
          ((frameChart M (utProj M z)).toFun (utProj M z).1) w.1 ∂(sphereProbMeasure 2)
    -- `gavg` is chart-independent by `O(2)`-invariance of `sphereProbMeasure 2`!
    have hgavg_chart : ∀ c hc, ∀ y ∈ c.target, ∀ w : EuclideanVec 2, w ≠ 0 →
        chartExtScalar M c hc gavg y w =
          ∫ v : Metric.sphere (0 : EuclideanVec 2) 1, chartExtScalar M c hc g y v.1 ∂(sphereProbMeasure 2) := by
      intro c hc y hy w hw
      have h1_ext : chartExtScalar M c hc gavg y w = gavg (utChartInv M c hc y hy (normSphere w hw)) := by
        simp [chartExtScalar, hy, hw]
      rw [h1_ext]
      set x : MReg M := ⟨c.invFun y, Set.disjoint_left.mp c.disjoint_sigma (c.invMapsTo hy)⟩
      set c₀ := frameChart M x; have hc₀ := frameChart_mem M x
      have hx₀ := mem_frameChart_source M x; have hx := c.invMapsTo hy
      set R := chartRot M c₀ c x.1
      have hmp : MeasurePreserving (orthSphereMeasurableEquiv R) (sphereProbMeasure 2) (sphereProbMeasure 2) :=
        haar_measurePreserving_orthSphereMap R
      change ∫ w_1 : Metric.sphere (0 : EuclideanVec 2) 1, chartExtScalar M c₀ hc₀ g (c₀.toFun x.1) w_1.1 ∂(sphereProbMeasure 2) =
        ∫ v : Metric.sphere (0 : EuclideanVec 2) 1, chartExtScalar M c hc g y v.1 ∂(sphereProbMeasure 2)
      rw [← hmp.integral_comp' (g := fun v : Metric.sphere (0 : EuclideanVec 2) 1 => chartExtScalar M c hc g y v.1)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
      obtain ⟨_, _, _, htr_v⟩ := chartExtScalar_transition M hc₀ hc hx₀ hx g
      have h1 : chartExtScalar M c hc g (c.toFun x.1) (orthApply R v.1) =
          chartExtScalar M c₀ hc₀ g (c₀.toFun x.1) v.1 := mem_of_mem_nhds (htr_v v.1 hv0)
      rw [c.right_inv y hy] at h1
      exact h1.symm
    have hgavg_sm : IsSmoothCompactScalar M gavg := by
      refine ⟨?_, fun c hc => ?_⟩
      · obtain ⟨δ, hδ, hs⟩ := hg.1
        refine ⟨δ, hδ, fun z hz => ?_⟩
        refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
        dsimp only [Pi.zero_apply]
        have hx := mem_frameChart_source M (utProj M z)
        rw [chartExtScalar_unit M _ _ g ((frameChart M (utProj M z)).mapsTo hx) w]
        have hdist_eq : distToSigma M (utProj M (utChartInv M (frameChart M (utProj M z))
            (frameChart_mem M (utProj M z)) ((frameChart M (utProj M z)).toFun (utProj M z).1)
            ((frameChart M (utProj M z)).mapsTo hx) w)) = distToSigma M (utProj M z) := by
          unfold distToSigma; congr 1; exact (frameChart M (utProj M z)).left_inv _ hx
        exact hs _ (hdist_eq.symm ▸ hz)
      · have hcd_int : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun q : EuclideanVec 2 × EuclideanVec 2 =>
              ∫ v : Metric.sphere (0 : EuclideanVec 2) 1, chartExtScalar M c hc g q.1 v.1 ∂(sphereProbMeasure 2))
            (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) :=
          (contDiffOn_integral_sphere c.isOpen_target (hg.2 c hc)).comp
            (contDiffOn_fst (s := c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (fun _ hp => hp.1)
        exact hcd_int.congr fun ⟨y, w⟩ ⟨hy, hw⟩ => hgavg_chart c hc y hy w hw
    -- Partition of unity + Fubini on each chart `c i`!
    obtain ⟨δ, hδ, hsupp⟩ := hg.1
    set K : Set M.core.Carrier := { x : M.core.Carrier | δ / 2 ≤ regularScale x M.core.Sigma }
    have hK_comp : IsCompact K := isCompact_infDist_ge M (δ / 2)
    have hK_reg : K ⊆ M.core.Sigmaᶜ := fun x hx hmem => by
      have hx' : δ / 2 ≤ regularScale x M.core.Sigma := hx
      rw [regularScale_zero_of_mem hmem] at hx'; linarith
    obtain ⟨N, c, hc, y, r, hr, hball, χ, hχ_sm, hχ_bd, hχ_supp, hχ_sum⟩ :=
      exists_finite_smooth_partition_of_unity M hne K hK_comp hK_reg
    have hg_sum : g = fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * g z := by
      ext z
      by_cases hz : distToSigma M (utProj M z) < δ
      · rw [hsupp z hz]; exact (Finset.sum_eq_zero fun i _ => by simp [hsupp z hz]).symm
      · have hmemK : (utProj M z).1 ∈ K := by
          unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK, Complex.ofReal_one, one_mul]
    have hgavg_sum : gavg = fun z => ∑ i : Fin N, (χ i (utProj M z) : ℂ) * gavg z := by
      ext z
      by_cases hz : distToSigma M (utProj M z) < δ
      · have h0 : gavg z = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
          dsimp only [Pi.zero_apply]
          have hx := mem_frameChart_source M (utProj M z)
          rw [chartExtScalar_unit M _ _ g ((frameChart M (utProj M z)).mapsTo hx) w]
          have hdist_eq : distToSigma M (utProj M (utChartInv M (frameChart M (utProj M z))
              (frameChart_mem M (utProj M z)) ((frameChart M (utProj M z)).toFun (utProj M z).1)
              ((frameChart M (utProj M z)).mapsTo hx) w)) = distToSigma M (utProj M z) := by
            unfold distToSigma; congr 1; exact (frameChart M (utProj M z)).left_inv _ hx
          exact hsupp _ (hdist_eq.symm ▸ hz)
        rw [h0]; exact (Finset.sum_eq_zero fun i _ => by simp).symm
      · have hmemK : (utProj M z).1 ∈ K := by
          unfold distToSigma at hz; show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; linarith [not_lt.mp hz]
        conv_rhs => rw [← Finset.sum_mul, ← Complex.ofReal_sum, hχ_sum (utProj M z) hmemK, Complex.ofReal_one, one_mul]
    have hχ_int : ∀ {f : UnitTangent M → ℂ}, IsSmoothCompactScalar M f → ∀ i : Fin N,
        Integrable (fun z => (χ i (utProj M z) : ℂ) * f z) ν := fun {f} hf i => by
      have hf_int : Integrable f ν := (memLp_of_isSmoothCompactScalar (ν := ν) M hf).integrable one_le_two
      have hcont : Continuous (fun z : UnitTangent M => (χ i (utProj M z) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_of_isSmoothCompactOnM M (hχ_sm i)).comp (continuous_utProj M))
      exact (hf_int.norm.mono' (hcont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          dsimp only [Pi.mul_apply]; rw [norm_mul]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_bd i _).1]; exact (hχ_bd i _).2)).congr
        (Eventually.of_forall fun _ => rfl)
    refine ⟨hgavg_sm, ?_⟩
    change ∫ z, g z ∂ν = ∫ z, gavg z ∂ν
    rw [hg_sum, hgavg_sum, integral_sum_finset _ _ (fun i _ => hχ_int hg i),
      integral_sum_finset _ _ (fun i _ => hχ_int hgavg_sm i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsupp_χ : ∀ z : UnitTangent M, (utProj M z).1 ∉ (c i).source → χ i (utProj M z) = 0 := fun z hz =>
      hχ_supp i (utProj M z) (by rintro ⟨y', hy', heq⟩; exact hz (heq ▸ (c i).invMapsTo (hball i (Metric.ball_subset_closedBall hy'))))
    rw [integral_chart_domain M hne hν_chart (c i) (hc i) _ (fun z hz => by simp [hsupp_χ z hz]),
      integral_chart_domain M hne hν_chart (c i) (hc i) _ (fun z hz => by simp [hsupp_χ z hz])]
    congr 1
    have hvol_lt : volume (c i).target < ⊤ := by
      have hA : (c i).toFun '' (c i).source = (c i).target := Set.Subset.antisymm
        (by rintro _ ⟨x, hx, rfl⟩; exact (c i).mapsTo hx)
        (fun y' hy' => ⟨(c i).invFun y', (c i).invMapsTo hy', (c i).right_inv y' hy'⟩)
      rw [← hA, ← M.vol_chart (c i) (hc i) (c i).source (c i).isOpen_source.measurableSet Subset.rfl]
      exact (measure_mono (Set.subset_univ _)).trans_lt (vol_univ_lt_top M hne)
    haveI : IsFiniteMeasure (volume.restrict (c i).target) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
    set μi := (volume.restrict (c i).target).prod (sphereProbMeasure 2)
    have hmul_sm : ∀ {f : UnitTangent M → ℂ}, IsSmoothCompactScalar M f →
        IsSmoothCompactScalar M (fun z => (χ i (utProj M z) : ℂ) * f z) := fun {f} hf => by
      refine ⟨?_, fun c' hc' => ?_⟩
      · obtain ⟨δ', hδ', hs'⟩ := hf.1; exact ⟨δ', hδ', fun z hz => by simp [hs' z hz]⟩
      · have heq : Function.uncurry (chartExtScalar M c' hc' (fun z => (χ i (utProj M z) : ℂ) * f z)) =
            fun p => (chartScalarR M c' (χ i) p.1 : ℂ) * Function.uncurry (chartExtScalar M c' hc' f) p := by
          ext ⟨y', w'⟩; by_cases h : y' ∈ c'.target ∧ w' ≠ 0
          · simp only [Function.uncurry, chartExtScalar, chartScalarR, h.1, h.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]; rfl
          · simp [Function.uncurry, chartExtScalar, h]
        rw [heq]
        exact (Complex.ofRealCLM.contDiff.contDiffOn.comp ((hχ_sm i).2 c' hc') (Set.mapsTo_univ _ _)).comp
          (contDiffOn_fst (s := c'.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2)))) (fun _ hp => hp.1) |>.mul (hf.2 c' hc')
    have hi1 : Integrable (fun q : EuclideanVec 2 × Metric.sphere (0 : EuclideanVec 2) 1 =>
        if hy : q.1 ∈ (c i).target then (χ i (utProj M (utChartInv M (c i) (hc i) q.1 hy q.2)) : ℂ) *
          g (utChartInv M (c i) (hc i) q.1 hy q.2) else 0) μi :=
      ((chartPullbackFn_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactScalar M (hmul_sm hg)).toLp _)).integrable one_le_two).congr
        (chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (hmul_sm hg))))
    have hi2 : Integrable (fun q : EuclideanVec 2 × Metric.sphere (0 : EuclideanVec 2) 1 =>
        if hy : q.1 ∈ (c i).target then (χ i (utProj M (utChartInv M (c i) (hc i) q.1 hy q.2)) : ℂ) *
          gavg (utChartInv M (c i) (hc i) q.1 hy q.2) else 0) μi :=
      ((chartPullbackFn_memLp M hne hν_chart (c i) (hc i) ((memLp_of_isSmoothCompactScalar M (hmul_sm hgavg_sm)).toLp _)).integrable one_le_two).congr
        (chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (MemLp.coeFn_toLp (memLp_of_isSmoothCompactScalar M (hmul_sm hgavg_sm))))
    rw [integral_prod _ hi1, integral_prod _ hi2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (c i).isOpen_target.measurableSet] with y' hy'
    simp only [hy', ↓reduceDIte]
    have hproj_eq : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
        utProj M (utChartInv M (c i) (hc i) y' hy' v) =
          ⟨(c i).invFun y', Set.disjoint_left.mp (c i).disjoint_sigma ((c i).invMapsTo hy')⟩ := fun _ => rfl
    simp_rw [hproj_eq, integral_const_mul]
    congr 1
    have hconst : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
        gavg (utChartInv M (c i) (hc i) y' hy' v) =
          ∫ w : Metric.sphere (0 : EuclideanVec 2) 1, chartExtScalar M (c i) (hc i) g y' w.1 ∂(sphereProbMeasure 2) := fun v => by
      have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
      rw [← chartExtScalar_unit M (c i) (hc i) gavg hy' v]
      exact hgavg_chart (c i) (hc i) y' hy' v.1 hv0
    simp_rw [hconst, integral_const]
    have hprob : (sphereProbMeasure 2).real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hprob, one_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    exact (chartExtScalar_unit M (c i) (hc i) g hy' v).symm
  -- 6. Apply `hfiber_avg` to the three smooth norm-squared functions:
  --    (i) `‖rawGradX u_rep‖²`, (ii) `‖smRep Xp‖²`, (iii) `‖smRep Xm‖²` (when `2 ≤ j`)!
  -- First, helper for `‖w.1‖²` and integrability of its fiber-averaged integrand:
  have hnorm_sq_scalar : ∀ (w : SmoothScalarSubmodule M ν),
      Integrable (fun z : UnitTangent M =>
        ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M w)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 *
            conj (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M w)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1) ∂(sphereProbMeasure 2)) ν ∧
      (‖w.1‖ ^ 2 : ℂ) = ∫ z : UnitTangent M,
        (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M w)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 *
            conj (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M w)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1) ∂(sphereProbMeasure 2)) ∂ν := by
    intro w
    have hw_sm := smRep_smooth M w
    let g : UnitTangent M → ℂ := fun z => smRep M w z * conj (smRep M w z)
    have hg_sm : IsSmoothCompactScalar M g := by
      refine ⟨?_, fun c hc => ?_⟩
      · obtain ⟨δ, hδ, hs⟩ := hw_sm.1; exact ⟨δ, hδ, fun z hz => by simp [g, hs z hz]⟩
      · have heq : Function.uncurry (chartExtScalar M c hc g) =
            fun p => Function.uncurry (chartExtScalar M c hc (smRep M w)) p *
              conj (Function.uncurry (chartExtScalar M c hc (smRep M w)) p) := by
          ext ⟨y', w'⟩; by_cases h : y' ∈ c.target ∧ w' ≠ 0 <;> simp [Function.uncurry, chartExtScalar, g, h]
        rw [heq]; exact (hw_sm.2 c hc).mul (Complex.conjCLE.contDiff.contDiffOn.comp (hw_sm.2 c hc) (Set.mapsTo_univ _ _))
    have hfa := hfiber_avg hg_sm
    have hpt : ∀ z : UnitTangent M,
        (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) g
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 ∂(sphereProbMeasure 2)) =
        ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M w)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 *
            conj (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M w)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1) ∂(sphereProbMeasure 2) := fun z => by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
      have hx := mem_frameChart_source M (utProj M z)
      simp [chartExtScalar, (frameChart M (utProj M z)).mapsTo hx, hv0, g]
    have hip : (‖w.1‖ ^ 2 : ℂ) = ∫ z : UnitTangent M, g z ∂ν := by
      rw [← ip_self_eq_norm_sq w.1]; change ⟪w.1, w.1⟫_ℂ = _; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [smRep_ae_eq M w] with z hz
      rw [RCLike.inner_apply, hz]
    refine ⟨((memLp_of_isSmoothCompactScalar M hfa.1).integrable one_le_two).congr (Eventually.of_forall hpt), ?_⟩
    rw [hip, hfa.2]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hnorm_sq_grad :
      Integrable (fun z : UnitTangent M =>
        ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          ∑ a : Fin 2,
            gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
                ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a *
              conj (gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
                ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a) ∂(sphereProbMeasure 2)) ν ∧
      (‖smGradX M u‖ ^ 2 : ℂ) = ∫ z : UnitTangent M,
        (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          ∑ a : Fin 2,
            gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
                ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a *
              conj (gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
                ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a) ∂(sphereProbMeasure 2)) ∂ν := by
    let g : UnitTangent M → ℂ := fun z => ⟪rawGradX M u_rep z, rawGradX M u_rep z⟫_ℂ
    have hgrad_sm : ∀ c hc a, ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun y w => chartExtVec M c hc (rawGradX M u_rep) y w a)
        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) := fun c hc a => by
      have hcd_g : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun y w => gradX (chartExtScalar M c hc u_rep) y w a)
          (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec 2))) := by
        rintro ⟨y, w⟩ ⟨hy, hw⟩
        exact (contDiffAt_gradX_top ((hu_sm.2 c hc).contDiffAt ((c.isOpen_target.prod isOpen_compl_singleton).mem_nhds (Set.mk_mem_prod hy hw))) a).contDiffWithinAt
      exact hcd_g.congr fun ⟨y, w⟩ ⟨hy, hw⟩ => chartExtVec_rawGradX M hu_sm hc hy hw a
    have hg_sm : IsSmoothCompactScalar M g := by
      refine ⟨?_, fun c hc => ?_⟩
      · obtain ⟨δ, hδ, hs⟩ := hu_sm.1
        refine ⟨δ / 2, half_pos hδ, fun z hz => ?_⟩
        have h0 : rawGradX M u_rep z = 0 := by
          set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
          have hv0 : (frameVel M z).1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h, norm_zero] at this; norm_num at this
          have hop : IsOpen (c₀.target ∩ c₀.invFun ⁻¹' { x : M.core.Carrier | regularScale x M.core.Sigma < δ }) :=
            c₀.continuousOn_invFun.isOpen_inter_preimage c₀.isOpen_target
              (isOpen_lt (continuous_regularScale_pt M.core.Sigma) continuous_const)
          have hmem : c₀.toFun (utProj M z).1 ∈ c₀.target ∩ c₀.invFun ⁻¹' { x | regularScale x M.core.Sigma < δ } := by
            refine ⟨c₀.mapsTo hx₀, ?_⟩; rw [Set.mem_preimage, Set.mem_setOf_eq, c₀.left_inv _ hx₀]
            unfold distToSigma at hz; linarith
          have hev0 : (fun y' => chartExtScalar M c₀ hc₀ u_rep y' (frameVel M z).1) =ᶠ[𝓝 (c₀.toFun (utProj M z).1)] fun _ => 0 := by
            filter_upwards [hop.mem_nhds hmem] with y' ⟨hyt, hyd⟩
            simp only [chartExtScalar, hyt, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
            exact hs _ hyd
          ext a
          change fderiv ℝ (fun y' => chartExtScalar M c₀ hc₀ u_rep y' (frameVel M z).1) (c₀.toFun (utProj M z).1) (eVec 2 a) = 0
          rw [hev0.fderiv_eq]; simp
        simp [g, h0]
      · have heq : Function.uncurry (chartExtScalar M c hc g) =
            fun p => ∑ a : Fin 2, Function.uncurry (fun y w => chartExtVec M c hc (rawGradX M u_rep) y w a) p *
              conj (Function.uncurry (fun y w => chartExtVec M c hc (rawGradX M u_rep) y w a) p) := by
          ext ⟨y, w⟩; by_cases h : y ∈ c.target ∧ w ≠ 0
          · simp only [Function.uncurry, chartExtScalar, chartExtVec, g, h.1, h.2, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
            set z' := utChartInv M c hc y h.1 (normSphere w h.2)
            rw [← orthApplyC_inner (frameToChartRot M c z'), PiLp.inner_apply]; rfl
          · simp [Function.uncurry, chartExtScalar, chartExtVec, h]
        rw [heq]
        exact ContDiffOn.sum fun a _ =>
          (hgrad_sm c hc a).mul (Complex.conjCLE.contDiff.contDiffOn.comp (hgrad_sm c hc a) (Set.mapsTo_univ _ _))
    have hfa := hfiber_avg hg_sm
    have hpt : ∀ z : UnitTangent M,
        (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) g
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 ∂(sphereProbMeasure 2)) =
        ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
          ∑ a : Fin 2,
            gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
                ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a *
              conj (gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
                ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a) ∂(sphereProbMeasure 2) := fun z => by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hv0 : v.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp v.2; rw [h, norm_zero] at this; norm_num at this
      set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hx₀ := mem_frameChart_source M (utProj M z)
      have hxt := c₀.mapsTo hx₀
      change chartExtScalar M c₀ hc₀ g (c₀.toFun (utProj M z).1) v.1 =
        ∑ a : Fin 2, gradX (chartExtScalar M c₀ hc₀ u_rep) (c₀.toFun (utProj M z).1) v.1 a *
          conj (gradX (chartExtScalar M c₀ hc₀ u_rep) (c₀.toFun (utProj M z).1) v.1 a)
      simp only [chartExtScalar, hxt, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte, g]
      set z' := utChartInv M c₀ hc₀ (c₀.toFun (utProj M z).1) hxt (normSphere v.1 hv0)
      rw [← orthApplyC_inner (frameToChartRot M c₀ z'), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply]
      have h1 := chartExtVec_rawGradX M hu_sm hc₀ hxt hv0 a
      dsimp only [c₀] at h1 hxt ⊢
      simp only [chartExtVec, hxt, hv0, and_self, ne_eq, not_false_eq_true, ↓reduceDIte] at h1
      rw [h1]
    have hip : (‖smGradX M u‖ ^ 2 : ℂ) = ∫ z : UnitTangent M, g z ∂ν := by
      rw [← ip_self_eq_norm_sq (smGradX M u)]; change ⟪smGradX M u, smGradX M u⟫_ℂ = _; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (rawGradX_memLp M hu_sm)] with z hz
      change ⟪(rawGradX_memLp M hu_sm).toLp (rawGradX M u_rep) z, (rawGradX_memLp M hu_sm).toLp (rawGradX M u_rep) z⟫_ℂ = _
      rw [hz]
    refine ⟨((memLp_of_isSmoothCompactScalar M hfa.1).integrable one_le_two).congr (Eventually.of_forall hpt), ?_⟩
    rw [hip, hfa.2]
    exact integral_congr_ae (Eventually.of_forall hpt)
  -- 7. Compute the three fiber integrals explicitly in terms of `∂₀ A, ∂₁ A, ∂₀ B, ∂₁ B`!
  -- Helper: fiber integral `∫_{S¹} |p ζ^k + q conj(ζ)^k|² = p * conj p + q * conj q` for ANY `k ≥ 1`!
  have hfiber_orth_sq : ∀ (k : ℕ) (hk : 1 ≤ k) (p q : ℂ),
      ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        (p * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k +
         q * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k) *
        conj (p * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k +
         q * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k) ∂(sphereProbMeasure 2) =
      p * conj p + q * conj q := by
    intro k hk p q
    have hexp : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
        (p * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k +
         q * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k) *
        conj (p * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k +
         q * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k) =
        (p * conj p + q * conj q) +
        (p * conj q) * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k) +
        (q * conj p) * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k) := fun v => by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, sphere2_conj_zPlus, sphere2_conj_zMinus]
      have h1 : (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k *
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k = 1 := by
        rw [← mul_pow, sphere2_zPlus_mul_zMinus, one_pow]
      have h2 : (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k *
          (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k =
          (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k) := by rw [← pow_add, two_mul]
      have h3 : (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k *
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ k =
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k) := by rw [← pow_add, two_mul]
      linear_combination (p * conj p + q * conj q) * h1 + (p * conj q) * h2 + (q * conj p) * h3
    simp_rw [hexp]
    have hi_p : Integrable (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
        (p * conj q) * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k)) (sphereProbMeasure 2) :=
      (continuous_const.mul ((polyToSphereC (zPlusPoly ^ (2 * k))).continuous.congr fun w =>
        by simp [polyToSphereC, evalPolyVec_zPlusPoly_pow])).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_m : Integrable (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
        (q * conj p) * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k)) (sphereProbMeasure 2) :=
      (continuous_const.mul ((polyToSphereC (zMinusPoly ^ (2 * k))).continuous.congr fun w =>
        by simp [polyToSphereC, evalPolyVec_zMinusPoly_pow])).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_1 : Integrable (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
        (p * conj p + q * conj q) +
        (p * conj q) * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (2 * k)) (sphereProbMeasure 2) :=
      (integrable_const _).add hi_p
    rw [integral_add hi_1 hi_m, integral_add (integrable_const _) hi_p,
      integral_const, integral_const_mul, integral_const_mul,
      integral_sphere2_zPlus_pow_eq_zero (by omega), integral_sphere2_zMinus_pow_eq_zero (by omega)]
    have hprob : (sphereProbMeasure 2).real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hprob]; simp
  -- Derivatives in chart `c` at `y`:
  have hgradX_expand : ∀ c hc, ∀ y ∈ c.target, ∀ v : Metric.sphere (0 : EuclideanVec 2) 1, ∀ a : Fin 2,
      gradX (chartExtScalar M c hc u_rep) y v.1 a =
        fderiv ℝ (A c hc) y (eVec 2 a) * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
        fderiv ℝ (B c hc) y (eVec 2 a) * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j := by
    intro c hc y hy v a
    have hev : (fun y' => chartExtScalar M c hc u_rep y' v.1) =ᶠ[𝓝 y]
        fun y' => A c hc y' * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          B c hc y' * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j := by
      filter_upwards [c.isOpen_target.mem_nhds hy] with y' hy'; exact hu_expand c hc y' hy' v
    have hdA : DifferentiableAt ℝ (A c hc) y := ((hA_cd c hc).contDiffAt (c.isOpen_target.mem_nhds hy)).differentiableAt (by simp)
    have hdB : DifferentiableAt ℝ (B c hc) y := ((hB_cd c hc).contDiffAt (c.isOpen_target.mem_nhds hy)).differentiableAt (by simp)
    unfold gradX dX
    rw [hev.fderiv_eq, fderiv_fun_add (hdA.mul_const _) (hdB.mul_const _)]
    change (fderiv ℝ (fun y' => A c hc y' * _) y) (eVec 2 a) + (fderiv ℝ (fun y' => B c hc y' * _) y) (eVec 2 a) = _
    rw [fderiv_mul_const hdA, fderiv_mul_const hdB]
    change _ * fderiv ℝ (A c hc) y (eVec 2 a) + _ * fderiv ℝ (B c hc) y (eVec 2 a) = _
    ring
  -- Express `rawX u_rep` in chart `c` as `(dhol A) ζ^{j+1} + (dbar B) conj(ζ)^{j+1} + (dbar A) ζ^{j-1} + (dhol B) conj(ζ)^{j-1}`!
  have hrawX_expand : ∀ c hc, ∀ y ∈ c.target, ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
      chartExtScalar M c hc (rawX M u_rep) y v.1 =
        ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j + 1) +
        ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j + 1) +
        ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j - 1) +
        ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j - 1) := by
    intro c hc y hy v
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv0 : v.1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; norm_num at hv1
    rw [chartExtScalar_rawX M hu_sm hc hy hv0, geodesicX_of_norm_eq_one _ hv1, Fin.sum_univ_two,
      hgradX_expand c hc y hy v 0, hgradX_expand c hc y hy v 1]
    set ζp : ℂ := ((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)
    set ζm : ℂ := ((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)
    have hpm : ζp * ζm = 1 := sphere2_zPlus_mul_zMinus v
    have hv0_eq : ((v.1 0 : ℝ) : ℂ) = (1 / 2 : ℂ) * (ζp + ζm) := by simp only [ζp, ζm]; ring
    have hv1_eq : ((v.1 1 : ℝ) : ℂ) = (1 / 2 : ℂ) * (-Complex.I * ζp + Complex.I * ζm) := by
      simp only [ζp, ζm]; ring_nf; rw [Complex.I_sq]; ring
    have hpow_p : ζp ^ j * ζm = ζp ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ, mul_assoc, hpm, mul_one]
    have hpow_m : ζm ^ j * ζp = ζm ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ, mul_assoc, mul_comm ζm ζp, hpm, mul_one]
    have hpow_p1 : ζp ^ (j + 1) = ζp ^ j * ζp := pow_succ ζp j
    have hpow_m1 : ζm ^ (j + 1) = ζm ^ j * ζm := pow_succ ζm j
    rw [hv0_eq, hv1_eq, hpow_p1, hpow_m1, ← hpow_p, ← hpow_m]
    ring_nf
  -- Hence `smRep Xp` and (for `2 ≤ j`) `smRep Xm` have exact Fourier formulas in every chart!
  set mode := smoothHarmonicMode M hne hν_chart u hu
  have hXp_chart : ∀ c hc, ∀ y ∈ c.target, ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
      chartExtScalar M c hc (smRep M mode.Xp) y v.1 =
        ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j + 1) +
        ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j + 1) := by
    intro c hc y hy v
    have hrep_Xp : smRep M mode.Xp = rawProjHarmonic M (j + 1) (rawX M u_rep) := by
      change smRep M (smProjHarmonic M hne hν_chart (j + 1) (smX M hne hν_chart u)) = _
      rw [smRep_smProjHarmonic M hne hν_chart]
      congr 1
      exact smRep_mkSmoothScalar M hne hν_chart (rawX M u_rep) (isSmoothCompactScalar_rawX M hu_sm)
    -- Show the `Ω_{j+1}` projection of `rawX u_rep` on `S¹` equals the degree-`(j+1)` part!
    let p_part : MvPolynomial (Fin 2) ℂ :=
      ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) • zPlusPoly ^ (j + 1) +
      ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) • zMinusPoly ^ (j + 1)
    let m_part : MvPolynomial (Fin 2) ℂ :=
      ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) • zPlusPoly ^ (j - 1) +
      ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) • zMinusPoly ^ (j - 1)
    have hp_mem : polyToSphereLp 2 p_part ∈ sphereHarmonicSubspace 2 (j + 1) :=
      Submodule.subset_span ⟨p_part, Submodule.add_mem _
        (Submodule.smul_mem _ _ (zPlusPoly_pow_mem_homogHarmonicPoly (j + 1)))
        (Submodule.smul_mem _ _ (zMinusPoly_pow_mem_homogHarmonicPoly (j + 1))), rfl⟩
    have hm_mem : polyToSphereLp 2 m_part ∈ sphereHarmonicSubspace 2 (j - 1) :=
      Submodule.subset_span ⟨m_part, Submodule.add_mem _
        (Submodule.smul_mem _ _ (zPlusPoly_pow_mem_homogHarmonicPoly (j - 1)))
        (Submodule.smul_mem _ _ (zMinusPoly_pow_mem_homogHarmonicPoly (j - 1))), rfl⟩
    haveI : CompleteSpace (sphereHarmonicSubspace 2 (j + 1)) :=
      (isClosed_sphereHarmonicSubspace 2 (j + 1)).completeSpace_coe
    let slC : C(Metric.sphere (0 : EuclideanVec 2) 1, ℂ) :=
      ⟨fun w => chartExtScalar M c hc (rawX M u_rep) y w.1,
       ((isSmoothCompactScalar_rawX M hu_sm).2 c hc).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
         (fun w => ⟨hy, fun h0 => by change w.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
    have hsl_eq : slC.toLp 2 (sphereProbMeasure 2) ℂ = polyToSphereLp 2 p_part + polyToSphereLp 2 m_part := by
      have hsum : polyToSphereLp 2 p_part + polyToSphereLp 2 m_part = polyToSphereLp 2 (p_part + m_part) :=
        (map_add (polyToSphereLpLinear 2) p_part m_part).symm
      rw [hsum]; apply Lp.ext
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) slC,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) (polyToSphereC (p_part + m_part))] with w hw1 hw2
      rw [hw1, show (polyToSphereLp 2 (p_part + m_part) : _ → ℂ) w = (polyToSphereC _).toLp 2 (sphereProbMeasure 2) ℂ w from rfl, hw2]
      change chartExtScalar M c hc (rawX M u_rep) y w.1 = evalPolyVec (p_part + m_part) w.1
      rw [hrawX_expand c hc y hy w]
      simp only [p_part, m_part, evalPolyVec, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      change _ = _ * evalPolyVec (zPlusPoly ^ (j + 1)) w.1 + _ * evalPolyVec (zMinusPoly ^ (j + 1)) w.1 +
        (_ * evalPolyVec (zPlusPoly ^ (j - 1)) w.1 + _ * evalPolyVec (zMinusPoly ^ (j - 1)) w.1)
      rw [evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow, evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow]
      ring
    have hproj_p : sphereHarmonicProj 2 (j + 1) (slC.toLp 2 (sphereProbMeasure 2) ℂ) = polyToSphereLp 2 p_part := by
      have hfix : sphereHarmonicProj 2 (j + 1) (polyToSphereLp 2 p_part) = polyToSphereLp 2 p_part :=
        Submodule.starProjection_eq_self_iff.mpr hp_mem
      rw [hsl_eq, map_add, hfix]
      have hm0 : sphereHarmonicProj 2 (j + 1) (polyToSphereLp 2 m_part) = 0 := by
        rw [sphereHarmonicProj_eq_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        rw [sphereHarmonicSubspace_orthogonal (le_refl 2) (by omega) _
          (Submodule.subset_span ⟨_, harmBasisPoly_mem 2 (j + 1) α, rfl⟩) _ hm_mem, zero_smul]
      rw [hm0, add_zero]
    -- Compare continuous representatives of both sides at `v`!
    let projC : C(Metric.sphere (0 : EuclideanVec 2) 1, ℂ) :=
      ⟨fun w => chartExtScalar M c hc (rawProjHarmonic M (j + 1) (rawX M u_rep)) y w.1,
       ((isSmoothCompactScalar_rawProjHarmonic M (isSmoothCompactScalar_rawX M hu_sm)).2 c hc).continuousOn.comp_continuous
         (continuous_const.prodMk continuous_subtypeVal)
         (fun w => ⟨hy, fun h0 => by change w.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
    have hproj_ae : (sphereHarmonicProj 2 (j + 1) (slC.toLp 2 (sphereProbMeasure 2) ℂ) : _ → ℂ) =ᵐ[sphereProbMeasure 2] projC := by
      rw [sphereHarmonicProj_eq_sum]
      have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim 2 (j + 1))))
        (fun α => ⟪polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ •
          polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α))
      have hall : ∀ᵐ w ∂(sphereProbMeasure 2), ∀ α : Fin (harmDim 2 (j + 1)),
          ((⟪polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ •
            polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α) : Lp ℂ 2 (sphereProbMeasure 2)) : _ → ℂ) w =
          (∫ u' : Metric.sphere (0 : EuclideanVec 2) 1,
            conj (evalPolyVec (harmBasisPoly 2 (j + 1) α) u'.1) * slC u' ∂(sphereProbMeasure 2)) *
          evalPolyVec (harmBasisPoly 2 (j + 1) α) w.1 := ae_all_iff.mpr fun α => by
        have hip : ⟪polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ =
            ∫ u' : Metric.sphere (0 : EuclideanVec 2) 1,
              conj (evalPolyVec (harmBasisPoly 2 (j + 1) α) u'.1) * slC u' ∂(sphereProbMeasure 2) := by
          rw [inner_polyToSphereLp_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) slC] with u' hu'
          rw [hu']
        filter_upwards [Lp.coeFn_smul ⟪polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ
            (polyToSphereLp 2 (harmBasisPoly 2 (j + 1) α)),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) (polyToSphereC (harmBasisPoly 2 (j + 1) α))] with w hw1 hw2
        rw [hw1, Pi.smul_apply, smul_eq_mul, hip]
        change _ * ((polyToSphereC _).toLp 2 (sphereProbMeasure 2) ℂ w) = _; rw [hw2]; rfl
      filter_upwards [hsum_ae, hall] with w hw1 hw2
      have hw0 : w.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
      have hw1' : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      rw [hw1]
      change _ = chartExtScalar M c hc (rawProjHarmonic M (j + 1) (rawX M u_rep)) y w.1
      rw [chartExtScalar_rawProjHarmonic M (isSmoothCompactScalar_rawX M hu_sm) hc hy hw0]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hw2 α]; simp only [homogZeroExt, hw1', one_pow, inv_one, one_smul]; rfl
    have hae : (projC : _ → ℂ) =ᵐ[sphereProbMeasure 2] polyToSphereC p_part := by
      have h1 : (projC : _ → ℂ) =ᵐ[sphereProbMeasure 2] (polyToSphereLp 2 p_part : _ → ℂ) := by
        rw [← hproj_p]; exact hproj_ae.symm
      exact h1.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) (polyToSphereC p_part))
    have hpt := congrFun ((Continuous.ae_eq_iff_eq (sphereProbMeasure 2) projC.continuous (polyToSphereC p_part).continuous).mp hae) v
    rw [hrep_Xp]
    change projC v = _
    rw [hpt]
    change evalPolyVec p_part v.1 = _
    simp only [p_part, evalPolyVec, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    change _ * evalPolyVec (zPlusPoly ^ (j + 1)) v.1 + _ * evalPolyVec (zMinusPoly ^ (j + 1)) v.1 = _
    rw [evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow]
  have hXm_chart : 2 ≤ j → ∀ c hc, ∀ y ∈ c.target, ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
      chartExtScalar M c hc (smRep M mode.Xm) y v.1 =
        ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j - 1) +
        ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) *
          (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ (j - 1) := by
    intro hj2 c hc y hy v
    have hrep_Xm : smRep M mode.Xm = rawProjHarmonic M (j - 1) (rawX M u_rep) := by
      change smRep M (if j = 0 then 0 else smProjHarmonic M hne hν_chart (j - 1) (smX M hne hν_chart u)) = _
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      rw [smRep_smProjHarmonic M hne hν_chart]
      congr 1
      exact smRep_mkSmoothScalar M hne hν_chart (rawX M u_rep) (isSmoothCompactScalar_rawX M hu_sm)
    let p_part : MvPolynomial (Fin 2) ℂ :=
      ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) • zPlusPoly ^ (j + 1) +
      ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) • zMinusPoly ^ (j + 1)
    let m_part : MvPolynomial (Fin 2) ℂ :=
      ((1 / 2 : ℂ) * (fderiv ℝ (A c hc) y (eVec 2 0) + Complex.I * fderiv ℝ (A c hc) y (eVec 2 1))) • zPlusPoly ^ (j - 1) +
      ((1 / 2 : ℂ) * (fderiv ℝ (B c hc) y (eVec 2 0) - Complex.I * fderiv ℝ (B c hc) y (eVec 2 1))) • zMinusPoly ^ (j - 1)
    have hp_mem : polyToSphereLp 2 p_part ∈ sphereHarmonicSubspace 2 (j + 1) :=
      Submodule.subset_span ⟨p_part, Submodule.add_mem _
        (Submodule.smul_mem _ _ (zPlusPoly_pow_mem_homogHarmonicPoly (j + 1)))
        (Submodule.smul_mem _ _ (zMinusPoly_pow_mem_homogHarmonicPoly (j + 1))), rfl⟩
    have hm_mem : polyToSphereLp 2 m_part ∈ sphereHarmonicSubspace 2 (j - 1) :=
      Submodule.subset_span ⟨m_part, Submodule.add_mem _
        (Submodule.smul_mem _ _ (zPlusPoly_pow_mem_homogHarmonicPoly (j - 1)))
        (Submodule.smul_mem _ _ (zMinusPoly_pow_mem_homogHarmonicPoly (j - 1))), rfl⟩
    haveI : CompleteSpace (sphereHarmonicSubspace 2 (j - 1)) :=
      (isClosed_sphereHarmonicSubspace 2 (j - 1)).completeSpace_coe
    let slC : C(Metric.sphere (0 : EuclideanVec 2) 1, ℂ) :=
      ⟨fun w => chartExtScalar M c hc (rawX M u_rep) y w.1,
       ((isSmoothCompactScalar_rawX M hu_sm).2 c hc).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
         (fun w => ⟨hy, fun h0 => by change w.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
    have hsl_eq : slC.toLp 2 (sphereProbMeasure 2) ℂ = polyToSphereLp 2 p_part + polyToSphereLp 2 m_part := by
      have hsum : polyToSphereLp 2 p_part + polyToSphereLp 2 m_part = polyToSphereLp 2 (p_part + m_part) :=
        (map_add (polyToSphereLpLinear 2) p_part m_part).symm
      rw [hsum]; apply Lp.ext
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) slC,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) (polyToSphereC (p_part + m_part))] with w hw1 hw2
      rw [hw1, show (polyToSphereLp 2 (p_part + m_part) : _ → ℂ) w = (polyToSphereC _).toLp 2 (sphereProbMeasure 2) ℂ w from rfl, hw2]
      change chartExtScalar M c hc (rawX M u_rep) y w.1 = evalPolyVec (p_part + m_part) w.1
      rw [hrawX_expand c hc y hy w]
      simp only [p_part, m_part, evalPolyVec, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      change _ = _ * evalPolyVec (zPlusPoly ^ (j + 1)) w.1 + _ * evalPolyVec (zMinusPoly ^ (j + 1)) w.1 +
        (_ * evalPolyVec (zPlusPoly ^ (j - 1)) w.1 + _ * evalPolyVec (zMinusPoly ^ (j - 1)) w.1)
      rw [evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow, evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow]
      ring
    have hproj_m : sphereHarmonicProj 2 (j - 1) (slC.toLp 2 (sphereProbMeasure 2) ℂ) = polyToSphereLp 2 m_part := by
      have hfix : sphereHarmonicProj 2 (j - 1) (polyToSphereLp 2 m_part) = polyToSphereLp 2 m_part :=
        Submodule.starProjection_eq_self_iff.mpr hm_mem
      rw [hsl_eq, map_add, hfix]
      have hp0 : sphereHarmonicProj 2 (j - 1) (polyToSphereLp 2 p_part) = 0 := by
        rw [sphereHarmonicProj_eq_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        rw [sphereHarmonicSubspace_orthogonal (le_refl 2) (by omega) _
          (Submodule.subset_span ⟨_, harmBasisPoly_mem 2 (j - 1) α, rfl⟩) _ hp_mem, zero_smul]
      rw [hp0, zero_add]
    let projC : C(Metric.sphere (0 : EuclideanVec 2) 1, ℂ) :=
      ⟨fun w => chartExtScalar M c hc (rawProjHarmonic M (j - 1) (rawX M u_rep)) y w.1,
       ((isSmoothCompactScalar_rawProjHarmonic M (isSmoothCompactScalar_rawX M hu_sm)).2 c hc).continuousOn.comp_continuous
         (continuous_const.prodMk continuous_subtypeVal)
         (fun w => ⟨hy, fun h0 => by change w.1 = 0 at h0; have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; norm_num at this⟩)⟩
    have hproj_ae : (sphereHarmonicProj 2 (j - 1) (slC.toLp 2 (sphereProbMeasure 2) ℂ) : _ → ℂ) =ᵐ[sphereProbMeasure 2] projC := by
      rw [sphereHarmonicProj_eq_sum]
      have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim 2 (j - 1))))
        (fun α => ⟪polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ •
          polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α))
      have hall : ∀ᵐ w ∂(sphereProbMeasure 2), ∀ α : Fin (harmDim 2 (j - 1)),
          ((⟪polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ •
            polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α) : Lp ℂ 2 (sphereProbMeasure 2)) : _ → ℂ) w =
          (∫ u' : Metric.sphere (0 : EuclideanVec 2) 1,
            conj (evalPolyVec (harmBasisPoly 2 (j - 1) α) u'.1) * slC u' ∂(sphereProbMeasure 2)) *
          evalPolyVec (harmBasisPoly 2 (j - 1) α) w.1 := ae_all_iff.mpr fun α => by
        have hip : ⟪polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ =
            ∫ u' : Metric.sphere (0 : EuclideanVec 2) 1,
              conj (evalPolyVec (harmBasisPoly 2 (j - 1) α) u'.1) * slC u' ∂(sphereProbMeasure 2) := by
          rw [inner_polyToSphereLp_eq_integral]
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) slC] with u' hu'
          rw [hu']
        filter_upwards [Lp.coeFn_smul ⟪polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α), slC.toLp 2 (sphereProbMeasure 2) ℂ⟫_ℂ
            (polyToSphereLp 2 (harmBasisPoly 2 (j - 1) α)),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) (polyToSphereC (harmBasisPoly 2 (j - 1) α))] with w hw1 hw2
        rw [hw1, Pi.smul_apply, smul_eq_mul, hip]
        change _ * ((polyToSphereC _).toLp 2 (sphereProbMeasure 2) ℂ w) = _; rw [hw2]; rfl
      filter_upwards [hsum_ae, hall] with w hw1 hw2
      have hw0 : w.1 ≠ 0 := fun h => by have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
      have hw1' : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      rw [hw1]
      change _ = chartExtScalar M c hc (rawProjHarmonic M (j - 1) (rawX M u_rep)) y w.1
      rw [chartExtScalar_rawProjHarmonic M (isSmoothCompactScalar_rawX M hu_sm) hc hy hw0]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hw2 α]; simp only [homogZeroExt, hw1', one_pow, inv_one, one_smul]; rfl
    have hae : (projC : _ → ℂ) =ᵐ[sphereProbMeasure 2] polyToSphereC m_part := by
      have h1 : (projC : _ → ℂ) =ᵐ[sphereProbMeasure 2] (polyToSphereLp 2 m_part : _ → ℂ) := by
        rw [← hproj_m]; exact hproj_ae.symm
      exact h1.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (sphereProbMeasure 2) (polyToSphereC m_part))
    have hpt := congrFun ((Continuous.ae_eq_iff_eq (sphereProbMeasure 2) projC.continuous (polyToSphereC m_part).continuous).mp hae) v
    rw [hrep_Xm]
    change projC v = _
    rw [hpt]
    change evalPolyVec m_part v.1 = _
    simp only [m_part, evalPolyVec, map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    change _ * evalPolyVec (zPlusPoly ^ (j - 1)) v.1 + _ * evalPolyVec (zMinusPoly ^ (j - 1)) v.1 = _
    rw [evalPolyVec_zPlusPoly_pow, evalPolyVec_zMinusPoly_pow]
  -- 8. Evaluate the three `L²` norm squares in terms of `A, B` derivatives and conclude by `hskewA, hskewB`!
  let dA : UnitTangent M → Fin 2 → ℂ := fun z a =>
    fderiv ℝ (A (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)))
      ((frameChart M (utProj M z)).toFun (utProj M z).1) (eVec 2 a)
  let dB : UnitTangent M → Fin 2 → ℂ := fun z a =>
    fderiv ℝ (B (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)))
      ((frameChart M (utProj M z)).toFun (utProj M z).1) (eVec 2 a)
  have hgrad_pt : ∀ z : UnitTangent M,
      (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        ∑ a : Fin 2,
          gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a *
            conj (gradX (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) u_rep)
              ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 a) ∂(sphereProbMeasure 2)) =
      (dA z 0 * conj (dA z 0) + dB z 0 * conj (dB z 0) +
        (dA z 1 * conj (dA z 1) + dB z 1 * conj (dB z 1))) := fun z => by
    set c₀ := frameChart M (utProj M z); have hc₀ := frameChart_mem M (utProj M z); have hxt := c₀.mapsTo (mem_frameChart_source M (utProj M z))
    have hsplit : ∀ v : Metric.sphere (0 : EuclideanVec 2) 1,
        (∑ a : Fin 2, gradX (chartExtScalar M c₀ hc₀ u_rep) (c₀.toFun (utProj M z).1) v.1 a *
          conj (gradX (chartExtScalar M c₀ hc₀ u_rep) (c₀.toFun (utProj M z).1) v.1 a)) =
        (dA z 0 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          dB z 0 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) *
          conj (dA z 0 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
            dB z 0 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) +
        (dA z 1 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          dB z 1 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) *
          conj (dA z 1 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
            dB z 1 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) := fun v => by
      rw [Fin.sum_univ_two, hgradX_expand c₀ hc₀ _ hxt v 0, hgradX_expand c₀ hc₀ _ hxt v 1]
    change ∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        ∑ a : Fin 2, gradX (chartExtScalar M c₀ hc₀ u_rep) (c₀.toFun (utProj M z).1) v.1 a *
          conj (gradX (chartExtScalar M c₀ hc₀ u_rep) (c₀.toFun (utProj M z).1) v.1 a) ∂(sphereProbMeasure 2) = _
    simp_rw [hsplit]
    have hi0 : Integrable (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
        (dA z 0 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          dB z 0 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) *
          conj (dA z 0 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
            dB z 0 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j)) (sphereProbMeasure 2) := by
      have hc0 : Continuous (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
          dA z 0 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          dB z 0 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) :=
        (continuous_const.mul ((polyToSphereC (zPlusPoly ^ j)).continuous.congr fun w => by simp [polyToSphereC, evalPolyVec_zPlusPoly_pow])).add
          (continuous_const.mul ((polyToSphereC (zMinusPoly ^ j)).continuous.congr fun w => by simp [polyToSphereC, evalPolyVec_zMinusPoly_pow]))
      exact (hc0.mul (Complex.continuous_conj.comp hc0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
        (dA z 1 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          dB z 1 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) *
          conj (dA z 1 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
            dB z 1 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j)) (sphereProbMeasure 2) := by
      have hc1 : Continuous (fun v : Metric.sphere (0 : EuclideanVec 2) 1 =>
          dA z 1 * (((v.1 0 : ℝ) : ℂ) + Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j +
          dB z 1 * (((v.1 0 : ℝ) : ℂ) - Complex.I * ((v.1 1 : ℝ) : ℂ)) ^ j) :=
        (continuous_const.mul ((polyToSphereC (zPlusPoly ^ j)).continuous.congr fun w => by simp [polyToSphereC, evalPolyVec_zPlusPoly_pow])).add
          (continuous_const.mul ((polyToSphereC (zMinusPoly ^ j)).continuous.congr fun w => by simp [polyToSphereC, evalPolyVec_zMinusPoly_pow]))
      exact (hc1.mul (Complex.continuous_conj.comp hc1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi0 hi1, hfiber_orth_sq j hj, hfiber_orth_sq j hj]
  have hgrad_int : Integrable (fun z : UnitTangent M => dA z 0 * conj (dA z 0) + dB z 0 * conj (dB z 0) +
      (dA z 1 * conj (dA z 1) + dB z 1 * conj (dB z 1))) ν :=
    hnorm_sq_grad.1.congr (Eventually.of_forall hgrad_pt)
  have hgrad_eval : (‖smGradX M u‖ ^ 2 : ℂ) =
      ∫ z : UnitTangent M, (dA z 0 * conj (dA z 0) + dB z 0 * conj (dB z 0) +
        (dA z 1 * conj (dA z 1) + dB z 1 * conj (dB z 1))) ∂ν := by
    rw [hnorm_sq_grad.2]; exact integral_congr_ae (Eventually.of_forall hgrad_pt)
  have hXp_pt : ∀ z : UnitTangent M,
      (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M mode.Xp)
            ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 *
          conj (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M mode.Xp)
            ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1) ∂(sphereProbMeasure 2)) =
      (((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) +
       ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1))) := fun z => by
    have hxt := (frameChart M (utProj M z)).mapsTo (mem_frameChart_source M (utProj M z))
    simp_rw [hXp_chart _ _ _ hxt]
    exact hfiber_orth_sq (j + 1) (by omega) _ _
  have hXp_int : Integrable (fun z : UnitTangent M =>
      ((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) +
      ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1))) ν :=
    (hnorm_sq_scalar mode.Xp).1.congr (Eventually.of_forall hXp_pt)
  have hXp_eval : (‖vecXp M j (smGradX M u)‖ ^ 2 : ℂ) =
      ∫ z : UnitTangent M,
        (((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) +
         ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1))) ∂ν := by
    rw [← smoothHarmonicMode_Xp_val M hne hν_chart u hu, (hnorm_sq_scalar mode.Xp).2]
    exact integral_congr_ae (Eventually.of_forall hXp_pt)
  have hXm_pt : 2 ≤ j → ∀ z : UnitTangent M,
      (∫ v : Metric.sphere (0 : EuclideanVec 2) 1,
        chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M mode.Xm)
            ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1 *
          conj (chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M mode.Xm)
            ((frameChart M (utProj M z)).toFun (utProj M z).1) v.1) ∂(sphereProbMeasure 2)) =
      (((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) +
       ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1))) := fun hj2 z => by
    have hxt := (frameChart M (utProj M z)).mapsTo (mem_frameChart_source M (utProj M z))
    simp_rw [hXm_chart hj2 _ _ _ hxt]
    exact hfiber_orth_sq (j - 1) (by omega) _ _
  -- Algebraic Wirtinger identity:
  have halg_p : ∀ z : UnitTangent M,
      4 * (((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 - Complex.I * dA z 1)) +
           ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 + Complex.I * dB z 1))) -
        (dA z 0 * conj (dA z 0) + dB z 0 * conj (dB z 0) + (dA z 1 * conj (dA z 1) + dB z 1 * conj (dB z 1))) =
      Complex.I * (dA z 0 * conj (dA z 1) - dA z 1 * conj (dA z 0)) -
      Complex.I * (dB z 0 * conj (dB z 1) - dB z 1 * conj (dB z 0)) := fun z => by
    simp only [map_mul, map_add, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring_nf; rw [Complex.I_sq]; ring
  have halg_m : ∀ z : UnitTangent M,
      4 * (((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) +
           ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1))) -
        (dA z 0 * conj (dA z 0) + dB z 0 * conj (dB z 0) + (dA z 1 * conj (dA z 1) + dB z 1 * conj (dB z 1))) =
      Complex.I * (dB z 0 * conj (dB z 1) - dB z 1 * conj (dB z 0)) -
      Complex.I * (dA z 0 * conj (dA z 1) - dA z 1 * conj (dA z 0)) := fun z => by
    simp only [map_mul, map_add, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring_nf; rw [Complex.I_sq]; ring
  have hint_skewA : Integrable (fun z : UnitTangent M => dA z 0 * conj (dA z 1) - dA z 1 * conj (dA z 0)) ν :=
    (memLp_of_isSmoothCompactScalar M hskewA.1).integrable one_le_two
  have hint_skewB : Integrable (fun z : UnitTangent M => dB z 0 * conj (dB z 1) - dB z 1 * conj (dB z 0)) ν :=
    (memLp_of_isSmoothCompactScalar M hskewB.1).integrable one_le_two
  -- Conclude `4 * ‖Xp‖² = ‖smGradX u‖²`!
  have hmain1 : ‖smGradX M u‖ ^ 2 = 4 * ‖vecXp M j (smGradX M u)‖ ^ 2 := by
    have hC : (4 : ℂ) * (‖vecXp M j (smGradX M u)‖ ^ 2 : ℂ) - (‖smGradX M u‖ ^ 2 : ℂ) = 0 := by
      rw [hXp_eval, hgrad_eval, ← integral_const_mul, ← integral_sub (hXp_int.const_mul 4) hgrad_int]
      simp_rw [halg_p]
      rw [integral_sub (hint_skewA.const_mul Complex.I) (hint_skewB.const_mul Complex.I),
        integral_const_mul, integral_const_mul, hskewA.2, hskewB.2]
      ring
    have hre := congrArg Complex.re hC
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  refine ⟨hmain1, fun hj2 => ?_⟩
  have hXm_int : Integrable (fun z : UnitTangent M =>
      ((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) +
      ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1))) ν :=
    (hnorm_sq_scalar mode.Xm).1.congr (Eventually.of_forall (hXm_pt hj2))
  have hXm_eval : (‖vecXm M j (smGradX M u)‖ ^ 2 : ℂ) =
      ∫ z : UnitTangent M,
        (((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) * conj ((1 / 2 : ℂ) * (dA z 0 + Complex.I * dA z 1)) +
         ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1)) * conj ((1 / 2 : ℂ) * (dB z 0 - Complex.I * dB z 1))) ∂ν := by
    rw [← smoothHarmonicMode_Xm_val M hne hν_chart u hu, (hnorm_sq_scalar mode.Xm).2]
    exact integral_congr_ae (Eventually.of_forall (hXm_pt hj2))
  have hmain2 : ‖smGradX M u‖ ^ 2 = 4 * ‖vecXm M j (smGradX M u)‖ ^ 2 := by
    have hC : (4 : ℂ) * (‖vecXm M j (smGradX M u)‖ ^ 2 : ℂ) - (‖smGradX M u‖ ^ 2 : ℂ) = 0 := by
      rw [hXm_eval, hgrad_eval, ← integral_const_mul, ← integral_sub (hXm_int.const_mul 4) hgrad_int]
      simp_rw [halg_m]
      rw [integral_sub (hint_skewB.const_mul Complex.I) (hint_skewA.const_mul Complex.I),
        integral_const_mul, integral_const_mul, hskewA.2, hskewB.2]
      ring
    have hre := congrArg Complex.re hC
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  linarith

end ModeIdentitiesD2

end SmoothPestovD2

end PolyhedralBilliards

end
