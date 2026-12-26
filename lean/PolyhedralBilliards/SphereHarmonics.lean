-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.HaarCocycle
public import PolyhedralBilliards.SphericalHarmonicsPestov
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Spherical Harmonics on `S^{d-1}` (§3.1)

Proves the pure-sphere spherical harmonic theory on `Metric.sphere (0 : EuclideanVec d) 1`
equipped with `sphereProbMeasure d` (for all `d ≥ 2`):
1. Homogeneous harmonic polynomials `homogHarmonicPoly d j` of degree `j` over `ℂ`, and their
   closed finite-dimensional `L²` subspaces `sphereHarmonicSubspace d j ≤ Lp ℂ 2 (sphereProbMeasure d)`.
2. Mutual `L²`-orthogonality (`sphereHarmonicSubspace_orthogonal`) and `L²`-completeness
   (`sphereHarmonicSubspace_iSup_closure`).
3. `O(d)`-equivariance of the orthogonal projections `sphereHarmonicProj d j`.
4. Raising/lowering coordinate multiplication (`coord_mul_harmonic_split`):
   for `p ∈ homogHarmonicPoly d j`, `v_a * p(v)` splits into degree `j + 1` and degree `j - 1`
   homogeneous harmonic polynomials on `S^{d-1}`.
5. Spherical Laplacian eigenvalue (`lapV_homogHarmonic_eq`): the 0-homogeneous extension
   `v ↦ ‖v‖^(-j) • p(v)` satisfies `lapV = -j(j + d - 2)` on `S^{d-1}`.
6. Sphere integration by parts (`integral_sphere_gradV_eq_neg_divV`):
   `∫_{S^{d-1}} ∑_a gradV u_a * conj(Z_a) dσ = - ∫_{S^{d-1}} u * conj(divV Z) dσ`
   for smooth 0-homogeneous `u` and tangential smooth 0-homogeneous `Z`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ComplexConjugate Topology
open MeasureTheory Set Metric MvPolynomial Filter

section SphereHarmonics

variable {d : ℕ}

/-- Euclidean polynomial Laplacian `Δ p = ∑_a ∂_a^2 p` on `MvPolynomial (Fin d) ℂ`. -/
noncomputable def polyLaplacian (d : ℕ) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
  ∑ a : Fin d, (MvPolynomial.pderiv a).toLinearMap.comp (MvPolynomial.pderiv a).toLinearMap

/-- Submodule of homogeneous harmonic polynomials of degree `j` in `d` variables over `ℂ`. -/
noncomputable def homogHarmonicPoly (d j : ℕ) : Submodule ℂ (MvPolynomial (Fin d) ℂ) :=
  (MvPolynomial.homogeneousSubmodule (Fin d) ℂ j) ⊓ LinearMap.ker (polyLaplacian d)

/-- Evaluation of `p : MvPolynomial (Fin d) ℂ` at a real vector `v : EuclideanVec d`. -/
noncomputable def evalPolyVec (p : MvPolynomial (Fin d) ℂ) (v : EuclideanVec d) : ℂ :=
  MvPolynomial.eval (fun a : Fin d => (v a : ℂ)) p

/-- Restriction of `p : MvPolynomial (Fin d) ℂ` to a continuous function on `S^{d-1}`. -/
noncomputable def polyToSphereC (p : MvPolynomial (Fin d) ℂ) :
    C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) where
  toFun v := evalPolyVec p v.1
  continuous_toFun := by
    refine MvPolynomial.induction_on
      (motive := fun q => Continuous (fun v : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec q v.1))
      p
      (fun c => by
        have : (fun v : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec (MvPolynomial.C c) v.1) =
            fun _ => c := by ext v; simp [evalPolyVec]
        rw [this]; exact continuous_const)
      (fun p q hp hq => by
        have : (fun v : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec (p + q) v.1) =
            (fun v => evalPolyVec p v.1 + evalPolyVec q v.1) := by ext v; simp [evalPolyVec, map_add]
        rw [this]; exact hp.add hq)
      (fun p a hp => by
        have : (fun v : Metric.sphere (0 : EuclideanVec d) 1 => evalPolyVec (p * MvPolynomial.X a) v.1) =
            (fun v => evalPolyVec p v.1 * (v.1 a : ℂ)) := by ext v; simp [evalPolyVec, map_mul]
        rw [this]
        exact hp.mul (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj a).continuous.comp continuous_subtype_val)))

theorem isFiniteMeasure_sphereProbMeasure (d : ℕ) :
    IsFiniteMeasure (sphereProbMeasure d) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : (volume : Measure (EuclideanVec 0)).toSphere = 0 :=
      (Measure.toSphere_eq_zero_iff (μ := (volume : Measure (EuclideanVec 0)))).mpr inferInstance
    rw [sphereProbMeasure, h0, smul_zero]
    infer_instance
  · have : NeZero d := ⟨hd⟩
    infer_instance

/-- `L^2(S^{d-1}, σ)` class of a polynomial restricted to `S^{d-1}`. -/
noncomputable def polyToSphereLp (d : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    Lp ℂ 2 (sphereProbMeasure d) :=
  letI := isFiniteMeasure_sphereProbMeasure d
  (polyToSphereC p).toLp 2 (sphereProbMeasure d) ℂ

/-- Degree-`j` spherical-harmonic subspace `ℋ_j ⊆ L^2(S^{d-1}, σ)`. -/
noncomputable def sphereHarmonicSubspace (d j : ℕ) :
    Submodule ℂ (Lp ℂ 2 (sphereProbMeasure d)) :=
  Submodule.span ℂ { f | ∃ p ∈ homogHarmonicPoly d j, f = polyToSphereLp d p }

private lemma polyToSphereC_add (p q : MvPolynomial (Fin d) ℂ) :
    polyToSphereC (p + q) = polyToSphereC p + polyToSphereC q := by
  ext v; simp [polyToSphereC, evalPolyVec, map_add]

private lemma polyToSphereC_smul (c : ℂ) (p : MvPolynomial (Fin d) ℂ) :
    polyToSphereC (c • p) = c • polyToSphereC p := by
  ext v; simp [polyToSphereC, evalPolyVec, smul_eq_C_mul, map_mul]

private lemma polyToSphereC_mul (p q : MvPolynomial (Fin d) ℂ) :
    polyToSphereC (p * q) = polyToSphereC p * polyToSphereC q := by
  ext v; simp [polyToSphereC, evalPolyVec, map_mul]

private lemma polyToSphereC_one :
    polyToSphereC (1 : MvPolynomial (Fin d) ℂ) = 1 := by
  ext v; simp [polyToSphereC, evalPolyVec]

private lemma polyToSphereC_C (c : ℂ) :
    polyToSphereC (MvPolynomial.C c : MvPolynomial (Fin d) ℂ) = ContinuousMap.const _ c := by
  ext v; simp [polyToSphereC, evalPolyVec]

/-- Linear map version of `polyToSphereLp`. -/
private noncomputable def polyToSphereLpLM (d : ℕ) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] Lp ℂ 2 (sphereProbMeasure d) where
  toFun := polyToSphereLp d
  map_add' p q := by
    have := isFiniteMeasure_sphereProbMeasure d
    simp only [polyToSphereLp, polyToSphereC_add, map_add]
  map_smul' c p := by
    have := isFiniteMeasure_sphereProbMeasure d
    simp only [polyToSphereLp, polyToSphereC_smul, map_smul, RingHom.id_apply]

private lemma sphereHarmonicSubspace_eq_map (d j : ℕ) :
    sphereHarmonicSubspace d j = (homogHarmonicPoly d j).map (polyToSphereLpLM d) := by
  apply le_antisymm
  · rw [sphereHarmonicSubspace, Submodule.span_le]
    rintro f ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro f ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨p, hp, rfl⟩

private instance finiteDimensional_homogeneousSubmodule (d j : ℕ) :
    FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin d) ℂ j) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin d) ℂ j)

theorem finiteDimensional_sphereHarmonicSubspace (d j : ℕ) :
    FiniteDimensional ℂ (sphereHarmonicSubspace d j) := by
  rw [sphereHarmonicSubspace_eq_map]
  have : FiniteDimensional ℂ (homogHarmonicPoly d j) :=
    Submodule.finiteDimensional_inf_left _ _
  exact Module.Finite.map (homogHarmonicPoly d j) (polyToSphereLpLM d)

theorem isClosed_sphereHarmonicSubspace (d j : ℕ) :
    IsClosed (sphereHarmonicSubspace d j : Set (Lp ℂ 2 (sphereProbMeasure d))) := by
  have := finiteDimensional_sphereHarmonicSubspace d j
  exact Submodule.isClosed_of_finiteDimensional _

/-- Orthogonal projection `P_j : L^2(S^{d-1}, σ) →L[ℂ] L^2(S^{d-1}, σ)` onto `ℋ_j`. -/
noncomputable def sphereHarmonicProj (d j : ℕ) :
    Lp ℂ 2 (sphereProbMeasure d) →L[ℂ] Lp ℂ 2 (sphereProbMeasure d) :=
  letI : CompleteSpace (sphereHarmonicSubspace d j) :=
    (isClosed_sphereHarmonicSubspace d j).completeSpace_coe
  (sphereHarmonicSubspace d j).starProjection

/-! ### Polynomial Laplacian, Euler identity, Fischer decomposition, and `O(d)` action -/

private noncomputable def r2Poly (d : ℕ) : MvPolynomial (Fin d) ℂ :=
  ∑ b : Fin d, (MvPolynomial.X b) ^ 2

private lemma evalPolyVec_r2Poly (v : EuclideanVec d) :
    evalPolyVec (r2Poly d) v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  unfold r2Poly evalPolyVec
  rw [map_sum]
  simp_rw [map_pow, MvPolynomial.eval_X, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    sum_coord_sq_eq_norm_sq]

private lemma r2Poly_isHomogeneous (d : ℕ) :
    (r2Poly d).IsHomogeneous 2 := by
  unfold r2Poly
  change (∑ b : Fin d, (MvPolynomial.X b : MvPolynomial (Fin d) ℂ) ^ 2) ∈
    MvPolynomial.homogeneousSubmodule (Fin d) ℂ 2
  refine Submodule.sum_mem _ fun b _ => ?_
  have hX : (MvPolynomial.X b : MvPolynomial (Fin d) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ b
  simpa using hX.pow 2

private lemma r2Poly_ne_zero (hd : 1 ≤ d) : r2Poly d ≠ 0 := by
  intro h
  have h1 := congrArg (fun p => evalPolyVec p (eVec d ⟨0, hd⟩)) h
  rw [evalPolyVec_r2Poly] at h1
  have he : ‖eVec d ⟨0, hd⟩‖ ^ 2 = 1 := by
    rw [← sum_coord_sq_eq_norm_sq]
    simp [eVec_apply]
  rw [he] at h1
  simp [evalPolyVec] at h1

private lemma polyLaplacian_apply (p : MvPolynomial (Fin d) ℂ) :
    polyLaplacian d p = ∑ a : Fin d, MvPolynomial.pderiv a (MvPolynomial.pderiv a p) := by
  simp [polyLaplacian]

private lemma polyLaplacian_mul (p q : MvPolynomial (Fin d) ℂ) :
    polyLaplacian d (p * q) =
      polyLaplacian d p * q +
      2 * (∑ a : Fin d, MvPolynomial.pderiv a p * MvPolynomial.pderiv a q) +
      p * polyLaplacian d q := by
  simp only [polyLaplacian_apply, MvPolynomial.pderiv_mul, map_add,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma pderiv_r2Poly (a : Fin d) :
    MvPolynomial.pderiv a (r2Poly d) = 2 * MvPolynomial.X a := by
  unfold r2Poly
  rw [map_sum]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [MvPolynomial.pderiv_X_of_ne hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma polyLaplacian_r2Poly (d : ℕ) :
    polyLaplacian d (r2Poly d) = MvPolynomial.C (2 * (d : ℂ)) := by
  rw [polyLaplacian_apply]
  simp_rw [pderiv_r2Poly, show (2 : MvPolynomial (Fin d) ℂ) = MvPolynomial.C 2 from rfl,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_mul, map_natCast, mul_comm]

private lemma isHomogeneous_pderiv {j : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsHomogeneous j) (a : Fin d) :
    (MvPolynomial.pderiv a p).IsHomogeneous (j - 1) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single a 1) ≠ 0 := left_ne_zero_of_mul hm
  have hdeg := hp hne
  have h1 : Finsupp.weight (1 : Fin d → ℕ) (m + Finsupp.single a 1) =
      Finsupp.weight (1 : Fin d → ℕ) m + 1 := by
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [add_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Finsupp.single_eq_of_ne hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [h1] at hdeg
  omega

private lemma isHomogeneous_zero_eq_C {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsHomogeneous 0) : p = MvPolynomial.C (p.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    by_contra hne
    have hdeg := hp hne
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    have hall : ∀ a : Fin d, m a = 0 := fun a =>
      (Finset.sum_eq_zero_iff.mp hdeg) a (Finset.mem_univ a)
    exact hm (Finsupp.ext hall)

private lemma pderiv_comm_polyLaplacian (a : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    polyLaplacian d (MvPolynomial.pderiv a p) = MvPolynomial.pderiv a (polyLaplacian d p) := by
  simp only [polyLaplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MvPolynomial.pderiv_comm b a p, MvPolynomial.pderiv_comm b a (MvPolynomial.pderiv b p)]

private lemma pderiv_mem_homogHarmonicPoly {j : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ homogHarmonicPoly d j) (a : Fin d) :
    MvPolynomial.pderiv a p ∈ homogHarmonicPoly d (j - 1) := by
  rcases hp with ⟨hdeg, hlap⟩
  refine ⟨isHomogeneous_pderiv hdeg a, ?_⟩
  change polyLaplacian d (MvPolynomial.pderiv a p) = 0
  have hlap0 : polyLaplacian d p = 0 := hlap
  rw [pderiv_comm_polyLaplacian, hlap0, map_zero]

private lemma euler_sum_X_mul_pderiv {j : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsHomogeneous j) :
    ∑ a : Fin d, MvPolynomial.X a * MvPolynomial.pderiv a p = (j : ℂ) • p := by
  conv_lhs => rw [p.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [p.as_sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcoeff : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hdeg := hp hcoeff
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
  simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← Finset.sum_smul, hdeg]
  rw [nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_eq_natCast]

private lemma polyLaplacian_r2Poly_mul {j : ℕ} {q : MvPolynomial (Fin d) ℂ}
    (hq : q.IsHomogeneous j) :
    polyLaplacian d (r2Poly d * q) =
      ((2 * (d : ℂ) + 4 * (j : ℂ)) • q) + r2Poly d * polyLaplacian d q := by
  rw [polyLaplacian_mul, polyLaplacian_r2Poly]
  have hcross : ∑ a : Fin d, MvPolynomial.pderiv a (r2Poly d) * MvPolynomial.pderiv a q =
      2 * ((j : ℂ) • q) := by
    simp_rw [pderiv_r2Poly, mul_assoc, ← Finset.mul_sum, euler_sum_X_mul_pderiv hq]
  rw [hcross]
  simp only [Algebra.smul_def, map_add, map_mul, map_ofNat, map_natCast]
  ring

/-- Fischer Hermitian form on `MvPolynomial (Fin d) ℂ`:
    `⟪p, q⟫_F = ∑_m (∏_a (m a)!) * conj(p_m) * q_m`. -/
private noncomputable def fischerForm (p q : MvPolynomial (Fin d) ℂ) : ℂ :=
  ∑ m ∈ p.support, (((∏ a : Fin d, (m a).factorial) : ℕ) : ℂ) * conj (p.coeff m) * q.coeff m

private lemma fischerForm_eq_sum_of_subset {p q : MvPolynomial (Fin d) ℂ}
    {s : Finset (Fin d →₀ ℕ)} (hs : p.support ⊆ s) :
    fischerForm p q =
      ∑ m ∈ s, (((∏ a : Fin d, (m a).factorial) : ℕ) : ℂ) * conj (p.coeff m) * q.coeff m := by
  unfold fischerForm
  refine Finset.sum_subset hs fun m _ hm => ?_
  have : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
  simp [this]

private lemma fischerForm_add_left (p₁ p₂ q : MvPolynomial (Fin d) ℂ) :
    fischerForm (p₁ + p₂) q = fischerForm p₁ q + fischerForm p₂ q := by
  let s := p₁.support ∪ p₂.support
  have h12 : (p₁ + p₂).support ⊆ s := MvPolynomial.support_add
  rw [fischerForm_eq_sum_of_subset h12,
    fischerForm_eq_sum_of_subset (Finset.subset_union_left : p₁.support ⊆ s),
    fischerForm_eq_sum_of_subset (Finset.subset_union_right : p₂.support ⊆ s),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [map_add]
  ring

private lemma fischerForm_add_right (p q₁ q₂ : MvPolynomial (Fin d) ℂ) :
    fischerForm p (q₁ + q₂) = fischerForm p q₁ + fischerForm p q₂ := by
  unfold fischerForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp
  ring

private lemma fischerForm_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ)
    (q : MvPolynomial (Fin d) ℂ) :
    fischerForm (∑ i ∈ s, f i) q = ∑ i ∈ s, fischerForm (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, fischerForm_add_left, ih, Finset.sum_insert ha]

private lemma fischerForm_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin d) ℂ)
    (g : ι → MvPolynomial (Fin d) ℂ) :
    fischerForm p (∑ i ∈ s, g i) = ∑ i ∈ s, fischerForm p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, fischerForm_add_right, ih, Finset.sum_insert ha]

private lemma fischerForm_monomial_left (m : Fin d →₀ ℕ) (c : ℂ) (q : MvPolynomial (Fin d) ℂ) :
    fischerForm (MvPolynomial.monomial m c) q =
      (((∏ a : Fin d, (m a).factorial) : ℕ) : ℂ) * conj c * q.coeff m := by
  by_cases hc : c = 0
  · subst hc; simp [fischerForm]
  · rw [fischerForm, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => absurd h hc),
      Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

private lemma fischerForm_pderiv (a : Fin d) (p q : MvPolynomial (Fin d) ℂ) :
    fischerForm (MvPolynomial.pderiv a p) q = fischerForm p (MvPolynomial.X a * q) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, fischerForm_add_left, fischerForm_add_left, h₁, h₂]
  | monomial m c =>
    rw [fischerForm_monomial_left, MvPolynomial.pderiv_monomial, fischerForm_monomial_left]
    by_cases hma : m a = 0
    · simp only [hma, Nat.cast_zero, mul_zero, map_zero, zero_mul]
      have hXq : (MvPolynomial.X a * q).coeff m = 0 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
        simp [Finsupp.single_le_iff, hma]
      rw [hXq, mul_zero]
    · set m' : Fin d →₀ ℕ := m - Finsupp.single a 1
      have hle : Finsupp.single a 1 ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      have hXq : (MvPolynomial.X a * q).coeff m = q.coeff m' := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul',
          ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul]
      rw [hXq]
      have hfac : (∏ b : Fin d, (m' b).factorial) * m a = ∏ b : Fin d, (m b).factorial := by
        rw [← Finset.mul_prod_erase Finset.univ (fun b => (m' b).factorial) (Finset.mem_univ a),
          ← Finset.mul_prod_erase Finset.univ (fun b => (m b).factorial) (Finset.mem_univ a)]
        have hrest :
            ∏ b ∈ Finset.univ.erase a, (m' b).factorial =
            ∏ b ∈ Finset.univ.erase a, (m b).factorial := by
          refine Finset.prod_congr rfl fun b hb => ?_
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          simp [m', Finsupp.single_eq_of_ne hba]
        rw [hrest]
        have ha_val : (m' a).factorial * m a = (m a).factorial := by
          have hm'a : m' a = m a - 1 := by simp [m']
          rw [hm'a]
          cases h : m a with
          | zero => exact absurd h hma
          | succ k => simp [Nat.factorial_succ, mul_comm]
        calc
          (m' a).factorial * (∏ b ∈ Finset.univ.erase a, (m b).factorial) * m a
            = ((m' a).factorial * m a) * (∏ b ∈ Finset.univ.erase a, (m b).factorial) := by ring
          _ = (m a).factorial * ∏ b ∈ Finset.univ.erase a, (m b).factorial := by rw [ha_val]
      have hfacC : (((∏ b : Fin d, (m' b).factorial) : ℕ) : ℂ) * (m a : ℂ) =
          (((∏ b : Fin d, (m b).factorial) : ℕ) : ℂ) := by
        exact_mod_cast hfac
      rw [map_mul, Complex.conj_natCast]
      calc
        (((∏ b : Fin d, (m' b).factorial) : ℕ) : ℂ) * (conj c * (m a : ℂ)) * q.coeff m'
          = ((((∏ b : Fin d, (m' b).factorial) : ℕ) : ℂ) * (m a : ℂ)) * conj c * q.coeff m' := by
              ring
        _ = (((∏ b : Fin d, (m b).factorial) : ℕ) : ℂ) * conj c * q.coeff m' := by rw [hfacC]

private lemma fischerForm_polyLaplacian (p q : MvPolynomial (Fin d) ℂ) :
    fischerForm (polyLaplacian d p) q = fischerForm p (r2Poly d * q) := by
  rw [polyLaplacian_apply, r2Poly, Finset.sum_mul, fischerForm_sum_left, fischerForm_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fischerForm_pderiv, fischerForm_pderiv, sq, mul_assoc]

private lemma fischerForm_self_eq_zero_iff (p : MvPolynomial (Fin d) ℂ) :
    fischerForm p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hre : (fischerForm p p).re = 0 := by rw [h]; simp
    unfold fischerForm at hre
    rw [Complex.re_sum] at hre
    have hterm : ∀ m ∈ p.support,
        ((((∏ a : Fin d, (m a).factorial) : ℕ) : ℂ) * conj (p.coeff m) * p.coeff m).re =
        (((∏ a : Fin d, (m a).factorial) : ℕ) : ℝ) * ‖p.coeff m‖ ^ 2 := by
      intro m _
      have hc : conj (p.coeff m) * p.coeff m = ((‖p.coeff m‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Finset.sum_congr rfl hterm] at hre
    have hnonneg : ∀ m ∈ p.support,
        (0 : ℝ) ≤ (((∏ a : Fin d, (m a).factorial) : ℕ) : ℝ) * ‖p.coeff m‖ ^ 2 := fun m _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
    ext m
    by_contra hne
    have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hzero := hall m hmem
    have hfac_pos : (0 : ℝ) < (((∏ a : Fin d, (m a).factorial) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun a _ => Nat.factorial_pos (m a)
    have hnorm_pos : (0 : ℝ) < ‖p.coeff m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith [mul_pos hfac_pos hnorm_pos]
  · rintro rfl; simp [fischerForm]

/-- Fischer decomposition: for `d ≥ 1`, every homogeneous polynomial `p` of degree `j + 2` splits
    as `p = h + r2Poly d * q` with `h ∈ homogHarmonicPoly d (j + 2)` and `q` homogeneous of degree `j`. -/
private lemma fischer_decomp (hd : 1 ≤ d) (j : ℕ) {p : MvPolynomial (Fin d) ℂ}
    (hp : p.IsHomogeneous (j + 2)) :
    ∃ h ∈ homogHarmonicPoly d (j + 2), ∃ q : MvPolynomial (Fin d) ℂ,
      q.IsHomogeneous j ∧ p = h + r2Poly d * q := by
  let Pj := MvPolynomial.homogeneousSubmodule (Fin d) ℂ j
  let L : Pj →ₗ[ℂ] Pj :=
    { toFun := fun q =>
        ⟨polyLaplacian d (r2Poly d * q.1), by
          have hmul : (r2Poly d * q.1).IsHomogeneous (j + 2) := by
            have := (r2Poly_isHomogeneous d).mul q.2
            simpa [add_comm] using this
          change (polyLaplacian d (r2Poly d * q.1)).IsHomogeneous j
          rw [polyLaplacian_apply]
          change (∑ a : Fin d, MvPolynomial.pderiv a (MvPolynomial.pderiv a (r2Poly d * q.1))) ∈ Pj
          refine Submodule.sum_mem _ fun a _ => ?_
          exact isHomogeneous_pderiv (isHomogeneous_pderiv hmul a) a⟩
      map_add' := fun q₁ q₂ => by ext; simp [mul_add, map_add]
      map_smul' := fun c q => by ext; simp [map_smul] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hlap0 : polyLaplacian d (r2Poly d * q.1) = 0 := congrArg Subtype.val hq
    have hf0 : fischerForm (r2Poly d * q.1) (r2Poly d * q.1) = 0 := by
      rw [← fischerForm_polyLaplacian, hlap0]
      simp [fischerForm]
    have hmul0 : r2Poly d * q.1 = 0 := (fischerForm_self_eq_zero_iff _).mp hf0
    have hq0 : q.1 = 0 := (mul_eq_zero.mp hmul0).resolve_left (r2Poly_ne_zero hd)
    exact Subtype.ext hq0
  have hLsurj : Function.Surjective L := LinearMap.surjective_of_injective hLinj
  have hLp_mem : polyLaplacian d p ∈ Pj := by
    rw [polyLaplacian_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact isHomogeneous_pderiv (isHomogeneous_pderiv hp a) a
  obtain ⟨q, hq⟩ := hLsurj ⟨polyLaplacian d p, hLp_mem⟩
  refine ⟨p - r2Poly d * q.1, ⟨?_, ?_⟩, q.1, q.2, by ring⟩
  · have hmul : (r2Poly d * q.1).IsHomogeneous (j + 2) := by
      have := (r2Poly_isHomogeneous d).mul q.2
      simpa [add_comm] using this
    exact Submodule.sub_mem (MvPolynomial.homogeneousSubmodule (Fin d) ℂ (j + 2)) hp hmul
  · change polyLaplacian d (p - r2Poly d * q.1) = 0
    have hq' : polyLaplacian d (r2Poly d * q.1) = polyLaplacian d p := congrArg Subtype.val hq
    rw [map_sub, hq', sub_self]

private lemma polyToSphereLp_mem_iSup_of_isHomogeneous (hd : 1 ≤ d) :
    ∀ j : ℕ, ∀ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous j →
      polyToSphereLp d p ∈ ⨆ k : ℕ, sphereHarmonicSubspace d k := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro p hp
    match j with
    | 0 =>
      have hlap : polyLaplacian d p = 0 := by
        rw [polyLaplacian_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [isHomogeneous_zero_eq_C hp, MvPolynomial.pderiv_C, map_zero]
      exact Submodule.mem_iSup_of_mem 0
        (Submodule.subset_span ⟨p, ⟨hp, LinearMap.mem_ker.mpr hlap⟩, rfl⟩)
    | 1 =>
      have hlap : polyLaplacian d p = 0 := by
        rw [polyLaplacian_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        have h1 : (MvPolynomial.pderiv a p).IsHomogeneous 0 := isHomogeneous_pderiv hp a
        rw [isHomogeneous_zero_eq_C h1, MvPolynomial.pderiv_C]
      exact Submodule.mem_iSup_of_mem 1
        (Submodule.subset_span ⟨p, ⟨hp, LinearMap.mem_ker.mpr hlap⟩, rfl⟩)
    | k + 2 =>
      obtain ⟨h, hh, q, hq, rfl⟩ := fischer_decomp hd k hp
      have hr2q : polyToSphereC (r2Poly d * q) = polyToSphereC q := by
        ext v
        simp only [polyToSphereC, ContinuousMap.coe_mk, evalPolyVec, map_mul]
        have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        have hr2 : evalPolyVec (r2Poly d) v.1 = 1 := by
          rw [evalPolyVec_r2Poly, hv]; simp
        change evalPolyVec (r2Poly d) v.1 * evalPolyVec q v.1 = evalPolyVec q v.1
        rw [hr2, one_mul]
      have h_eq : polyToSphereLp d (h + r2Poly d * q) =
          polyToSphereLp d h + polyToSphereLp d q := by
        have := isFiniteMeasure_sphereProbMeasure d
        simp only [polyToSphereLp, polyToSphereC_add, hr2q, map_add]
      rw [h_eq]
      exact Submodule.add_mem _
        (Submodule.mem_iSup_of_mem (k + 2) (Submodule.subset_span ⟨h, hh, rfl⟩))
        (ih k (by omega) q hq)

private lemma polyToSphereLp_mem_iSup (hd : 1 ≤ d) (p : MvPolynomial (Fin d) ℂ) :
    polyToSphereLp d p ∈ ⨆ k : ℕ, sphereHarmonicSubspace d k := by
  have hsum : p = ∑ j ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent j p := by
    rw [MvPolynomial.sum_homogeneousComponent]
  rw [hsum]
  change polyToSphereLpLM d (∑ j ∈ Finset.range (p.totalDegree + 1),
    MvPolynomial.homogeneousComponent j p) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact polyToSphereLp_mem_iSup_of_isHomogeneous hd j _
    (MvPolynomial.homogeneousComponent_isHomogeneous j p)

private lemma evalPolyVec_map_conj (p : MvPolynomial (Fin d) ℂ) (v : EuclideanVec d) :
    evalPolyVec (MvPolynomial.map (starRingEnd ℂ) p) v = conj (evalPolyVec p v) := by
  unfold evalPolyVec
  rw [MvPolynomial.eval_map]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p a hp => simp [map_mul, hp]

/-- The `StarSubalgebra` of polynomial functions on `S^{d-1}`. -/
private noncomputable def polyToSphereStarSubalgebra (d : ℕ) :
    StarSubalgebra ℂ C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) where
  carrier := Set.range (polyToSphereC (d := d))
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, polyToSphereC_mul p q⟩
  one_mem' := ⟨1, polyToSphereC_one⟩
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, polyToSphereC_add p q⟩
  zero_mem' := ⟨0, by ext v; simp [polyToSphereC, evalPolyVec]⟩
  algebraMap_mem' c := ⟨MvPolynomial.C c, by ext v; simp [polyToSphereC, evalPolyVec]⟩
  star_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨MvPolynomial.map (starRingEnd ℂ) p, ?_⟩
    ext v
    exact evalPolyVec_map_conj p v.1

private lemma polyToSphereStarSubalgebra_separatesPoints (d : ℕ) :
    (polyToSphereStarSubalgebra d).SeparatesPoints := by
  intro x y hxy
  have hval : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hex : ∃ a : Fin d, x.1 a ≠ y.1 a := by
    by_contra hall
    push Not at hall
    exact hval (by ext a; exact hall a)
  obtain ⟨a, ha⟩ := hex
  refine ⟨(polyToSphereC (MvPolynomial.X a : MvPolynomial (Fin d) ℂ) : _ → ℂ),
    ⟨polyToSphereC (MvPolynomial.X a : MvPolynomial (Fin d) ℂ),
      ⟨(MvPolynomial.X a : MvPolynomial (Fin d) ℂ), rfl⟩, rfl⟩, ?_⟩
  simp only [polyToSphereC, ContinuousMap.coe_mk, evalPolyVec, MvPolynomial.eval_X]
  exact Complex.ofReal_injective.ne ha

/-- Orthogonal rotation of a polynomial: `(rotPoly g p)(v) = p(g v)`. -/
private noncomputable def rotPoly (g : OrthGroup (EuclideanVec d)) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
  MvPolynomial.aeval (fun a : Fin d =>
    ∑ b : Fin d, MvPolynomial.C ((orthApply g (eVec d b) a : ℝ) : ℂ) * MvPolynomial.X b)

private lemma evalPolyVec_rotPoly (g : OrthGroup (EuclideanVec d))
    (p : MvPolynomial (Fin d) ℂ) (v : EuclideanVec d) :
    evalPolyVec (rotPoly g p) v = evalPolyVec p (orthApply g v) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [rotPoly, evalPolyVec]
  | add p q hp hq => simp [evalPolyVec, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p a hp =>
    rw [map_mul]
    simp only [evalPolyVec, map_mul] at hp ⊢
    rw [hp]
    congr 1
    simp only [rotPoly, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    have hv : v = ∑ b : Fin d, v b • eVec d b := (sum_coord_smul_eVec v).symm
    conv_rhs => rw [hv]
    change ∑ b : Fin d, orthApply g (eVec d b) a * v b =
      (EuclideanSpace.proj a) (orthToLinearIsometryEquiv g (∑ b : Fin d, v b • eVec d b))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    change orthApply g (eVec d b) a * v b = v b * orthApply g (eVec d b) a
    ring

private lemma isHomogeneous_rotPoly (g : OrthGroup (EuclideanVec d)) {j : ℕ}
    {p : MvPolynomial (Fin d) ℂ} (hp : p.IsHomogeneous j) :
    (rotPoly g p).IsHomogeneous j := by
  have h1 : ∀ a : Fin d,
      (∑ b : Fin d, MvPolynomial.C ((orthApply g (eVec d b) a : ℝ) : ℂ) *
        MvPolynomial.X b).IsHomogeneous 1 := by
    intro a
    change (∑ b : Fin d, _) ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℂ 1
    refine Submodule.sum_mem _ fun b _ => ?_
    have hX := MvPolynomial.isHomogeneous_X ℂ b
    have hC := MvPolynomial.isHomogeneous_C (Fin d) ((orthApply g (eVec d b) a : ℝ) : ℂ)
    simpa using hC.mul hX
  have h := hp.aeval _ h1
  rwa [one_mul] at h

private lemma pderiv_rotPoly (g : OrthGroup (EuclideanVec d)) (c : Fin d)
    (p : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.pderiv c (rotPoly g p) =
      ∑ a : Fin d, MvPolynomial.C ((orthApply g (eVec d c) a : ℝ) : ℂ) *
        rotPoly g (MvPolynomial.pderiv a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [rotPoly]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p b hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, hp]
    have hXb : MvPolynomial.pderiv c (rotPoly g (MvPolynomial.X b)) =
        MvPolynomial.C ((orthApply g (eVec d c) b : ℝ) : ℂ) := by
      simp only [rotPoly, MvPolynomial.aeval_X, map_sum, MvPolynomial.pderiv_C_mul]
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [MvPolynomial.pderiv_X_of_ne hkc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hXb]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_eq_single b]
      · simp [mul_comm]
      · intro a _ hab; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hab)]
      · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma orth_matrix_row_inner (g : OrthGroup (EuclideanVec d)) (a b : Fin d) :
    ∑ c : Fin d, orthApply g (eVec d c) a * orthApply g (eVec d c) b =
      if a = b then 1 else 0 := by
  have h1 : ∀ k c : Fin d, orthApply g (eVec d c) k = (orthApply g⁻¹ (eVec d k)) c := by
    intro k c
    have hinner := (orthToLinearIsometryEquiv g).inner_map_map (eVec d c) (orthApply g⁻¹ (eVec d k))
    have hinv : orthToLinearIsometryEquiv g (orthApply g⁻¹ (eVec d k)) = eVec d k := by
      change orthApply g (orthApply g⁻¹ (eVec d k)) = eVec d k
      exact haar_orthApply_apply_inv g (eVec d k)
    rw [hinv] at hinner
    change ⟪orthApply g (eVec d c), eVec d k⟫_ℝ = ⟪eVec d c, orthApply g⁻¹ (eVec d k)⟫_ℝ at hinner
    rw [inner_eVec_right, real_inner_comm, inner_eVec_right] at hinner
    exact hinner
  simp_rw [h1]
  have h2 : ∑ c : Fin d, (orthApply g⁻¹ (eVec d a)) c * (orthApply g⁻¹ (eVec d b)) c =
      ⟪orthApply g⁻¹ (eVec d a), orthApply g⁻¹ (eVec d b)⟫_ℝ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [h2]
  have h3 : ⟪orthApply g⁻¹ (eVec d a), orthApply g⁻¹ (eVec d b)⟫_ℝ = ⟪eVec d a, eVec d b⟫_ℝ :=
    (orthToLinearIsometryEquiv g⁻¹).inner_map_map (eVec d a) (eVec d b)
  rw [h3, inner_eVec_right, eVec_apply]
  by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma polyLaplacian_rotPoly (g : OrthGroup (EuclideanVec d))
    (p : MvPolynomial (Fin d) ℂ) :
    polyLaplacian d (rotPoly g p) = rotPoly g (polyLaplacian d p) := by
  rw [polyLaplacian_apply, polyLaplacian_apply, map_sum]
  simp_rw [pderiv_rotPoly, map_sum, MvPolynomial.pderiv_C_mul, pderiv_rotPoly, Finset.mul_sum]
  calc
    ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        MvPolynomial.C ((orthApply g (eVec d c) a : ℝ) : ℂ) *
          (MvPolynomial.C ((orthApply g (eVec d c) b : ℝ) : ℂ) *
            rotPoly g (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)))
      = ∑ a : Fin d, ∑ b : Fin d,
          (∑ c : Fin d, MvPolynomial.C ((orthApply g (eVec d c) a *
              orthApply g (eVec d c) b : ℝ) : ℂ)) *
            rotPoly g (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mul_assoc, ← map_mul, ← Complex.ofReal_mul]
    _ = ∑ a : Fin d, ∑ b : Fin d,
          MvPolynomial.C ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) *
            rotPoly g (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        rw [← map_sum, ← Complex.ofReal_sum, orth_matrix_row_inner]
    _ = ∑ a : Fin d, rotPoly g (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma rotPoly_mem_homogHarmonicPoly (g : OrthGroup (EuclideanVec d)) {j : ℕ}
    {p : MvPolynomial (Fin d) ℂ} (hp : p ∈ homogHarmonicPoly d j) :
    rotPoly g p ∈ homogHarmonicPoly d j := by
  refine ⟨isHomogeneous_rotPoly g hp.1, ?_⟩
  change polyLaplacian d (rotPoly g p) = 0
  have hlap0 : polyLaplacian d p = 0 := hp.2
  rw [polyLaplacian_rotPoly, hlap0, map_zero]

private lemma compMeasurePreserving_polyToSphereLp (g : OrthGroup (EuclideanVec d))
    (p : MvPolynomial (Fin d) ℂ) :
    Lp.compMeasurePreserving (orthSphereMap g) (haar_measurePreserving_orthSphereMap g)
      (polyToSphereLp d p) = polyToSphereLp d (rotPoly g p) := by
  have := isFiniteMeasure_sphereProbMeasure d
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (polyToSphereLp d p)
      (haar_measurePreserving_orthSphereMap g),
    (haar_measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (polyToSphereC p) (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ)),
    ContinuousMap.coeFn_toLp (polyToSphereC (rotPoly g p)) (p := 2)
      (μ := sphereProbMeasure d) (𝕜 := ℂ)] with v h1 h2 h3
  rw [h1, Function.comp_apply]
  dsimp only [polyToSphereLp]
  rw [h2, h3]
  exact (evalPolyVec_rotPoly g p v.1).symm

/-- Unitary operator on `L^2(S^{d-1}, σ)` induced by `g ∈ O(d)`. -/
private noncomputable def orthSphereUnitary (g : OrthGroup (EuclideanVec d)) :
    Lp ℂ 2 (sphereProbMeasure d) ≃ₗᵢ[ℂ] Lp ℂ 2 (sphereProbMeasure d) where
  toFun := Lp.compMeasurePreserving (orthSphereMap g) (haar_measurePreserving_orthSphereMap g)
  invFun := Lp.compMeasurePreserving (orthSphereMap g⁻¹) (haar_measurePreserving_orthSphereMap g⁻¹)
  map_add' f₁ f₂ :=
    (Lp.compMeasurePreserving (orthSphereMap g) (haar_measurePreserving_orthSphereMap g)).map_add
      f₁ f₂
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (haar_measurePreserving_orthSphereMap g),
      Lp.coeFn_smul c (Lp.compMeasurePreserving (orthSphereMap g)
        (haar_measurePreserving_orthSphereMap g) f),
      (haar_measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae (Lp.coeFn_smul c f),
      Lp.coeFn_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g)] with v h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  left_inv f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (orthSphereMap g) (haar_measurePreserving_orthSphereMap g) f)
        (haar_measurePreserving_orthSphereMap g⁻¹),
      (haar_measurePreserving_orthSphereMap g⁻¹).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g))] with v h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, orthSphereMap_apply_inv]
  right_inv f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (orthSphereMap g⁻¹) (haar_measurePreserving_orthSphereMap g⁻¹) f)
        (haar_measurePreserving_orthSphereMap g),
      (haar_measurePreserving_orthSphereMap g).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g⁻¹))] with v h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, orthSphereMap_inv_apply]
  norm_map' f := Lp.norm_compMeasurePreserving f (haar_measurePreserving_orthSphereMap g)

/-! ### Calculus of `evalPolyVec` and 0-homogeneous extensions -/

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

private lemma hasFDerivAt_evalPolyVec (p : MvPolynomial (Fin d) ℂ) (v : EuclideanVec d) :
    HasFDerivAt (evalPolyVec p)
      (∑ a : Fin d, (evalPolyVec (MvPolynomial.pderiv a p) v) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj a))) v := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hfun : evalPolyVec (MvPolynomial.C c : MvPolynomial (Fin d) ℂ) = fun _ => c := by
      ext w; simp [evalPolyVec]
    rw [hfun]
    have hsum : (∑ a : Fin d, (evalPolyVec (MvPolynomial.pderiv a
        (MvPolynomial.C c : MvPolynomial (Fin d) ℂ)) v) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj a))) = 0 := by
      ext w; simp [evalPolyVec]
    rw [hsum]
    exact hasFDerivAt_const c v
  | add p q hp hq =>
    have hfun : evalPolyVec (p + q) = fun w => evalPolyVec p w + evalPolyVec q w := by
      ext w; simp [evalPolyVec, map_add]
    rw [hfun]
    convert hp.add hq using 1
    ext w
    simp [evalPolyVec, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p b hp =>
    have hfun : evalPolyVec (p * MvPolynomial.X b) =
        fun w => evalPolyVec p w * (Complex.ofRealCLM.comp (EuclideanSpace.proj b) w) := by
      ext w; simp [evalPolyVec, map_mul]
    rw [hfun]
    have hX : HasFDerivAt (fun w : EuclideanVec d =>
        Complex.ofRealCLM.comp (EuclideanSpace.proj b) w)
        (Complex.ofRealCLM.comp (EuclideanSpace.proj b)) v :=
      ContinuousLinearMap.hasFDerivAt _
    convert hp.mul hX using 1
    ext w
    simp only [clm_sum_apply, clm_add_apply, clm_smulC_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, MvPolynomial.pderiv_mul]
    change ∑ a : Fin d, evalPolyVec (MvPolynomial.pderiv a p * MvPolynomial.X b +
        p * MvPolynomial.pderiv a (MvPolynomial.X b)) v * (w a : ℂ) =
      evalPolyVec p v * (w b : ℂ) +
        (v b : ℂ) * ∑ a : Fin d, evalPolyVec (MvPolynomial.pderiv a p) v * (w a : ℂ)
    have hsplit : ∑ a : Fin d, evalPolyVec (MvPolynomial.pderiv a p * MvPolynomial.X b +
          p * MvPolynomial.pderiv a (MvPolynomial.X b)) v * (w a : ℂ) =
        (∑ a : Fin d, evalPolyVec (MvPolynomial.pderiv a p) v * (v b : ℂ) * (w a : ℂ)) +
        evalPolyVec p v * (w b : ℂ) := by
      simp only [evalPolyVec, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hab)]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsplit, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring

private lemma fderiv_evalPolyVec_eVec (p : MvPolynomial (Fin d) ℂ) (v : EuclideanVec d) (a : Fin d) :
    fderiv ℝ (evalPolyVec p) v (eVec d a) = evalPolyVec (MvPolynomial.pderiv a p) v := by
  rw [(hasFDerivAt_evalPolyVec p v).fderiv]
  simp only [clm_sum_apply, clm_smulC_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  change ∑ b : Fin d, evalPolyVec (MvPolynomial.pderiv b p) v * ((eVec d a) b : ℂ) = _
  rw [Finset.sum_eq_single a]
  · simp [eVec_apply]
  · intro b _ hba; simp [eVec_apply, hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma contDiff_evalPolyVec (n : WithTop ℕ∞) (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ n (evalPolyVec p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : evalPolyVec (MvPolynomial.C c : MvPolynomial (Fin d) ℂ) = fun _ => c := by
      ext w; simp [evalPolyVec]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : evalPolyVec (p + q) = fun w => evalPolyVec p w + evalPolyVec q w := by
      ext w; simp [evalPolyVec, map_add]
    rw [this]; exact hp.add hq
  | mul_X p a hp =>
    have : evalPolyVec (p * MvPolynomial.X a) =
        fun w => evalPolyVec p w * (Complex.ofRealCLM.comp (EuclideanSpace.proj a) w) := by
      ext w; simp [evalPolyVec, map_mul]
    rw [this]; exact hp.mul (ContinuousLinearMap.contDiff _)

private lemma hasFDerivAt_inv_norm_pow (j : ℕ) {v : EuclideanVec d} (hv : v ≠ 0) :
    HasFDerivAt (fun w : EuclideanVec d => ((‖w‖ ^ j)⁻¹ : ℝ))
      ((-(j : ℝ) * (‖v‖ ^ (j + 2))⁻¹) • innerSL ℝ v) v := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_ne : ‖v‖ ≠ 0 := hnorm_pos.ne'
  have hsq : HasFDerivAt (fun w : EuclideanVec d => ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖v‖ ^ 2))) (‖v‖ ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne'
  have hnorm : HasFDerivAt (fun w : EuclideanVec d => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
    have hcomp := hsqrt.comp_hasFDerivAt v hsq
    have hfun : (Real.sqrt ∘ fun w : EuclideanVec d => ‖w‖ ^ 2) = fun w => ‖w‖ := by
      ext w; exact Real.sqrt_sq (norm_nonneg w)
    rw [hfun, Real.sqrt_sq (norm_nonneg v)] at hcomp
    convert hcomp using 1
    ext w
    simp [smul_eq_mul]
    field_simp [hnorm_ne]
  have hpow : HasDerivAt (fun t : ℝ => (t ^ j)⁻¹) (-(j : ℝ) * (‖v‖ ^ (j + 1))⁻¹) ‖v‖ := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * ‖v‖ ^ (j - 1)) ‖v‖ :=
      hasDerivAt_pow j ‖v‖
    have h2 := h1.inv (pow_ne_zero j hnorm_ne)
    convert h2 using 1
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp [hnorm_ne]
  have hcomp : HasFDerivAt (fun w : EuclideanVec d => ((‖w‖ ^ j)⁻¹ : ℝ))
      ((-(j : ℝ) * (‖v‖ ^ (j + 1))⁻¹) • (‖v‖⁻¹ • innerSL ℝ v)) v :=
    hpow.comp_hasFDerivAt v hnorm
  convert hcomp using 1
  rw [smul_smul]
  congr 1
  rw [pow_succ, mul_inv]
  ring

private lemma gradV_homogZeroExt_eq (j : ℕ) (p : MvPolynomial (Fin d) ℂ) (x : EuclideanVec d)
    {v : EuclideanVec d} (hv : v ≠ 0) (a : Fin d) :
    gradV (fun _ w => ((‖w‖ ^ j)⁻¹ : ℝ) • evalPolyVec p w) x v a =
      (((‖v‖ ^ j)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v -
      (j : ℂ) * (((‖v‖ ^ (j + 2))⁻¹ : ℝ) : ℂ) * (v a : ℂ) * evalPolyVec p v := by
  have h1 : HasFDerivAt (fun w : EuclideanVec d => (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((-(j : ℝ) * (‖v‖ ^ (j + 2))⁻¹) • innerSL ℝ v)) v :=
    Complex.ofRealCLM.hasFDerivAt.comp v (hasFDerivAt_inv_norm_pow j hv)
  have h2 := hasFDerivAt_evalPolyVec p v
  have hprod := h1.mul h2
  have hfun : (fun w : EuclideanVec d => ((‖w‖ ^ j)⁻¹ : ℝ) • evalPolyVec p w) =
      (fun w : EuclideanVec d => (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ)) * evalPolyVec p := by
    ext w; exact Complex.real_smul
  rw [gradV, hfun, hprod.fderiv]
  simp only [clm_add_apply, clm_smulC_apply, clm_sum_apply, clm_smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  have hsum : ∑ b : Fin d, evalPolyVec (MvPolynomial.pderiv b p) v *
      (((EuclideanSpace.proj b) (eVec d a) : ℝ) : ℂ) =
      evalPolyVec (MvPolynomial.pderiv a p) v := by
    rw [Finset.sum_eq_single a]
    · change evalPolyVec (MvPolynomial.pderiv a p) v * (((eVec d a) a : ℝ) : ℂ) = _
      simp [eVec_apply]
    · intro b _ hba
      change evalPolyVec (MvPolynomial.pderiv b p) v * (((eVec d a) b : ℝ) : ℂ) = 0
      simp [eVec_apply, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hinner : ⟪v, eVec d a⟫_ℝ = v a := inner_eVec_right v a
  rw [hsum, hinner]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  ring

private lemma lapV_homogHarmonic_eq_aux {j : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ homogHarmonicPoly d j) (x v : EuclideanVec d) (hv : ‖v‖ = 1) :
    lapV (fun _ w => ((‖w‖ ^ j)⁻¹ : ℝ) • evalPolyVec p w) x v =
      -((j : ℂ) * ((j : ℂ) + (d : ℂ) - 2)) * evalPolyVec p v := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  rw [lapV, divV]
  have hterm : ∀ a : Fin d,
      fderiv ℝ (fun w => gradV (fun _ y => ((‖y‖ ^ j)⁻¹ : ℝ) • evalPolyVec p y) x w a) v
        (eVec d a) =
      evalPolyVec (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) v -
      (j : ℂ) * (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v -
      (j : ℂ) * (-(j + 2 : ℂ) * (v a : ℂ) ^ 2 * evalPolyVec p v +
        evalPolyVec p v + (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v) := by
    intro a
    let g₁ : EuclideanVec d → ℂ :=
      (fun w => (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ)) * evalPolyVec (MvPolynomial.pderiv a p)
    let g₂ : EuclideanVec d → ℂ :=
      ((fun w => (j : ℂ) * (((‖w‖ ^ (j + 2))⁻¹ : ℝ) : ℂ)) *
        (fun w => (Complex.ofRealCLM.comp (EuclideanSpace.proj a)) w)) * evalPolyVec p
    have heq : (fun w => gradV (fun _ y => ((‖y‖ ^ j)⁻¹ : ℝ) • evalPolyVec p y) x w a) =ᶠ[𝓝 v]
        g₁ - g₂ := by
      filter_upwards [isOpen_ne.mem_nhds hv0] with w hw
      exact gradV_homogZeroExt_eq j p x hw a
    have hg1 : HasFDerivAt g₁
        ((((‖v‖ ^ j)⁻¹ : ℝ) : ℂ) • (∑ b : Fin d,
            evalPolyVec (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)) v •
              (Complex.ofRealCLM.comp (EuclideanSpace.proj b))) +
          evalPolyVec (MvPolynomial.pderiv a p) v •
            (Complex.ofRealCLM.comp ((-(j : ℝ) * (‖v‖ ^ (j + 2))⁻¹) • innerSL ℝ v))) v := by
      have ha1 : HasFDerivAt (fun w : EuclideanVec d => (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ))
          (Complex.ofRealCLM.comp ((-(j : ℝ) * (‖v‖ ^ (j + 2))⁻¹) • innerSL ℝ v)) v :=
        Complex.ofRealCLM.hasFDerivAt.comp v (hasFDerivAt_inv_norm_pow j hv0)
      exact ha1.mul (hasFDerivAt_evalPolyVec (MvPolynomial.pderiv a p) v)
    have hcoord : HasFDerivAt (fun w : EuclideanVec d =>
        (Complex.ofRealCLM.comp (EuclideanSpace.proj a)) w)
        (Complex.ofRealCLM.comp (EuclideanSpace.proj a)) v :=
      ContinuousLinearMap.hasFDerivAt _
    have hinv2 : HasFDerivAt (fun w : EuclideanVec d => (((‖w‖ ^ (j + 2))⁻¹ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((-((j + 2 : ℕ) : ℝ) * (‖v‖ ^ (j + 2 + 2))⁻¹) • innerSL ℝ v)) v :=
      Complex.ofRealCLM.hasFDerivAt.comp v (hasFDerivAt_inv_norm_pow (j + 2) hv0)
    have hmid := (hinv2.const_mul (j : ℂ)).mul hcoord
    have hg2 := hmid.mul (hasFDerivAt_evalPolyVec p v)
    have hsub := (hg1.sub hg2).congr_of_eventuallyEq heq
    rw [hsub.fderiv]
    simp only [clm_sub_apply, clm_add_apply, clm_smulC_apply, clm_sum_apply, clm_smul_apply,
      ContinuousLinearMap.comp_apply, Pi.mul_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, inner_eVec_right, hv, one_pow, inv_one,
      Complex.ofReal_one, one_mul, mul_one]
    have hproj_self : ((EuclideanSpace.proj a) (eVec d a) : ℝ) = 1 := by
      change (eVec d a) a = 1; simp [eVec_apply]
    have hproj_v : ((EuclideanSpace.proj a) v : ℝ) = v a := rfl
    have hsum1 : ∑ b : Fin d, evalPolyVec (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)) v *
        (((EuclideanSpace.proj b) (eVec d a) : ℝ) : ℂ) =
        evalPolyVec (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) v := by
      rw [Finset.sum_eq_single a]
      · change evalPolyVec (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) v *
            (((eVec d a) a : ℝ) : ℂ) = _
        simp [eVec_apply]
      · intro b _ hba
        change evalPolyVec (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)) v *
            (((eVec d a) b : ℝ) : ℂ) = 0
        simp [eVec_apply, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hsum2 : ∑ b : Fin d, evalPolyVec (MvPolynomial.pderiv b p) v *
        (((EuclideanSpace.proj b) (eVec d a) : ℝ) : ℂ) =
        evalPolyVec (MvPolynomial.pderiv a p) v := by
      rw [Finset.sum_eq_single a]
      · change evalPolyVec (MvPolynomial.pderiv a p) v * (((eVec d a) a : ℝ) : ℂ) = _
        simp [eVec_apply]
      · intro b _ hba
        change evalPolyVec (MvPolynomial.pderiv b p) v * (((eVec d a) b : ℝ) : ℂ) = 0
        simp [eVec_apply, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hproj_self, hproj_v, hsum1, hsum2]
    simp only [Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  simp_rw [hterm]
  have hlap0 : ∑ a : Fin d, evalPolyVec (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) v = 0 := by
    have hker : polyLaplacian d p = 0 := hp.2
    have := congrArg (fun q => evalPolyVec q v) hker
    rw [polyLaplacian_apply] at this
    simpa [evalPolyVec, map_sum] using this
  have heuler : ∑ a : Fin d, (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v =
      (j : ℂ) * evalPolyVec p v := by
    have := congrArg (fun q => evalPolyVec q v) (euler_sum_X_mul_pderiv hp.1)
    simpa [evalPolyVec, map_sum, map_mul, MvPolynomial.smul_eq_C_mul] using this
  have hsq : ∑ a : Fin d, (v a : ℂ) ^ 2 = 1 := by
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, sum_coord_sq_eq_norm_sq, hv, one_pow,
      Complex.ofReal_one]
  have hsimp : ∑ a : Fin d,
      (evalPolyVec (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) v -
        (j : ℂ) * (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v -
        (j : ℂ) * (-(j + 2 : ℂ) * (v a : ℂ) ^ 2 * evalPolyVec p v +
          evalPolyVec p v + (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v)) =
      (∑ a : Fin d, evalPolyVec (MvPolynomial.pderiv a (MvPolynomial.pderiv a p)) v) -
      2 * (j : ℂ) * (∑ a : Fin d, (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v) +
      (j : ℂ) * (j + 2 : ℂ) * (∑ a : Fin d, (v a : ℂ) ^ 2) * evalPolyVec p v -
      (j : ℂ) * (∑ _a : Fin d, evalPolyVec p v) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsimp, hlap0, heuler, hsq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Sphere integration by parts via smooth radial bump + polar disintegration -/

private lemma fderiv_homogZero_smul {f : EuclideanVec d → ℂ}
    (hf_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → f (r • v) = f v)
    {v : EuclideanVec d} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hf_diff : DifferentiableAt ℝ f (r • v)) (h : EuclideanVec d) :
    fderiv ℝ f (r • v) h = ((r⁻¹ : ℝ) : ℂ) * fderiv ℝ f v h := by
  have hscale : HasFDerivAt (fun w : EuclideanVec d => r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanVec d)) v :=
    (r • ContinuousLinearMap.id ℝ (EuclideanVec d)).hasFDerivAt
  have hcomp : HasFDerivAt (fun w : EuclideanVec d => f (r • w))
      ((fderiv ℝ f (r • v)).comp (r • ContinuousLinearMap.id ℝ (EuclideanVec d))) v :=
    hf_diff.hasFDerivAt.comp v hscale
  have heq : f =ᶠ[𝓝 v] fun w : EuclideanVec d => f (r • w) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact (hf_hom w hw r hr).symm
  have hf' := hcomp.congr_of_eventuallyEq heq
  have hval := congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L h) hf'.fderiv
  simp only [ContinuousLinearMap.comp_apply, clm_smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Complex.real_smul] at hval
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [hval, Complex.ofReal_inv]
  field_simp [hrC]

private lemma fderiv_conj_apply {f : EuclideanVec d → ℂ} {v : EuclideanVec d}
    (hf : DifferentiableAt ℝ f v) (h : EuclideanVec d) :
    fderiv ℝ (fun w => conj (f w)) v h = conj (fderiv ℝ f v h) := by
  have hcomp : HasFDerivAt (fun w => Complex.conjCLE (f w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f v)) v :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp v hf.hasFDerivAt
  exact congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L h) hcomp.fderiv

private lemma integral_sphere_gradV_eq_neg_divV_aux (hd : 2 ≤ d)
    (u : EuclideanVec d → ℂ) (Z : EuclideanVec d → Fin d → ℂ)
    (hu_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → u (r • v) = u v)
    (hZ_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → ∀ a, Z (r • v) a = Z v a)
    (hZ_tan : ∀ v, v ≠ 0 → ∑ a : Fin d, (v a : ℂ) * Z v a = 0)
    (hu_smooth : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hZ_smooth : ∀ a : Fin d, ContDiffOn ℝ 2 (fun v => Z v a) ({0}ᶜ))
    (x : EuclideanVec d) :
    ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      (∑ a : Fin d, gradV (fun _ w => u w) x v.1 a * conj (Z v.1 a)) ∂(sphereProbMeasure d) =
    - ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      (u v.1 * conj (divV (fun _ w => Z w) x v.1)) ∂(sphereProbMeasure d) := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  -- Smooth radial bump supported in (1/2, 3/2) and equal to 1 on [3/4, 5/4]
  let φBump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := φBump
  let ψ : EuclideanVec d → ℝ := fun w => φ ‖w‖
  have hφ_zero_of_lt : ∀ r : ℝ, r ≤ 1 / 2 → φ r = 0 := fun r hr =>
    φBump.zero_of_le_dist (by dsimp only [φBump]; rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
  have hφ_zero_of_gt : ∀ r : ℝ, 3 / 2 ≤ r → φ r = 0 := fun r hr =>
    φBump.zero_of_le_dist (by dsimp only [φBump]; rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  have hψ_zero_near_zero : ∀ w ∈ Metric.ball (0 : EuclideanVec d) (1 / 2), ψ w = 0 := fun w hw =>
    hφ_zero_of_lt ‖w‖ (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw))
  have hψ_zero_far : ∀ w : EuclideanVec d, 3 / 2 ≤ ‖w‖ → ψ w = 0 := fun w hw =>
    hφ_zero_of_gt ‖w‖ hw
  have hψ_smooth : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have heq : ψ =ᶠ[𝓝 (0 : EuclideanVec d)] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanVec d) (by norm_num : (0 : ℝ) < 1 / 2)]
          with y hy
        exact hψ_zero_near_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · exact (φBump.contDiffAt (n := 1)).comp w (contDiffAt_norm ℝ hw)
  have hψC_smooth : ContDiff ℝ 1 (fun w : EuclideanVec d => (ψ w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ_smooth
  let U : EuclideanVec d → ℂ := fun w => (ψ w : ℂ) * u w
  let W : Fin d → EuclideanVec d → ℂ := fun a w => (ψ w : ℂ) * conj (Z w a)
  have hU_smooth : ContDiff ℝ 1 U := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have heq : U =ᶠ[𝓝 (0 : EuclideanVec d)] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanVec d) (by norm_num : (0 : ℝ) < 1 / 2)]
          with y hy
        simp [U, hψ_zero_near_zero y hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hu1 : ContDiffAt ℝ 1 u w :=
        (hu_smooth.contDiffAt (isOpen_ne.mem_nhds hw)).of_le (by norm_num)
      exact hψC_smooth.contDiffAt.mul hu1
  have hW_smooth : ∀ a : Fin d, ContDiff ℝ 1 (W a) := by
    intro a
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have heq : W a =ᶠ[𝓝 (0 : EuclideanVec d)] fun _ => (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanVec d) (by norm_num : (0 : ℝ) < 1 / 2)]
          with y hy
        simp [W, hψ_zero_near_zero y hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hZ1 : ContDiffAt ℝ 1 (fun y => Z y a) w :=
        ((hZ_smooth a).contDiffAt (isOpen_ne.mem_nhds hw)).of_le (by norm_num)
      have hZc : ContDiffAt ℝ 1 (fun y => conj (Z y a)) w :=
        Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp w hZ1
      exact hψC_smooth.contDiffAt.mul hZc
  have hsupp_compact : ∀ f : EuclideanVec d → ℂ,
      (∀ w, 3 / 2 ≤ ‖w‖ → f w = 0) → HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanVec d) (3 / 2)) ?_
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hw (hf w hlt.le)
  have hU_far : ∀ w, 3 / 2 ≤ ‖w‖ → U w = 0 := fun w hw => by simp [U, hψ_zero_far w hw]
  have hW_far : ∀ a w, 3 / 2 ≤ ‖w‖ → W a w = 0 := fun a w hw => by simp [W, hψ_zero_far w hw]
  have hdU_far : ∀ a w, 2 ≤ ‖w‖ → fderiv ℝ U w (eVec d a) = 0 := by
    intro a w hw
    have heq : U =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (by linarith : (3 / 2 : ℝ) < ‖w‖)]
        with y hy
      exact hU_far y hy.le
    rw [heq.fderiv_eq, fderiv_const_apply]
    simp
  have hdW_far : ∀ a w, 2 ≤ ‖w‖ → fderiv ℝ (W a) w (eVec d a) = 0 := by
    intro a w hw
    have heq : W a =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (by linarith : (3 / 2 : ℝ) < ‖w‖)]
        with y hy
      exact hW_far a y hy.le
    rw [heq.fderiv_eq, fderiv_const_apply]
    simp
  have hsupp_compact2 : ∀ f : EuclideanVec d → ℂ,
      (∀ w, 2 ≤ ‖w‖ → f w = 0) → HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanVec d) 2) ?_
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hw (hf w hlt.le)
  -- Integration by parts on ℝ^d for each coordinate a : Fin d
  have hibp_coord : ∀ a : Fin d,
      ∫ w : EuclideanVec d, U w * fderiv ℝ (W a) w (eVec d a) =
      - ∫ w : EuclideanVec d, fderiv ℝ U w (eVec d a) * W a w := by
    intro a
    have hcontU : Continuous U := hU_smooth.continuous
    have hcontW : Continuous (W a) := (hW_smooth a).continuous
    have hcontdU : Continuous (fun w => fderiv ℝ U w (eVec d a)) :=
      (hU_smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hcontdW : Continuous (fun w => fderiv ℝ (W a) w (eVec d a)) :=
      ((hW_smooth a).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hint1 : Integrable (fun w => fderiv ℝ U w (eVec d a) * W a w) volume :=
      (hcontdU.mul hcontW).integrable_of_hasCompactSupport
        (hsupp_compact2 _ fun w hw => by simp [hdU_far a w hw])
    have hint2 : Integrable (fun w => U w * fderiv ℝ (W a) w (eVec d a)) volume :=
      (hcontU.mul hcontdW).integrable_of_hasCompactSupport
        (hsupp_compact2 _ fun w hw => by simp [hdW_far a w hw])
    have hint3 : Integrable (fun w => U w * W a w) volume :=
      (hcontU.mul hcontW).integrable_of_hasCompactSupport
        (hsupp_compact _ fun w hw => by simp [hU_far w hw])
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2 hint3
      (fun w _ => hU_smooth.differentiable (by norm_num) w)
      (fun w _ => (hW_smooth a).differentiable (by norm_num) w)
  have hint_lhs : ∀ a : Fin d,
      Integrable (fun w : EuclideanVec d => U w * fderiv ℝ (W a) w (eVec d a)) volume := by
    intro a
    exact (hU_smooth.continuous.mul
      (((hW_smooth a).continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hsupp_compact2 _ fun w hw => by simp [hdW_far a w hw])
  have hint_rhs : ∀ a : Fin d,
      Integrable (fun w : EuclideanVec d => fderiv ℝ U w (eVec d a) * W a w) volume := by
    intro a
    exact ((((hU_smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      (hW_smooth a).continuous)).integrable_of_hasCompactSupport
      (hsupp_compact2 _ fun w hw => by simp [hdU_far a w hw])
  -- Sum over coordinates a : Fin d
  have hint_sum : ∀ {s : Finset (Fin d)} (F : Fin d → EuclideanVec d → ℂ),
      (∀ a ∈ s, Integrable (F a) volume) →
      (Integrable (fun w : EuclideanVec d => ∑ a ∈ s, F a w) volume) ∧
      (∫ w : EuclideanVec d, (∑ a ∈ s, F a w) = ∑ a ∈ s, ∫ w : EuclideanVec d, F a w) := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hih := ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have ha_int := hF a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hih.1, by rw [integral_add ha_int hih.1, hih.2]⟩
  have hibp_sum :
      ∫ w : EuclideanVec d, (∑ a : Fin d, U w * fderiv ℝ (W a) w (eVec d a)) =
      - ∫ w : EuclideanVec d, (∑ a : Fin d, fderiv ℝ U w (eVec d a) * W a w) := by
    rw [(hint_sum _ (fun a _ => hint_lhs a)).2,
      (hint_sum _ (fun a _ => hint_rhs a)).2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hibp_coord a
  -- Compute radial derivative of ψ at w ≠ 0
  have hderiv_ψ : ∀ {w : EuclideanVec d}, w ≠ 0 → ∀ a : Fin d,
      fderiv ℝ (fun y : EuclideanVec d => (ψ y : ℂ)) w (eVec d a) =
        ((deriv φ ‖w‖ * (‖w‖⁻¹ * w a) : ℝ) : ℂ) := by
    intro w hw a
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsq : HasFDerivAt (fun y : EuclideanVec d => ‖y‖ ^ 2) (2 • innerSL ℝ w) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖w‖ ^ 2))) (‖w‖ ^ 2) :=
      Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne'
    have hnorm : HasFDerivAt (fun y : EuclideanVec d => ‖y‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
      have hcomp := hsqrt.comp_hasFDerivAt w hsq
      have hfun : (Real.sqrt ∘ fun y : EuclideanVec d => ‖y‖ ^ 2) = fun y => ‖y‖ := by
        ext y; exact Real.sqrt_sq (norm_nonneg y)
      rw [hfun, Real.sqrt_sq (norm_nonneg w)] at hcomp
      convert hcomp using 1
      ext y
      simp [smul_eq_mul]
      field_simp [hnorm_pos.ne']
    have hφ_deriv : HasDerivAt φ (deriv φ ‖w‖) ‖w‖ :=
      ((φBump.contDiff (n := 1)).differentiable (by norm_num) ‖w‖).hasDerivAt
    have hψ_fderiv : HasFDerivAt ψ (deriv φ ‖w‖ • (‖w‖⁻¹ • innerSL ℝ w)) w :=
      hφ_deriv.comp_hasFDerivAt w hnorm
    have hψC_fderiv : HasFDerivAt (fun y : EuclideanVec d => (ψ y : ℂ))
        (Complex.ofRealCLM.comp (deriv φ ‖w‖ • (‖w‖⁻¹ • innerSL ℝ w))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w hψ_fderiv
    rw [hψC_fderiv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, clm_smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, inner_eVec_right]
  -- Simplify integrands at w ≠ 0 using tangency ∑ w_a conj(Z_a) = 0
  have hZ_tan_conj : ∀ {w : EuclideanVec d}, w ≠ 0 → ∑ a : Fin d, (w a : ℂ) * conj (Z w a) = 0 := by
    intro w hw
    have h := congrArg (starRingEnd ℂ) (hZ_tan w hw)
    simpa [map_sum, map_mul] using h
  have hlhs_pt : ∀ {w : EuclideanVec d}, w ≠ 0 →
      (∑ a : Fin d, U w * fderiv ℝ (W a) w (eVec d a)) =
      (((φ ‖w‖) ^ 2 : ℝ) : ℂ) * u w *
        conj (∑ a : Fin d, fderiv ℝ (fun y => Z y a) w (eVec d a)) := by
    intro w hw
    have hterm : ∀ a : Fin d,
        U w * fderiv ℝ (W a) w (eVec d a) =
        U w * ((deriv φ ‖w‖ * ‖w‖⁻¹ : ℝ) : ℂ) * ((w a : ℂ) * conj (Z w a)) +
        (((φ ‖w‖) ^ 2 : ℝ) : ℂ) * u w * conj (fderiv ℝ (fun y => Z y a) w (eVec d a)) := by
      intro a
      have hZdiff : DifferentiableAt ℝ (fun y => Z y a) w :=
        ((hZ_smooth a).contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by norm_num)
      have hZcdiff : DifferentiableAt ℝ (fun y => conj (Z y a)) w :=
        Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp w hZdiff
      have hprod := (hψC_smooth.differentiable (by norm_num) w).hasFDerivAt.mul hZcdiff.hasFDerivAt
      have hW_eq : W a = (fun y => (ψ y : ℂ)) * (fun y => conj (Z y a)) := rfl
      rw [hW_eq, hprod.fderiv]
      simp only [clm_add_apply, clm_smulC_apply]
      rw [hderiv_ψ hw a, fderiv_conj_apply hZdiff]
      simp only [U, ψ, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hZ_tan_conj hw, mul_zero, zero_add,
      map_sum]
  have hrhs_pt : ∀ {w : EuclideanVec d}, w ≠ 0 →
      (∑ a : Fin d, fderiv ℝ U w (eVec d a) * W a w) =
      (((φ ‖w‖) ^ 2 : ℝ) : ℂ) *
        (∑ a : Fin d, fderiv ℝ u w (eVec d a) * conj (Z w a)) := by
    intro w hw
    have hudiff : DifferentiableAt ℝ u w :=
      (hu_smooth.contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by norm_num)
    have hterm : ∀ a : Fin d,
        fderiv ℝ U w (eVec d a) * W a w =
        ((deriv φ ‖w‖ * ‖w‖⁻¹ : ℝ) : ℂ) * u w * (φ ‖w‖ : ℂ) * ((w a : ℂ) * conj (Z w a)) +
        (((φ ‖w‖) ^ 2 : ℝ) : ℂ) * (fderiv ℝ u w (eVec d a) * conj (Z w a)) := by
      intro a
      have hprod := (hψC_smooth.differentiable (by norm_num) w).hasFDerivAt.mul hudiff.hasFDerivAt
      have hU_eq : U = (fun y => (ψ y : ℂ)) * u := rfl
      rw [hU_eq, hprod.fderiv]
      simp only [clm_add_apply, clm_smulC_apply]
      rw [hderiv_ψ hw a]
      simp only [W, ψ, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hZ_tan_conj hw, mul_zero, zero_add]
  -- Disintegrate both integrals on ℝ^d into sphere × radial product
  let ν : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanVec d) - 1)
  let rad : Ioi (0 : ℝ) → ℝ := fun r => (φ r.1) ^ 2 * r.1⁻¹
  have hdisint : ∀ (F : EuclideanVec d → ℂ) (G : Metric.sphere (0 : EuclideanVec d) 1 → ℂ),
      (∀ (v : Metric.sphere (0 : EuclideanVec d) 1) (r : Ioi (0 : ℝ)),
        F (r.1 • v.1) = G v * (rad r : ℂ)) →
      ∫ w : EuclideanVec d, F w =
        (∫ v : Metric.sphere (0 : EuclideanVec d) 1, G v ∂(volume : Measure (EuclideanVec d)).toSphere) *
        (∫ r : Ioi (0 : ℝ), (rad r : ℂ) ∂ν) := by
    intro F G hFG
    have h0 : (volume : Measure (EuclideanVec d)) ({0} : Set (EuclideanVec d)) = 0 :=
      measure_singleton 0
    have hcompl : ∫ w : EuclideanVec d, F w = ∫ w in ({0}ᶜ : Set (EuclideanVec d)), F w := by
      rw [← setIntegral_univ]
      exact (setIntegral_congr_set (ae_eq_univ.mpr (by simp [h0]))).symm
    rw [hcompl, ← integral_subtype_comap (measurableSet_singleton (0 : EuclideanVec d)).compl F]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure (EuclideanVec d)))
    have heq_mp := hmp.integral_comp (homeomorphUnitSphereProd (EuclideanVec d)).measurableEmbedding
      (fun p : Metric.sphere (0 : EuclideanVec d) 1 × Ioi (0 : ℝ) =>
        F ((homeomorphUnitSphereProd (EuclideanVec d)).symm p).1)
    have hcomp_eq : (fun w : ({0}ᶜ : Set (EuclideanVec d)) =>
        F ((homeomorphUnitSphereProd (EuclideanVec d)).symm
          (homeomorphUnitSphereProd (EuclideanVec d) w)).1) =
        fun w : ({0}ᶜ : Set (EuclideanVec d)) => F w.1 := by
      ext w; simp
    rw [hcomp_eq] at heq_mp
    rw [heq_mp]
    have hsymm_eq : (fun p : Metric.sphere (0 : EuclideanVec d) 1 × Ioi (0 : ℝ) =>
        F ((homeomorphUnitSphereProd (EuclideanVec d)).symm p).1) =
        fun p => G p.1 * (rad p.2 : ℂ) := by
      ext ⟨v, r⟩
      exact hFG v r
    rw [hsymm_eq]
    exact integral_prod_mul G (fun r => (rad r : ℂ))
  -- Apply disintegration to LHS and RHS
  have hLHS_eq :
      ∫ w : EuclideanVec d, (∑ a : Fin d, U w * fderiv ℝ (W a) w (eVec d a)) =
      (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (u v.1 * conj (divV (fun _ w => Z w) x v.1)) ∂(volume : Measure (EuclideanVec d)).toSphere) *
      (∫ r : Ioi (0 : ℝ), (rad r : ℂ) ∂ν) := by
    refine hdisint _ _ fun v r => ?_
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv0 : v.1 ≠ 0 := by intro h; rw [h, norm_zero] at hv1; norm_num at hv1
    have hr0 : 0 < r.1 := r.2
    have hrv0 : r.1 • v.1 ≠ 0 := smul_ne_zero hr0.ne' hv0
    have hnorm_rv : ‖r.1 • v.1‖ = r.1 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hv1, mul_one]
    rw [hlhs_pt hrv0, hnorm_rv, hu_hom v.1 hv0 r.1 hr0]
    have hdiv : ∑ a : Fin d, fderiv ℝ (fun y => Z y a) (r.1 • v.1) (eVec d a) =
        ((r.1⁻¹ : ℝ) : ℂ) * divV (fun _ w => Z w) x v.1 := by
      rw [divV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hZa_diff : DifferentiableAt ℝ (fun y => Z y a) (r.1 • v.1) :=
        ((hZ_smooth a).contDiffAt (isOpen_ne.mem_nhds hrv0)).differentiableAt (by norm_num)
      exact fderiv_homogZero_smul (fun w hw s hs => hZ_hom w hw s hs a) hv0 hr0 hZa_diff (eVec d a)
    rw [hdiv, map_mul, Complex.conj_ofReal]
    simp only [rad, Complex.ofReal_mul]
    ring
  have hRHS_eq :
      ∫ w : EuclideanVec d, (∑ a : Fin d, fderiv ℝ U w (eVec d a) * W a w) =
      (∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (∑ a : Fin d, gradV (fun _ w => u w) x v.1 a * conj (Z v.1 a))
        ∂(volume : Measure (EuclideanVec d)).toSphere) *
      (∫ r : Ioi (0 : ℝ), (rad r : ℂ) ∂ν) := by
    refine hdisint _ _ fun v r => ?_
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hv0 : v.1 ≠ 0 := by intro h; rw [h, norm_zero] at hv1; norm_num at hv1
    have hr0 : 0 < r.1 := r.2
    have hrv0 : r.1 • v.1 ≠ 0 := smul_ne_zero hr0.ne' hv0
    have hnorm_rv : ‖r.1 • v.1‖ = r.1 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hv1, mul_one]
    rw [hrhs_pt hrv0, hnorm_rv]
    have hudiff : DifferentiableAt ℝ u (r.1 • v.1) :=
      (hu_smooth.contDiffAt (isOpen_ne.mem_nhds hrv0)).differentiableAt (by norm_num)
    have hgrad : ∑ a : Fin d, fderiv ℝ u (r.1 • v.1) (eVec d a) * conj (Z (r.1 • v.1) a) =
        ((r.1⁻¹ : ℝ) : ℂ) * ∑ a : Fin d, gradV (fun _ w => u w) x v.1 a * conj (Z v.1 a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fderiv_homogZero_smul hu_hom hv0 hr0 hudiff (eVec d a), hZ_hom v.1 hv0 r.1 hr0 a, gradV]
      ring
    rw [hgrad]
    simp only [rad, Complex.ofReal_mul]
    ring
  -- Show the radial integral ∫ rad ∂ν is strictly positive (hence nonzero in ℂ)
  have hrad_int : Integrable rad ν := by
    let r₃ : Ioi (0 : ℝ) := ⟨2, by norm_num⟩
    have hrad_nonneg : ∀ r : Ioi (0 : ℝ), 0 ≤ rad r := fun r =>
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr r.2.le)
    have hcont : Continuous rad :=
      (φBump.continuous.comp continuous_subtypeVal).pow 2 |>.mul
        (continuous_subtypeVal.inv₀ fun r => r.2.ne')
    have hle_Iio : Function.support rad ⊆ Iio r₃ := by
      intro r hr
      by_contra hge
      have h2 : (2 : ℝ) ≤ r.1 := not_lt.mp hge
      have : φ r.1 = 0 := hφ_zero_of_gt r.1 (by linarith)
      exact hr (by simp [rad, this])
    have hfin : ν (Iio r₃) < ⊤ := by
      simp [ν, Measure.volumeIoiPow_apply_Iio]
    have hbdd : ∃ C, ∀ r ∈ Iio r₃, ‖rad r‖ ≤ C := by
      refine ⟨2, fun r _ => ?_⟩
      rw [Real.norm_of_nonneg (hrad_nonneg r)]
      by_cases hlt : r.1 ≤ 1 / 2
      · simp [rad, hφ_zero_of_lt r.1 hlt]
      · push Not at hlt
        have hφ1 : (φ r.1) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ φ r.1 := φBump.nonneg
          have h1 : φ r.1 ≤ 1 := φBump.le_one
          nlinarith
        have hinv : r.1⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ r.2 (by norm_num : (0 : ℝ) < 2)]
          linarith
        calc
          (φ r.1) ^ 2 * r.1⁻¹ ≤ 1 * 2 := mul_le_mul hφ1 hinv (inv_nonneg.mpr r.2.le) zero_le_one
          _ = 2 := one_mul 2
    obtain ⟨C, hC⟩ := hbdd
    have hint_on : IntegrableOn rad (Iio r₃) ν :=
      IntegrableOn.of_bound hfin hcont.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_Iio hC)
    have hind : rad = Set.indicator (Iio r₃) rad := by
      ext r
      by_cases hr : r ∈ Iio r₃
      · simp [Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr]
        by_contra hne
        exact hr (hle_Iio hne)
    rw [hind]
    exact (integrable_indicator_iff measurableSet_Iio).mpr hint_on
  have hrad_pos : 0 < ∫ r : Ioi (0 : ℝ), rad r ∂ν := by
    set n := Module.finrank ℝ (EuclideanVec d) - 1
    let r₁ : Ioi (0 : ℝ) := ⟨3 / 4, by norm_num⟩
    let r₂ : Ioi (0 : ℝ) := ⟨5 / 4, by norm_num⟩
    let s : Set (Ioi (0 : ℝ)) := Iio r₂ \ Iio r₁
    have hs_meas : MeasurableSet s := measurableSet_Iio.diff measurableSet_Iio
    have hrad_nonneg : ∀ r : Ioi (0 : ℝ), 0 ≤ rad r := fun r =>
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr r.2.le)
    have hrad_on_s : ∀ r ∈ s, (4 / 5 : ℝ) ≤ rad r := by
      intro r hr
      have hge : (3 / 4 : ℝ) ≤ r.1 := not_lt.mp hr.2
      have hlt : r.1 < 5 / 4 := hr.1
      have hφ1 : φ r.1 = 1 := φBump.one_of_mem_closedBall (by
        dsimp only [φBump]
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith)
      simp only [rad, hφ1, one_pow, one_mul]
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4 / 5) r.2]
      linarith
    have hνs_pos : 0 < ν.real s := by
      have hsub : Iio r₁ ⊆ Iio r₂ := fun r hr => lt_trans hr (by show (3 / 4 : ℝ) < 5 / 4; norm_num)
      have hfin1 : ν (Iio r₁) ≠ ⊤ := by simp [ν, Measure.volumeIoiPow_apply_Iio]
      rw [Measure.real, measure_sdiff hsub measurableSet_Iio.nullMeasurableSet hfin1]
      simp only [ν, Measure.volumeIoiPow_apply_Iio]
      have hlt : (r₁.1 ^ (n + 1) / (n + 1 : ℝ)) < (r₂.1 ^ (n + 1) / (n + 1 : ℝ)) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        exact pow_lt_pow_left₀ (by show (3 / 4 : ℝ) < 5 / 4; norm_num) (by positivity) (Nat.succ_ne_zero n)
      rw [← ENNReal.ofReal_sub _ (by positivity), ENNReal.toReal_ofReal (by linarith)]
      linarith
    have hle1 : (4 / 5 : ℝ) * ν.real s ≤ ∫ r in s, rad r ∂ν := by
      have hfin_s : ν s < ⊤ := (measure_mono sdiff_subset).trans_lt (by simp [ν, Measure.volumeIoiPow_apply_Iio])
      calc
        (4 / 5 : ℝ) * ν.real s = ∫ _ in s, (4 / 5 : ℝ) ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ r in s, rad r ∂ν := by
          refine setIntegral_mono_on (integrableOn_const hfin_s.ne) hrad_int.integrableOn hs_meas hrad_on_s
    have hle2 : ∫ r in s, rad r ∂ν ≤ ∫ r : Ioi (0 : ℝ), rad r ∂ν :=
      setIntegral_le_integral hrad_int (ae_of_all _ hrad_nonneg)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 4 / 5) hνs_pos]
  have hradC_ne : (∫ r : Ioi (0 : ℝ), (rad r : ℂ) ∂ν) ≠ 0 := by
    have heqC : (∫ r : Ioi (0 : ℝ), (rad r : ℂ) ∂ν) = ((∫ r : Ioi (0 : ℝ), rad r ∂ν : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hrad_int
    rw [heqC]
    exact Complex.ofReal_ne_zero.mpr hrad_pos.ne'
  rw [hLHS_eq, hRHS_eq, ← neg_mul] at hibp_sum
  have htoSphere :
      ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (u v.1 * conj (divV (fun _ w => Z w) x v.1)) ∂(volume : Measure (EuclideanVec d)).toSphere =
      - ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
        (∑ a : Fin d, gradV (fun _ w => u w) x v.1 a * conj (Z v.1 a))
        ∂(volume : Measure (EuclideanVec d)).toSphere :=
    mul_right_cancel₀ hradC_ne hibp_sum
  -- Scale from volume.toSphere to sphereProbMeasure d
  have hscale : ∀ f : Metric.sphere (0 : EuclideanVec d) 1 → ℂ,
      ∫ v, f v ∂(sphereProbMeasure d) =
        ((((volume : Measure (EuclideanVec d)).toSphere Set.univ)⁻¹).toReal : ℂ) *
        ∫ v, f v ∂(volume : Measure (EuclideanVec d)).toSphere := by
    intro f
    rw [sphereProbMeasure, integral_smul_measure, Complex.real_smul]
  rw [hscale, hscale, htoSphere]
  ring

/-- **Orthogonality**: `ℋ_j ⊥ ℋ_k` in `L^2(S^{d-1}, σ)` for `j ≠ k` (`d ≥ 2`). -/
theorem sphereHarmonicSubspace_orthogonal (hd : 2 ≤ d) {j k : ℕ} (hjk : j ≠ k) :
    ∀ u ∈ sphereHarmonicSubspace d j, ∀ w ∈ sphereHarmonicSubspace d k,
      ⟪u, w⟫_ℂ = 0 := by
  have := isFiniteMeasure_sphereProbMeasure d
  -- Reduce via bilinearity to polynomial generators p ∈ homogHarmonicPoly d j, q ∈ homogHarmonicPoly d k
  have hgen : ∀ p ∈ homogHarmonicPoly d j, ∀ q ∈ homogHarmonicPoly d k,
      ⟪polyToSphereLp d p, polyToSphereLp d q⟫_ℂ = 0 := by
    intro p hp q hq
    let U : EuclideanVec d → ℂ := fun v => ((‖v‖ ^ j)⁻¹ : ℝ) • evalPolyVec p v
    let V : EuclideanVec d → ℂ := fun v => ((‖v‖ ^ k)⁻¹ : ℝ) • evalPolyVec q v
    let x0 : EuclideanVec d := 0
    have hU_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → U (r • v) = U v := by
      intro v hv r hr
      simp only [U, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_inv, Complex.real_smul]
      have heval : evalPolyVec p (r • v) = ((r ^ j : ℝ) : ℂ) * evalPolyVec p v := by
        have h := hp.1.eval_smul (r : ℂ) (fun a : Fin d => (v a : ℂ))
        have harg : (fun a : Fin d => (((r • v) a : ℝ) : ℂ)) =
            (r : ℂ) • (fun a : Fin d => (v a : ℂ)) := by
          ext a; simp [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        rw [evalPolyVec, harg]
        simpa [evalPolyVec, Complex.ofReal_pow] using h
      rw [heval]
      have hrC : ((r ^ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero j hr.ne')
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] at hrC ⊢
      field_simp [hrC]
    have hV_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → V (r • v) = V v := by
      intro v hv r hr
      simp only [V, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_inv, Complex.real_smul]
      have heval : evalPolyVec q (r • v) = ((r ^ k : ℝ) : ℂ) * evalPolyVec q v := by
        have h := hq.1.eval_smul (r : ℂ) (fun a : Fin d => (v a : ℂ))
        have harg : (fun a : Fin d => (((r • v) a : ℝ) : ℂ)) =
            (r : ℂ) • (fun a : Fin d => (v a : ℂ)) := by
          ext a; simp [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        rw [evalPolyVec, harg]
        simpa [evalPolyVec, Complex.ofReal_pow] using h
      rw [heval]
      have hrC : ((r ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero k hr.ne')
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] at hrC ⊢
      field_simp [hrC]
    have hinv_smooth : ∀ m : ℕ, ContDiffOn ℝ 2 (fun w : EuclideanVec d => (((‖w‖ ^ m)⁻¹ : ℝ) : ℂ)) ({0}ᶜ) := by
      intro m
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
      refine ContDiffOn.inv ((contDiffOn_id.norm ℝ fun w hw => hw).pow m) ?_
      intro w hw
      exact pow_ne_zero m (norm_ne_zero_iff.mpr hw)
    have hU_smooth : ContDiffOn ℝ 2 U ({0}ᶜ) := by
      have hfun : U = fun w => (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ) * evalPolyVec p w := by
        ext w; exact Complex.real_smul
      rw [hfun]
      exact (hinv_smooth j).mul (contDiff_evalPolyVec 2 p).contDiffOn
    have hV_smooth : ContDiffOn ℝ 2 V ({0}ᶜ) := by
      have hfun : V = fun w => (((‖w‖ ^ k)⁻¹ : ℝ) : ℂ) * evalPolyVec q w := by
        ext w; exact Complex.real_smul
      rw [hfun]
      exact (hinv_smooth k).mul (contDiff_evalPolyVec 2 q).contDiffOn
    -- Define tangential 0-homogeneous vector fields ZU = ‖v‖ • gradV U and ZV = ‖v‖ • gradV V
    let ZU : EuclideanVec d → Fin d → ℂ := fun w a => (‖w‖ : ℂ) * gradV (fun _ y => U y) x0 w a
    let ZV : EuclideanVec d → Fin d → ℂ := fun w a => (‖w‖ : ℂ) * gradV (fun _ y => V y) x0 w a
    have hZU_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → ∀ a, ZU (r • v) a = ZU v a := by
      intro v hv r hr a
      have hrv0 : r • v ≠ 0 := smul_ne_zero hr.ne' hv
      have hdiff : DifferentiableAt ℝ U (r • v) :=
        (hU_smooth.contDiffAt (isOpen_ne.mem_nhds hrv0)).differentiableAt (by norm_num)
      simp only [ZU, gradV, norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul]
      rw [fderiv_homogZero_smul hU_hom hv hr hdiff (eVec d a)]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      simp only [Complex.ofReal_inv]
      field_simp [hrC]
    have hZV_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → ∀ a, ZV (r • v) a = ZV v a := by
      intro v hv r hr a
      have hrv0 : r • v ≠ 0 := smul_ne_zero hr.ne' hv
      have hdiff : DifferentiableAt ℝ V (r • v) :=
        (hV_smooth.contDiffAt (isOpen_ne.mem_nhds hrv0)).differentiableAt (by norm_num)
      simp only [ZV, gradV, norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul]
      rw [fderiv_homogZero_smul hV_hom hv hr hdiff (eVec d a)]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      simp only [Complex.ofReal_inv]
      field_simp [hrC]
    have hgradU_tan : ∀ v, v ≠ 0 → ∑ a : Fin d, (v a : ℂ) * gradV (fun _ y => U y) x0 v a = 0 := by
      intro v hv
      dsimp only [U]
      simp_rw [gradV_homogZeroExt_eq j p x0 hv]
      have heuler : ∑ a : Fin d, (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v =
          (j : ℂ) * evalPolyVec p v := by
        have := congrArg (fun f => evalPolyVec f v) (euler_sum_X_mul_pderiv hp.1)
        simpa [evalPolyVec, map_sum, map_mul, MvPolynomial.smul_eq_C_mul] using this
      have hsq : ∑ a : Fin d, (v a : ℂ) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, sum_coord_sq_eq_norm_sq]
      have hsplit : ∑ a : Fin d, (v a : ℂ) *
          ((((‖v‖ ^ j)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v -
            (j : ℂ) * (((‖v‖ ^ (j + 2))⁻¹ : ℝ) : ℂ) * (v a : ℂ) * evalPolyVec p v) =
          (((‖v‖ ^ j)⁻¹ : ℝ) : ℂ) * (∑ a : Fin d, (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) v) -
          (j : ℂ) * (((‖v‖ ^ (j + 2))⁻¹ : ℝ) : ℂ) * (∑ a : Fin d, (v a : ℂ) ^ 2) * evalPolyVec p v := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsplit, heuler, hsq]
      have hnormC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      simp only [Complex.ofReal_inv, Complex.ofReal_pow, pow_add, Complex.ofReal_mul]
      field_simp [hnormC]
      ring
    have hgradV_tan : ∀ v, v ≠ 0 → ∑ a : Fin d, (v a : ℂ) * gradV (fun _ y => V y) x0 v a = 0 := by
      intro v hv
      dsimp only [V]
      simp_rw [gradV_homogZeroExt_eq k q x0 hv]
      have heuler : ∑ a : Fin d, (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a q) v =
          (k : ℂ) * evalPolyVec q v := by
        have := congrArg (fun f => evalPolyVec f v) (euler_sum_X_mul_pderiv hq.1)
        simpa [evalPolyVec, map_sum, map_mul, MvPolynomial.smul_eq_C_mul] using this
      have hsq : ∑ a : Fin d, (v a : ℂ) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, sum_coord_sq_eq_norm_sq]
      have hsplit : ∑ a : Fin d, (v a : ℂ) *
          ((((‖v‖ ^ k)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a q) v -
            (k : ℂ) * (((‖v‖ ^ (k + 2))⁻¹ : ℝ) : ℂ) * (v a : ℂ) * evalPolyVec q v) =
          (((‖v‖ ^ k)⁻¹ : ℝ) : ℂ) * (∑ a : Fin d, (v a : ℂ) * evalPolyVec (MvPolynomial.pderiv a q) v) -
          (k : ℂ) * (((‖v‖ ^ (k + 2))⁻¹ : ℝ) : ℂ) * (∑ a : Fin d, (v a : ℂ) ^ 2) * evalPolyVec q v := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsplit, heuler, hsq]
      have hnormC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      simp only [Complex.ofReal_inv, Complex.ofReal_pow, pow_add, Complex.ofReal_mul]
      field_simp [hnormC]
      ring
    have hZU_tan : ∀ v, v ≠ 0 → ∑ a : Fin d, (v a : ℂ) * ZU v a = 0 := by
      intro v hv
      have : ∑ a : Fin d, (v a : ℂ) * ZU v a =
          (‖v‖ : ℂ) * ∑ a : Fin d, (v a : ℂ) * gradV (fun _ y => U y) x0 v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by dsimp [ZU]; ring
      rw [this, hgradU_tan v hv, mul_zero]
    have hZV_tan : ∀ v, v ≠ 0 → ∑ a : Fin d, (v a : ℂ) * ZV v a = 0 := by
      intro v hv
      have : ∑ a : Fin d, (v a : ℂ) * ZV v a =
          (‖v‖ : ℂ) * ∑ a : Fin d, (v a : ℂ) * gradV (fun _ y => V y) x0 v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by dsimp [ZV]; ring
      rw [this, hgradV_tan v hv, mul_zero]
    have hnormC_smooth : ContDiffOn ℝ 2 (fun w : EuclideanVec d => (‖w‖ : ℂ)) ({0}ᶜ) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_id.norm ℝ fun _ hw => hw)
    have hZU_smooth : ∀ a : Fin d, ContDiffOn ℝ 2 (fun w => ZU w a) ({0}ᶜ) := by
      intro a
      have hcongr : Set.EqOn (fun w => ZU w a)
          (fun w => (‖w‖ : ℂ) *
            ((((‖w‖ ^ j)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) w -
              (j : ℂ) * (((‖w‖ ^ (j + 2))⁻¹ : ℝ) : ℂ) * (w a : ℂ) * evalPolyVec p w)) ({0}ᶜ) := by
        intro w hw
        dsimp [ZU]
        rw [gradV_homogZeroExt_eq j p x0 hw a]
      refine ContDiffOn.congr ?_ hcongr
      refine hnormC_smooth.mul ?_
      refine ((hinv_smooth j).mul (contDiff_evalPolyVec 2 _).contDiffOn).sub ?_
      refine (((contDiffOn_const.mul (hinv_smooth (j + 2))).mul
        ((Complex.ofRealCLM.comp (EuclideanSpace.proj a)).contDiff.contDiffOn)).mul
        (contDiff_evalPolyVec 2 p).contDiffOn)
    have hZV_smooth : ∀ a : Fin d, ContDiffOn ℝ 2 (fun w => ZV w a) ({0}ᶜ) := by
      intro a
      have hcongr : Set.EqOn (fun w => ZV w a)
          (fun w => (‖w‖ : ℂ) *
            ((((‖w‖ ^ k)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a q) w -
              (k : ℂ) * (((‖w‖ ^ (k + 2))⁻¹ : ℝ) : ℂ) * (w a : ℂ) * evalPolyVec q w)) ({0}ᶜ) := by
        intro w hw
        dsimp [ZV]
        rw [gradV_homogZeroExt_eq k q x0 hw a]
      refine ContDiffOn.congr ?_ hcongr
      refine hnormC_smooth.mul ?_
      refine ((hinv_smooth k).mul (contDiff_evalPolyVec 2 _).contDiffOn).sub ?_
      refine (((contDiffOn_const.mul (hinv_smooth (k + 2))).mul
        ((Complex.ofRealCLM.comp (EuclideanSpace.proj a)).contDiff.contDiffOn)).mul
        (contDiff_evalPolyVec 2 q).contDiffOn)
    -- At ‖v‖ = 1: divV ZU = lapV U and divV ZV = lapV V
    have hdivZU : ∀ v : EuclideanVec d, ‖v‖ = 1 →
        divV (fun _ w => ZU w) x0 v = lapV (fun _ w => U w) x0 v := by
      intro v hv
      have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
      rw [divV, lapV, divV]
      have hterm : ∀ a : Fin d,
          fderiv ℝ (fun w => ZU w a) v (eVec d a) =
            (v a : ℂ) * gradV (fun _ y => U y) x0 v a +
            fderiv ℝ (fun w => gradV (fun _ y => U y) x0 w a) v (eVec d a) := by
        intro a
        have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hnorm : HasFDerivAt (fun w : EuclideanVec d => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
          have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
          have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne'
          have hcomp := hsqrt.comp_hasFDerivAt v hsq
          have hfun : (Real.sqrt ∘ fun w : EuclideanVec d => ‖w‖ ^ 2) = fun w => ‖w‖ := by
            ext w; exact Real.sqrt_sq (norm_nonneg w)
          rw [hfun, Real.sqrt_sq (norm_nonneg v)] at hcomp
          convert hcomp using 1
          ext w; simp [smul_eq_mul]; field_simp [hnorm_pos.ne']
        have hnormC : HasFDerivAt (fun w : EuclideanVec d => (‖w‖ : ℂ))
            (Complex.ofRealCLM.comp (‖v‖⁻¹ • innerSL ℝ v)) v :=
          Complex.ofRealCLM.hasFDerivAt.comp v hnorm
        have hg_diff : DifferentiableAt ℝ (fun w => gradV (fun _ y => U y) x0 w a) v := by
          have heq : (fun w => gradV (fun _ y => U y) x0 w a) =ᶠ[𝓝 v]
              fun w => (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) w -
                (j : ℂ) * (((‖w‖ ^ (j + 2))⁻¹ : ℝ) : ℂ) * (w a : ℂ) * evalPolyVec p w := by
            filter_upwards [isOpen_ne.mem_nhds hv0] with w hw
            exact gradV_homogZeroExt_eq j p x0 hw a
          have hcd : ContDiffOn ℝ 2 (fun w =>
              (((‖w‖ ^ j)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a p) w -
                (j : ℂ) * (((‖w‖ ^ (j + 2))⁻¹ : ℝ) : ℂ) * (w a : ℂ) * evalPolyVec p w) ({0}ᶜ) := by
            refine ((hinv_smooth j).mul (contDiff_evalPolyVec 2 _).contDiffOn).sub ?_
            exact (((contDiffOn_const.mul (hinv_smooth (j + 2))).mul
              ((Complex.ofRealCLM.comp (EuclideanSpace.proj a)).contDiff.contDiffOn)).mul
              (contDiff_evalPolyVec 2 p).contDiffOn)
          exact ((hcd.contDiffAt (isOpen_ne.mem_nhds hv0)).differentiableAt (by norm_num)).congr_of_eventuallyEq heq
        have hprod := hnormC.mul hg_diff.hasFDerivAt
        have hZU_eq : (fun w => ZU w a) = (fun w => (‖w‖ : ℂ)) * (fun w => gradV (fun _ y => U y) x0 w a) := rfl
        rw [hZU_eq, hprod.fderiv]
        simp only [clm_add_apply, clm_smulC_apply, clm_smul_apply,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          innerSL_apply_apply, smul_eq_mul, inner_eVec_right, hv, inv_one, one_mul,
          Complex.ofReal_one]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, hgradU_tan v hv0, zero_add]
    have hdivZV : ∀ v : EuclideanVec d, ‖v‖ = 1 →
        divV (fun _ w => ZV w) x0 v = lapV (fun _ w => V w) x0 v := by
      intro v hv
      have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
      rw [divV, lapV, divV]
      have hterm : ∀ a : Fin d,
          fderiv ℝ (fun w => ZV w a) v (eVec d a) =
            (v a : ℂ) * gradV (fun _ y => V y) x0 v a +
            fderiv ℝ (fun w => gradV (fun _ y => V y) x0 w a) v (eVec d a) := by
        intro a
        have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hnorm : HasFDerivAt (fun w : EuclideanVec d => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
          have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
          have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne'
          have hcomp := hsqrt.comp_hasFDerivAt v hsq
          have hfun : (Real.sqrt ∘ fun w : EuclideanVec d => ‖w‖ ^ 2) = fun w => ‖w‖ := by
            ext w; exact Real.sqrt_sq (norm_nonneg w)
          rw [hfun, Real.sqrt_sq (norm_nonneg v)] at hcomp
          convert hcomp using 1
          ext w; simp [smul_eq_mul]; field_simp [hnorm_pos.ne']
        have hnormC : HasFDerivAt (fun w : EuclideanVec d => (‖w‖ : ℂ))
            (Complex.ofRealCLM.comp (‖v‖⁻¹ • innerSL ℝ v)) v :=
          Complex.ofRealCLM.hasFDerivAt.comp v hnorm
        have hg_diff : DifferentiableAt ℝ (fun w => gradV (fun _ y => V y) x0 w a) v := by
          have heq : (fun w => gradV (fun _ y => V y) x0 w a) =ᶠ[𝓝 v]
              fun w => (((‖w‖ ^ k)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a q) w -
                (k : ℂ) * (((‖w‖ ^ (k + 2))⁻¹ : ℝ) : ℂ) * (w a : ℂ) * evalPolyVec q w := by
            filter_upwards [isOpen_ne.mem_nhds hv0] with w hw
            exact gradV_homogZeroExt_eq k q x0 hw a
          have hcd : ContDiffOn ℝ 2 (fun w =>
              (((‖w‖ ^ k)⁻¹ : ℝ) : ℂ) * evalPolyVec (MvPolynomial.pderiv a q) w -
                (k : ℂ) * (((‖w‖ ^ (k + 2))⁻¹ : ℝ) : ℂ) * (w a : ℂ) * evalPolyVec q w) ({0}ᶜ) := by
            refine ((hinv_smooth k).mul (contDiff_evalPolyVec 2 _).contDiffOn).sub ?_
            exact (((contDiffOn_const.mul (hinv_smooth (k + 2))).mul
              ((Complex.ofRealCLM.comp (EuclideanSpace.proj a)).contDiff.contDiffOn)).mul
              (contDiff_evalPolyVec 2 q).contDiffOn)
          exact ((hcd.contDiffAt (isOpen_ne.mem_nhds hv0)).differentiableAt (by norm_num)).congr_of_eventuallyEq heq
        have hprod := hnormC.mul hg_diff.hasFDerivAt
        have hZV_eq : (fun w => ZV w a) = (fun w => (‖w‖ : ℂ)) * (fun w => gradV (fun _ y => V y) x0 w a) := rfl
        rw [hZV_eq, hprod.fderiv]
        simp only [clm_add_apply, clm_smulC_apply, clm_smul_apply,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          innerSL_apply_apply, smul_eq_mul, inner_eVec_right, hv, inv_one, one_mul,
          Complex.ofReal_one]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, hgradV_tan v hv0, zero_add]
    -- Apply sphere IBP twice
    have hibp1 := integral_sphere_gradV_eq_neg_divV_aux hd U ZV hU_hom hZV_hom hZV_tan hU_smooth hZV_smooth x0
    have hibp2 := integral_sphere_gradV_eq_neg_divV_aux hd V ZU hV_hom hZU_hom hZU_tan hV_smooth hZU_smooth x0
    have hibp2_conj := congrArg (starRingEnd ℂ) hibp2
    rw [← integral_conj, map_neg, ← integral_conj] at hibp2_conj
    have hgrad_symm :
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          (∑ a : Fin d, gradV (fun _ w => U w) x0 v.1 a * conj (ZV v.1 a)) ∂(sphereProbMeasure d) =
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (∑ a : Fin d, gradV (fun _ w => V w) x0 v.1 a * conj (ZU v.1 a)) ∂(sphereProbMeasure d) := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ZU, ZV, hv,
        Complex.ofReal_one, one_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hsymm :
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          (U v.1 * conj (divV (fun _ w => ZV w) x0 v.1)) ∂(sphereProbMeasure d) =
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (V v.1 * conj (divV (fun _ w => ZU w) x0 v.1)) ∂(sphereProbMeasure d) := by
      have h1 := hibp1.symm.trans (hgrad_symm.trans hibp2_conj)
      exact neg_inj.mp h1
    -- Substitute eigenvalues -(k*(k+d-2)) and -(j*(j+d-2))
    let I : ℂ := ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      (evalPolyVec p v.1 * conj (evalPolyVec q v.1)) ∂(sphereProbMeasure d)
    have hlhs_val :
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          (U v.1 * conj (divV (fun _ w => ZV w) x0 v.1)) ∂(sphereProbMeasure d) =
        -((k : ℂ) * ((k : ℂ) + (d : ℂ) - 2)) * I := by
      have hcongr : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
          U v.1 * conj (divV (fun _ w => ZV w) x0 v.1) =
          -((k : ℂ) * ((k : ℂ) + (d : ℂ) - 2)) * (evalPolyVec p v.1 * conj (evalPolyVec q v.1)) := by
        intro v
        have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        rw [hdivZV v.1 hv, lapV_homogHarmonic_eq_aux hq x0 v.1 hv]
        simp only [U, hv, one_pow, inv_one, one_smul, map_mul, map_neg, map_sub, map_add,
          Complex.conj_natCast, Complex.conj_ofNat]
        ring
      simp_rw [hcongr]
      rw [integral_const_mul]
    have hrhs_val :
        ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (V v.1 * conj (divV (fun _ w => ZU w) x0 v.1)) ∂(sphereProbMeasure d) =
        -((j : ℂ) * ((j : ℂ) + (d : ℂ) - 2)) * I := by
      have hcongr : ∀ v : Metric.sphere (0 : EuclideanVec d) 1,
          conj (V v.1 * conj (divV (fun _ w => ZU w) x0 v.1)) =
          -((j : ℂ) * ((j : ℂ) + (d : ℂ) - 2)) * (evalPolyVec p v.1 * conj (evalPolyVec q v.1)) := by
        intro v
        have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        rw [hdivZU v.1 hv, lapV_homogHarmonic_eq_aux hp x0 v.1 hv]
        simp only [V, hv, one_pow, inv_one, one_smul, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
      simp_rw [hcongr]
      rw [integral_const_mul]
    rw [hlhs_val, hrhs_val] at hsymm
    have heig_ne : -((k : ℂ) * ((k : ℂ) + (d : ℂ) - 2)) ≠ -((j : ℂ) * ((j : ℂ) + (d : ℂ) - 2)) := by
      intro heq
      have h1 : (k : ℂ) * ((k : ℂ) + ((d - 2 : ℕ) : ℂ)) = (j : ℂ) * ((j : ℂ) + ((d - 2 : ℕ) : ℂ)) := by
        have hd2 : ((d - 2 : ℕ) : ℂ) = (d : ℂ) - 2 := by
          rw [Nat.cast_sub hd]; simp
        rw [hd2, ← add_sub_assoc, ← add_sub_assoc]
        exact neg_inj.mp heq
      have hnat : k * (k + (d - 2)) = j * (j + (d - 2)) := by exact_mod_cast h1
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : j * (j + (d - 2)) < k * (k + (d - 2)) :=
          Nat.mul_lt_mul_of_lt_of_lt hlt (by omega)
        omega
      · have : k * (k + (d - 2)) < j * (j + (d - 2)) :=
          Nat.mul_lt_mul_of_lt_of_lt hgt (by omega)
        omega
    have hI0 : I = 0 := by
      have hmul0 : (-((k : ℂ) * ((k : ℂ) + (d : ℂ) - 2)) -
          (-((j : ℂ) * ((j : ℂ) + (d : ℂ) - 2)))) * I = 0 := by
        rw [sub_mul, hsymm, sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr heig_ne)
    -- Relate L^2 inner product to conj I
    rw [L2.inner_def]
    have hae : (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
        ⟪(polyToSphereLp d p : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v,
         (polyToSphereLp d q : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) v⟫_ℂ) =ᵐ[sphereProbMeasure d]
        fun v => conj (evalPolyVec p v.1 * conj (evalPolyVec q v.1)) := by
      filter_upwards [ContinuousMap.coeFn_toLp (polyToSphereC p) (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ),
        ContinuousMap.coeFn_toLp (polyToSphereC q) (p := 2) (μ := sphereProbMeasure d) (𝕜 := ℂ)] with v hpv hqv
      dsimp only [polyToSphereLp]
      rw [hpv, hqv, RCLike.inner_apply]
      simp [polyToSphereC, mul_comm]
    rw [integral_congr_ae hae, integral_conj]
    change conj I = 0
    rw [hI0, map_zero]
  intro u hu w hw
  rw [sphereHarmonicSubspace] at hu hw
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨p, hp, rfl⟩
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨q, hq, rfl⟩
      exact hgen p hp q hq
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_right, hy₁, hy₂, add_zero]
    | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **Completeness**: `⨆ j, ℋ_j` is dense in `L^2(S^{d-1}, σ)` (`d ≥ 2`). -/
theorem sphereHarmonicSubspace_iSup_closure (hd : 2 ≤ d) :
    (⨆ j : ℕ, sphereHarmonicSubspace d j).topologicalClosure = ⊤ := by
  have := isFiniteMeasure_sphereProbMeasure d
  have hSW : (polyToSphereStarSubalgebra d).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (polyToSphereStarSubalgebra d) (polyToSphereStarSubalgebra_separatesPoints d)
  have hdenseA : Dense ((polyToSphereStarSubalgebra d : Set C(Metric.sphere (0 : EuclideanVec d) 1, ℂ))) := by
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe hSW
  let T : C(Metric.sphere (0 : EuclideanVec d) 1, ℂ) →L[ℂ] Lp ℂ 2 (sphereProbMeasure d) :=
    ContinuousMap.toLp 2 (sphereProbMeasure d) ℂ
  have hTrange : DenseRange T :=
    ContinuousMap.toLp_denseRange ℂ (sphereProbMeasure d) ℂ (p := 2) (by norm_num)
  have hdenseImg : Dense (T '' (polyToSphereStarSubalgebra d : Set _)) :=
    hTrange.dense_image T.continuous hdenseA
  have hsub : T '' (polyToSphereStarSubalgebra d : Set _) ⊆
      ((⨆ j : ℕ, sphereHarmonicSubspace d j : Submodule ℂ (Lp ℂ 2 (sphereProbMeasure d))) : Set _) := by
    rintro _ ⟨f, ⟨p, rfl⟩, rfl⟩
    exact polyToSphereLp_mem_iSup (by omega) p
  have hdenseSup : Dense ((⨆ j : ℕ, sphereHarmonicSubspace d j :
      Submodule ℂ (Lp ℂ 2 (sphereProbMeasure d))) : Set _) :=
    hdenseImg.mono hsub
  ext f
  simp only [Submodule.mem_top, iff_true]
  exact hdenseSup f

/-- **`O(d)`-equivariance**: `P_j` commutes with orthogonal rotations on `S^{d-1}`. -/
theorem sphereHarmonicProj_orth (hd : 2 ≤ d) (j : ℕ) (g : OrthGroup (EuclideanVec d))
    (f : Lp ℂ 2 (sphereProbMeasure d)) :
    Lp.compMeasurePreserving (orthSphereMap g) (haar_measurePreserving_orthSphereMap g)
      (sphereHarmonicProj d j f) =
    sphereHarmonicProj d j
      (Lp.compMeasurePreserving (orthSphereMap g) (haar_measurePreserving_orthSphereMap g) f) := by
  have : CompleteSpace (sphereHarmonicSubspace d j) :=
    (isClosed_sphereHarmonicSubspace d j).completeSpace_coe
  let U := orthSphereUnitary g
  have hle : ∀ h : OrthGroup (EuclideanVec d), ∀ x ∈ sphereHarmonicSubspace d j,
      orthSphereUnitary h x ∈ sphereHarmonicSubspace d j := by
    intro h x hx
    rw [sphereHarmonicSubspace] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨p, hp, rfl⟩
      refine Submodule.subset_span ⟨rotPoly h p, rotPoly_mem_homogHarmonicPoly h hp, ?_⟩
      exact compMeasurePreserving_polyToSphereLp h p
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [map_add]; exact Submodule.add_mem _ hy₁ hy₂
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  change U ((sphereHarmonicSubspace d j).starProjection f) =
    (sphereHarmonicSubspace d j).starProjection (U f)
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · exact hle g _ (Submodule.starProjection_apply_mem _ f)
  · intro y hy
    have hsymm : U.symm y ∈ sphereHarmonicSubspace d j := hle g⁻¹ y hy
    have hinner : ⟪U f - U ((sphereHarmonicSubspace d j).starProjection f), y⟫_ℂ =
        ⟪U (f - (sphereHarmonicSubspace d j).starProjection f), U (U.symm y)⟫_ℂ := by
      rw [map_sub, U.apply_symm_apply]
    rw [hinner, U.inner_map_map]
    exact Submodule.starProjection_inner_eq_zero f (U.symm y) hsymm

/-- **Coordinate multiplication raising/lowering**: for `p ∈ ℋ_j` and `a : Fin d`,
    `v_a * p(v) = q_plus(v) + q_minus(v)` on `S^{d-1}` with `q_plus ∈ ℋ_{j+1}` and
    `q_minus ∈ ℋ_{j-1}` (and `q_minus = 0` when `j = 0`). -/
theorem coord_mul_harmonic_split (hd : 2 ≤ d) {j : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ homogHarmonicPoly d j) (a : Fin d) :
    ∃ (q_plus q_minus : MvPolynomial (Fin d) ℂ),
      q_plus ∈ homogHarmonicPoly d (j + 1) ∧
      (if j = 0 then q_minus = 0 else q_minus ∈ homogHarmonicPoly d (j - 1)) ∧
      ∀ v : EuclideanVec d, ‖v‖ = 1 →
        (v a : ℂ) * evalPolyVec p v = evalPolyVec q_plus v + evalPolyVec q_minus v := by
  by_cases hj : j = 0
  · subst hj
    have hpC : p = MvPolynomial.C (p.coeff 0) := isHomogeneous_zero_eq_C hp.1
    refine ⟨MvPolynomial.X a * p, 0, ⟨?_, ?_⟩, by simp, ?_⟩
    · have hX := MvPolynomial.isHomogeneous_X ℂ a
      simpa using hX.mul hp.1
    · change polyLaplacian d (MvPolynomial.X a * p) = 0
      rw [hpC, polyLaplacian_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [mul_comm, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]
      by_cases hba : b = a
      · subst hba; simp
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hba)]
    · intro v _
      simp [evalPolyVec, map_mul]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    set c : ℂ := ((2 * (j - 1 : ℕ) + d : ℕ) : ℂ)⁻¹
    have hc_ne : ((2 * (j - 1 : ℕ) + d : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (j - 1) + d ≠ 0)
    set q_minus : MvPolynomial (Fin d) ℂ := c • MvPolynomial.pderiv a p
    set q_plus : MvPolynomial (Fin d) ℂ := MvPolynomial.X a * p - r2Poly d * q_minus
    have hqm_mem : q_minus ∈ homogHarmonicPoly d (j - 1) :=
      Submodule.smul_mem _ c (pderiv_mem_homogHarmonicPoly hp a)
    refine ⟨q_plus, q_minus, ⟨?_, ?_⟩, by simp [hj, hqm_mem], ?_⟩
    · have h1 : (MvPolynomial.X a * p).IsHomogeneous (j + 1) := by
        simpa [add_comm] using (MvPolynomial.isHomogeneous_X ℂ a).mul hp.1
      have h2 : (r2Poly d * q_minus).IsHomogeneous (j + 1) := by
        have h := (r2Poly_isHomogeneous d).mul hqm_mem.1
        have hdeg : 2 + (j - 1) = j + 1 := by omega
        rwa [hdeg] at h
      exact Submodule.sub_mem (MvPolynomial.homogeneousSubmodule (Fin d) ℂ (j + 1)) h1 h2
    · change polyLaplacian d q_plus = 0
      dsimp only [q_plus]
      rw [map_sub]
      have hlap1 : polyLaplacian d (MvPolynomial.X a * p) = 2 * MvPolynomial.pderiv a p := by
        rw [polyLaplacian_mul]
        have hlapX : polyLaplacian d (MvPolynomial.X a : MvPolynomial (Fin d) ℂ) = 0 := by
          rw [polyLaplacian_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hba : b = a
          · subst hba; simp
          · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hba)]
        have hcross : ∑ b : Fin d, MvPolynomial.pderiv b (MvPolynomial.X a) *
            MvPolynomial.pderiv b p = MvPolynomial.pderiv a p := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hba)]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hlap_p : polyLaplacian d p = 0 := hp.2
        rw [hlapX, hcross, hlap_p]
        simp
      have hlap2 : polyLaplacian d (r2Poly d * q_minus) = 2 * MvPolynomial.pderiv a p := by
        have hlap_qm : polyLaplacian d q_minus = 0 := hqm_mem.2
        rw [polyLaplacian_r2Poly_mul hqm_mem.1, hlap_qm, mul_zero, add_zero]
        dsimp only [q_minus]
        rw [smul_smul]
        have hcoef : (2 * (d : ℂ) + 4 * ((j - 1 : ℕ) : ℂ)) * c = 2 := by
          dsimp only [c]
          have hnum : (2 * (d : ℂ) + 4 * ((j - 1 : ℕ) : ℂ)) =
              2 * ((2 * (j - 1 : ℕ) + d : ℕ) : ℂ) := by
            push_cast; ring
          rw [hnum, mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]
        rw [hcoef, MvPolynomial.smul_eq_C_mul, map_ofNat]
      rw [hlap1, hlap2, sub_self]
    · intro v hv
      have hr2 : evalPolyVec (r2Poly d) v = 1 := by
        rw [evalPolyVec_r2Poly, hv]; simp
      have hqp : evalPolyVec q_plus v =
          (v a : ℂ) * evalPolyVec p v - evalPolyVec (r2Poly d) v * evalPolyVec q_minus v := by
        dsimp only [q_plus]
        simp [evalPolyVec, map_sub, map_mul]
      rw [hqp, hr2]
      ring

/-- Degree-0 homogeneous extension of `p : MvPolynomial (Fin d) ℂ` of degree `j` off `0`. -/
noncomputable def homogZeroExt (j : ℕ) (p : MvPolynomial (Fin d) ℂ) (v : EuclideanVec d) : ℂ :=
  ((‖v‖ ^ j)⁻¹ : ℝ) • evalPolyVec p v

/-- **Spherical Laplacian eigenvalue**: for `p ∈ ℋ_j`, its 0-homogeneous extension satisfies
    `lapV (fun _ v => homogZeroExt j p v) x v = -(j * (j + d - 2)) * evalPolyVec p v`
    at every unit vector `v ∈ S^{d-1}` (`d ≥ 2`). -/
theorem lapV_homogHarmonic_eq (hd : 2 ≤ d) {j : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ homogHarmonicPoly d j) (x v : EuclideanVec d) (hv : ‖v‖ = 1) :
    lapV (fun _ w => homogZeroExt j p w) x v =
      -((j : ℂ) * ((j : ℂ) + (d : ℂ) - 2)) * evalPolyVec p v :=
  lapV_homogHarmonic_eq_aux hp x v hv

/-- **Sphere integration by parts**: for `C^2` degree-0 homogeneous scalar `u` and tangential
    `C^2` degree-0 homogeneous vector field `Z` on `ℝ^d \ {0}` (`∑_a v_a Z_a(v) = 0`),
    `∫_{S^{d-1}} ∑_a (gradV u)_a * conj(Z_a) dσ = - ∫_{S^{d-1}} u * conj(divV Z) dσ`. -/
theorem integral_sphere_gradV_eq_neg_divV (hd : 2 ≤ d)
    (u : EuclideanVec d → ℂ) (Z : EuclideanVec d → Fin d → ℂ)
    (hu_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → u (r • v) = u v)
    (hZ_hom : ∀ v, v ≠ 0 → ∀ r : ℝ, 0 < r → ∀ a, Z (r • v) a = Z v a)
    (hZ_tan : ∀ v, v ≠ 0 → ∑ a : Fin d, (v a : ℂ) * Z v a = 0)
    (hu_smooth : ContDiffOn ℝ 2 u ({0}ᶜ))
    (hZ_smooth : ∀ a : Fin d, ContDiffOn ℝ 2 (fun v => Z v a) ({0}ᶜ))
    (x : EuclideanVec d) :
    ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      (∑ a : Fin d, gradV (fun _ w => u w) x v.1 a * conj (Z v.1 a)) ∂(sphereProbMeasure d) =
    - ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
      (u v.1 * conj (divV (fun _ w => Z w) x v.1)) ∂(sphereProbMeasure d) :=
  integral_sphere_gradV_eq_neg_divV_aux hd u Z hu_hom hZ_hom hZ_tan hu_smooth hZ_smooth x

end SphereHarmonics

end PolyhedralBilliards

end
