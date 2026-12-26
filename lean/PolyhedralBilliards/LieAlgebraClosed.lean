-- Adapted from MathePhysics/4D_Wilson_Loop_RG (CC0-1.0 public domain).
-- Adaptations Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Lie Algebra of a Closed Subgroup of Units in a Real Banach Algebra

Adapted from `CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.ExpUnit` and
`CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.ClosedSubgroup.LieAlgebra`
(MathePhysics/4D_Wilson_Loop_RG, CC0-1.0 public domain), combined into a single Lean 4.37.1
`module` file with zero external dependencies beyond Mathlib.
-/

@[expose] public section


/-!
# The exponential of a Banach algebra as a map into the group of units

In a Banach algebra `𝔸` the exponential `NormedSpace.exp x` is invertible, with the inverse
`NormedSpace.exp (-x)`.  This file bundles it as a continuous map `NormedSpace.expUnit : 𝔸 → 𝔸ˣ`
into the topological group of units, which is the form in which the exponential meets the
subgroups of `𝔸ˣ` (the linear groups).

## Main definitions

* `NormedSpace.expUnit x`: `NormedSpace.exp x` as a unit of `𝔸`.
* `NormedAlgebra.ratOfReal`: a real normed algebra as a normed algebra over `ℚ`.

## Main statements

* `NormedSpace.val_expUnit`: `expUnit x` is `exp x`, in a complete normed `ℚ`-algebra.
* `NormedSpace.expUnit_add_of_commute`, `NormedSpace.expUnit_neg`, `NormedSpace.expUnit_zsmul`,
  `NormedSpace.expUnit_add_smul`, `NormedSpace.expUnit_intCast_smul`: the algebra of the
  exponential, in `𝔸ˣ`; `t ↦ expUnit (t • x)` is a one-parameter subgroup of `𝔸ˣ`.
* `NormedSpace.expUnit_units_conj`: `expUnit (u x u⁻¹) = u (expUnit x) u⁻¹`.
* `NormedSpace.continuous_expUnit`: `expUnit` is continuous for the topology of `𝔸ˣ`.

## Implementation notes

Like `NormedSpace.exp`, the map `expUnit` is defined on every topological ring and does not
refer to a field of scalars: where `exp x` is not a unit, the value is `1`.  Its properties are
stated, like those of `exp` in Mathlib (`NormedSpace.isUnit_exp`, `NormedSpace.exp_units_conj`),
for the complete normed `ℚ`-algebras.  In this way a statement on `expUnit` in a real or complex
Banach algebra does not mention a `ℚ`-algebra structure; its proof supplies one, for a real
algebra by the local instance `NormedAlgebra.ratOfReal`.

Mathlib has the statement `NormedSpace.isUnit_exp` and the instance-like
`NormedSpace.invertibleExp`; the bundled map is a Mathlib candidate, next to them in
`Mathlib/Analysis/Normed/Algebra/Exponential.lean`.
-/

open Filter Topology

/-- A real normed algebra, as a normed algebra over `ℚ`.  This is not an instance, since an
algebra may carry a `ℚ`-structure of its own.  The files on real Banach algebras make it a local
instance, for the properties of `NormedSpace.exp`, which Mathlib states for the normed
`ℚ`-algebras. -/
noncomputable abbrev NormedAlgebra.ratOfReal (𝔸 : Type*) [SeminormedRing 𝔸] [NormedAlgebra ℝ 𝔸] :
    NormedAlgebra ℚ 𝔸 :=
  .restrictScalars ℚ ℝ 𝔸

namespace NormedSpace

section TopologicalRing

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

open Classical in
/-- The exponential `NormedSpace.exp x`, as a unit.  In a complete normed `ℚ`-algebra `exp x` is
a unit (`NormedSpace.isUnit_exp`) and this is `exp x` (`NormedSpace.val_expUnit`); where `exp x`
is not a unit, the value is `1`. -/
noncomputable def expUnit (x : 𝔸) : 𝔸ˣ :=
  if h : IsUnit (exp x) then h.unit else 1

theorem val_expUnit_of_isUnit {x : 𝔸} (h : IsUnit (exp x)) : (expUnit x : 𝔸) = exp x := by
  simp [expUnit, h]

end TopologicalRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

@[simp, norm_cast]
theorem val_expUnit (x : 𝔸) : (expUnit x : 𝔸) = exp x :=
  val_expUnit_of_isUnit (isUnit_exp x)

theorem expUnit_eq_iff {x : 𝔸} {u : 𝔸ˣ} : expUnit x = u ↔ exp x = u := by
  rw [← Units.val_inj, val_expUnit]

@[simp]
theorem expUnit_zero : expUnit (0 : 𝔸) = 1 :=
  Units.ext (by rw [val_expUnit, exp_zero, Units.val_one])

/-- `exp (x + y) = exp x * exp y` in `𝔸ˣ`, for commuting `x` and `y`. -/
theorem expUnit_add_of_commute {x y : 𝔸} (h : Commute x y) :
    expUnit (x + y) = expUnit x * expUnit y :=
  Units.ext (by simp only [Units.val_mul, val_expUnit, exp_add_of_commute h])

@[simp]
theorem expUnit_neg (x : 𝔸) : expUnit (-x) = (expUnit x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← expUnit_add_of_commute (Commute.refl x).neg_left, neg_add_cancel,
    expUnit_zero]

theorem val_inv_expUnit (x : 𝔸) : ((expUnit x)⁻¹ : 𝔸ˣ) = exp (-x) := by
  rw [← expUnit_neg, val_expUnit]

theorem expUnit_nsmul (n : ℕ) (x : 𝔸) : expUnit (n • x) = expUnit x ^ n :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, val_expUnit, val_expUnit, exp_nsmul])

theorem expUnit_zsmul (n : ℤ) (x : 𝔸) : expUnit (n • x) = expUnit x ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul, expUnit_nsmul, zpow_natCast]
  · rw [neg_smul, natCast_zsmul, expUnit_neg, expUnit_nsmul, zpow_neg, zpow_natCast]

/-- `expUnit (u x u⁻¹) = u (expUnit x) u⁻¹`. -/
theorem expUnit_units_conj (u : 𝔸ˣ) (x : 𝔸) :
    expUnit (u * x * ↑u⁻¹ : 𝔸) = u * expUnit x * u⁻¹ :=
  Units.ext (by simp only [Units.val_mul, val_expUnit, exp_units_conj u x])

/-- The exponential is continuous as a map into the units. -/
@[continuity, fun_prop]
theorem continuous_expUnit : Continuous (expUnit : 𝔸 → 𝔸ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simpa only [Function.comp_def, val_expUnit] using exp_continuous (𝔸 := 𝔸)
  · simpa only [Function.comp_def, val_inv_expUnit] using
      (exp_continuous (𝔸 := 𝔸)).comp continuous_neg

theorem _root_.Filter.Tendsto.expUnit {α : Type*} {l : Filter α} {f : α → 𝔸} {a : 𝔸}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ expUnit (f x)) l (𝓝 (expUnit a)) :=
  (continuous_expUnit.tendsto a).comp hf

section Module

variable {R : Type*} [Ring R] [Module R 𝔸]

theorem expUnit_neg_smul (t : R) (x : 𝔸) : expUnit (-t • x) = (expUnit (t • x))⁻¹ := by
  rw [neg_smul, expUnit_neg]

theorem expUnit_intCast_smul (n : ℤ) (x : 𝔸) : expUnit ((n : R) • x) = expUnit x ^ n := by
  rw [Int.cast_smul_eq_zsmul, expUnit_zsmul]

/-- `t ↦ expUnit (t • x)` is additive: a one-parameter subgroup of `𝔸ˣ`. -/
theorem expUnit_add_smul [IsScalarTower R 𝔸 𝔸] [SMulCommClass R 𝔸 𝔸] (s t : R) (x : 𝔸) :
    expUnit ((s + t) • x) = expUnit (s • x) * expUnit (t • x) := by
  rw [add_smul, expUnit_add_of_commute (((Commute.refl x).smul_left s).smul_right t)]

end Module

end NormedSpace


/-!
# The Lie algebra of a closed subgroup of the units of a Banach algebra

Let `H` be a closed subgroup of the group of units `𝔸ˣ` of a real Banach algebra `𝔸` (for
`𝔸 = M_n(ℝ)` or `M_n(ℂ)`: a closed linear group).  Its *Lie algebra* is the set of the generators
of the one-parameter subgroups of `H`,
`𝔥 = {X ∈ 𝔸 | ∀ t ∈ ℝ, exp (t X) ∈ H}`.
It is a closed real Lie subalgebra of `𝔸`, and it is the set of the tangent vectors at `1` of the
curves in `H`.

## Main definitions

* `ClosedSubgroup.lieAlgebra H : Submodule ℝ 𝔸`: the Lie algebra of the closed subgroup `H` of
  `𝔸ˣ`, as a real subspace of `𝔸`.
* `ClosedSubgroup.lieSubalgebra H : LieSubalgebra ℝ 𝔸`: the same, as a Lie subalgebra of `𝔸` with
  the commutator.

## Main statements

* `Subgroup.expUnit_smul_mem_of_tendsto` (von Neumann's lemma): if `exp (A i) ∈ H`, `A i → 0`
  and `c i • A i → Y` for real `c i`, then `exp (t Y) ∈ H` for all real `t`.
* `NormedSpace.exists_hasFDerivAt_exp_eq`: a map with the value `1` at a point where it is
  differentiable is locally the exponential of a map with the value `0` and the same derivative
  there.
* `Subgroup.expUnit_smul_mem_of_hasDerivAt`: the derivative at `0` of a curve in `H` through `1`
  generates a one-parameter subgroup of `H`.
* `Subgroup.expUnit_smul_add_mem`, `Subgroup.expUnit_smul_commutator_mem`: the generators of the
  one-parameter subgroups of `H` are closed under addition and under the commutator.
* `ClosedSubgroup.mem_lieAlgebra`, `ClosedSubgroup.mem_lieAlgebra_of_tendsto`,
  `ClosedSubgroup.mem_lieAlgebra_of_hasDerivAt`, `ClosedSubgroup.commutator_mem_lieAlgebra`: the
  same for `ClosedSubgroup.lieAlgebra`.
* `ClosedSubgroup.isClosed_lieAlgebra`: the Lie algebra is closed.
* `ClosedSubgroup.units_conj_mem_lieAlgebra`: the Lie algebra is invariant under the conjugations
  by the elements of `H`.

## Implementation notes

No logarithm and no Lie product formula is used.  The closedness of `𝔥` under addition and under
the commutator both follow from von Neumann's lemma: the curve `s ↦ exp (s X) exp (s Y)` in `H` is
`exp (Z s)` with `Z s → 0` and `Z s / s → X + Y`, where `Z` comes from the inverse function
theorem for `exp` at `0` (`NormedSpace.exists_hasFDerivAt_exp_eq`); and
`V s = exp (s X) Y exp (-s X) - Y` lies in `𝔥`, with `V s → 0` and `V s / s → X Y - Y X`.

The Lie algebra is a `Submodule` first, so that its users need no Lie ring structure on `𝔸`: the
commutator Lie ring of an associative ring, `LieRing.ofAssociativeRing`, is a local instance in
Mathlib, and `ClosedSubgroup.lieSubalgebra` and its users need
`attribute [local instance 100] LieRing.ofAssociativeRing`.

The algebra need not be finite-dimensional here.  For a finite-dimensional `𝔸`, the elements of
`H` near `1` are the exponentials of the small elements of `𝔥` (the closed subgroup theorem,
`exponential membership in the Lie algebra` in
`ForMathlib/Analysis/Normed/Algebra/ClosedSubgroup/Exponential.lean`).

Mathlib has neither the Lie algebra of a closed linear group nor the closed subgroup theorem; a
Mathlib candidate.  Upstream's `Lie-algebra addition closure` and `Lie-algebra commutator closure`
(`CoreLean/LieAlgebra.lean`) prove the two closure properties for a group of unitary matrices
whose matrices form a closed set, from the Lie product formula `lie_product` (for a
complex Banach algebra with `‖1‖ ≤ 1`).

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Section 3.7 (Lemma 3.44
  and Theorem 3.42).
* J. von Neumann, *Über die analytischen Eigenschaften von Gruppen linearer Transformationen und
  ihrer Darstellungen*, Math. Z. 30 (1929).
-/

open Filter Topology NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

-- The properties of `exp` and `expUnit` are stated for the normed `ℚ`-algebras.
attribute [local instance] NormedAlgebra.ratOfReal

/-! ### The local inverse of the exponential along a map -/

namespace NormedSpace

/-- A map `γ` into a real Banach algebra, with the value `1` at a point `a` where it has the
derivative `γ'`, is near `a` the exponential of a map `Z` with `Z a = 0` and the same derivative
`γ'` at `a`. -/
theorem exists_hasFDerivAt_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → 𝔸} {γ' : E →L[ℝ] 𝔸} {a : E} (h1 : γ a = 1) (hγ : HasFDerivAt γ γ' a) :
    ∃ Z : E → 𝔸, Z a = 0 ∧ HasFDerivAt Z γ' a ∧ ∀ᶠ (x : E) in 𝓝 a, exp (Z x) = γ x := by
  have hexp : HasStrictFDerivAt (exp : 𝔸 → 𝔸) ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸)) 0 :=
    hasStrictFDerivAt_exp_zero
  have hγ1 : γ a = exp (0 : 𝔸) := by rw [h1, exp_zero]
  refine ⟨fun x ↦ hexp.localInverse exp _ 0 (γ x), ?_, ?_, ?_⟩
  · simp only [hγ1, hexp.localInverse_apply_image]
  · have h := hexp.to_localInverse.hasFDerivAt
    rw [← hγ1] at h
    exact h.comp a hγ
  · have h := hexp.eventually_right_inverse
    rw [← hγ1] at h
    exact hγ.continuousAt.eventually h

/-- A curve `γ` in a real Banach algebra with `γ 0 = 1` and the derivative `D` at `0` is near `0`
the exponential of a curve `Z` with `Z 0 = 0` and the same derivative `D` at `0`. -/
theorem exists_hasDerivAt_exp_eq {γ : ℝ → 𝔸} {D : 𝔸} (h1 : γ 0 = 1) (hγ : HasDerivAt γ D 0) :
    ∃ Z : ℝ → 𝔸, Z 0 = 0 ∧ HasDerivAt Z D 0 ∧ ∀ᶠ (s : ℝ) in 𝓝 0, exp (Z s) = γ s :=
  exists_hasFDerivAt_exp_eq h1 hγ

end NormedSpace

/-! ### One-parameter subgroups of a closed subgroup -/

namespace Subgroup

variable {H : Subgroup 𝔸ˣ}

/-- **Von Neumann's lemma.**  Let `H` be a closed subgroup of the units of a real Banach algebra.
If `exp (A i) ∈ H` along a filter on which `A i → 0` and `c i • A i → Y`, for real numbers `c i`,
then `exp (t Y) ∈ H` for all real `t`: the limit directions of the logarithms of the elements of
`H` near `1` generate one-parameter subgroups of `H` (Hall, Lemma 3.44). -/
theorem expUnit_smul_mem_of_tendsto (hH : IsClosed (H : Set 𝔸ˣ)) {ι : Type*} {l : Filter ι}
    [l.NeBot] {A : ι → 𝔸} {c : ι → ℝ} {Y : 𝔸} (hA : Tendsto A l (𝓝 0))
    (hc : Tendsto (fun i ↦ c i • A i) l (𝓝 Y)) (hmem : ∀ᶠ (i : ι) in l, expUnit (A i) ∈ H) (t : ℝ) :
    expUnit (t • Y) ∈ H := by
  have hfract : Tendsto (fun i ↦ Int.fract (t * c i) • A i) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_) (tendsto_norm_zero.comp hA)
    rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  have hfloor : Tendsto (fun i ↦ (⌊t * c i⌋ : ℝ) • A i) l (𝓝 (t • Y)) := by
    have h := (hc.const_smul t).sub hfract
    rw [sub_zero] at h
    refine h.congr fun i ↦ ?_
    rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  refine hH.mem_of_tendsto hfloor.expUnit (hmem.mono fun i hi ↦ ?_)
  rw [expUnit_intCast_smul]
  exact H.zpow_mem hi _

/-- **The tangent vectors of a closed subgroup generate one-parameter subgroups.**  Let `H` be a
closed subgroup of the units of a real Banach algebra and `γ` a curve of units with `γ 0 = 1`,
with the derivative `D` at `0`, and with `γ s ∈ H` for the `s ≠ 0` near `0`.  Then
`exp (t D) ∈ H` for all real `t`. -/
theorem expUnit_smul_mem_of_hasDerivAt (hH : IsClosed (H : Set 𝔸ˣ)) {γ : ℝ → 𝔸ˣ} {D : 𝔸}
    (h1 : γ 0 = 1) (hγ : HasDerivAt (fun s ↦ (γ s : 𝔸)) D 0) (hmem : ∀ᶠ (s : ℝ) in 𝓝[≠] 0, γ s ∈ H)
    (t : ℝ) : expUnit (t • D) ∈ H := by
  obtain ⟨Z, hZ0, hZ, hexp⟩ := exists_hasDerivAt_exp_eq (by simp [h1]) hγ
  refine expUnit_smul_mem_of_tendsto hH (l := 𝓝[≠] 0) (A := Z) (c := fun s ↦ s⁻¹) ?_ ?_ ?_ t
  · simpa [hZ0] using hZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa [hZ0] using hZ.tendsto_slope_zero
  · filter_upwards [hmem, hexp.filter_mono nhdsWithin_le_nhds] with s hs hes
    rwa [expUnit_eq_iff.2 hes]

/-- The conjugate by an element of the subgroup `H` of the generator of a one-parameter subgroup
of `H` generates a one-parameter subgroup of `H`. -/
theorem expUnit_smul_units_conj_mem {u : 𝔸ˣ} (hu : u ∈ H) {X : 𝔸}
    (hX : ∀ t : ℝ, expUnit (t • X) ∈ H) (t : ℝ) : expUnit (t • (u * X * ↑u⁻¹ : 𝔸)) ∈ H := by
  rw [← smul_mul_assoc, ← mul_smul_comm, expUnit_units_conj]
  exact H.mul_mem (H.mul_mem hu (hX t)) (H.inv_mem hu)

/-- The sum of the generators of two one-parameter subgroups of a closed subgroup `H` generates a
one-parameter subgroup of `H`. -/
theorem expUnit_smul_add_mem (hH : IsClosed (H : Set 𝔸ˣ)) {X Y : 𝔸}
    (hX : ∀ t : ℝ, expUnit (t • X) ∈ H) (hY : ∀ t : ℝ, expUnit (t • Y) ∈ H) (t : ℝ) :
    expUnit (t • (X + Y)) ∈ H := by
  refine expUnit_smul_mem_of_hasDerivAt hH (γ := fun s ↦ expUnit (s • X) * expUnit (s • Y))
    (by simp) ?_ (Eventually.of_forall fun s ↦ H.mul_mem (hX s) (hY s)) t
  have h : HasDerivAt (fun s : ℝ ↦ exp (s • X) * exp (s • Y)) _ 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0)
  simpa using h

/-- The commutator of the generators of two one-parameter subgroups of a closed subgroup `H`
generates a one-parameter subgroup of `H`. -/
theorem expUnit_smul_commutator_mem (hH : IsClosed (H : Set 𝔸ˣ)) {X Y : 𝔸}
    (hX : ∀ t : ℝ, expUnit (t • X) ∈ H) (hY : ∀ t : ℝ, expUnit (t • Y) ∈ H) (t : ℝ) :
    expUnit (t • (X * Y - Y * X)) ∈ H := by
  -- `V s = e^{sX} Y e^{-sX} - Y` generates a one-parameter subgroup, and `V s / s → XY - YX`
  have hVmem (s r : ℝ) : expUnit (r • (exp (s • X) * Y * exp (-(s • X)) - Y)) ∈ H := by
    have h := expUnit_smul_add_mem hH (Y := -Y) (expUnit_smul_units_conj_mem (hX s) hY)
      (fun r ↦ by simpa using hY (-r)) r
    rwa [val_expUnit, val_inv_expUnit, ← sub_eq_add_neg] at h
  have hd : HasDerivAt (fun s : ℝ ↦ exp (s • X) * Y * exp (-(s • X)) - Y) (X * Y - Y * X) 0 := by
    have h : HasDerivAt (fun s : ℝ ↦ exp (s • X) * Y * exp (s • -X) - Y) _ 0 :=
      (((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const Y).mul
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0)).sub_const Y
    simpa [sub_eq_add_neg] using h
  refine expUnit_smul_mem_of_tendsto hH (l := 𝓝[≠] 0) (c := fun s ↦ s⁻¹) ?_ ?_
    (Eventually.of_forall fun s ↦ by simpa using hVmem s 1) t
  · simpa using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using hd.tendsto_slope_zero

end Subgroup

/-! ### The Lie algebra -/

namespace ClosedSubgroup

variable (H : ClosedSubgroup 𝔸ˣ)

/-- **The Lie algebra of a closed subgroup** `H` of the units of a real Banach algebra `𝔸`: the
real subspace of the `X ∈ 𝔸` with `exp (t X) ∈ H` for all real `t`.  It is closed under the
commutator (`ClosedSubgroup.commutator_mem_lieAlgebra`); `ClosedSubgroup.lieSubalgebra` is the
same set as a Lie subalgebra of `𝔸`. -/
def lieAlgebra : Submodule ℝ 𝔸 where
  carrier := {X | ∀ t : ℝ, expUnit (t • X) ∈ H}
  zero_mem' t := by simp [one_mem]
  add_mem' hX hY := Subgroup.expUnit_smul_add_mem (H := H.toSubgroup) H.isClosed' hX hY
  smul_mem' c X hX t := by simpa [smul_smul] using hX (t * c)

variable {H}

theorem mem_lieAlgebra {X : 𝔸} : X ∈ H.lieAlgebra ↔ ∀ t : ℝ, expUnit (t • X) ∈ H :=
  Iff.rfl

/-- The Lie algebra of a closed subgroup is monotone in the subgroup. -/
theorem lieAlgebra_mono {H K : ClosedSubgroup 𝔸ˣ} (h : H ≤ K) : H.lieAlgebra ≤ K.lieAlgebra :=
  fun _ hX t ↦ h (hX t)

/-- The exponential of an element of the Lie algebra of `H` lies in `H`. -/
theorem expUnit_mem_of_mem_lieAlgebra {X : 𝔸} (hX : X ∈ H.lieAlgebra) : expUnit X ∈ H := by
  simpa using hX 1

/-- Von Neumann's lemma (`Subgroup.expUnit_smul_mem_of_tendsto`): if `exp (A i) ∈ H` along a
filter on which `A i → 0` and `c i • A i → Y`, then `Y` lies in the Lie algebra of `H`. -/
theorem mem_lieAlgebra_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → 𝔸} {c : ι → ℝ}
    {Y : 𝔸} (hA : Tendsto A l (𝓝 0)) (hc : Tendsto (fun i ↦ c i • A i) l (𝓝 Y))
    (hmem : ∀ᶠ (i : ι) in l, expUnit (A i) ∈ H) : Y ∈ H.lieAlgebra :=
  Subgroup.expUnit_smul_mem_of_tendsto (H := H.toSubgroup) H.isClosed' hA hc hmem

/-- The derivative at `0` of a curve in `H` through `1` lies in the Lie algebra of `H`
(`Subgroup.expUnit_smul_mem_of_hasDerivAt`). -/
theorem mem_lieAlgebra_of_hasDerivAt {γ : ℝ → 𝔸ˣ} {D : 𝔸} (h1 : γ 0 = 1)
    (hγ : HasDerivAt (fun s ↦ (γ s : 𝔸)) D 0) (hmem : ∀ᶠ (s : ℝ) in 𝓝[≠] 0, γ s ∈ H) :
    D ∈ H.lieAlgebra :=
  Subgroup.expUnit_smul_mem_of_hasDerivAt (H := H.toSubgroup) H.isClosed' h1 hγ hmem

/-- The Lie algebra of `H` is invariant under the conjugations by the elements of `H`. -/
theorem units_conj_mem_lieAlgebra {u : 𝔸ˣ} (hu : u ∈ H) {X : 𝔸} (hX : X ∈ H.lieAlgebra) :
    (u * X * ↑u⁻¹ : 𝔸) ∈ H.lieAlgebra :=
  Subgroup.expUnit_smul_units_conj_mem (H := H.toSubgroup) hu hX

/-- The Lie algebra of `H` is closed under the commutator. -/
theorem commutator_mem_lieAlgebra {X Y : 𝔸} (hX : X ∈ H.lieAlgebra) (hY : Y ∈ H.lieAlgebra) :
    X * Y - Y * X ∈ H.lieAlgebra :=
  Subgroup.expUnit_smul_commutator_mem (H := H.toSubgroup) H.isClosed' hX hY

variable (H) in
/-- The Lie algebra of a closed subgroup of the units is closed. -/
theorem isClosed_lieAlgebra : IsClosed (H.lieAlgebra : Set 𝔸) := by
  have h : (H.lieAlgebra : Set 𝔸) = ⋂ t : ℝ, (fun X : 𝔸 ↦ expUnit (t • X)) ⁻¹' (H : Set 𝔸ˣ) := by
    ext X
    simp [mem_lieAlgebra]
  rw [h]
  exact isClosed_iInter fun t ↦
    H.isClosed'.preimage (continuous_expUnit.comp (continuous_const_smul t))

section LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (H) in
/-- The Lie algebra of a closed subgroup `H` of the units of a real Banach algebra `𝔸`, as a Lie
subalgebra of `𝔸` with the commutator (`LieRing.ofAssociativeRing`, a local instance in
Mathlib). -/
def lieSubalgebra : LieSubalgebra ℝ 𝔸 where
  __ := H.lieAlgebra
  lie_mem' hX hY := commutator_mem_lieAlgebra hX hY

@[simp]
theorem lieSubalgebra_toSubmodule : H.lieSubalgebra.toSubmodule = H.lieAlgebra :=
  rfl

@[simp]
theorem mem_lieSubalgebra {X : 𝔸} : X ∈ H.lieSubalgebra ↔ X ∈ H.lieAlgebra :=
  Iff.rfl

end LieSubalgebra

end ClosedSubgroup

end
