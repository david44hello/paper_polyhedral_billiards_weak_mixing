-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.ExternalInputs

/-!
# Concrete Compiled Witnesses

Examples include positive mass tuples, a planar reflection and a one-point flow.
The metric doubles in GeneralPolytopeDouble supply the geometric examples.
-/

@[expose] public section

namespace PolyhedralBilliards.Witnesses

open MeasureTheory

/-- Concrete equal-mass tuple `(1, ..., 1)` for any `N`. -/
def equalMassTuple (N : ℕ) : MassTuple N where
  m := fun _ => 1
  pos := fun _ => zero_lt_one

/-- Equal masses satisfy `IsExceptionalIntervalMass` for all `N`. -/
theorem equalMass_isExceptionalInterval (N : ℕ) :
    IsExceptionalIntervalMass N (equalMassTuple N).m := by
  left
  exact ⟨1, zero_lt_one, fun _ => by simp [equalMassTuple]⟩

/-- Equal masses satisfy `IsExceptionalRingMass` for all `N`. -/
theorem equalMass_isExceptionalRing (N : ℕ) :
    IsExceptionalRingMass N (equalMassTuple N).m := by
  left
  exact ⟨1, zero_lt_one, fun _ => by simp [equalMassTuple]⟩

/-- Concrete alternating diatomic mass tuple `(1, 2, 1, 2, ...)` for any `N`. -/
def diatomic12Tuple (N : ℕ) : MassTuple N where
  m := fun k => if k.val % 2 = 0 then 1 else 2
  pos := fun k => by split_ifs <;> norm_num

/-- `diatomic12Tuple N` satisfies `IsAlternatingDiatomic`. -/
theorem diatomic12_isAlternating (N : ℕ) :
    IsAlternatingDiatomic (diatomic12Tuple N).m :=
  ⟨1, 2, by norm_num, fun _ => rfl⟩

/-- Concrete `F_4` mass tuple `(6, 2, 1, 3)` for `N = 4`. -/
def f4MassTuple : MassTuple 4 where
  m := ![6, 2, 1, 3]
  pos := fun k => by fin_cases k <;> norm_num

/-- `(6, 2, 1, 3)` satisfies `IsExceptionalIntervalMass 4`. -/
theorem f4Mass_isExceptional : IsExceptionalIntervalMass 4 f4MassTuple.m := by
  right
  refine ⟨rfl, ![6, 2, 1, 3], ?_, ⟨1, zero_lt_one, fun k => by simp [f4MassTuple]⟩⟩
  simp [f4IntervalTuples]

/-- Concrete unit basis vector `e_0 ∈ ℝ^2` and hyperplane reflection `r_{e_0} ∈ O(ℝ^2)`. -/
theorem stdBasisVec0_norm_two : ‖stdBasisVec (N := 2) 0‖ = 1 := by
  simp [stdBasisVec]

noncomputable def reflE0_2D : OrthGroup (EuclideanVec 2) :=
  reflOrth (stdBasisVec (N := 2) 0) stdBasisVec0_norm_two

/-- Concrete `MeasurePreservingFlow` witness on `Unit` with `Measure.dirac ()`. -/
noncomputable def trivialUnitFlow : MeasurePreservingFlow Unit (Measure.dirac ()) where
  flow _ x := x
  measurable_flow _ := measurable_id
  measurePreserving _ := MeasurePreserving.id _
  flow_zero _ := rfl
  flow_add _ _ := Filter.EventuallyEq.rfl

/-- `trivialUnitFlow` is weakly mixing (and hence ergodic). -/
theorem trivialUnitFlow_isWeaklyMixing : trivialUnitFlow.IsWeaklyMixing := by
  intro A _ _
  by_cases h : ((), ()) ∈ A
  · right
    have hcompl : Aᶜ = ∅ := by
      ext ⟨⟨⟩, ⟨⟩⟩
      simp [h]
    rw [hcompl, measure_empty]
  · left
    have hempty : A = ∅ := by
      ext ⟨⟨⟩, ⟨⟩⟩
      simp [h]
    rw [hempty, measure_empty]

end PolyhedralBilliards.Witnesses

end
