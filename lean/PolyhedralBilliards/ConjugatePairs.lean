-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ExceptionalList

@[expose] public section
namespace PolyhedralBilliards

/-- In each of the five consecutive pairs, all four coordinates are conjugate
    under the substitution √5 ↦ -√5. The witnesses are rational. -/
theorem h4IntervalTuples_conjugate (i : Fin 5) (k : Fin 4) :
    ∃ a b : ℚ,
      h4IntervalTuples.get ⟨2 * i.val, by rw [h4IntervalTuples_length]; omega⟩ k =
        (a : ℝ) - (b : ℝ) * Real.sqrt 5 ∧
      h4IntervalTuples.get ⟨2 * i.val + 1, by rw [h4IntervalTuples_length]; omega⟩ k =
        (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  fin_cases i <;> fin_cases k
  · refine ⟨1, 0, ?_⟩
    change (1 : ℝ) = _ ∧ (1 : ℝ) = _
    constructor <;> norm_num
  · refine ⟨1/3, 0, ?_⟩
    change (1/3 : ℝ) = _ ∧ (1/3 : ℝ) = _
    constructor <;> norm_num
  · refine ⟨7/6, 1/2, ?_⟩
    change (7/6 - Real.sqrt 5/2 : ℝ) = _ ∧ (7/6 + Real.sqrt 5/2 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨7/2, 3/2, ?_⟩
    change (7/2 - 3*Real.sqrt 5/2 : ℝ) = _ ∧ (7/2 + 3*Real.sqrt 5/2 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨1, 0, ?_⟩
    change (1 : ℝ) = _ ∧ (1 : ℝ) = _
    constructor <;> norm_num
  · refine ⟨1, 2/5, ?_⟩
    change (1 - 2*Real.sqrt 5/5 : ℝ) = _ ∧ (1 + 2*Real.sqrt 5/5 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨5/2, 11/10, ?_⟩
    change (5/2 - 11*Real.sqrt 5/10 : ℝ) = _ ∧ (5/2 + 11*Real.sqrt 5/10 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨47/2, 21/2, ?_⟩
    change (47/2 - 21*Real.sqrt 5/2 : ℝ) = _ ∧ (47/2 + 21*Real.sqrt 5/2 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨1, 0, ?_⟩
    change (1 : ℝ) = _ ∧ (1 : ℝ) = _
    constructor <;> norm_num
  · refine ⟨1, 2/5, ?_⟩
    change (1 - 2*Real.sqrt 5/5 : ℝ) = _ ∧ (1 + 2*Real.sqrt 5/5 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨5/2, 11/10, ?_⟩
    change (5/2 - 11*Real.sqrt 5/10 : ℝ) = _ ∧ (5/2 + 11*Real.sqrt 5/10 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨3/2, 1/2, ?_⟩
    change (3/2 - Real.sqrt 5/2 : ℝ) = _ ∧ (3/2 + Real.sqrt 5/2 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨1, 0, ?_⟩
    change (1 : ℝ) = _ ∧ (1 : ℝ) = _
    constructor <;> norm_num
  · refine ⟨1, 2/5, ?_⟩
    change (1 - 2*Real.sqrt 5/5 : ℝ) = _ ∧ (1 + 2*Real.sqrt 5/5 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨1/2, 1/10, ?_⟩
    change (1/2 - Real.sqrt 5/10 : ℝ) = _ ∧ (1/2 + Real.sqrt 5/10 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨3/2, -(1/2), ?_⟩
    change (3/2 + Real.sqrt 5/2 : ℝ) = _ ∧ (3/2 - Real.sqrt 5/2 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨1, 0, ?_⟩
    change (1 : ℝ) = _ ∧ (1 : ℝ) = _
    constructor <;> norm_num
  · refine ⟨1, 2/5, ?_⟩
    change (1 - 2*Real.sqrt 5/5 : ℝ) = _ ∧ (1 + 2*Real.sqrt 5/5 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨1/2, 1/10, ?_⟩
    change (1/2 - Real.sqrt 5/10 : ℝ) = _ ∧ (1/2 + Real.sqrt 5/10 : ℝ) = _
    constructor <;> norm_num <;> ring
  · refine ⟨7/2, 3/2, ?_⟩
    change (7/2 - 3*Real.sqrt 5/2 : ℝ) = _ ∧ (7/2 + 3*Real.sqrt 5/2 : ℝ) = _
    constructor <;> norm_num <;> ring

end PolyhedralBilliards
end
