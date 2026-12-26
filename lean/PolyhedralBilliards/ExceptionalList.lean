-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HardPointBridge

/-!
# The list of twelve unequal-mass exceptions in Theorem 1.4

Checks on `f4IntervalTuples ++ h4IntervalTuples`, by explicit algebra in `ℚ(√5)`:

* it has exactly twelve entries (two of type `F_4`, ten of type `H_4`);
* no two entries are proportional, and none is proportional to the equal-mass tuple;
* so there are exactly twelve unequal-mass exceptions for `N = 4` up to positive scaling;
* each of the two sublists is closed under reversal of the particle order, up to positive scaling,
  and reversal interchanges the third and fourth conjugate pairs of type `H_4`.
-/

@[expose] public section

namespace PolyhedralBilliards

open HardPointClassification

/-! ## 1. Proportionality is an equivalence relation -/

section Proportional

variable {N : ℕ}

lemma MassProportional.refl (t : Fin N → ℝ) : MassProportional t t :=
  ⟨1, one_pos, fun _ => (one_mul _).symm⟩

lemma MassProportional.symm {t u : Fin N → ℝ} (h : MassProportional t u) :
    MassProportional u t := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c⁻¹, inv_pos.mpr hc, fun k => by rw [h k, inv_mul_cancel_left₀ hc.ne']⟩

lemma MassProportional.trans {t u v : Fin N → ℝ} (h : MassProportional t u)
    (h' : MassProportional u v) : MassProportional t v := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, h'⟩ := h'
  exact ⟨d * c, mul_pos hd hc, fun k => by rw [h' k, h k, mul_assoc]⟩

/-- Reversing the particle order in both tuples keeps them proportional. -/
lemma MassProportional.reverse {t u : Fin N → ℝ} (h : MassProportional t u) :
    MassProportional (fun k => t k.rev) (fun k => u k.rev) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun k => h k.rev⟩

/-- Mass tuples up to positive scaling. -/
def massProportionalSetoid (N : ℕ) : Setoid (Fin N → ℝ) where
  r := MassProportional
  iseqv := ⟨MassProportional.refl, MassProportional.symm, MassProportional.trans⟩

end Proportional

/-! ## 2. Criteria for explicit quadruples -/

private lemma not_massProportional_of_cross {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (h : ¬ (b₁ * a₀ = a₁ * b₀ ∧ b₂ * a₀ = a₂ * b₀ ∧ b₃ * a₀ = a₃ * b₀)) :
    ¬ MassProportional ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂, b₃] := by
  rintro ⟨c, -, hc⟩
  have h0 : b₀ = c * a₀ := hc 0
  have h1 : b₁ = c * a₁ := hc 1
  have h2 : b₂ = c * a₂ := hc 2
  have h3 : b₃ = c * a₃ := hc 3
  refine h ⟨?_, ?_, ?_⟩
  · rw [h0, h1]; ring
  · rw [h0, h2]; ring
  · rw [h0, h3]; ring

private lemma massProportional_reverse_of_eq {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ} (c : ℝ) (hc : 0 < c)
    (h0 : b₃ = c * a₀) (h1 : b₂ = c * a₁) (h2 : b₁ = c * a₂) (h3 : b₀ = c * a₃) :
    MassProportional ![a₀, a₁, a₂, a₃] (fun k => ![b₀, b₁, b₂, b₃] k.rev) := by
  refine ⟨c, hc, fun k => ?_⟩
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma sqrt_five_gt : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_five_lt : Real.sqrt 5 < 22361 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## 3. Twelve entries, pairwise non-proportional, none proportional to equal masses -/

theorem f4IntervalTuples_length : f4IntervalTuples.length = 2 := rfl

theorem h4IntervalTuples_length : h4IntervalTuples.length = 10 := rfl

/-- The list of unequal-mass exceptions has exactly twelve entries. -/
theorem f4_h4_intervalTuples_length : (f4IntervalTuples ++ h4IntervalTuples).length = 12 := rfl

/-- No two entries (at different places) of the list are proportional. -/
theorem f4_h4_intervalTuples_pairwise :
    (f4IntervalTuples ++ h4IntervalTuples).Pairwise (fun t u => ¬ MassProportional t u) := by
  have hlo := sqrt_five_gt
  have hhi := sqrt_five_lt
  simp only [f4IntervalTuples, h4IntervalTuples, List.cons_append, List.nil_append,
    List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    false_imp_iff, implies_true, List.Pairwise.nil, and_true]
  generalize Real.sqrt 5 = s at hlo hhi ⊢
  and_intros <;>
    · refine not_massProportional_of_cross ?_
      rintro ⟨h1, h2, h3⟩
      linarith only [h1, h2, h3, hlo, hhi]

/-- Two proportional entries of the list are the same entry. -/
theorem f4_h4_intervalTuples_eq_of_massProportional {t u : Fin 4 → ℝ}
    (ht : t ∈ f4IntervalTuples ++ h4IntervalTuples)
    (hu : u ∈ f4IntervalTuples ++ h4IntervalTuples) (h : MassProportional t u) : t = u := by
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  have hp := List.pairwise_iff_getElem.mp f4_h4_intervalTuples_pairwise
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hp i j hi hj hij h
  · exact hne rfl
  · exact hp j i hj hi hij h.symm

theorem f4_h4_intervalTuples_nodup : (f4IntervalTuples ++ h4IntervalTuples).Nodup :=
  f4_h4_intervalTuples_pairwise.imp fun {t _} h heq =>
    h (Eq.subst (motive := MassProportional t) heq (MassProportional.refl t))

/-- In every entry of the list the first two masses are different. -/
theorem f4_h4_intervalTuples_zero_ne_one :
    ∀ t ∈ f4IntervalTuples ++ h4IntervalTuples, t 0 ≠ t 1 := by
  have hlo := sqrt_five_gt
  intro t ht heq
  simp only [f4IntervalTuples, h4IntervalTuples, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  generalize Real.sqrt 5 = s at hlo ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq <;>
    linarith only [heq, hlo]

/-- No entry of the list is proportional to the equal-mass tuple. -/
theorem f4_h4_intervalTuples_not_equal_mass :
    ∀ t ∈ f4IntervalTuples ++ h4IntervalTuples,
      ¬ MassProportional (fun _ : Fin 4 => (1 : ℝ)) t := by
  rintro t ht ⟨c, -, hc⟩
  exact f4_h4_intervalTuples_zero_ne_one t ht ((hc 0).trans (hc 1).symm)

/-! ## 4. Exactly twelve unequal-mass exceptions up to positive scaling -/

/-- An unequal-mass exception for `N = 4` is a positive multiple of exactly one listed tuple. -/
theorem unequal_exception_iff_existsUnique (m : Fin 4 → ℝ) :
    (IsExceptionalIntervalMass 4 m ∧ ¬ MassProportional (fun _ => (1 : ℝ)) m) ↔
      ∃! t : Fin 4 → ℝ, t ∈ f4IntervalTuples ++ h4IntervalTuples ∧ MassProportional t m := by
  constructor
  · rintro ⟨h | ⟨_, t, ht, htm⟩, hne⟩
    · exact absurd h hne
    · have htm : MassProportional t m := htm
      exact ⟨t, ⟨ht, htm⟩, fun u hu =>
        f4_h4_intervalTuples_eq_of_massProportional hu.1 ht (hu.2.trans htm.symm)⟩
  · rintro ⟨t, ⟨ht, htm⟩, -⟩
    exact ⟨Or.inr ⟨rfl, t, ht, htm⟩,
      fun h => f4_h4_intervalTuples_not_equal_mass t ht (h.trans htm.symm)⟩

private lemma ncard_classes_of_pairwise {N : ℕ} (l : List (Fin N → ℝ))
    (hl : l.Pairwise (fun t u => ¬ MassProportional t u)) :
    { q : Quotient (massProportionalSetoid N) |
      ∃ t ∈ l, Quotient.mk (massProportionalSetoid N) t = q }.ncard = l.length := by
  classical
  have hnodup : (l.map (Quotient.mk (massProportionalSetoid N))).Nodup :=
    List.pairwise_map.mpr (hl.imp fun h heq => h (Quotient.exact heq))
  have hset : { q : Quotient (massProportionalSetoid N) |
      ∃ t ∈ l, Quotient.mk (massProportionalSetoid N) t = q } =
      ((l.map (Quotient.mk (massProportionalSetoid N))).toFinset : Set _) := by
    ext q
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Theorem 1.4(b), the count: up to positive scaling there are exactly twelve unequal-mass
    exceptions for `N = 4`. -/
theorem unequal_exceptional_classes_ncard :
    { q : Quotient (massProportionalSetoid 4) |
      ∃ m : Fin 4 → ℝ, IsExceptionalIntervalMass 4 m ∧
        ¬ MassProportional (fun _ => (1 : ℝ)) m ∧
        Quotient.mk (massProportionalSetoid 4) m = q }.ncard = 12 := by
  rw [← f4_h4_intervalTuples_length, ← ncard_classes_of_pairwise _ f4_h4_intervalTuples_pairwise]
  congr 1
  ext q
  constructor
  · rintro ⟨m, hm, hne, rfl⟩
    obtain ⟨t, ⟨ht, htm⟩, -⟩ := (unequal_exception_iff_existsUnique m).mp ⟨hm, hne⟩
    exact ⟨t, ht, Quotient.sound (s := massProportionalSetoid 4) htm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, Or.inr ⟨rfl, t, ht, MassProportional.refl t⟩,
      f4_h4_intervalTuples_not_equal_mass t ht, rfl⟩

/-! ## 5. Reversal of the particle order -/

/-- The two `F_4` tuples are the reversals of each other. -/
theorem f4IntervalTuples_reverse :
    ∀ t ∈ f4IntervalTuples, (fun k : Fin 4 => t k.rev) ∈ f4IntervalTuples := by
  have h1 : (fun k : Fin 4 => (![6, 2, 1, 3] : Fin 4 → ℝ) k.rev) = ![3, 1, 2, 6] := by
    funext k; fin_cases k <;> rfl
  have h2 : (fun k : Fin 4 => (![3, 1, 2, 6] : Fin 4 → ℝ) k.rev) = ![6, 2, 1, 3] := by
    funext k; fin_cases k <;> rfl
  intro t ht
  simp only [f4IntervalTuples, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  rcases ht with rfl | rfl
  · exact Or.inr h1
  · exact Or.inl h2

/-- The place in `h4IntervalTuples` of the reversal of each entry: reversal exchanges the two
    members of the first, second and fifth conjugate pairs, and interchanges the third and fourth
    pairs. -/
def h4ReverseIndex : Fin 10 → Fin 10 := ![1, 0, 3, 2, 6, 7, 4, 5, 9, 8]

/-- The reversal of entry `i` of `h4IntervalTuples` is a positive multiple of entry
    `h4ReverseIndex i`. -/
theorem h4IntervalTuples_reverse_index (i : Fin 10) :
    MassProportional (h4IntervalTuples.get (h4ReverseIndex i))
      (fun k : Fin 4 => h4IntervalTuples.get i k.rev) := by
  have hlo := sqrt_five_gt
  have hhi := sqrt_five_lt
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  fin_cases i
  · exact massProportional_reverse_of_eq (7/2 - 3 * Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (7/2 + 3 * Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (47/2 - 21 * Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (47/2 + 21 * Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (3/2 - Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (3/2 + Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (3/2 + Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (3/2 - Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (7/2 - 3 * Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact massProportional_reverse_of_eq (7/2 + 3 * Real.sqrt 5 / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)

/-- The ten `H_4` tuples are closed under reversal, up to positive scaling. -/
theorem h4IntervalTuples_reverse :
    ∀ t ∈ h4IntervalTuples, ∃ u ∈ h4IntervalTuples,
      MassProportional u (fun k : Fin 4 => t k.rev) := by
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
  exact ⟨_, List.get_mem _ _, h4IntervalTuples_reverse_index i⟩

/-- The list of twelve tuples is closed under reversal, up to positive scaling; the matching
    entry is unique. -/
theorem f4_h4_intervalTuples_reverse :
    ∀ t ∈ f4IntervalTuples ++ h4IntervalTuples,
      ∃! u : Fin 4 → ℝ, u ∈ f4IntervalTuples ++ h4IntervalTuples ∧
        MassProportional u (fun k : Fin 4 => t k.rev) := by
  intro t ht
  obtain ⟨u, hu, hut⟩ : ∃ u ∈ f4IntervalTuples ++ h4IntervalTuples,
      MassProportional u (fun k : Fin 4 => t k.rev) := by
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨_, List.mem_append_left _ (f4IntervalTuples_reverse t ht), MassProportional.refl _⟩
    · obtain ⟨u, hu, hut⟩ := h4IntervalTuples_reverse t ht
      exact ⟨u, List.mem_append_right _ hu, hut⟩
  exact ⟨u, ⟨hu, hut⟩, fun v hv =>
    f4_h4_intervalTuples_eq_of_massProportional hv.1 hu (hv.2.trans hut.symm)⟩

/-- The exceptional set of Theorem 1.4 does not depend on the direction in which the particles are
    numbered, for every `N`. -/
theorem isExceptionalIntervalMass_reverse_iff {N : ℕ} (m : Fin N → ℝ) :
    IsExceptionalIntervalMass N (fun k => m k.rev) ↔ IsExceptionalIntervalMass N m := by
  have key : ∀ m : Fin N → ℝ, IsExceptionalIntervalMass N m →
      IsExceptionalIntervalMass N (fun k => m k.rev) := by
    rintro m (h | ⟨h4, t, ht, htm⟩)
    · exact Or.inl h.reverse
    · subst h4
      have htm : MassProportional t m := htm
      obtain ⟨u, ⟨hu, hut⟩, -⟩ := f4_h4_intervalTuples_reverse t ht
      exact Or.inr ⟨rfl, u, hu, hut.trans htm.reverse⟩
  refine ⟨fun h => ?_, key m⟩
  have h' := key _ h
  simpa only [Fin.rev_rev] using h'

end PolyhedralBilliards

end
