-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SimpleRoots
public import PolyhedralBilliards.EdgeValues
public import PolyhedralBilliards.GoldenFrame
public import PolyhedralBilliards.IntegralFrame

/-!
# Finite reflection groups in rank at least three

We prove the part of the classification needed for the gas theorems. An elementary
construction of simple roots reduces the problem to their pairwise inner products.
The edge of order five forces the standard three- or four-dimensional model.
In its absence one can rescale the simple roots to obtain integral Cartan numbers.
-/

@[expose] public section
namespace PolyhedralBilliards
open scoped InnerProductSpace

/-- The consequence of the classification used in Lemma 6.1, in rank at least three.
    See Coxeter (1934), §9 and p. 618, Coxeter (1935), Bourbaki, Ch. VI, §1 no. 3 and
    §4 nos. 1–2, and Humphreys, §§2.7, 2.9–2.10 and 2.13. -/
theorem finite_reflection_classification :
  ∀ (d : ℕ) (_hd : 3 ≤ d) (S : Set (EuclideanVec d)) (hS : ∀ u ∈ S, ‖u‖ = 1),
    let W := reflectionSubgroup S hS
    Set.Finite (W : Set (OrthGroup (EuclideanVec d))) →
    ActsIrreducibly W →
    PreservesRankGe3CrystallographicRoots W ∨
    (∃ h3 : d = 3, OrthogonallyConjugate (h3 ▸ W) H3ReflectionGroup) ∨
    (∃ h4 : d = 4, OrthogonallyConjugate (h4 ▸ W) H4ReflectionGroup) := by
  intro d hd S hS W hfin hirr
  obtain ⟨D, F, he⟩ := exists_simpleFrame hd S hS hfin hirr
  have heq : W = reflectionSubgroup D F.unit := he
  rw [heq] at hfin ⊢
  by_cases hg : ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ ⟪u, v⟫_ℝ = -((1 + Real.sqrt 5) / 4)
  · exact Or.inr (goldenFrame_conjugate hd D F (F.edge_values hd) hg)
  · obtain ⟨c, hc⟩ := F.color hd hg
    exact Or.inl (integralFrame_crystallographic D F hfin c hc)

/-- Lemma 6.1. Pass from the classification of groups to the restrictions on all their
    reflection normals. The exceptional branches use the sign of the product of root forms. -/
theorem reflectionNormalAlternatives_of_classification :
    ReflectionNormalAlternatives := by
  intro d hd S hS W hfin hirr
  rcases finite_reflection_classification d hd S hS hfin hirr with hc | ⟨h3, hconj⟩ | ⟨h4, hconj⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨h3, conjugateIntoH3_of_orthogonallyConjugate hconj⟩)
  · exact Or.inr (Or.inr ⟨h4, conjugateIntoH4_of_orthogonallyConjugate hconj⟩)

end PolyhedralBilliards
end
