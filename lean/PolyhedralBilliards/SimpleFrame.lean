-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ReflectionNormals

@[expose] public section
namespace PolyhedralBilliards
open scoped InnerProductSpace

structure SimpleFrame {d : ℕ} (D : Set (EuclideanVec d)) : Prop where
  finite : D.Finite
  unit : ∀ u ∈ D, ‖u‖ = 1
  pos : ∃ x : EuclideanVec d, ∀ u ∈ D, 0 < ⟪x, u⟫_ℝ
  obtuse : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ⟪u, v⟫_ℝ ≤ 0
  span : Submodule.span ℝ D = ⊤
  touch : ∀ A : Set (EuclideanVec d), A ⊆ D → A.Nonempty → A ≠ D →
    ∃ u ∈ A, ∃ v ∈ D, v ∉ A ∧ ⟪u, v⟫_ℝ ≠ 0
  signs : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ a b : ℝ, ∀ hn : ‖a • u + b • v‖ = 1,
    reflOrth (a • u + b • v) hn ∈ reflectionSubgroup D unit → 0 ≤ a * b

end PolyhedralBilliards
end
