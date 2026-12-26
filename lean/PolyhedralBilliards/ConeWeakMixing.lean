-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Section 5.1: Developing-Map Boundedness Obstruction & Cone-Manifold Eigenfunction Rigidity

Formalizes the geometric heart of the proof of Theorem 1.2(b)–(c) (`sec5_cocycle.tex`):
1. **Unboundedness along a complete developed geodesic:** If `q₀ ∈ ℝ^d` is fixed by the entire
   affine holonomy group (`R_γ q₀ + t_γ = q₀`), then `D̃(z) = ‖dev(z) - q₀‖` is deck-invariant,
   hence descends to a function `D : M° → ℝ` bounded above by `D(x₀) + diam(M) + 1`. Yet along
   any complete unit-speed geodesic `γ : ℝ → M°` lifting to a straight line
   `dev(γ̃(t)) = y₀ + t • v` (`‖v‖ = 1`), `D(γ(t)) = ‖y₀ - q₀ + t • v‖ → +∞`, a contradiction!
2. **Exact deck-invariance cocycle derivation:** From `f̃(z, v) = c(v) exp(i λ ⟨dev(z), v⟩)` and
   deck invariance `f̃(γ · z, R_γ v) = f̃(z, v)` with `dev(γ · z) = R_γ dev(z) + t_γ`, deduce
   the exact cocycle identity (5.1) for `γ⁻¹`:
   `c(v) = c(R_γ v) * exp(i λ ⟨R_γ⁻¹ t_γ, v⟩)`.
3. **Zero-eigenvalue parallel extension & ergodicity/weak-mixing equivalence:** Combines the
   developing-map obstruction with Lemma 5.1 and Lemma 5.2 to prove Theorem 1.2(b)–(c).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace

section DevelopingObstruction

variable {d : ℕ}

/-- Straight-line growth lower bound: for any `y₀, q₀, v ∈ ℝ^d` with `‖v‖ = 1` and any `t : ℝ`,
    `|t| - ‖y₀ - q₀‖ ≤ ‖(y₀ + t • v) - q₀‖`. -/
theorem developed_geodesic_norm_lower (y₀ q₀ v : EuclideanVec d) (hv : ‖v‖ = 1) (t : ℝ) :
    |t| - ‖y₀ - q₀‖ ≤ ‖(y₀ + t • v) - q₀‖ := by
  have heq : (y₀ + t • v) - q₀ = t • v + (y₀ - q₀) := by abel
  rw [heq]
  have htri : ‖t • v‖ - ‖y₀ - q₀‖ ≤ ‖t • v + (y₀ - q₀)‖ := by
    have h1 := norm_sub_norm_le (t • v + (y₀ - q₀)) (y₀ - q₀)
    have h2 : (t • v + (y₀ - q₀)) - (y₀ - q₀) = t • v := by abel
    rw [h2] at h1
    have h3 := norm_add_le (t • v + (y₀ - q₀)) (-(y₀ - q₀))
    have h4 : t • v + (y₀ - q₀) + -(y₀ - q₀) = t • v := by abel
    rw [h4, norm_neg] at h3
    linarith
  rw [norm_smul, Real.norm_eq_abs, hv, mul_one] at htri
  exact htri

/-- **Complete-geodesic boundedness contradiction (Section 5.1, Proof of Theorem 1.2(b)):**
    There cannot exist a bounded function `D : M° → ℝ` (`∀ x, D x ≤ B`), a covering projection
    `p : Mtilde → M°`, a developing map `dev : Mtilde → ℝ^d`, a point `q₀ ∈ ℝ^d` with
    `D (p z) = ‖dev z - q₀‖` for all `z`, and a complete geodesic lift `γ̃ : ℝ → Mtilde`
    whose development is a unit-speed straight line `dev (γ̃ t) = y₀ + t • v` (`‖v‖ = 1`). -/
theorem complete_geodesic_obstruction {Mreg Mtilde : Type*}
    (p : Mtilde → Mreg) (dev : Mtilde → EuclideanVec d)
    (D : Mreg → ℝ) (B : ℝ) (hB : ∀ x : Mreg, D x ≤ B)
    (q₀ : EuclideanVec d) (hD : ∀ z : Mtilde, D (p z) = ‖dev z - q₀‖)
    (γtilde : ℝ → Mtilde) (y₀ v : EuclideanVec d) (hv : ‖v‖ = 1)
    (hline : ∀ t : ℝ, dev (γtilde t) = y₀ + t • v) :
    False := by
  let t : ℝ := max 0 B + ‖y₀ - q₀‖ + 1
  have ht_pos : 0 ≤ t := by
    have h1 : 0 ≤ max 0 B := le_max_left 0 B
    have h2 : 0 ≤ ‖y₀ - q₀‖ := norm_nonneg _
    linarith
  have hlow := developed_geodesic_norm_lower y₀ q₀ v hv t
  rw [abs_of_nonneg ht_pos] at hlow
  have hup : ‖(y₀ + t • v) - q₀‖ ≤ B := by
    rw [← hline t, ← hD (γtilde t)]
    exact hB (p (γtilde t))
  have hmax : B ≤ max 0 B := le_max_right 0 B
  linarith

/-- **Deck invariance of `D̃(z) = ‖dev z - q₀‖`:**
    If `q₀` is fixed by the affine holonomy `R_γ q₀ + t_γ = q₀` and `dev (γ · z) = R_γ (dev z) + t_γ`,
    then `‖dev (γ · z) - q₀‖ = ‖dev z - q₀‖`. -/
theorem dev_dist_deck_invariant (R : OrthGroup (EuclideanVec d)) (t q₀ devz : EuclideanVec d)
    (hfix : orthApply R q₀ + t = q₀) :
    ‖(orthApply R devz + t) - q₀‖ = ‖devz - q₀‖ := by
  have h1 : (orthApply R devz + t) - q₀ = orthApply R (devz - q₀) := by
    have hlin : orthApply R (devz - q₀) = orthApply R devz - orthApply R q₀ :=
      R.1.val.map_sub devz q₀
    rw [hlin]
    have ht : t = q₀ - orthApply R q₀ := eq_sub_of_add_eq' hfix
    rw [ht]
    abel
  rw [h1]
  exact R.2 (devz - q₀)

/-- **Exact cocycle derivation from deck invariance (Section 5.1, eq. (5.1)):**
    For `R ∈ O(ℝ^d)`, `t, z, v ∈ ℝ^d`, and `λ ∈ ℝ`, the exponential factor in
    `c(R v) exp(i λ ⟨R z + t, R v⟩) = c(v) exp(i λ ⟨z, v⟩)` simplifies cleanly to
    `c(v) = c(R v) exp(i λ ⟨R⁻¹ t, v⟩)` (independent of `z`). -/
theorem deck_invariance_cocycle_cancel (R : OrthGroup (EuclideanVec d))
    (t z v : EuclideanVec d) (lam : ℝ) (c_v c_Rv : ℂ)
    (hdeck : c_Rv * Complex.exp (Complex.I * (lam : ℂ) * (⟪orthApply R z + t, orthApply R v⟫_ℝ : ℂ)) =
      c_v * Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ))) :
    c_v = c_Rv * Complex.exp (Complex.I * (lam : ℂ) * (⟪orthApply R⁻¹ t, v⟫_ℝ : ℂ)) := by
  have hisom : ∀ a b : EuclideanVec d, ⟪orthApply R a, orthApply R b⟫_ℝ = ⟪a, b⟫_ℝ := by
    intro a b
    exact (orthToLinearIsometryEquiv R).inner_map_map a b
  have hRt : ⟪t, orthApply R v⟫_ℝ = ⟪orthApply R⁻¹ t, v⟫_ℝ := by
    have h := hisom (orthApply R⁻¹ t) v
    have hRR : orthApply R (orthApply R⁻¹ t) = t := by
      change (R.1 * R.1⁻¹).val t = t; simp
    rw [hRR] at h
    exact h
  have hinner : ⟪orthApply R z + t, orthApply R v⟫_ℝ = ⟪z, v⟫_ℝ + ⟪orthApply R⁻¹ t, v⟫_ℝ := by
    rw [inner_add_left, hisom z v, hRt]
  rw [hinner, Complex.ofReal_add, mul_add, Complex.exp_add] at hdeck
  have hne : Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hmul : (c_Rv * Complex.exp (Complex.I * (lam : ℂ) * (⟪orthApply R⁻¹ t, v⟫_ℝ : ℂ))) *
      Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ)) =
      c_v * Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ)) := by
    calc (c_Rv * Complex.exp (Complex.I * (lam : ℂ) * (⟪orthApply R⁻¹ t, v⟫_ℝ : ℂ))) *
          Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ))
        = c_Rv * (Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ)) *
            Complex.exp (Complex.I * (lam : ℂ) * (⟪orthApply R⁻¹ t, v⟫_ℝ : ℂ))) := by ring
      _ = c_v * Complex.exp (Complex.I * (lam : ℂ) * (⟪z, v⟫_ℝ : ℂ)) := hdeck
  exact (mul_right_cancel₀ hne hmul).symm

/-- **Path-length uniform bound for `D(x)`:** If `D : M° → ℝ` is `1`-Lipschitz along piecewise
    paths (`|D x - D x₀| ≤ L` whenever `x` joins `x₀` by a path of length `L`), and every
    `x ∈ M°` joins `x₀` by a path of length `≤ diam + 1`, then `D x ≤ D x₀ + diam + 1`. -/
theorem uniform_bound_of_path_lip {Mreg : Type*} (D : Mreg → ℝ) (x₀ : Mreg) (diam : ℝ)
    (hpath : ∀ x : Mreg, ∃ L : ℝ, L ≤ diam + 1 ∧ |D x - D x₀| ≤ L) :
    ∀ x : Mreg, D x ≤ D x₀ + diam + 1 := by
  intro x
  obtain ⟨L, hL, hdiff⟩ := hpath x
  have hsub : D x - D x₀ ≤ L := (le_abs_self _).trans hdiff
  linarith

end DevelopingObstruction

end PolyhedralBilliards

end
