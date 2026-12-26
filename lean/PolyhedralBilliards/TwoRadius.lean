-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.ProjectedEnergy

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))


/- Test a sequence of smoothed orbit averages against one fixed shift.
The two radii go to zero in order. No uniform bound on the full gradients
is required, only a bound after multiplying each gradient by its radius. -/
include hne hν_chart in
theorem two_radius_cross_limit
    (W : ℕ → ℝ) (C : ℝ) (hW : ∀ k, |W k| ≤ C)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (u F : ℕ → Lp ℂ 2 ν) (G : ℕ → Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (B H R : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hu : ∀ n, ‖u n‖ ≤ H) (hF : ∀ n, ‖F n‖ ≤ B * ε n)
    (hG : ∀ n, ε n * ‖G n‖ ≤ R)
    (hF_supp : ∀ n, ∀ᵐ z ∂ν, utProj M z ∉ mollA M hne (ε n) → F n z = 0)
    (hw : ∀ n, HasWeakGrad M (u n) (G n)) :
    let L := shiftVecOp M hne hν_chart 0 W C hW
    let D := fun n => mollifyOp M hne hν_chart (ε n) (hε n) (F n)
    (∀ n, (ip (D n) (L (G n))).re ≤ Real.sqrt 2 * C * B * R) ∧
    ∃ (φ : ℕ → ℕ) (l : ℕ → ℝ), StrictMono φ ∧ Tendsto l atTop (𝓝 0) ∧
      ∀ n, Tendsto (fun j => (ip (D (φ n)) (L (G (φ j)))).re +
        (ip (D (φ j)) (L (G (φ n)))).re) atTop (𝓝 (l n)) := by
  let L := shiftVecOp M hne hν_chart 0 W C hW (ν := ν)
  let D := fun n => mollifyOp M hne hν_chart (ε n) (hε n) (F n)
  let T := fun n => L.comp (mollifyGradOp M hne hν_chart (ε n) (hε n))
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hW 0)
  have hD n : ‖D n‖ ≤ B * ε n :=
    (mollifyOp_norm_le M hne hν_chart (hε n) _).trans (hF n)
  have hb (n : ℕ) (v : Lp ℂ 2 ν) (hv : ‖v‖ ≤ B * ε n)
      (Z : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
      ‖ip v (L Z)‖ ≤ Real.sqrt 2 * C * B * (ε n * ‖Z‖) := by
    calc
      _ ≤ ‖L Z‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ Real.sqrt 2 * C * ‖Z‖ * (B * ε n) :=
        mul_le_mul (shiftVecOp_norm_le M hne hν_chart 0 W C hW Z)
          hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  constructor
  · intro n
    exact (Complex.re_le_norm _).trans ((hb n (D n) (hD n) (G n)).trans
      (mul_le_mul_of_nonneg_left (hG n) (by positivity)))
  obtain ⟨φ, w, hφ, _, hweak⟩ := hilbert_weak_seq_compact u H hH hu
  have hpair (n j : ℕ) : ip (D n) (L (G j)) = ip (F n) (T n (u j)) := by
    change ⟪L (G j), mollifyOp M hne hν_chart (ε n) (hε n) (F n)⟫_ℂ =
      ⟪L (mollifyGradOp M hne hν_chart (ε n) (hε n) (u j)), F n⟫_ℂ
    rw [mollifyOp_symm_of_support M hne hν_chart (hε n) (L (G j)) _ (hF_supp n),
      mollifyGradOp_eq_mollifyVecOp_of_hasWeakGrad M hne hν_chart (hε n) (hw j)]
    rw [mollifyOp_shiftVecOp_comm M hne hν_chart (hε n) 0 W C hW]
  have hl : Tendsto (fun n => ip (F n) (T n w)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz := (tendsto_mul_mollifyGradOp M hne hν_chart hε hε0 w).const_mul (Real.sqrt 2 * C * B)
    rw [mul_zero] at hz
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n _ (hF n) _) hz
  refine ⟨φ, fun n => (ip (F (φ n)) (T (φ n) w)).re, hφ,
    (Complex.continuous_re.tendsto 0).comp (hl.comp hφ.tendsto_atTop), ?_⟩
  intro n
  have h₁ : Tendsto (fun j => ip (D (φ n)) (L (G (φ j)))) atTop
      (𝓝 (ip (F (φ n)) (T (φ n) w))) := by
    have hh := (continuous_star.tendsto _).comp (hweak ((T (φ n)).adjoint (F (φ n))))
    simp only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left,
      Complex.star_def, inner_conj_symm] at hh
    exact hh.congr fun j => (hpair _ _).symm
  have hDz : Tendsto D atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hD (by simpa using hε0.const_mul B)
  have h₂ : Tendsto (fun j => ip (D (φ j)) (L (G (φ n)))) atTop (𝓝 0) := by
    have h := ((innerSL ℂ (L (G (φ n)))).continuous.tendsto 0).comp (hDz.comp hφ.tendsto_atTop)
    rw [map_zero] at h
    exact h
  have h := (Complex.continuous_re.tendsto _).comp (h₁.add h₂)
  simpa only [Function.comp_def, add_zero, Complex.add_re] using h

end
end PolyhedralBilliards
end

