-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.RadialMollifier
public import PolyhedralBilliards.EnergyWeight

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


private lemma ip_shift_term {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x z y : H) (r : ℝ) :
    (ip (x+z-y) ((r:ℂ) • (x-z))).re =
      r * (‖x‖^2 - ‖z‖^2 - (ip y x).re + (ip y z).re) := by
  have h : (ip x z).re = (ip z x).re := by
    rw [← ip_conj_symm, Complex.star_def, Complex.conj_re]
  simp only [ip_smul_right, Complex.star_def, Complex.conj_ofReal, ip_sub_left,
    ip_sub_right, ip_add_left, ip_self_eq_norm_sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, Complex.sub_re, Complex.add_re, ← Complex.ofReal_pow, h]
  ring

private lemma ip_abs_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    |(ip x y).re| ≤ ‖y‖ * ‖x‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

include hne hν_chart in
theorem shift_energy_series (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (D : Lp ℂ 2 ν) (W : ℕ → ℝ) (C : ℝ) (hW : ∀ k, |W k| ≤ C)
    (x z y : ℕ → Lp ℂ 2 ν) (c : ℕ → ℝ)
    (hx : ∀ j, vecXp M j (projHarmonicVec M j G) = x j)
    (hz : ∀ j, vecXm M j (projHarmonicVec M j G) = z j)
    (hD : ∀ j, projHarmonic M (j+1) D = x j + z (j+2) - y (j+1))
    (hc : ∀ j, (ip (y (j+1)) (x j)).re = c j)
    (hc' : ∀ j, (ip (y j) (z (j+1))).re = c j) :
    HasSum (fun j => W j * (‖x j‖^2 - ‖z (j+2)‖^2 - c j + c (j+1)))
      (ip D (shiftVecOp M hne hν_chart 0 W C hW G)).re := by
  let f : ℕ → Lp ℂ 2 ν := fun k => if 0 ≤ k then (W k : ℂ) •
    (vecXp M k (projHarmonicVec M k G) - vecXm M (k+2) (projHarmonicVec M (k+2) G)) else 0
  have ht : HasSum f (shiftVecOp M hne hν_chart 0 W C hW G) :=
    (shiftVecOp_summable_and_norm M hne hν_chart 0 W C hW G).1.hasSum
  have he (j : ℕ) : (ip D (f j)).re = W j * (‖x j‖^2 - ‖z (j+2)‖^2 - c j + c (j+1)) := by
    have hP : projHarmonic M (j+1) (f j) = f j :=
      projHarmonic_eq_self_of_mem M (shiftVecOp_term_mem M hne hν_chart 0 W G j)
    have hh : ip D (f j) = ip (projHarmonic M (j+1) D) (f j) := by
      unfold ip; rw [← projHarmonic_self_adjoint, hP]
    rw [hh, hD]
    simp only [f, if_pos (Nat.zero_le j), hx, hz, ip_shift_term, hc, hc']
  have hL : Continuous (fun v : Lp ℂ 2 ν => (ip D v).re) :=
    Complex.continuous_re.comp (Continuous.inner continuous_id continuous_const)
  refine ((hL.tendsto _).comp ht).congr fun s => ?_
  change (ip D (∑ j ∈ s, f j)).re = _
  simp only [ip, sum_inner, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => he j

set_option maxHeartbeats 1000000 in
include hne hν_chart in
theorem projected_energy_estimate (N : ℕ) (hN : d ≤ N) (h4 : 4 ≤ N)
    (lam : ℝ) (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hP : ∀ j, ‖projHarmonicVec M j G‖ ^ 2 =
      (2 * (j:ℝ) + d) * ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 -
      (2 * (j:ℝ) + d - 4) * ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2)
    (hb : ∀ j ≥ 2, ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 ≤
      (1 + r3 j) * ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2)
    (hadj : ∀ j, ip (projHarmonic M (j+1) u) (vecXp M j (projHarmonicVec M j G)) =
        -ip (vecXm M (j+1) (projHarmonicVec M (j+1) G)) (projHarmonic M j u))
    (h0 : projHarmonic M 0 (vecGeodesicX M G) = vecXm M 1 (projHarmonicVec M 1 G))
    (hs : ∀ j, projHarmonic M (j+1) (vecGeodesicX M G) =
      vecXp M j (projHarmonicVec M j G) + vecXm M (j+2) (projHarmonicVec M (j+2) G)) :
    let D := vecGeodesicX M G - (Complex.I * (lam:ℂ)) • u
    ∑ k ∈ Finset.range N, ‖projHarmonicVec M k G‖ ^ 2 ≤
      (ip D (shiftVecOp M hne hν_chart 0 (energyWeight d N)
        (2 * (2 * (N:ℝ) + d)) (energyWeight_bound hd hN) G)).re +
      ‖(Complex.I * (lam:ℂ)) • u‖ ^ 2 +
      ((N:ℝ) + 1) * (d * (‖D‖ * ‖(Complex.I * (lam:ℂ)) • u‖)) := by
  let a := Complex.I * (lam:ℂ)
  let D := vecGeodesicX M G - a • u
  let V := fun k => projHarmonicVec M k G
  let x := fun k => vecXp M k (V k)
  let z := fun k => vecXm M k (V k)
  let w := fun k => projHarmonic M k u
  let y := fun k => projHarmonic M k (a • u)
  let c := fun k => (ip (y (k+1)) (x k)).re
  let E := ‖D‖ * ‖a • u‖
  have hc' (k : ℕ) : (ip (y k) (z (k+1))).re = c k := by
    dsimp only [y,c]; rw [map_smul, map_smul]
    exact (mode_ibp_real lam w x z k (hadj k)).symm
  have hD (j : ℕ) : projHarmonic M (j+1) D = x j + z (j+2) - y (j+1) := by
    dsimp only [D]; rw [map_sub, hs]
  have ht (k : ℕ) : |(ip (y k) (projHarmonic M k (vecGeodesicX M G))).re - ‖y k‖ ^ 2| ≤ E := by
    have heq : (ip (y k) (projHarmonic M k D)).re =
        (ip (y k) (projHarmonic M k (vecGeodesicX M G))).re - ‖y k‖ ^ 2 := by
      dsimp only [D]; rw [map_sub]
      change (ip (y k) (_ - y k)).re = _
      rw [ip_sub_right, Complex.sub_re, ip_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← heq]
    exact (ip_abs_re _ _).trans (mul_le_mul (projHarmonic_norm_le M k D)
      (projHarmonic_norm_le M k (a • u)) (norm_nonneg _) (norm_nonneg _))
  have hc0 := ht 0
  rw [h0] at hc0
  change |(ip (y 0) (z (0+1))).re - ‖y 0‖ ^ 2| ≤ E at hc0
  rw [hc'] at hc0
  have hb1 : 2 * c 0 ≤ ‖z 1‖ ^ 2 + ‖y 0‖ ^ 2 := by
    rw [← hc']
    have h := (le_abs_self _).trans (ip_abs_re (y 0) (z 1))
    change 2 * (ip (y 0) (z 1)).re ≤ _
    nlinarith [sq_nonneg (‖z 1‖ - ‖y 0‖)]
  have ht' (k : ℕ) (hk : 1 ≤ k) : c k + c (k-1) ≤ ‖y k‖^2 + E := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    have hh := (abs_le.mp (ht (j+1))).2
    rw [hs] at hh
    change (ip (y (j+1)) (x j + z (j+1+1))).re - _ ≤ E at hh
    rw [ip_add_right, Complex.add_re, hc'] at hh
    change c j + c (j+1) - _ ≤ _ at hh
    rw [Nat.add_sub_cancel]; linarith
  have hv := (projHarmonicVec_parseval M hne hν_chart G).1
  have hx (k) : ‖x k‖^2 ≤ ‖V k‖^2 := by
    have h := norm_sq_eq_vecGeodesicX_add_vecGradPerp M (V k)
    have h' : ‖x k‖ ≤ ‖vecGeodesicX M (V k)‖ := projHarmonic_norm_le M _ _
    nlinarith [sq_nonneg ‖vecGradPerp M (V k)‖, norm_nonneg (x k)]
  have hz (k) : ‖z k‖^2 ≤ ‖V k‖^2 := by
    by_cases h : k = 0
    · simp [h,z,vecXm]
    have h' : ‖z k‖ ≤ ‖vecGeodesicX M (V k)‖ := by
      unfold z vecXm; rw [if_neg h]; exact projHarmonic_norm_le M _ _
    nlinarith [norm_sq_eq_vecGeodesicX_add_vecGradPerp M (V k),
      sq_nonneg ‖vecGradPerp M (V k)‖, norm_nonneg (z k)]
  have hy := projHarmonic_parseval M hne hν_chart (a • u)
  have hcz : Tendsto c atTop (𝓝 0) := by
    have h1 := (hy.1.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).add hv.tendsto_atTop_zero
    rw [add_zero] at h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
    rw [Real.norm_eq_abs]
    change |(ip (y (k+1)) (x k)).re| ≤ ‖y (k+1)‖ ^ 2 + ‖V k‖ ^ 2
    exact (ip_abs_re _ _).trans (by nlinarith [hx k, sq_nonneg (‖x k‖ - ‖y (k+1)‖), sq_nonneg ‖V k‖])
  have hz0 : Tendsto (fun k => ‖z k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) hz hv.tendsto_atTop_zero
  have hs' := shift_energy_series M hne hν_chart G D _ _ (energyWeight_bound hd hN)
    x z y c (fun _ => rfl) (fun _ => rfl) hD (fun _ => rfl) hc'
  exact energy_bound_of_shift hd hN h4 (fun k => ‖x k‖) (fun k => ‖z k‖^2)
    c (fun k => ‖y k‖) (fun k => ‖V k‖^2) E (by unfold E; positivity)
    hb (by simp [z,vecXm]) hP (fun k => (le_abs_self _).trans (ip_abs_re _ _))
    hc0 hb1 ht' hz0 hcz _ _ (hy.2.1 ▸ hy.1.hasSum) hs'

end
end PolyhedralBilliards
end

