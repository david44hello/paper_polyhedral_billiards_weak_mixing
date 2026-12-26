-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.GradientLimit
public import PolyhedralBilliards.ModeIdentities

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


set_option maxHeartbeats 1500000 in
include hne hν_chart in
/-- Transverse rigidity for arbitrary square-integrable eigenfunctions.
At stage n we retain n+d+4 modes and choose the approximation error of
order (n+1)⁻². Thus the endpoint cost, linear in the number of modes,
vanishes and the weak limit attains the sharp energy bound. -/
theorem eigenfunction_hasWeakGrad
    (Φ : MeasurePreservingFlow (UnitTangent M) ν) (hstrong : Φ.StronglyContinuousKoopman)
    (hflow_reg : ∃ ℛ : Set (UnitTangent M),
      MeasurableSet ℛ ∧ ν ℛᶜ = 0 ∧ (∀ t : ℝ, Φ.flow t ⁻¹' ℛ = ℛ) ∧
      (∀ z ∈ ℛ, ∀ t₀ : ℝ, ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (h₀ : (utProj M (Φ.flow t₀ z)).1 ∈ c.source),
        ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
          ∃ (ht : (utProj M (Φ.flow t z)).1 ∈ c.source),
            let v₀ := (utChartEquiv M c hc ⟨Φ.flow t₀ z, h₀⟩).2
            c.toFun (utProj M (Φ.flow t z)).1 =
              c.toFun (utProj M (Φ.flow t₀ z)).1 + (t - t₀) • v₀.1 ∧
            (utChartEquiv M c hc ⟨Φ.flow t z, ht⟩).2 = v₀) ∧
      (∃ C_bad : ℝ, 0 < C_bad ∧ ∀ T > 0, ∀ Λ > 0, ∀ ε > 0,
        ν { z | z ∉ ℛ ∨ ∃ t ∈ Set.Icc 0 T, distToSigma M (utProj M (Φ.flow t z)) ≤ Λ * ε } ≤
          ENNReal.ofReal (C_bad * (Λ + 1) ^ 2 * (T * ε + ε ^ 2))))
    (lam : ℝ) (f : Lp ℂ 2 ν) (hf : f ∈ Φ.eigenspace lam) :
    ∃ V : Lp (EuclideanSpace ℂ (Fin d)) 2 ν, HasWeakGrad M f V ∧
      vecGeodesicX M V = (Complex.I * (lam:ℂ)) • f ∧ vecGradPerp M V = 0 := by
  let a := Complex.I * (lam:ℂ)
  let N := fun n : ℕ => n + d + 4
  have hN (n) : d ≤ N n := by unfold N; omega
  have h4 (n) : 4 ≤ N n := by unfold N; omega
  have hNtop : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun n => show n ≤ N n by unfold N; omega) tendsto_id
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  let δ := fun n => (r n)^2
  have hδ (n) : 0 < δ n := by unfold δ r; positivity
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hr.pow 2
  have hNδ : Tendsto (fun n => ((N n:ℝ)+1) * δ n) atTop (𝓝 0) := by
    have ht := hr.add (hδ0.const_mul ((d:ℝ)+4))
    rw [mul_zero, add_zero] at ht
    refine ht.congr fun n => ?_
    unfold N δ r
    push_cast
    field_simp
    ring
  let W n := energyWeight d (N n)
  let C n := 2 * (2 * (N n:ℝ) + d)
  have hW (n) : ∀ k, |W n k| ≤ C n := energyWeight_bound hd (hN n)
  choose p hp hpair using fun n => eigenfunction_approximation M hne hν_chart Φ hstrong hflow_reg
    lam f hf (δ n) (hδ n) (W n) (C n) (hW n)
  let u := fun n => (p n).1
  let G := fun n => (p n).2
  have hu : Tendsto u atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp n).2.2.1) hδ0
  have hau : Tendsto (fun n => a • u n) atTop (𝓝 (a • f)) := hu.const_smul a
  have hD : Tendsto (fun n => flowError M a (p n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp n).2.2.2) hδ0
  have hX : Tendsto (fun n => vecGeodesicX M (G n)) atTop (𝓝 (a • f)) := by
    have ht := hD.add hau
    rw [zero_add] at ht
    exact ht.congr fun n => sub_add_cancel (vecGeodesicX M (G n)) (a • u n)
  let b := fun n => δ n + ‖a • u n‖^2 + ((N n:ℝ)+1) * (d * (δ n * ‖a • u n‖))
  have hb : Tendsto b atTop (𝓝 (‖a • f‖^2)) := by
    have ht := (hδ0.add (hau.norm.pow 2)).add ((hNδ.mul hau.norm).const_mul (d:ℝ))
    rw [zero_add, zero_mul, mul_zero, add_zero] at ht
    refine ht.congr fun n => ?_
    unfold b
    ring
  have hboth (n : ℕ) :
      (∀ j, j+1 < N n → projHarmonic M j (vecGeodesicX M
        (∑ k ∈ Finset.range (N n), projHarmonicVec M k (G n))) =
          projHarmonic M j (vecGeodesicX M (G n))) ∧
      ∑ k ∈ Finset.range (N n), ‖projHarmonicVec M k (G n)‖ ^ 2 ≤ b n := by
    obtain ⟨_, hP, hlower, hadj, hsplit⟩ := smooth_projection_data M hne hν_chart
      (u n) (G n) (hp n).1 (hp n).2.1
    obtain ⟨h0, hs, hproj⟩ := projection_split_X M hne hν_chart (G n) hsplit
    refine ⟨hproj (N n), ?_⟩
    have hbound := projected_energy_estimate M hne hν_chart (N n) (hN n) (h4 n)
      lam (u n) (G n) hP hlower hadj h0 hs
    exact hbound.trans (add_le_add (add_le_add (hpair n) le_rfl)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hp n).2.2.2 (norm_nonneg _))
        (Nat.cast_nonneg d)) (by positivity)))
  exact rigidity_by_finite_energy M hne hν_chart f a u G N hNtop b hb hu (fun n => (hp n).1)
    hX (fun n => (hboth n).1) (fun n => (hboth n).2)

end
end PolyhedralBilliards
end

