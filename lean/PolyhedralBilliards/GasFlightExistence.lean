-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HardPointGasFull
public import PolyhedralBilliards.DoubleDynamics

/-! # Almost-everywhere existence of the complete flight chains in the gas coordinates -/

@[expose] public section
namespace PolyhedralBilliards
open MeasureTheory Set

private theorem flights_under_coordinates {α : Type*} {d : ℕ} {hd : 2 ≤ d}
    (Q : BoundedPolytope d hd) (e : α ≃ BilliardPhase d) :
    letI : MeasurableSpace α := MeasurableSpace.comap e inferInstance
    ∀ᵐ p ∂(Measure.comap e (billiardMeasure Q)), Nonempty (BilliardFlightChain Q (e p)) := by
  let mβ : MeasurableSpace (BilliardPhase d) := inferInstance
  let ν := billiardMeasure Q
  letI mα : MeasurableSpace α := MeasurableSpace.comap e mβ
  let μ : Measure α := @Measure.comap α (BilliardPhase d) mα mβ e ν
  have he_meas : Measurable e := comap_measurable e
  have he_symm_meas : Measurable e.symm := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    have hpre : e.symm ⁻¹' (e ⁻¹' t) = t := by
      ext y; simp
    rw [hpre]
    exact ht
  have he_img_meas : ∀ s : Set α, MeasurableSet s → MeasurableSet (e '' s) := by
    intro s hs
    have himg : e '' s = e.symm ⁻¹' s := e.image_eq_preimage_symm s
    rw [himg]
    exact he_symm_meas hs
  have hμ_apply : ∀ s : Set α, MeasurableSet s → μ s = ν (e '' s) := fun s hs =>
    Measure.comap_apply e e.injective he_img_meas ν hs
  have he_mp : MeasurePreserving e μ ν := by
    refine ⟨he_meas, ?_⟩
    ext t ht
    rw [Measure.map_apply he_meas ht, hμ_apply (e ⁻¹' t) (he_meas ht),
      Set.image_preimage_eq t e.surjective]
  exact he_mp.quasiMeasurePreserving.ae (billiard_flights_ae Q)

/-- Almost every interval gas state has a complete specular trajectory in mass coordinates. -/
theorem interval_gas_flights_ae {N : ℕ} (hN : 2 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    letI := intervalGasMeasurableSpace M hE
    ∀ᵐ p ∂intervalGasMeasure hN M hE,
      Nonempty (BilliardFlightChain (intervalPolytope M hN) (intervalGasToBilliardEquiv M hE p)) :=
  flights_under_coordinates _ _

/-- Almost every zero-momentum ring state has a complete flight chain in the relative simplex. -/
theorem ring_gas_flights_ae {N : ℕ} (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    letI := ringGasMeasurableSpace (by omega) M hE
    ∀ᵐ p ∂ringGasMeasure hN M hE,
      Nonempty (BilliardFlightChain (ringPolytope M hN) (ringGasToBilliardEquiv (by omega) M hE p)) :=
  flights_under_coordinates _ _

end PolyhedralBilliards
end

