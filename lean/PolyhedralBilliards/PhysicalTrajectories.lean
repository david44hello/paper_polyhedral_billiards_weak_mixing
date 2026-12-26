-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.GasTrajectories
public import PolyhedralBilliards.GasFlightExistence

/-! # Physical trajectories for almost every initial state -/

@[expose] public section
namespace PolyhedralBilliards
open MeasureTheory Set
variable {N : ℕ} (M : MassTuple N)

/-- The interval flow follows a complete physical trajectory almost everywhere. -/
theorem intervalGas_physical_almost_everywhere (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E) :
    letI : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
      intervalGasMeasurableSpace M hE
    ∀ᵐ p ∂(intervalGasMeasure hN M hE),
      ∃ τ : IntervalGasTrajectory hN M E p.1 p.2.1,
        ∀ (k : ℤ) (t : ℝ), τ.time k ≤ t → t < τ.time (k + 1) →
          (intervalGasFlowMap hN M hE t p).1 =
            (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
          (intervalGasFlowMap hN M hE t p).2.1 = τ.vel k :=
  intervalGas_ae_physical M hN hE (billiard_flights_ae (intervalPolytope M hN))

/-- The ring flow follows a complete physical trajectory almost everywhere. -/
theorem ringGas_physical_almost_everywhere (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E) :
    letI : MeasurableSpace (RingPositionGauge M × RingVelocityShell M E) :=
      ringGasMeasurableSpace (by omega) M hE
    ∀ᵐ p ∂(ringGasMeasure hN M hE),
      ∃ τ : RingGasTrajectory (by omega) M E p.1.1 p.2.1,
        ∀ (k : ℤ) (t : ℝ), τ.time k ≤ t → t < τ.time (k + 1) →
          (ringGasFlowMap hN M hE t p).1.1 =
            (fun i => τ.pos k i + (t - τ.time k) * τ.vel k i) ∧
          (ringGasFlowMap hN M hE t p).2.1 = τ.vel k :=
  ringGas_ae_physical M hN hE (billiard_flights_ae (ringPolytope M hN))

end PolyhedralBilliards
end

