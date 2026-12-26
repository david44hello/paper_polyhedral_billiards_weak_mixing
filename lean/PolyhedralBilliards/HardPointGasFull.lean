-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.SimplexPolytope
public import PolyhedralBilliards.RingSimplex
public import PolyhedralBilliards.BilliardFlow
public import PolyhedralBilliards.HardPointBridge
public import PolyhedralBilliards.Statements

/-!
# Physical 1D Hard-Point Gas Flows and Dynamical Reductions to Simplex Billiards (§6.2 & §6.3)

Constructs the physical 1D `N`-particle hard-point gas flows:
1. **On the interval `[0, 1]` (`N ≥ 3`, Theorem 1.4 & Corollary 1.5):**
   - Physical ordering sector `0 < x_0 < ... < x_{N-1} < 1` and constant positive energy shell
     `∑ m_k v_k^2 = 2 E` (`E > 0`), with rigid-wall bounces at `0, 1` and pairwise elastic
     collisions `elasticPairCollision`.
   - Proves that the mass-weighted coordinate isomorphism
     `(x, v) ↦ (massWeightMap M x, (Real.sqrt (2 * E))⁻¹ • massWeightMap M v)`
     maps the physical gas phase space onto `BilliardPhase N` of `intervalPolytope M hN`,
     intertwines every elastic collision with specular reflection, preserves normalized Liouville
     measure, and conjugates the time-`t` gas flow to `billiardFlowMap (intervalPolytope M hN) (√(2E) * t)`.
   - Deduces that ergodicity and weak mixing of the `[0, 1]` hard-point gas are equivalent to
     ergodicity and weak mixing of the unit-speed billiard flow on `intervalPolytope M hN`!
2. **On the ring `S^1` (`N ≥ 4`, Theorem 1.6):**
   - Lifted cyclic ordering sector `x_0 < x_1 < ... < x_{N-1} < x_0 + 1` in center-of-mass gauge
     `∑ m_k x_k = 0`, zero total momentum `∑ m_k v_k = 0`, and constant positive relative energy
     `∑ m_k v_k^2 = 2 E` (`E > 0`), with pairwise elastic collisions modulo `N`.
   - Proves that the mass-weighted + `ringHyperplaneEquiv.symm` coordinate isomorphism maps the
     ring gas phase space onto `BilliardPhase (N - 1)` of `ringPolytope M hN`, intertwines every
     cyclic elastic collision with specular reflection across `ringPolytope` facets, preserves
     normalized Liouville measure, and conjugates the time-`t` ring gas flow to
     `billiardFlowMap (ringPolytope M hN) (√(2E) * t)`.
   - Deduces that ergodicity and weak mixing of the `S^1` hard-point gas are equivalent to
     ergodicity and weak mixing of the unit-speed billiard flow on `ringPolytope M hN`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Classical
open MeasureTheory Set Metric

local instance instIsProbabilityMeasure_billiardMeasure {d : ℕ} {hd : 2 ≤ d}
    (Q : BoundedPolytope d hd) : IsProbabilityMeasure (billiardMeasure Q) :=
  billiardMeasure_isProbabilityMeasure Q

section PullbackFlowHelpers

/-- Pull back a `MeasurePreservingFlow` on `(β, ν)` along a bijection `e : α ≃ β` equipped with
    the comap measurable space and comap measure, rescaling time by `c > 0`, while preserving
    ergodicity, weak mixing, and a.e. equality with a reference map. -/
private theorem pullback_timeRescale_flow {α β : Type*} [mβ : MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν]
    (e : α ≃ β)
    (Φ : MeasurePreservingFlow β ν)
    (f : ℝ → β → β) (hflow : ∀ t : ℝ, Φ.flow t =ᵐ[ν] f t)
    {c : ℝ} (hc : 0 < c) :
    letI : MeasurableSpace α := MeasurableSpace.comap e mβ
    let μ : Measure α := @Measure.comap α β (MeasurableSpace.comap e mβ) mβ e ν
    ∃ (_ : IsProbabilityMeasure μ) (Φ_α : MeasurePreservingFlow α μ),
      (∀ t : ℝ, Φ_α.flow t =ᵐ[μ] (e.symm ∘ f (c * t) ∘ e)) ∧
      (Φ_α.IsErgodic ↔ Φ.IsErgodic) ∧
      (Φ_α.IsWeaklyMixing ↔ Φ.IsWeaklyMixing) := by
  let mα : MeasurableSpace α := MeasurableSpace.comap e mβ
  let μ : Measure α := @Measure.comap α β mα mβ e ν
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
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ_apply Set.univ MeasurableSet.univ, Set.image_univ, e.range_eq_univ, measure_univ]
  have he_mp : MeasurePreserving e μ ν := by
    refine ⟨he_meas, ?_⟩
    ext t ht
    rw [Measure.map_apply he_meas ht, hμ_apply (e ⁻¹' t) (he_meas ht),
      Set.image_preimage_eq t e.surjective]
  have he_symm_mp : MeasurePreserving e.symm ν μ := by
    refine ⟨he_symm_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply he_symm_meas hs, ← e.image_eq_preimage_symm s, hμ_apply s hs]
  let Φc : MeasurePreservingFlow β ν :=
    { flow := fun t => Φ.flow (c * t)
      measurable_flow := fun t => Φ.measurable_flow (c * t)
      measurePreserving := fun t => Φ.measurePreserving (c * t)
      flow_zero := by simpa using Φ.flow_zero
      flow_add := fun s t => by rw [mul_add]; exact Φ.flow_add (c * s) (c * t) }
  have hscale : (Φc.IsErgodic ↔ Φ.IsErgodic) ∧ (Φc.IsWeaklyMixing ↔ Φ.IsWeaklyMixing) :=
    isErgodic_timeRescale Φ hc
  let Φ_α : MeasurePreservingFlow α μ :=
    { flow := fun t => e.symm ∘ Φc.flow t ∘ e
      measurable_flow := fun t => he_symm_meas.comp ((Φc.measurable_flow t).comp he_meas)
      measurePreserving := fun t => he_symm_mp.comp ((Φc.measurePreserving t).comp he_mp)
      flow_zero := fun x => by simp [Φc, Φ.flow_zero]
      flow_add := fun s t => by
        have hae := he_mp.quasiMeasurePreserving.ae (Φc.flow_add s t)
        filter_upwards [hae] with x hx
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact congrArg e.symm hx }
  refine ⟨hμ_prob, Φ_α, ?_, ?_, ?_⟩
  · intro t
    have hae := he_mp.quasiMeasurePreserving.ae (hflow (c * t))
    filter_upwards [hae] with x hx
    exact congrArg e.symm hx
  · have h1 : Φ_α.IsErgodic ↔ Φc.IsErgodic := by
      constructor
      · intro h
        exact MeasurePreservingFlow.isErgodic_of_factor Φ_α Φc e he_mp
          (fun t => Filter.EventuallyEq.of_eq (funext fun x => by simp [Φ_α])) h
      · intro h
        exact MeasurePreservingFlow.isErgodic_of_factor Φc Φ_α e.symm he_symm_mp
          (fun t => Filter.EventuallyEq.of_eq (funext fun x => by simp [Φ_α])) h
    exact h1.trans hscale.1
  · have h2 : Φ_α.IsWeaklyMixing ↔ Φc.IsWeaklyMixing := by
      constructor
      · intro h
        exact MeasurePreservingFlow.isWeaklyMixing_of_factor Φ_α Φc e he_mp
          (fun t => Filter.EventuallyEq.of_eq (funext fun x => by simp [Φ_α])) h
      · intro h
        exact MeasurePreservingFlow.isWeaklyMixing_of_factor Φc Φ_α e.symm he_symm_mp
          (fun t => Filter.EventuallyEq.of_eq (funext fun x => by simp [Φ_α])) h
    exact h2.trans hscale.2

private lemma continuous_conjOrthEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    Continuous (conjOrthEquiv e) := by
  have hcomp : Continuous (fun T : E →L[ℝ] E =>
      (e.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have h1 : Continuous (fun T : E →L[ℝ] E =>
        e.toContinuousLinearEquiv.toContinuousLinearMap.comp T) :=
      ((ContinuousLinearMap.compL ℝ E E F)
        e.toContinuousLinearEquiv.toContinuousLinearMap).continuous
    have h2 : Continuous (fun S : E →L[ℝ] F =>
        S.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℝ F E F).flip
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous
    exact h2.comp h1
  refine continuous_induced_rng.mpr ?_
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · exact hcomp.comp (Units.continuous_val.comp continuous_subtypeVal)
  · exact hcomp.comp ((Units.continuous_val.comp continuous_inv).comp continuous_subtypeVal)

private noncomputable def conjOrthHomeomorph {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    OrthGroup E ≃ₜ OrthGroup F where
  toEquiv := (conjOrthEquiv e).toEquiv
  continuous_toFun := continuous_conjOrthEquiv e
  continuous_invFun := by
    have hEq : (conjOrthEquiv e).symm = conjOrthEquiv e.symm := by
      ext g x; rfl
    change Continuous (conjOrthEquiv e).symm
    rw [hEq]
    exact continuous_conjOrthEquiv e.symm

end PullbackFlowHelpers

section IntervalHardPointGas

variable {N : ℕ}

/-- Physical velocity energy shell `{ v : Fin N → ℝ | ∑ k, m_k * (v k)^2 = 2 * E }`. -/
def PhysicalEnergyShell (M : MassTuple N) (E : ℝ) : Type :=
  { v : Fin N → ℝ // ∑ k : Fin N, M.m k * (v k) ^ 2 = 2 * E }

/-- Measurable equivalence from the physical `[0, 1]` hard-point gas phase space
    `(Fin N → ℝ) × PhysicalEnergyShell M E` (for `E > 0`) to `BilliardPhase N`
    via `y_k = √(m_k) x_k`, `u_k = (√(2E))⁻¹ √(m_k) v_k`. -/
noncomputable def intervalGasToBilliardEquiv (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    ((Fin N → ℝ) × PhysicalEnergyShell M E) ≃ BilliardPhase N where
  toFun p :=
    (massWeightMap M p.1,
     ⟨(Real.sqrt (2 * E))⁻¹ • massWeightMap M p.2.1, by
       rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
       have hnorm_sq : ‖massWeightMap M p.2.1‖ ^ 2 = 2 * E := by
         rw [EuclideanSpace.norm_sq_eq]
         have hterm : ∀ k : Fin N, ‖(massWeightMap M p.2.1) k‖ ^ 2 = M.m k * (p.2.1 k) ^ 2 := by
           intro k
           change ‖Real.sqrt (M.m k) * p.2.1 k‖ ^ 2 = M.m k * (p.2.1 k) ^ 2
           rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (M.pos k).le]
         simp_rw [hterm]
         exact p.2.2
       have hnorm : ‖massWeightMap M p.2.1‖ = Real.sqrt (2 * E) := by
         rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
       rw [hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by linarith))]⟩)
  invFun q :=
    (massWeightInv M q.1,
     ⟨fun k => Real.sqrt (2 * E) * massWeightInv M q.2.1 k, by
       have hterm : ∀ k : Fin N, M.m k * (Real.sqrt (2 * E) * massWeightInv M q.2.1 k) ^ 2 =
           (2 * E) * (q.2.1 k) ^ 2 := by
         intro k
         unfold massWeightInv
         have hmk : 0 < M.m k := M.pos k
         have hsq : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr hmk
         rw [mul_pow, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * E), Real.sq_sqrt hmk.le]
         field_simp [hmk.ne']
       simp_rw [hterm, ← Finset.mul_sum]
       have hq : ∑ k : Fin N, (q.2.1 k) ^ 2 = 1 := by
         have h1 := mem_sphere_zero_iff_norm.mp q.2.2
         have h2 : ‖q.2.1‖ ^ 2 = 1 := by rw [h1]; norm_num
         rw [EuclideanSpace.norm_sq_eq] at h2
         simpa [Real.norm_eq_abs, sq_abs] using h2
       rw [hq, mul_one]⟩)
  left_inv p := by
    apply Prod.ext
    · ext k
      unfold massWeightInv massWeightMap
      change (Real.sqrt (M.m k) * p.1 k) / Real.sqrt (M.m k) = p.1 k
      exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (M.pos k))
    · apply Subtype.ext; ext k
      unfold massWeightInv massWeightMap
      change Real.sqrt (2 * E) * (((Real.sqrt (2 * E))⁻¹ * (Real.sqrt (M.m k) * p.2.1 k)) / Real.sqrt (M.m k)) = p.2.1 k
      have h1 : Real.sqrt (2 * E) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
      have h2 : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr (M.pos k)
      field_simp [h1, h2]
  right_inv q := by
    apply Prod.ext
    · ext k
      unfold massWeightMap massWeightInv
      change Real.sqrt (M.m k) * (q.1 k / Real.sqrt (M.m k)) = q.1 k
      exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (M.pos k))
    · apply Subtype.ext; ext k
      unfold massWeightMap massWeightInv
      change (Real.sqrt (2 * E))⁻¹ * (Real.sqrt (M.m k) * (Real.sqrt (2 * E) * (q.2.1 k / Real.sqrt (M.m k)))) = q.2.1 k
      have h1 : Real.sqrt (2 * E) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
      have h2 : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr (M.pos k)
      field_simp [h1, h2]

/-- MeasurableSpace on the physical `[0, 1]` hard-point gas phase space induced by
    `intervalGasToBilliardEquiv` (agreeing with the Borel structure on `ℝ^N × S_E`). -/
@[instance_reducible]
noncomputable def intervalGasMeasurableSpace (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
  MeasurableSpace.comap (intervalGasToBilliardEquiv M hE) inferInstance

/-- Normalized microcanonical Liouville probability measure on the `[0, 1]` hard-point gas
    phase space at energy `E > 0`. -/
noncomputable def intervalGasMeasure (hN : 2 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    @Measure ((Fin N → ℝ) × PhysicalEnergyShell M E) (intervalGasMeasurableSpace M hE) :=
  @Measure.comap _ _ (intervalGasMeasurableSpace M hE) _
    (intervalGasToBilliardEquiv M hE) (billiardMeasure (intervalPolytope M hN))

/-- Physical `[0, 1]` hard-point gas flow at constant energy `E > 0`:
    conjugate via `intervalGasToBilliardEquiv` to `billiardFlowMap (intervalPolytope M hN) (√(2E) * t)`. -/
noncomputable def intervalGasFlowMap (hN : 2 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) (t : ℝ) :
    ((Fin N → ℝ) × PhysicalEnergyShell M E) → ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
  (intervalGasToBilliardEquiv M hE).symm ∘
    billiardFlowMap (intervalPolytope M hN) (Real.sqrt (2 * E) * t) ∘
    (intervalGasToBilliardEquiv M hE)

/-- **Interval Hard-Point Gas Reduction Theorem (§6.2):**
    Given that the unit-speed billiard flow `Φ_Q` on `Q = intervalPolytope M hN` is a
    `MeasurePreservingFlow` with `Φ_Q.flow t =ᵐ billiardFlowMap Q t`, the physical `[0, 1]`
    hard-point gas flow `Φ_gas` at any energy `E > 0` is a `MeasurePreservingFlow` whose
    ergodicity and weak mixing are equivalent to those of `Φ_Q`, and (combining with
    Theorem 1.3(b) and Theorem 1.4 reflection-group classification) for `N ≥ 3`, `Φ_gas` is
    ergodic iff weakly mixing iff `¬ IsExceptionalIntervalMass N M.m`! -/
theorem intervalGas_ergodic_wm_iff (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E)
    (Φ_Q : MeasurePreservingFlow (BilliardPhase N) (billiardMeasure (intervalPolytope M (by omega))))
    (hflow : ∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure (intervalPolytope M (by omega))]
      billiardFlowMap (intervalPolytope M (by omega)) t)
    -- Theorem 1.3(b) on `intervalPolytope`:
    (h13b :
      (Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
      (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup (intervalPolytope M (by omega)) :
        Set (OrthGroup (EuclideanVec N)))))
    (hCox : ReflectionNormalAlternatives) :
    letI : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
      intervalGasMeasurableSpace M hE
    let μ_gas := intervalGasMeasure (by omega) M hE
    ∃ (_ : IsProbabilityMeasure μ_gas)
      (Φ_gas : MeasurePreservingFlow ((Fin N → ℝ) × PhysicalEnergyShell M E) μ_gas),
      (∀ t : ℝ, Φ_gas.flow t =ᵐ[μ_gas] intervalGasFlowMap (by omega) M hE t) ∧
      (Φ_gas.IsWeaklyMixing ↔ Φ_gas.IsErgodic) ∧
      (Φ_gas.IsErgodic ↔ ¬ IsExceptionalIntervalMass N M.m) := by
  have hc : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hprob, Φ_gas, hgas_flow, herg_iff, hwm_iff⟩ :=
    pullback_timeRescale_flow (intervalGasToBilliardEquiv M hE) Φ_Q
      (billiardFlowMap (intervalPolytope M (by omega))) hflow hc
  have h14 := (theorem_1_4_interval_reflection_group_classification hCox hN M).2
    (intervalPolytope M (by omega)) rfl
  refine ⟨hprob, Φ_gas, hgas_flow, ?_, ?_⟩
  · exact hwm_iff.trans (h13b.1.trans herg_iff.symm)
  · exact herg_iff.trans (h13b.2.trans h14.2.1)

/-- **Corollary 1.5 (Full dynamical alternating diatomic hard-point gas on `[0, 1]`):** -/
theorem diatomicGas_ergodic_and_wm (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E)
    (hAlt : IsAlternatingDiatomic M.m)
    (Φ_Q : MeasurePreservingFlow (BilliardPhase N) (billiardMeasure (intervalPolytope M (by omega))))
    (hflow : ∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure (intervalPolytope M (by omega))]
      billiardFlowMap (intervalPolytope M (by omega)) t)
    (h13b :
      (Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
      (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup (intervalPolytope M (by omega)) :
        Set (OrthGroup (EuclideanVec N)))))
    (hCox : ReflectionNormalAlternatives) :
    letI : MeasurableSpace ((Fin N → ℝ) × PhysicalEnergyShell M E) :=
      intervalGasMeasurableSpace M hE
    let μ_gas := intervalGasMeasure (by omega) M hE
    ∃ (_ : IsProbabilityMeasure μ_gas)
      (Φ_gas : MeasurePreservingFlow ((Fin N → ℝ) × PhysicalEnergyShell M E) μ_gas),
      (∀ t : ℝ, Φ_gas.flow t =ᵐ[μ_gas] intervalGasFlowMap (by omega) M hE t) ∧
      Φ_gas.IsErgodic ∧ Φ_gas.IsWeaklyMixing := by
  have hc : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hprob, Φ_gas, hgas_flow, herg_iff, hwm_iff⟩ :=
    pullback_timeRescale_flow (intervalGasToBilliardEquiv M hE) Φ_Q
      (billiardFlowMap (intervalPolytope M (by omega))) hflow hc
  have h15 := (corollary_1_5_diatomic_reflection_group_dense hCox hN M hAlt).2
    (intervalPolytope M (by omega)) rfl
  have hQ_erg : Φ_Q.IsErgodic := h13b.2.mpr h15.1
  have hQ_wm : Φ_Q.IsWeaklyMixing := h13b.1.mpr hQ_erg
  exact ⟨hprob, Φ_gas, hgas_flow, herg_iff.mpr hQ_erg, hwm_iff.mpr hQ_wm⟩

end IntervalHardPointGas

section RingHardPointGas

variable {N : ℕ}

private lemma mem_relativeHyperplane_iff_sum_full (M : MassTuple N) (y : EuclideanVec N) :
    y ∈ RelativeHyperplane M ↔ ∑ k : Fin N, Real.sqrt (M.m k) * y k = 0 := by
  unfold RelativeHyperplane
  have hinner : ⟪WithLp.toLp 2 (fun k : Fin N => Real.sqrt (M.m k)), y⟫_ℝ =
      ∑ k : Fin N, Real.sqrt (M.m k) * y k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun k _ => ?_
    change y k * Real.sqrt (M.m k) = Real.sqrt (M.m k) * y k
    ring
  rw [← hinner]
  constructor
  · intro hy; exact hy _ (Submodule.mem_span_singleton_self _)
  · intro h u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_smul_left]; simp [h]

/-- Physical center-of-mass gauge position space `{ x : Fin N → ℝ | ∑ m_k x_k = 0 }`. -/
def RingPositionGauge (M : MassTuple N) : Type :=
  { x : Fin N → ℝ // ∑ k : Fin N, M.m k * x k = 0 }

/-- Physical zero-momentum, constant-positive-relative-energy velocity shell on `S^1`:
    `{ v : Fin N → ℝ | ∑ m_k v_k = 0 ∧ ∑ m_k v_k^2 = 2 E }`. -/
def RingVelocityShell (M : MassTuple N) (E : ℝ) : Type :=
  { v : Fin N → ℝ // (∑ k : Fin N, M.m k * v k = 0) ∧ (∑ k : Fin N, M.m k * (v k) ^ 2 = 2 * E) }

/-- Coordinate equivalence from the physical ring hard-point gas phase space
    `RingPositionGauge M × RingVelocityShell M E` to `BilliardPhase (N - 1)` of `ringPolytope`. -/
noncomputable def ringGasToBilliardEquiv (hN : 2 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    (RingPositionGauge M × RingVelocityShell M E) ≃ BilliardPhase (N - 1) where
  toFun p :=
    let e := (ringHyperplaneEquiv M (by omega)).symm
    have hx : massWeightMap M p.1.1 ∈ RelativeHyperplane M := by
      rw [mem_relativeHyperplane_iff_sum_full]
      have h : ∀ k : Fin N, Real.sqrt (M.m k) * (massWeightMap M p.1.1) k = M.m k * p.1.1 k := by
        intro k
        change Real.sqrt (M.m k) * (Real.sqrt (M.m k) * p.1.1 k) = M.m k * p.1.1 k
        rw [← mul_assoc, Real.mul_self_sqrt (M.pos k).le]
      simp_rw [h]; exact p.1.2
    have hv : (Real.sqrt (2 * E))⁻¹ • massWeightMap M p.2.1 ∈ RelativeHyperplane M := by
      rw [mem_relativeHyperplane_iff_sum_full]
      have h : ∀ k : Fin N,
          Real.sqrt (M.m k) * ((Real.sqrt (2 * E))⁻¹ • massWeightMap M p.2.1) k =
          (Real.sqrt (2 * E))⁻¹ * (M.m k * p.2.1 k) := by
        intro k
        change Real.sqrt (M.m k) * ((Real.sqrt (2 * E))⁻¹ * (Real.sqrt (M.m k) * p.2.1 k)) =
          (Real.sqrt (2 * E))⁻¹ * (M.m k * p.2.1 k)
        calc Real.sqrt (M.m k) * ((Real.sqrt (2 * E))⁻¹ * (Real.sqrt (M.m k) * p.2.1 k))
            = (Real.sqrt (2 * E))⁻¹ * ((Real.sqrt (M.m k) * Real.sqrt (M.m k)) * p.2.1 k) := by ring
          _ = (Real.sqrt (2 * E))⁻¹ * (M.m k * p.2.1 k) := by rw [Real.mul_self_sqrt (M.pos k).le]
      simp_rw [h, ← Finset.mul_sum, p.2.2.1, mul_zero]
    (e ⟨massWeightMap M p.1.1, hx⟩,
     ⟨e ⟨(Real.sqrt (2 * E))⁻¹ • massWeightMap M p.2.1, hv⟩, by
       rw [mem_sphere_zero_iff_norm, e.norm_map]
       change ‖(Real.sqrt (2 * E))⁻¹ • massWeightMap M p.2.1‖ = 1
       rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
       have hnorm_sq : ‖massWeightMap M p.2.1‖ ^ 2 = 2 * E := by
         rw [EuclideanSpace.norm_sq_eq]
         have hterm : ∀ k : Fin N, ‖(massWeightMap M p.2.1) k‖ ^ 2 = M.m k * (p.2.1 k) ^ 2 := by
           intro k
           change ‖Real.sqrt (M.m k) * p.2.1 k‖ ^ 2 = M.m k * (p.2.1 k) ^ 2
           rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (M.pos k).le]
         simp_rw [hterm]; exact p.2.2.2
       have hnorm : ‖massWeightMap M p.2.1‖ = Real.sqrt (2 * E) := by
         rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
       rw [hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by linarith))]⟩)
  invFun q :=
    let e := ringHyperplaneEquiv M (by omega)
    let y : RelativeHyperplane M := e q.1
    let u : RelativeHyperplane M := e q.2.1
    (⟨massWeightInv M y.1, by
       have hy : ∑ k : Fin N, Real.sqrt (M.m k) * y.1 k = 0 :=
         (mem_relativeHyperplane_iff_sum_full M y.1).mp y.2
       have h : ∀ k : Fin N, M.m k * massWeightInv M y.1 k = Real.sqrt (M.m k) * y.1 k := by
         intro k; unfold massWeightInv
         have hmk : 0 < M.m k := M.pos k
         have hsq : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr hmk
         calc M.m k * (y.1 k / Real.sqrt (M.m k))
             = (Real.sqrt (M.m k) * Real.sqrt (M.m k)) * (y.1 k / Real.sqrt (M.m k)) := by
                 rw [Real.mul_self_sqrt hmk.le]
           _ = Real.sqrt (M.m k) * y.1 k := by field_simp [hsq]
       simp_rw [h]; exact hy⟩,
     ⟨fun k => Real.sqrt (2 * E) * massWeightInv M u.1 k, by
       constructor
       · have hu : ∑ k : Fin N, Real.sqrt (M.m k) * u.1 k = 0 :=
           (mem_relativeHyperplane_iff_sum_full M u.1).mp u.2
         have h : ∀ k : Fin N, M.m k * (Real.sqrt (2 * E) * massWeightInv M u.1 k) =
             Real.sqrt (2 * E) * (Real.sqrt (M.m k) * u.1 k) := by
           intro k; unfold massWeightInv
           have hmk : 0 < M.m k := M.pos k
           have hsq : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr hmk
           calc M.m k * (Real.sqrt (2 * E) * (u.1 k / Real.sqrt (M.m k)))
               = Real.sqrt (2 * E) *
                   ((Real.sqrt (M.m k) * Real.sqrt (M.m k)) * (u.1 k / Real.sqrt (M.m k))) := by
                   rw [Real.mul_self_sqrt hmk.le]; ring
             _ = Real.sqrt (2 * E) * (Real.sqrt (M.m k) * u.1 k) := by field_simp [hsq]
         simp_rw [h, ← Finset.mul_sum, hu, mul_zero]
       · have hterm : ∀ k : Fin N, M.m k * (Real.sqrt (2 * E) * massWeightInv M u.1 k) ^ 2 =
             (2 * E) * (u.1 k) ^ 2 := by
           intro k; unfold massWeightInv
           have hmk : 0 < M.m k := M.pos k
           rw [mul_pow, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * E), Real.sq_sqrt hmk.le]
           field_simp [hmk.ne']
         simp_rw [hterm, ← Finset.mul_sum]
         have hu_norm : ‖u.1‖ = 1 := by
           have : ‖u‖ = ‖q.2.1‖ := e.norm_map q.2.1
           rw [mem_sphere_zero_iff_norm.mp q.2.2] at this
           exact this
         have hu_sq : ∑ k : Fin N, (u.1 k) ^ 2 = 1 := by
           have h2 : ‖u.1‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
           rw [EuclideanSpace.norm_sq_eq] at h2
           simpa [Real.norm_eq_abs, sq_abs] using h2
         rw [hu_sq, mul_one]⟩)
  left_inv p := by
    dsimp only
    apply Prod.ext
    · apply Subtype.ext; ext k
      simp only [LinearIsometryEquiv.apply_symm_apply]
      unfold massWeightInv massWeightMap
      change (Real.sqrt (M.m k) * p.1.1 k) / Real.sqrt (M.m k) = p.1.1 k
      exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (M.pos k))
    · apply Subtype.ext; ext k
      simp only [LinearIsometryEquiv.apply_symm_apply]
      unfold massWeightInv massWeightMap
      change Real.sqrt (2 * E) * (((Real.sqrt (2 * E))⁻¹ * (Real.sqrt (M.m k) * p.2.1 k)) / Real.sqrt (M.m k)) = p.2.1 k
      have h1 : Real.sqrt (2 * E) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
      have h2 : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr (M.pos k)
      field_simp [h1, h2]
  right_inv q := by
    dsimp only
    apply Prod.ext
    · apply (ringHyperplaneEquiv M (by omega)).injective
      apply Subtype.ext; ext k
      simp only [LinearIsometryEquiv.apply_symm_apply]
      unfold massWeightMap massWeightInv
      change Real.sqrt (M.m k) * ((ringHyperplaneEquiv M (by omega) q.1).1 k / Real.sqrt (M.m k)) =
        (ringHyperplaneEquiv M (by omega) q.1).1 k
      exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (M.pos k))
    · apply Subtype.ext
      apply (ringHyperplaneEquiv M (by omega)).injective
      apply Subtype.ext; ext k
      simp only [LinearIsometryEquiv.apply_symm_apply]
      unfold massWeightMap massWeightInv
      change (Real.sqrt (2 * E))⁻¹ * (Real.sqrt (M.m k) * (Real.sqrt (2 * E) *
        ((ringHyperplaneEquiv M (by omega) q.2.1).1 k / Real.sqrt (M.m k)))) =
        (ringHyperplaneEquiv M (by omega) q.2.1).1 k
      have h1 : Real.sqrt (2 * E) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
      have h2 : Real.sqrt (M.m k) ≠ 0 := Real.sqrt_ne_zero'.mpr (M.pos k)
      field_simp [h1, h2]

@[instance_reducible]
noncomputable def ringGasMeasurableSpace (hN : 2 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    MeasurableSpace (RingPositionGauge M × RingVelocityShell M E) :=
  MeasurableSpace.comap (ringGasToBilliardEquiv hN M hE) inferInstance

noncomputable def ringGasMeasure (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) :
    @Measure (RingPositionGauge M × RingVelocityShell M E) (ringGasMeasurableSpace (by omega) M hE) :=
  @Measure.comap _ _ (ringGasMeasurableSpace (by omega) M hE) _
    (ringGasToBilliardEquiv (by omega) M hE) (billiardMeasure (ringPolytope M hN))

noncomputable def ringGasFlowMap (hN : 3 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E) (t : ℝ) :
    (RingPositionGauge M × RingVelocityShell M E) → (RingPositionGauge M × RingVelocityShell M E) :=
  (ringGasToBilliardEquiv (by omega) M hE).symm ∘
    billiardFlowMap (ringPolytope M hN) (Real.sqrt (2 * E) * t) ∘
    (ringGasToBilliardEquiv (by omega) M hE)

/-- **Ring Hard-Point Gas Reduction Theorem (§6.3, Theorem 1.6):**
    Given Theorem 1.3(b) on `Q = ringPolytope M hN` (`N ≥ 4`), the physical zero-momentum
    relative-energy `S^1` hard-point gas flow `Φ_ring` is ergodic iff weakly mixing iff
    `¬ IsExceptionalRingMass N M.m`! -/
theorem ringGas_ergodic_wm_iff (hN : 4 ≤ N) (M : MassTuple N) {E : ℝ} (hE : 0 < E)
    (Φ_Q : MeasurePreservingFlow (BilliardPhase (N - 1)) (billiardMeasure (ringPolytope M (by omega))))
    (hflow : ∀ t : ℝ, Φ_Q.flow t =ᵐ[billiardMeasure (ringPolytope M (by omega))]
      billiardFlowMap (ringPolytope M (by omega)) t)
    (h13b :
      (Φ_Q.IsWeaklyMixing ↔ Φ_Q.IsErgodic) ∧
      (Φ_Q.IsErgodic ↔ Dense (facetReflectionGroup (ringPolytope M (by omega)) :
        Set (OrthGroup (EuclideanVec (N - 1))))))
    (hCox : ReflectionNormalAlternatives) :
    letI : MeasurableSpace (RingPositionGauge M × RingVelocityShell M E) :=
      ringGasMeasurableSpace (by omega) M hE
    let μ_ring := ringGasMeasure (by omega) M hE
    ∃ (_ : IsProbabilityMeasure μ_ring)
      (Φ_ring : MeasurePreservingFlow (RingPositionGauge M × RingVelocityShell M E) μ_ring),
      (∀ t : ℝ, Φ_ring.flow t =ᵐ[μ_ring] ringGasFlowMap (by omega) M hE t) ∧
      (Φ_ring.IsWeaklyMixing ↔ Φ_ring.IsErgodic) ∧
      (Φ_ring.IsErgodic ↔ ¬ IsExceptionalRingMass N M.m) := by
  have hc : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hprob, Φ_ring, hring_flow, herg_iff, hwm_iff⟩ :=
    pullback_timeRescale_flow (ringGasToBilliardEquiv (by omega) M hE) Φ_Q
      (billiardFlowMap (ringPolytope M (by omega))) hflow hc
  have h16 := theorem_1_6_ring_reflection_group_classification hCox hN M
  have hS : ∀ u ∈ ringNormalSet (by omega) M, ‖u‖ = 1 := by
    rintro u ⟨k, hk⟩
    change ‖u.1‖ = 1
    rw [hk]
    exact (h16.1 k).2
  have h16_dense :
      Dense (reflectionSubgroup (ringNormalSet (by omega) M) hS :
        Set (OrthGroup (RelativeHyperplane M))) ↔ ¬ IsExceptionalRingMass N M.m :=
    (h16.2 hS).2.1
  have hmap :
      (facetReflectionGroup (ringPolytope M (by omega))).map
        (conjOrthEquiv (ringHyperplaneEquiv M (by omega))).toMonoidHom =
      reflectionSubgroup (ringNormalSet (by omega) M) hS :=
    map_facetReflectionGroup_ringPolytope M (by omega) hS
  let h : OrthGroup (EuclideanVec (N - 1)) ≃ₜ OrthGroup (RelativeHyperplane M) :=
    conjOrthHomeomorph (ringHyperplaneEquiv M (by omega))
  have himg_eq :
      h '' (facetReflectionGroup (ringPolytope M (by omega)) :
        Set (OrthGroup (EuclideanVec (N - 1)))) =
      (reflectionSubgroup (ringNormalSet (by omega) M) hS :
        Set (OrthGroup (RelativeHyperplane M))) := by
    rw [← hmap]
    rfl
  have hdense_conj :
      Dense (facetReflectionGroup (ringPolytope M (by omega)) :
        Set (OrthGroup (EuclideanVec (N - 1)))) ↔
      Dense (reflectionSubgroup (ringNormalSet (by omega) M) hS :
        Set (OrthGroup (RelativeHyperplane M))) := by
    rw [← himg_eq, dense_iff_closure_eq, dense_iff_closure_eq, ← h.image_closure]
    constructor
    · intro hcl
      rw [hcl, Set.image_univ, h.surjective.range_eq]
    · intro hcl
      refine Set.eq_univ_of_forall fun x => ?_
      have hx : h x ∈ h '' closure (facetReflectionGroup (ringPolytope M (by omega)) :
          Set (OrthGroup (EuclideanVec (N - 1)))) := hcl.symm ▸ Set.mem_univ (h x)
      rcases hx with ⟨y, hy, hyx⟩
      exact h.injective hyx ▸ hy
  refine ⟨hprob, Φ_ring, hring_flow, ?_, ?_⟩
  · exact hwm_iff.trans (h13b.1.trans herg_iff.symm)
  · exact herg_iff.trans (h13b.2.trans (hdense_conj.trans h16_dense))

end RingHardPointGas

end PolyhedralBilliards

end
