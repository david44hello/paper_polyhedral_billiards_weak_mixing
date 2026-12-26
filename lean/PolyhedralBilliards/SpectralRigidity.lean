-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.Defs
public import PolyhedralBilliards.PestovCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Section 4: Spectral Rigidity — Single-Scale Bounds, Two-Radius Weak Limit `(B2)`, Capacity Transfer, and Proof of Theorem 1.2(a)

Formalizes all core analytic and functional-analytic arguments of Section 4 of:
*Weak Mixing Equals Ergodicity for Bounded Polyhedral Billiards in Every Dimension,
Classifying 1D Hard-Point Gases*

1. **Lemma 4.1 (`lem:orbit-avg`):** Orbit-cutoff time average `g_ε` on any measure-preserving flow
   with strongly continuous Koopman group: `L^∞` bound `‖g_ε‖_∞ ≤ H`, `L^2` approximation
   `‖g_ε - f‖_2 ≤ √C₃ H √(s + ε²)`, `L^2` strong derivative `(e^{-iλh} U_h g_ε - g_ε)/h → F_ε`,
   and `‖F_ε‖_2 ≤ (2H/s) ε`.
2. **Lemma 4.2 (`lem:single-scale`):** Uniform single-scale energy bounds in all dimensions
   `d = 2`, `d = 3` (via `PolyhedralBilliards.PestovCore.gamma3`, `delta3`, and `gamma3_young_absorption`),
   and `d ≥ 4`, plus the uniform mode gradient bound `‖∇_x (w_ε)_m‖² ≤ (2m + d + 2) M_s²`.
3. **Proposition 4.3 (`prop:B2`):** Hilbert-space weak sequential compactness (with zero
   separability assumption) + simultaneous diagonal extraction across countably many Hilbert
   spaces, passing `n → ∞` then `ℓ → ∞` in the unweighted two-radius identity to deduce `(B2)`.
4. **Lemma 4.4 (`lem:mode-transfer`):** Mode-by-mode logarithmic-capacity `H^{1,0}` transfer
   `ψ_η u → u` and `∇_x (ψ_η u) → ∇_x u` strongly in `L^2`.
5. **Theorem 1.2(a) Closure:** Complete closure for all dimensions `d = 2`, `d = 3` (including the
   explicit `O(1/J)` tail convergence `(2J+2) ∑_{k ≥ J+1} r_k → 0`), and `d ≥ 4`, plus the final
   `s ↓ 0` and truncation `f_N = f 1_{|f| ≤ N} → f` distributional limits.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate
open MeasureTheory Set Filter Metric PolyhedralBilliards.PestovCore

/-! ## Section 1: Lemma 4.1 — Orbit-Cutoff Time Average `g_ε` (`lem:orbit-avg`) -/

section Lemma41

variable {SM : Type*} [MeasurableSpace SM] {ν : Measure SM} [IsProbabilityMeasure ν]

/-- Indicator cutoff `f · 1_G` inside `Lp ℂ 2 ν`. -/
noncomputable def lpIndicator (f : Lp ℂ 2 ν) {G : Set SM} (hG : MeasurableSet G) : Lp ℂ 2 ν :=
  ((Lp.memLp f).indicator hG.nullMeasurableSet).toLp (G.indicator f)

omit [IsProbabilityMeasure ν] in
lemma lpIndicator_coeFn (f : Lp ℂ 2 ν) {G : Set SM} (hG : MeasurableSet G) :
    (lpIndicator f hG : SM → ℂ) =ᵐ[ν] G.indicator f :=
  MemLp.coeFn_toLp _

omit [IsProbabilityMeasure ν] in
lemma lpIndicator_ae_norm_le {f : Lp ℂ 2 ν} {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) {G : Set SM} (hG : MeasurableSet G) :
    ∀ᵐ z ∂ν, ‖(lpIndicator f hG) z‖ ≤ H := by
  filter_upwards [lpIndicator_coeFn f hG, hf] with z hz hfz
  rw [hz]
  by_cases h : z ∈ G
  · simpa [Set.indicator_of_mem h] using hfz
  · simpa [Set.indicator_of_notMem h] using hH

lemma lpIndicator_norm_le {f : Lp ℂ 2 ν} {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) {G : Set SM} (hG : MeasurableSet G) :
    ‖lpIndicator f hG‖ ≤ H := by
  have hbound : ∀ᵐ z ∂ν, ‖(lpIndicator f hG) z‖ ≤ H := lpIndicator_ae_norm_le hH hf hG
  have h_eLp : eLpNorm (lpIndicator f hG) 2 ν ≤ ν Set.univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal H :=
    eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hbound
  simp only [measure_univ, ENNReal.one_rpow, one_mul] at h_eLp
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hH h_eLp

lemma lpIndicator_sub_norm_le {f : Lp ℂ 2 ν} {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) {G : Set SM} (hG : MeasurableSet G) :
    ‖lpIndicator f hG - f‖ ≤ H * Real.sqrt (ν Gᶜ).toReal := by
  have hsub : (lpIndicator f hG - f : Lp ℂ 2 ν) =ᵐ[ν] fun z => - (Gᶜ.indicator f z) := by
    filter_upwards [Lp.coeFn_sub (lpIndicator f hG) f, lpIndicator_coeFn f hG] with z h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases h : z ∈ G
    · simp [Set.indicator_of_mem h, Set.indicator_of_notMem (show z ∉ Gᶜ by simpa using h)]
    · simp [Set.indicator_of_notMem h, Set.indicator_of_mem (show z ∈ Gᶜ by simpa using h)]
  have hsq_ae : ∀ᵐ z ∂ν, ‖(lpIndicator f hG - f : Lp ℂ 2 ν) z‖ ^ 2 ≤
      Gᶜ.indicator (fun _ => H ^ 2) z := by
    filter_upwards [hsub, hf] with z hz hfz
    rw [hz, norm_neg]
    by_cases h : z ∈ Gᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact pow_le_pow_left₀ (norm_nonneg _) hfz 2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  have hint_lhs : Integrable (fun z => ‖(lpIndicator f hG - f : Lp ℂ 2 ν) z‖ ^ 2) ν :=
    (Lp.memLp (lpIndicator f hG - f)).integrable_norm_pow (by norm_num)
  have hint_rhs : Integrable (Gᶜ.indicator (fun _ : SM => H ^ 2)) ν :=
    (integrable_const (H ^ 2)).indicator hG.compl
  have h_int_le : ∫ z, ‖(lpIndicator f hG - f : Lp ℂ 2 ν) z‖ ^ 2 ∂ν ≤
      H ^ 2 * (ν Gᶜ).toReal := by
    calc ∫ z, ‖(lpIndicator f hG - f : Lp ℂ 2 ν) z‖ ^ 2 ∂ν
        ≤ ∫ z, Gᶜ.indicator (fun _ : SM => H ^ 2) z ∂ν :=
          integral_mono_ae hint_lhs hint_rhs hsq_ae
      _ = (ν Gᶜ).toReal • (H ^ 2) := integral_indicator_const (H ^ 2) hG.compl
      _ = H ^ 2 * (ν Gᶜ).toReal := by simp [smul_eq_mul, mul_comm]
  have hnorm_sq : ‖lpIndicator f hG - f‖ ^ 2 =
      ∫ z, ‖(lpIndicator f hG - f : Lp ℂ 2 ν) z‖ ^ 2 ∂ν := by
    rw [← Complex.ofReal_inj]
    have h1 := L2.inner_def (𝕜 := ℂ) (lpIndicator f hG - f) (lpIndicator f hG - f)
    have h2 : ⟪lpIndicator f hG - f, lpIndicator f hG - f⟫_ℂ =
        ((‖lpIndicator f hG - f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [← h2, h1]
    have h3 : (fun z => ⟪(lpIndicator f hG - f : Lp ℂ 2 ν) z,
        (lpIndicator f hG - f : Lp ℂ 2 ν) z⟫_ℂ) =
        fun z => ((‖(lpIndicator f hG - f : Lp ℂ 2 ν) z‖ ^ 2 : ℝ) : ℂ) := by
      ext z; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [h3]
    exact Complex.ofRealCLM.integral_comp_comm hint_lhs
  have hsq : ‖lpIndicator f hG - f‖ ^ 2 ≤ (H * Real.sqrt (ν Gᶜ).toReal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, hnorm_sq]
    exact h_int_le
  have hrhs_nonneg : 0 ≤ H * Real.sqrt (ν Gᶜ).toReal :=
    mul_nonneg hH (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (lpIndicator f hG - f)]

/-- Helper for `L^∞` bounds via set integrals: if `‖∫ z in A, u z ∂ν‖ ≤ H * (ν A).toReal`
    for every measurable set `A`, then `‖u z‖ ≤ H` for `ν`-a.e. `z`. -/
lemma ae_norm_le_of_forall_setIntegral_norm_le {u : Lp ℂ 2 ν} {H : ℝ} (hH : 0 ≤ H)
    (hint : ∀ A : Set SM, MeasurableSet A → ‖∫ z in A, u z ∂ν‖ ≤ H * (ν A).toReal) :
    ∀ᵐ z ∂ν, ‖u z‖ ≤ H := by
  have h_ae_dir : ∀ (q : ℚ) (k : ℕ),
      ∀ᵐ z ∂ν, (Complex.exp (Complex.I * ((q : ℝ) : ℂ)) * u z).re ≤ H + (1 : ℝ) / ((k : ℝ) + 1) := by
    intro q k
    set c : ℂ := Complex.exp (Complex.I * ((q : ℝ) : ℂ))
    have hc_norm : ‖c‖ = 1 := by
      change ‖Complex.exp (Complex.I * ((q : ℝ) : ℂ))‖ = 1
      rw [mul_comm Complex.I ((q : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I]
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hu_meas : AEStronglyMeasurable u ν := Lp.aestronglyMeasurable u
    -- Replace `u` by a measurable representative `u₀` equal a.e. to `u`
    set u₀ : SM → ℂ := hu_meas.mk u
    have hu₀_meas : Measurable u₀ := hu_meas.stronglyMeasurable_mk.measurable
    have hu_eq : (u : SM → ℂ) =ᵐ[ν] u₀ := hu_meas.ae_eq_mk
    set A : Set SM := { z | H + ε < (c * u₀ z).re }
    have hA : MeasurableSet A := by
      have hm : Measurable (fun z => (c * u₀ z).re) :=
        Complex.continuous_re.measurable.comp (measurable_const.mul hu₀_meas)
      exact measurableSet_lt measurable_const hm
    have hu_int : Integrable u ν := (Lp.memLp u).integrable one_le_two
    have hcu_int : Integrable (fun z => (c * u z).re) (ν.restrict A) :=
      (Complex.reCLM.integrable_comp (hu_int.const_mul c)).restrict
    have hconst_int : Integrable (fun _ : SM => H + ε) (ν.restrict A) := integrable_const _
    have h_ae_A : ∀ᵐ z ∂(ν.restrict A), H + ε ≤ (c * u z).re := by
      filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hu_eq] with z hz hzeq
      rw [hzeq]
      exact le_of_lt hz
    have h_lower : (H + ε) * (ν A).toReal ≤ ∫ z in A, (c * u z).re ∂ν := by
      calc (H + ε) * (ν A).toReal
          = ∫ _ in A, (H + ε) ∂ν := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ z in A, (c * u z).re ∂ν :=
            integral_mono_ae hconst_int hcu_int h_ae_A
    have h_upper : ∫ z in A, (c * u z).re ∂ν ≤ H * (ν A).toReal := by
      have hcomm : ∫ z in A, (c * u z).re ∂ν = (c * ∫ z in A, u z ∂ν).re := by
        rw [← integral_const_mul]
        exact Complex.reCLM.integral_comp_comm ((hu_int.const_mul c).restrict (s := A))
      rw [hcomm]
      calc (c * ∫ z in A, u z ∂ν).re
          ≤ ‖c * ∫ z in A, u z ∂ν‖ := Complex.re_le_norm _
        _ = ‖c‖ * ‖∫ z in A, u z ∂ν‖ := norm_mul _ _
        _ = ‖∫ z in A, u z ∂ν‖ := by rw [hc_norm, one_mul]
        _ ≤ H * (ν A).toReal := hint A hA
    have hνA_zero : (ν A).toReal = 0 := by
      have hnonneg : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
      nlinarith
    have hνA : ν A = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (ν A)).mp hνA_zero with h0 | htop
      · exact h0
      · exact absurd htop (measure_ne_top ν A)
    have h_not_A : ∀ᵐ z ∂ν, z ∉ A := by
      rw [ae_iff]
      simpa using hνA
    filter_upwards [h_not_A, hu_eq] with z hz hzeq
    rw [hzeq]
    simp only [A, Set.mem_ofPred_eq, not_lt] at hz
    exact hz
  have h_all : ∀ᵐ z ∂ν, ∀ (q : ℚ) (k : ℕ),
      (Complex.exp (Complex.I * ((q : ℝ) : ℂ)) * u z).re ≤ H + (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    exact h_ae_dir q
  filter_upwards [h_all] with z hz
  -- First send `k → ∞` at fixed `q : ℚ`
  have hq_le : ∀ q : ℚ, (Complex.exp (Complex.I * ((q : ℝ) : ℂ)) * u z).re ≤ H := by
    intro q
    have htend : Tendsto (fun k : ℕ => H + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (H + 0)) := by
      apply tendsto_const_nhds.add
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall (hz q))
  -- By continuity of `θ ↦ (exp(i θ) * u z).re` and density of `ℚ ⊆ ℝ`, holds for all `θ : ℝ`
  have hθ_le : ∀ θ : ℝ, (Complex.exp (Complex.I * (θ : ℂ)) * u z).re ≤ H := by
    intro θ
    have hcont : Continuous (fun t : ℝ => (Complex.exp (Complex.I * (t : ℂ)) * u z).re) := by
      fun_prop
    have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
    have hclosed : IsClosed { t : ℝ | (Complex.exp (Complex.I * (t : ℂ)) * u z).re ≤ H } :=
      isClosed_le hcont continuous_const
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ { t : ℝ | (Complex.exp (Complex.I * (t : ℂ)) * u z).re ≤ H } := by
      rintro _ ⟨q, rfl⟩
      exact hq_le q
    have hcl := closure_minimal hsub hclosed
    rw [hdense.closure_eq] at hcl
    exact hcl (Set.mem_univ θ)
  -- Choose `θ = -Complex.arg (u z)` so `exp(i θ) * u z = ‖u z‖`
  by_cases huz : u z = 0
  · simpa [huz] using hH
  · have hspec := hθ_le (-(Complex.arg (u z)))
    have hpolar : Complex.exp (Complex.I * ((-(Complex.arg (u z)) : ℝ) : ℂ)) * u z =
        ((‖u z‖ : ℝ) : ℂ) := by
      conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I (u z)]
      have harg : Complex.exp (Complex.I * ((-(Complex.arg (u z)) : ℝ) : ℂ)) *
          Complex.exp ((Complex.arg (u z) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        push_cast
        have : Complex.I * -(Complex.arg (u z) : ℂ) + (Complex.arg (u z) : ℂ) * Complex.I = 0 := by
          ring
        rw [this, Complex.exp_zero]
      calc Complex.exp (Complex.I * ((-(Complex.arg (u z)) : ℝ) : ℂ)) *
            (((‖u z‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (u z) : ℂ) * Complex.I))
          = ((‖u z‖ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((-(Complex.arg (u z)) : ℝ) : ℂ)) *
               Complex.exp ((Complex.arg (u z) : ℂ) * Complex.I)) := by ring
        _ = ((‖u z‖ : ℝ) : ℂ) := by rw [harg, mul_one]
    rw [hpolar, Complex.ofReal_re] at hspec
    exact hspec

/-- Koopman group property `U_s (U_t f) = U_{s+t} f` on `Lp ℂ 2 ν`. -/
lemma koopmanOp_add (Φ : MeasurePreservingFlow SM ν) (s t : ℝ) (f : Lp ℂ 2 ν) :
    Φ.koopmanOp s (Φ.koopmanOp t f) = Φ.koopmanOp (s + t) f := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (Φ.koopmanOp t f) (Φ.measurePreserving s)
  have h2 := (Φ.measurePreserving s).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving t))
  have h3 := Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving (s + t))
  have h4 := Φ.flow_add t s
  have h5 : (fun x => Φ.flow (t + s) x) =ᵐ[ν] (fun x => Φ.flow t (Φ.flow s x)) := h4
  -- Note: `(U_s (U_t f)) x = (U_t f) (flow s x) = f (flow t (flow s x)) = f (flow (t + s) x)`
  filter_upwards [h1, h2, h3, h5] with x hx1 hx2 hx3 hx5
  change (Φ.koopmanIsometry s (Φ.koopmanIsometry t f)) x = (Φ.koopmanIsometry (s + t) f) x
  change (Lp.compMeasurePreserving (Φ.flow s) (Φ.measurePreserving s) (Φ.koopmanOp t f)) x =
    (Lp.compMeasurePreserving (Φ.flow (s + t)) (Φ.measurePreserving (s + t)) f) x
  rw [hx1, Function.comp_apply]
  change (Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t) f) (Φ.flow s x) =
    (Lp.compMeasurePreserving (Φ.flow (s + t)) (Φ.measurePreserving (s + t)) f) x
  rw [hx2, Function.comp_apply, hx3, Function.comp_apply]
  have hcomm : s + t = t + s := add_comm s t
  rw [hcomm, hx5]

lemma koopmanOp_zero (Φ : MeasurePreservingFlow SM ν) (f : Lp ℂ 2 ν) :
    Φ.koopmanOp 0 f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving 0)] with x hx
  change (Lp.compMeasurePreserving (Φ.flow 0) (Φ.measurePreserving 0) f) x = f x
  rw [hx, Function.comp_apply, Φ.flow_zero]

/-- Orbit-cutoff time average `g_ε` in `Lp ℂ 2 ν` (Lemma 4.1):
    `g_ε = (1 / T_ε) ∫_{0}^{T_ε} e^{i λ t} U_{-t} (f 1_{G_ε}) dt`, where `T_ε = s / ε`. -/
noncomputable def orbitAvg (Φ : MeasurePreservingFlow SM ν) (lam s ε : ℝ)
    (f : Lp ℂ 2 ν) {G : Set SM} (hG : MeasurableSet G) : Lp ℂ 2 ν :=
  (((s / ε)⁻¹ : ℝ) : ℂ) •
    ∫ t in (0 : ℝ)..(s / ε),
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) (lpIndicator f hG)

/-- Strong `L^2` generator defect `F_ε = (1 / T_ε) (f 1_{G_ε} - e^{i λ T_ε} U_{-T_ε} (f 1_{G_ε}))`. -/
noncomputable def orbitAvgDefect (Φ : MeasurePreservingFlow SM ν) (lam s ε : ℝ)
    (f : Lp ℂ 2 ν) {G : Set SM} (hG : MeasurableSet G) : Lp ℂ 2 ν :=
  (((s / ε)⁻¹ : ℝ) : ℂ) •
    (lpIndicator f hG -
      Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ)) •
        Φ.koopmanOp (-(s / ε)) (lpIndicator f hG))

lemma continuous_orbitAvg_integrand (Φ : MeasurePreservingFlow SM ν)
    (hSC : Φ.StronglyContinuousKoopman) (lam : ℝ) (u : Lp ℂ 2 ν) :
    Continuous (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) u) := by
  have h1 : Continuous (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by fun_prop
  exact h1.smul ((hSC u).comp continuous_neg)

/-- **Lemma 4.1(a):** Pointwise a.e. `L^∞` bound `‖g_ε‖_∞ ≤ H`. -/
theorem lemma_4_1_linf_bound (Φ : MeasurePreservingFlow SM ν)
    (hSC : Φ.StronglyContinuousKoopman) (lam s ε H : ℝ) (hs : 0 < s) (hε : 0 < ε) (hH : 0 ≤ H)
    (f : Lp ℂ 2 ν) (hf_bound : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) {G : Set SM} (hG : MeasurableSet G) :
    ∀ᵐ z ∂ν, ‖(orbitAvg Φ lam s ε f hG) z‖ ≤ H := by
  have hT : 0 < s / ε := div_pos hs hε
  set T : ℝ := s / ε
  set fG : Lp ℂ 2 ν := lpIndicator f hG
  have hfG_ae : ∀ᵐ z ∂ν, ‖fG z‖ ≤ H := lpIndicator_ae_norm_le hH hf_bound hG
  set φ : ℝ → Lp ℂ 2 ν := fun t =>
    Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) fG
  have hφ_cont : Continuous φ := continuous_orbitAvg_integrand Φ hSC lam fG
  have hφ_int : IntervalIntegrable φ volume 0 T := hφ_cont.intervalIntegrable 0 T
  apply ae_norm_le_of_forall_setIntegral_norm_le hH
  intro A hA
  have hμA : ν A ≠ ∞ := measure_ne_top ν A
  set indA : Lp ℂ 2 ν := indicatorConstLp 2 hA hμA (1 : ℂ)
  set L : Lp ℂ 2 ν →L[ℂ] ℂ := innerSL ℂ indA
  have hL_apply : ∀ u : Lp ℂ 2 ν, L u = ∫ z in A, u z ∂ν := fun u =>
    L2.inner_indicatorConstLp_one hA hμA u
  rw [← hL_apply (orbitAvg Φ lam s ε f hG)]
  have horb : orbitAvg Φ lam s ε f hG = (((T⁻¹ : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T, φ t) := rfl
  rw [horb, map_smul, ← L.intervalIntegral_comp_comm hφ_int]
  have h_ptwise : ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖L (φ t)‖ ≤ H * (ν A).toReal := by
    intro t _
    rw [hL_apply (φ t)]
    dsimp only [φ]
    have hsmul_ae : (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) fG :
        Lp ℂ 2 ν) =ᵐ[ν]
        fun z => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * fG (Φ.flow (-t) z) := by
      filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
          (Φ.koopmanOp (-t) fG),
        Lp.coeFn_compMeasurePreserving fG (Φ.measurePreserving (-t))] with z h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      change Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
          (Lp.compMeasurePreserving (Φ.flow (-t)) (Φ.measurePreserving (-t)) fG) z = _
      rw [h2, Function.comp_apply]
    have hnorm_ae : ∀ᵐ z ∂(ν.restrict A), ‖(φ t) z‖ ≤ H := by
      filter_upwards [ae_restrict_of_ae hsmul_ae,
        ae_restrict_of_ae ((Φ.measurePreserving (-t)).quasiMeasurePreserving.ae hfG_ae)]
        with z h1 h2
      dsimp only [φ]
      rw [h1, norm_mul]
      have hexp : ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
        have : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
      exact h2
    calc ‖∫ z in A, (φ t) z ∂ν‖
        ≤ ∫ z in A, ‖(φ t) z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in A, H ∂ν :=
          integral_mono_ae ((Lp.memLp (φ t)).integrable one_le_two).norm.restrict
            (integrable_const H) hnorm_ae
      _ = H * (ν A).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const h_ptwise
  rw [sub_zero, abs_of_pos hT] at hint_norm
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, L (φ t)‖
      ≤ T⁻¹ * (H * (ν A).toReal * T) := mul_le_mul_of_nonneg_left hint_norm (inv_pos.mpr hT).le
    _ = H * (ν A).toReal := by field_simp [hT.ne']

/-- **Lemma 4.1(b):** `L^2` approximation `‖g_ε - f‖_2 ≤ √C₃ * H * √(s + ε²)`. -/
theorem lemma_4_1_l2_approx (Φ : MeasurePreservingFlow SM ν)
    (hSC : Φ.StronglyContinuousKoopman) (lam s ε H C₃ : ℝ)
    (hs : 0 < s) (hε : 0 < ε) (hH : 0 ≤ H) (hC₃ : 0 ≤ C₃)
    (f : Lp ℂ 2 ν) (hf_bound : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) (hf_eig : f ∈ Φ.eigenspace lam)
    {G : Set SM} (hG : MeasurableSet G)
    (hG_meas : (ν Gᶜ).toReal ≤ C₃ * (s + ε ^ 2)) :
    ‖orbitAvg Φ lam s ε f hG - f‖ ≤ Real.sqrt C₃ * H * Real.sqrt (s + ε ^ 2) := by
  have hT : 0 < s / ε := div_pos hs hε
  set T : ℝ := s / ε
  set fG : Lp ℂ 2 ν := lpIndicator f hG
  have hf_const : ∀ t : ℝ,
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) f = f := by
    intro t
    rw [hf_eig (-t), smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * (lam : ℂ) * (t : ℂ) + Complex.I * (lam : ℂ) * ((-t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  have hf_int_eq : f = (((T⁻¹ : ℝ) : ℂ) • ∫ _ in (0 : ℝ)..T, f) := by
    rw [intervalIntegral.integral_const, sub_zero]
    have hsm : (T : ℝ) • f = (T : ℂ) • f := (IsScalarTower.algebraMap_smul ℂ T f).symm
    rw [hsm, smul_smul]
    have : ((T⁻¹ : ℝ) : ℂ) * (T : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne', Complex.ofReal_one]
    rw [this, one_smul]
  have hφ_int : IntervalIntegrable
      (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) fG)
      volume 0 T :=
    (continuous_orbitAvg_integrand Φ hSC lam fG).intervalIntegrable 0 T
  have hdiff_eq : orbitAvg Φ lam s ε f hG - f =
      (((T⁻¹ : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) (fG - f)) := by
    dsimp only [orbitAvg]
    conv_lhs => rhs; rw [hf_int_eq]
    rw [← smul_sub, ← intervalIntegral.integral_sub hφ_int intervalIntegrable_const]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [map_sub, smul_sub, hf_const t]
  rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) (fG - f)‖ ≤
        ‖fG - f‖ := by
    intro t _
    rw [norm_smul]
    have hexp : ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
      have : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    exact ((Φ.koopmanIsometry (-t)).norm_map (fG - f)).le
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hT] at hint_norm
  have h1 : T⁻¹ * ‖∫ t in (0 : ℝ)..T,
      Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) (fG - f)‖ ≤
      ‖fG - f‖ := by
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T,
          Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) (fG - f)‖
        ≤ T⁻¹ * (‖fG - f‖ * T) := mul_le_mul_of_nonneg_left hint_norm (inv_pos.mpr hT).le
      _ = ‖fG - f‖ := by field_simp [hT.ne']
  have h2 := lpIndicator_sub_norm_le hH hf_bound hG
  have h3 : Real.sqrt (ν Gᶜ).toReal ≤ Real.sqrt (C₃ * (s + ε ^ 2)) :=
    Real.sqrt_le_sqrt hG_meas
  have h4 : Real.sqrt (C₃ * (s + ε ^ 2)) = Real.sqrt C₃ * Real.sqrt (s + ε ^ 2) :=
    Real.sqrt_mul hC₃ (s + ε ^ 2)
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T,
        Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) (fG - f)‖
      ≤ ‖fG - f‖ := h1
    _ ≤ H * Real.sqrt (ν Gᶜ).toReal := h2
    _ ≤ H * (Real.sqrt C₃ * Real.sqrt (s + ε ^ 2)) := by
        rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hH
    _ = Real.sqrt C₃ * H * Real.sqrt (s + ε ^ 2) := by ring

/-- **Lemma 4.1(c):** The `L^2` difference quotient `(e^{-iλh} U_h g_ε - g_ε) / h` converges in `L^2`
    as `h → 0` to `F_ε = (1 / T_ε)(f 1_{G_ε} - e^{i λ T_ε} U_{-T_ε}(f 1_{G_ε}))`. -/
theorem lemma_4_1_diff_quot_tendsto (Φ : MeasurePreservingFlow SM ν)
    (hSC : Φ.StronglyContinuousKoopman) (lam s ε : ℝ) (_hs : 0 < s) (_hε : 0 < ε)
    (f : Lp ℂ 2 ν) {G : Set SM} (hG : MeasurableSet G) :
    Tendsto
      (fun h : ℝ =>
        ((h⁻¹ : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) •
              Φ.koopmanOp h (orbitAvg Φ lam s ε f hG) -
            orbitAvg Φ lam s ε f hG))
      (𝓝[≠] 0)
      (𝓝 (orbitAvgDefect Φ lam s ε f hG)) := by
  set T : ℝ := s / ε
  set fG : Lp ℂ 2 ν := lpIndicator f hG
  set φ : ℝ → Lp ℂ 2 ν := fun t =>
    Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • Φ.koopmanOp (-t) fG
  have hφ_cont : Continuous φ := continuous_orbitAvg_integrand Φ hSC lam fG
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b :=
    fun a b => hφ_cont.intervalIntegrable a b
  -- Step 1: exact identity for `e^{-iλh} U_h g_ε - g_ε`
  have hshift : ∀ h : ℝ,
      Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) •
          Φ.koopmanOp h (orbitAvg Φ lam s ε f hG) -
        orbitAvg Φ lam s ε f hG =
      (((T⁻¹ : ℝ) : ℂ) •
        ((∫ u in (-h)..(0 : ℝ), φ u) - (∫ u in (T - h)..T, φ u))) := by
    intro h
    have horb : orbitAvg Φ lam s ε f hG = (((T⁻¹ : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T, φ t) := rfl
    set Lh : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
      Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) • Φ.koopmanOp h
    have hLh_eq : ∀ u : Lp ℂ 2 ν,
        Lh u = Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) • Φ.koopmanOp h u := fun _ => rfl
    rw [horb, ← hLh_eq, map_smul, ← Lh.intervalIntegral_comp_comm (hφ_int 0 T), ← smul_sub]
    congr 1
    have hLh_φ : ∀ t : ℝ, Lh (φ t) = φ (t - h) := by
      intro t
      rw [hLh_eq (φ t)]
      dsimp only [φ]
      rw [map_smul, smul_smul, ← Complex.exp_add, koopmanOp_add Φ h (-t)]
      have hexp_eq : -(Complex.I * (lam : ℂ) * (h : ℂ)) + Complex.I * (lam : ℂ) * (t : ℂ) =
          Complex.I * (lam : ℂ) * ((t - h : ℝ) : ℂ) := by
        push_cast; ring
      have harg_eq : h + -t = -(t - h) := by ring
      rw [hexp_eq, harg_eq]
    have hint1 : (∫ t in (0 : ℝ)..T, Lh (φ t)) = ∫ u in (-h)..(T - h), φ u := by
      have hcongr : (∫ t in (0 : ℝ)..T, Lh (φ t)) = ∫ t in (0 : ℝ)..T, φ (t - h) := by
        apply intervalIntegral.integral_congr
        intro t _; exact hLh_φ t
      rw [hcongr, intervalIntegral.integral_comp_sub_right (f := φ) h, zero_sub]
    rw [hint1]
    -- Use interval additivity:
    -- `∫_{-h}^{T-h} + ∫_{T-h}^{T} = ∫_{-h}^{T} = ∫_{-h}^{0} + ∫_{0}^{T}`
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hφ_int (-h) (T - h))
      (hφ_int (T - h) T)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hφ_int (-h) 0) (hφ_int 0 T)
    have hcomb : (∫ u in (-h)..(T - h), φ u) + (∫ u in (T - h)..T, φ u) =
        (∫ u in (-h)..(0 : ℝ), φ u) + (∫ u in (0 : ℝ)..T, φ u) :=
      hadd1.trans hadd2.symm
    exact sub_eq_sub_iff_add_eq_add.mpr hcomb
  -- Step 2: FTC at `0` and `T` via `integral_hasDerivAt_right`
  have hderiv0 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, φ u) (φ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hφ_int 0 0)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hφ_cont.continuousAt
  have hderivT : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, φ u) (φ T) T :=
    intervalIntegral.integral_hasDerivAt_right (hφ_int 0 T)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 T)) hφ_cont.continuousAt
  have hneg_map : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Tendsto (fun h : ℝ => -h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ)).tendsto
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using neg_ne_zero.mpr hh
  have htend0 : Tendsto (fun h : ℝ => h⁻¹ • ∫ u in (-h)..(0 : ℝ), φ u) (𝓝[≠] 0) (𝓝 (φ 0)) := by
    have h1 := hderiv0.tendsto_slope_zero
    have h2 := h1.comp hneg_map
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [Function.comp_apply, zero_add, intervalIntegral.integral_same, sub_zero,
      intervalIntegral.integral_symm (0 : ℝ) (-h), inv_neg, neg_smul, smul_neg]
  have htendT : Tendsto (fun h : ℝ => h⁻¹ • ∫ u in (T - h)..T, φ u) (𝓝[≠] 0) (𝓝 (φ T)) := by
    have h1 := hderivT.tendsto_slope_zero
    have h2 := h1.comp hneg_map
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [Function.comp_apply, inv_neg, neg_smul]
    have hsplit : (∫ u in (0 : ℝ)..(T + -h), φ u) - (∫ u in (0 : ℝ)..T, φ u) =
        -(∫ u in (T - h)..T, φ u) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 (T - h))
        (hφ_int (T - h) T)
      have hsub_eq : T + -h = T - h := (sub_eq_add_neg T h).symm
      rw [hsub_eq, ← hadd]
      abel
    rw [hsplit, smul_neg, neg_neg]
  have htend_diff :
      Tendsto (fun h : ℝ => (((T⁻¹ : ℝ) : ℂ) •
          (h⁻¹ • (∫ u in (-h)..(0 : ℝ), φ u) - h⁻¹ • (∫ u in (T - h)..T, φ u))))
        (𝓝[≠] 0) (𝓝 ((((T⁻¹ : ℝ) : ℂ) • (φ 0 - φ T)))) :=
    (htend0.sub htendT).const_smul (((T⁻¹ : ℝ) : ℂ))
  have htarget_eq : (((T⁻¹ : ℝ) : ℂ) • (φ 0 - φ T)) = orbitAvgDefect Φ lam s ε f hG := by
    dsimp only [φ, orbitAvgDefect]
    have hφ0 : Complex.exp (Complex.I * (lam : ℂ) * ((0 : ℝ) : ℂ)) • Φ.koopmanOp (-0) fG = fG := by
      simp [koopmanOp_zero]
    rw [hφ0]
  rw [htarget_eq] at htend_diff
  refine htend_diff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [hshift h]
  have hsm : ∀ v : Lp ℂ 2 ν, (h⁻¹ : ℝ) • v = ((h⁻¹ : ℝ) : ℂ) • v :=
    fun v => (IsScalarTower.algebraMap_smul ℂ (h⁻¹ : ℝ) v).symm
  simp only [smul_sub, hsm, smul_comm ((h⁻¹ : ℝ) : ℂ) ((T⁻¹ : ℝ) : ℂ)]

/-- **Lemma 4.1(d):** `L^2` defect bound `‖F_ε‖_2 ≤ (2 * H / s) * ε`. -/
theorem lemma_4_1_defect_norm (Φ : MeasurePreservingFlow SM ν) (lam s ε H : ℝ)
    (hs : 0 < s) (hε : 0 < ε) (hH : 0 ≤ H)
    (f : Lp ℂ 2 ν) (hf_bound : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) {G : Set SM} (hG : MeasurableSet G) :
    ‖orbitAvgDefect Φ lam s ε f hG‖ ≤ (2 * H / s) * ε := by
  have hT : 0 < s / ε := div_pos hs hε
  set fG : Lp ℂ 2 ν := lpIndicator f hG
  have hfG_norm : ‖fG‖ ≤ H := lpIndicator_norm_le hH hf_bound hG
  dsimp only [orbitAvgDefect]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hterm2 : ‖Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ)) •
      Φ.koopmanOp (-(s / ε)) fG‖ = ‖fG‖ := by
    rw [norm_smul]
    have hexp : ‖Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ))‖ = 1 := by
      have : Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ) = ((lam * (s / ε) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    exact (Φ.koopmanIsometry (-(s / ε))).norm_map fG
  have hsub_le : ‖fG - Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ)) •
      Φ.koopmanOp (-(s / ε)) fG‖ ≤ 2 * H := by
    calc ‖fG - Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ)) •
            Φ.koopmanOp (-(s / ε)) fG‖
        ≤ ‖fG‖ + ‖Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ)) •
            Φ.koopmanOp (-(s / ε)) fG‖ := norm_sub_le _ _
      _ = 2 * ‖fG‖ := by rw [hterm2]; ring
      _ ≤ 2 * H := by linarith
  calc (s / ε)⁻¹ * ‖fG - Complex.exp (Complex.I * (lam : ℂ) * ((s / ε : ℝ) : ℂ)) •
          Φ.koopmanOp (-(s / ε)) fG‖
      ≤ (s / ε)⁻¹ * (2 * H) := mul_le_mul_of_nonneg_left hsub_le (inv_pos.mpr hT).le
    _ = (2 * H / s) * ε := by field_simp [hs.ne', hε.ne']

/-- **Lemma 4.1 (`lem:orbit-avg`, bundled):** Complete orbit-cutoff time average bounds and
    strong `L^2` differentiability along the Koopman flow. -/
theorem lemma_4_1_orbit_avg (Φ : MeasurePreservingFlow SM ν)
    (hSC : Φ.StronglyContinuousKoopman) (lam s ε H C₃ : ℝ)
    (hs : 0 < s) (hε : 0 < ε) (hH : 0 ≤ H) (hC₃ : 0 ≤ C₃)
    (f : Lp ℂ 2 ν) (hf_bound : ∀ᵐ z ∂ν, ‖f z‖ ≤ H) (hf_eig : f ∈ Φ.eigenspace lam)
    {G : Set SM} (hG : MeasurableSet G)
    (hG_meas : (ν Gᶜ).toReal ≤ C₃ * (s + ε ^ 2)) :
    (∀ᵐ z ∂ν, ‖(orbitAvg Φ lam s ε f hG) z‖ ≤ H) ∧
    ‖orbitAvg Φ lam s ε f hG - f‖ ≤ Real.sqrt C₃ * H * Real.sqrt (s + ε ^ 2) ∧
    Tendsto
      (fun h : ℝ =>
        ((h⁻¹ : ℝ) : ℂ) •
          (Complex.exp (-(Complex.I * (lam : ℂ) * (h : ℂ))) •
              Φ.koopmanOp h (orbitAvg Φ lam s ε f hG) -
            orbitAvg Φ lam s ε f hG))
      (𝓝[≠] 0)
      (𝓝 (orbitAvgDefect Φ lam s ε f hG)) ∧
    ‖orbitAvgDefect Φ lam s ε f hG‖ ≤ (2 * H / s) * ε :=
  ⟨lemma_4_1_linf_bound Φ hSC lam s ε H hs hε hH f hf_bound hG,
   lemma_4_1_l2_approx Φ hSC lam s ε H C₃ hs hε hH hC₃ f hf_bound hf_eig hG hG_meas,
   lemma_4_1_diff_quot_tendsto Φ hSC lam s ε hs hε f hG,
   lemma_4_1_defect_norm Φ lam s ε H hs hε hH f hf_bound hG⟩

end Lemma41

/-! ## Section 2: Lemma 4.2 — Single-Scale Uniform Bounds (`lem:single-scale`) -/

section Lemma42

/-- **Lemma 4.2 (Cases `d = 2` and `d ≥ 4`):** With constant weight `γ ≡ 1`, Young's inequality
    `|C_m| ≤ a_m + λ² H²` yields `Q_m^{(pos)} ≤ K₀ + λ² H²`, `a_m ≤ K₀ + λ² H²`, and
    `a_m + Q_m^{(pos)} ≤ 2 K₀ + 2 λ² H²`. -/
theorem lemma_4_2_d2_and_d_ge_4 (lam H K₀ a_m Q_pos C_m rhs : ℝ)
    (_ha_nonneg : 0 ≤ a_m) (ha_le_Q : a_m ≤ Q_pos)
    (hB1 : 2 * Q_pos + C_m = rhs)
    (hrhs : |rhs| ≤ K₀)
    (hCm : |C_m| ≤ a_m + lam ^ 2 * H ^ 2) :
    Q_pos ≤ K₀ + lam ^ 2 * H ^ 2 ∧
    a_m ≤ K₀ + lam ^ 2 * H ^ 2 ∧
    a_m + Q_pos ≤ 2 * K₀ + 2 * lam ^ 2 * H ^ 2 := by
  have hrhs_le : rhs ≤ K₀ := (le_abs_self rhs).trans hrhs
  have hnegC : -C_m ≤ a_m + lam ^ 2 * H ^ 2 := (neg_le_abs C_m).trans hCm
  have hQ : Q_pos ≤ K₀ + lam ^ 2 * H ^ 2 := by linarith
  have ha : a_m ≤ K₀ + lam ^ 2 * H ^ 2 := ha_le_Q.trans hQ
  exact ⟨hQ, ha, by linarith⟩

/-- Young's inequality helper `|C_m| ≤ a_m + λ² H²` from `|C_m| ≤ 2 |λ| √a_m ‖w_{m+1}‖`. -/
lemma abs_C_le_young (lam H w_norm x_norm C_m : ℝ)
    (hw_nonneg : 0 ≤ w_norm) (hw_le : w_norm ≤ H)
    (hC : |C_m| ≤ 2 * |lam| * x_norm * w_norm) :
    |C_m| ≤ x_norm ^ 2 + lam ^ 2 * H ^ 2 := by
  have hsq : 0 ≤ (x_norm - |lam| * w_norm) ^ 2 := sq_nonneg _
  have hw2 : w_norm ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hw_nonneg hw_le 2
  have hlam : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  have hyoung : 2 * |lam| * x_norm * w_norm ≤ x_norm ^ 2 + lam ^ 2 * w_norm ^ 2 := by
    nlinarith [hsq, hlam]
  have hmul : lam ^ 2 * w_norm ^ 2 ≤ lam ^ 2 * H ^ 2 :=
    mul_le_mul_of_nonneg_left hw2 (sq_nonneg lam)
  linarith

/-- **Lemma 4.2 (Case `d = 3`):** Using the closed-form weight `γ_k = 2 - 1/(k+1)` from
    `PolyhedralBilliards.PestovCore.gamma3`, the identity `γ_j a_j - γ_{j-2} b_j = δ_j a_j + γ_{j-2} q_j`,
    `delta3_gt_inv_sq`, and `gamma3_young_absorption`, summing over `j ≥ m` gives the exact
    uniform bounds `Q_m^{(pos)} ≤ K₀ + λ² H²`, `a_m ≤ K₀ + λ² H²`, and
    `a_m + Q_m^{(pos)} ≤ 2 K₀ + 2 λ² H²`. -/
theorem lemma_4_2_d3 (lam H K₀ rhs : ℝ) (m : ℕ)
    (a b q w_sq C : ℕ → ℝ)
    (hK₀ : 0 ≤ K₀)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hq_nonneg : ∀ j ≥ 2, 0 ≤ q j)
    (hw_nonneg : ∀ j, 0 ≤ w_sq j)
    (hP3 : ∀ j ≥ 2, (1 + r3 j) * a j - b j = q j)
    (hC_bound : ∀ j, |C j| ≤ 2 * |lam| * Real.sqrt (a j) * Real.sqrt (w_sq (j + 1)))
    (hw_sum : Summable w_sq) (hw_total : ∑' j, w_sq j ≤ H ^ 2)
    (hsum_delta_a : Summable (fun k => delta3 (k + m + 2) * a (k + m + 2)))
    (hsum_gq : Summable (fun k => gamma3 (k + m) * q (k + m + 2)))
    (hsum_q : Summable (fun k => q (k + m + 2)))
    (hsum_stepC : Summable (fun k => (gamma3 (k + m + 1) - gamma3 (k + m)) * C (k + m + 1)))
    (hB1 :
      2 * (gamma3 m * a m + gamma3 (m + 1) * a (m + 1) +
            ∑' k, (gamma3 (k + m + 2) * a (k + m + 2) - gamma3 (k + m) * b (k + m + 2))) +
        gamma3 m * C m +
        ∑' k, (gamma3 (k + m + 1) - gamma3 (k + m)) * C (k + m + 1) = rhs)
    (hrhs : |rhs| ≤ K₀) :
    let Q_pos := a m + a (m + 1) + ∑' k, q (k + m + 2)
    Q_pos ≤ K₀ + lam ^ 2 * H ^ 2 ∧
    a m ≤ K₀ + lam ^ 2 * H ^ 2 ∧
    a m + Q_pos ≤ 2 * K₀ + 2 * lam ^ 2 * H ^ 2 := by
  intro Q_pos
  have hgm := gamma3_bounds m
  have hgm1 := gamma3_bounds (m + 1)
  have hgm_pos : 0 < gamma3 m := by linarith
  -- Rewrite each spatial tail term using `δ_j = γ_j - γ_{j-2}(1 + r_j)` and `(P3-d3)`
  have htail_eq : ∀ k : ℕ,
      gamma3 (k + m + 2) * a (k + m + 2) - gamma3 (k + m) * b (k + m + 2) =
      delta3 (k + m + 2) * a (k + m + 2) + gamma3 (k + m) * q (k + m + 2) := by
    intro k
    have hsub : (k + m + 2) - 2 = k + m := by omega
    have hP := hP3 (k + m + 2) (by omega)
    unfold delta3
    rw [hsub, ← hP]
    ring
  have hsum_spatial :
      ∑' k, (gamma3 (k + m + 2) * a (k + m + 2) - gamma3 (k + m) * b (k + m + 2)) =
      (∑' k, delta3 (k + m + 2) * a (k + m + 2)) + ∑' k, gamma3 (k + m) * q (k + m + 2) := by
    simp_rw [htail_eq]
    exact hsum_delta_a.tsum_add hsum_gq
  -- Split the `C` sum at `k = 0` (`j = m + 1`) and `k ≥ 1` (`j ≥ m + 2`)
  have hC_split :
      ∑' k, (gamma3 (k + m + 1) - gamma3 (k + m)) * C (k + m + 1) =
      (gamma3 (m + 1) - gamma3 m) * C (m + 1) +
        ∑' k, (gamma3 (k + m + 2) - gamma3 (k + m + 1)) * C (k + m + 2) := by
    have h := hsum_stepC.tsum_eq_zero_add
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hstep_pos : ∀ j ≥ 1, 0 < gamma3 j - gamma3 (j - 1) := by
    intro j hj
    rw [gamma3_step j hj]
    have hjR : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
    positivity
  -- Bound `-γ_m C_m`
  have hCm_abs : -(gamma3 m * C m) ≤ gamma3 m * a m + gamma3 m * (lam ^ 2 * w_sq (m + 1)) := by
    have h1 : |C m| ≤ a m + lam ^ 2 * w_sq (m + 1) := by
      have hsq : 0 ≤ (Real.sqrt (a m) - |lam| * Real.sqrt (w_sq (m + 1))) ^ 2 := sq_nonneg _
      have ha_sq : Real.sqrt (a m) ^ 2 = a m := Real.sq_sqrt (ha_nonneg m)
      have hw_sq' : Real.sqrt (w_sq (m + 1)) ^ 2 = w_sq (m + 1) := Real.sq_sqrt (hw_nonneg (m + 1))
      have hlam : |lam| ^ 2 = lam ^ 2 := sq_abs lam
      have hy : 2 * |lam| * Real.sqrt (a m) * Real.sqrt (w_sq (m + 1)) ≤
          a m + lam ^ 2 * w_sq (m + 1) := by
        nlinarith [hsq, ha_sq, hw_sq', hlam]
      exact (hC_bound m).trans hy
    have h2 : -C m ≤ a m + lam ^ 2 * w_sq (m + 1) := (neg_le_abs (C m)).trans h1
    nlinarith [hgm_pos]
  -- Bound `-(γ_{m+1} - γ_m) C_{m+1}`
  have hstep_m1 : 0 < gamma3 (m + 1) - gamma3 m := by
    simpa using hstep_pos (m + 1) (by omega)
  have hCm1_abs : -((gamma3 (m + 1) - gamma3 m) * C (m + 1)) ≤
      (gamma3 (m + 1) - gamma3 m) * a (m + 1) +
        (gamma3 (m + 1) - gamma3 m) * (lam ^ 2 * w_sq (m + 2)) := by
    have h1 : |C (m + 1)| ≤ a (m + 1) + lam ^ 2 * w_sq (m + 2) := by
      have hsq : 0 ≤ (Real.sqrt (a (m + 1)) - |lam| * Real.sqrt (w_sq (m + 2))) ^ 2 := sq_nonneg _
      have ha_sq : Real.sqrt (a (m + 1)) ^ 2 = a (m + 1) := Real.sq_sqrt (ha_nonneg (m + 1))
      have hw_sq' : Real.sqrt (w_sq (m + 2)) ^ 2 = w_sq (m + 2) := Real.sq_sqrt (hw_nonneg (m + 2))
      have hlam : |lam| ^ 2 = lam ^ 2 := sq_abs lam
      have hy : 2 * |lam| * Real.sqrt (a (m + 1)) * Real.sqrt (w_sq (m + 2)) ≤
          a (m + 1) + lam ^ 2 * w_sq (m + 2) := by
        nlinarith [hsq, ha_sq, hw_sq', hlam]
      exact (hC_bound (m + 1)).trans hy
    have h2 : -C (m + 1) ≤ a (m + 1) + lam ^ 2 * w_sq (m + 2) := (neg_le_abs (C (m + 1))).trans h1
    nlinarith [hstep_m1]
  -- Bound each tail `-(γ_j - γ_{j-1}) C_j` for `j = k + m + 2 ≥ 2` via `gamma3_young_absorption`
  have hCtail_term : ∀ k : ℕ,
      -((gamma3 (k + m + 2) - gamma3 (k + m + 1)) * C (k + m + 2)) ≤
        delta3 (k + m + 2) * a (k + m + 2) + lam ^ 2 * w_sq (k + m + 3) := by
    intro k
    have hst : 0 < gamma3 (k + m + 2) - gamma3 (k + m + 1) := by
      simpa using hstep_pos (k + m + 2) (by omega)
    have hsub1 : (k + m + 2) - 1 = k + m + 1 := by omega
    have hy := gamma3_young_absorption (k + m + 2) (by omega) lam
      (Real.sqrt (a (k + m + 2))) (Real.sqrt (w_sq (k + m + 3)))
    rw [hsub1, Real.sq_sqrt (ha_nonneg (k + m + 2)), Real.sq_sqrt (hw_nonneg (k + m + 3))] at hy
    have hneg : -C (k + m + 2) ≤
        2 * |lam| * Real.sqrt (a (k + m + 2)) * Real.sqrt (w_sq (k + m + 3)) :=
      (neg_le_abs _).trans (hC_bound (k + m + 2))
    have hmul : (gamma3 (k + m + 2) - gamma3 (k + m + 1)) * (-C (k + m + 2)) ≤
        (gamma3 (k + m + 2) - gamma3 (k + m + 1)) *
          (2 * |lam| * Real.sqrt (a (k + m + 2)) * Real.sqrt (w_sq (k + m + 3))) :=
      mul_le_mul_of_nonneg_left hneg hst.le
    linarith
  have hsum_w_tail : Summable (fun k => lam ^ 2 * w_sq (k + m + 3)) :=
    ((summable_nat_add_iff (m + 3)).mpr hw_sum).mul_left (lam ^ 2)
  have hsum_C_tail_neg :
      Summable (fun k => -((gamma3 (k + m + 2) - gamma3 (k + m + 1)) * C (k + m + 2))) := by
    have h := (summable_nat_add_iff 1).mpr hsum_stepC
    have h' : Summable (fun k => (gamma3 (k + m + 2) - gamma3 (k + m + 1)) * C (k + m + 2)) := by
      refine h.congr (fun k => ?_)
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    exact h'.neg
  have hCtail_sum_le :
      -(∑' k, (gamma3 (k + m + 2) - gamma3 (k + m + 1)) * C (k + m + 2)) ≤
        (∑' k, delta3 (k + m + 2) * a (k + m + 2)) + ∑' k, lam ^ 2 * w_sq (k + m + 3) := by
    rw [← tsum_neg, ← hsum_delta_a.tsum_add hsum_w_tail]
    exact hsum_C_tail_neg.tsum_le_tsum hCtail_term (hsum_delta_a.add hsum_w_tail)
  -- Assemble the absorbed energy inequality
  have hrhs_le : rhs ≤ K₀ := (le_abs_self rhs).trans hrhs
  have h_delta_a_nonneg : 0 ≤ ∑' k, delta3 (k + m + 2) * a (k + m + 2) := by
    apply tsum_nonneg
    intro k
    have hd : 0 < delta3 (k + m + 2) := by
      have h1 := delta3_gt_inv_sq (k + m + 2) (by omega)
      have h2 : (0 : ℝ) < 1 / ((k + m + 2 : ℕ) : ℝ) ^ 2 := by positivity
      linarith
    exact mul_nonneg hd.le (ha_nonneg _)
  have h_energy :
      gamma3 m * a m + (gamma3 (m + 1) + gamma3 m) * a (m + 1) +
        2 * ∑' k, gamma3 (k + m) * q (k + m + 2) ≤
      K₀ + gamma3 m * (lam ^ 2 * w_sq (m + 1)) +
        (gamma3 (m + 1) - gamma3 m) * (lam ^ 2 * w_sq (m + 2)) +
        ∑' k, lam ^ 2 * w_sq (k + m + 3) := by
    rw [hsum_spatial, hC_split] at hB1
    linarith
  -- Compare LHS ≥ γ_m * Q_pos (since 1 ≤ γ_k < 2 gives γ_m + γ_{m+1} ≥ 2 γ_m? Wait: γ_{m+1} ≥ γ_m
  -- so γ_{m+1} + γ_m ≥ 2 γ_m ≥ γ_m, and 2 γ_{k+m} ≥ 2 > γ_m!)
  have h_lhs_lower : gamma3 m * Q_pos ≤
      gamma3 m * a m + (gamma3 (m + 1) + gamma3 m) * a (m + 1) +
        2 * ∑' k, gamma3 (k + m) * q (k + m + 2) := by
    have hq_le : gamma3 m * ∑' k, q (k + m + 2) ≤ 2 * ∑' k, gamma3 (k + m) * q (k + m + 2) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine (hsum_q.mul_left (gamma3 m)).tsum_le_tsum ?_ (hsum_gq.mul_left 2)
      intro k
      have hgkm := gamma3_bounds (k + m)
      have hqk := hq_nonneg (k + m + 2) (by omega)
      nlinarith [hgm.2, hgkm.1]
    have hgm1_ge : gamma3 m ≤ gamma3 (m + 1) + gamma3 m := by linarith [hgm1.1]
    have ha1_le : gamma3 m * a (m + 1) ≤ (gamma3 (m + 1) + gamma3 m) * a (m + 1) :=
      mul_le_mul_of_nonneg_right hgm1_ge (ha_nonneg (m + 1))
    dsimp only [Q_pos]
    linarith
  -- Compare RHS ≤ γ_m * (K₀ + λ² * ∑'_j w_sq j) ≤ γ_m * (K₀ + λ² H²)
  have h_w_tail_le :
      w_sq (m + 1) + w_sq (m + 2) + ∑' k, w_sq (k + m + 3) ≤ ∑' j, w_sq j := by
    have hsplit := hw_sum.sum_add_tsum_nat_add (m + 3)
    have hsum_ge : w_sq (m + 1) + w_sq (m + 2) ≤ ∑ j ∈ Finset.range (m + 3), w_sq j := by
      have hmem1 : m + 1 ∈ Finset.range (m + 3) := by simp
      have hmem2 : m + 2 ∈ Finset.range (m + 3) := by simp
      have hsub : ({m + 1, m + 2} : Finset ℕ) ⊆ Finset.range (m + 3) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc w_sq (m + 1) + w_sq (m + 2)
          = ∑ j ∈ ({m + 1, m + 2} : Finset ℕ), w_sq j := by
            rw [Finset.sum_pair (by omega)]
        _ ≤ ∑ j ∈ Finset.range (m + 3), w_sq j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw_nonneg i)
    have htsum_eq : (∑' k, w_sq (k + m + 3)) = ∑' k, w_sq (k + (m + 3)) :=
      tsum_congr fun k => by rw [Nat.add_assoc]
    linarith
  have h_rhs_upper :
      K₀ + gamma3 m * (lam ^ 2 * w_sq (m + 1)) +
        (gamma3 (m + 1) - gamma3 m) * (lam ^ 2 * w_sq (m + 2)) +
        ∑' k, lam ^ 2 * w_sq (k + m + 3) ≤
      gamma3 m * (K₀ + lam ^ 2 * H ^ 2) := by
    have hK_le : K₀ ≤ gamma3 m * K₀ := by nlinarith [hgm.1]
    have hstep_le : gamma3 (m + 1) - gamma3 m ≤ gamma3 m := by linarith [hgm.1, hgm1.2]
    have h1_le : (1 : ℝ) ≤ gamma3 m := hgm.1
    have h2 : (gamma3 (m + 1) - gamma3 m) * (lam ^ 2 * w_sq (m + 2)) ≤
        gamma3 m * (lam ^ 2 * w_sq (m + 2)) :=
      mul_le_mul_of_nonneg_right hstep_le (mul_nonneg (sq_nonneg lam) (hw_nonneg (m + 2)))
    have h3 : (∑' k, lam ^ 2 * w_sq (k + m + 3)) = lam ^ 2 * ∑' k, w_sq (k + m + 3) :=
      tsum_mul_left
    have h4 : lam ^ 2 * ∑' k, w_sq (k + m + 3) ≤ gamma3 m * (lam ^ 2 * ∑' k, w_sq (k + m + 3)) := by
      have hnn : 0 ≤ lam ^ 2 * ∑' k, w_sq (k + m + 3) :=
        mul_nonneg (sq_nonneg lam) (tsum_nonneg fun k => hw_nonneg _)
      nlinarith
    have h5 : lam ^ 2 * (w_sq (m + 1) + w_sq (m + 2) + ∑' k, w_sq (k + m + 3)) ≤ lam ^ 2 * H ^ 2 :=
      mul_le_mul_of_nonneg_left (h_w_tail_le.trans hw_total) (sq_nonneg lam)
    nlinarith [hgm_pos]
  have hQ_mul : gamma3 m * Q_pos ≤ gamma3 m * (K₀ + lam ^ 2 * H ^ 2) :=
    h_lhs_lower.trans (h_energy.trans h_rhs_upper)
  have hQ : Q_pos ≤ K₀ + lam ^ 2 * H ^ 2 := le_of_mul_le_mul_left hQ_mul hgm_pos
  have ha_le_Q : a m ≤ Q_pos := by
    dsimp only [Q_pos]
    have hq_sum_nonneg : 0 ≤ ∑' k, q (k + m + 2) := tsum_nonneg fun k => hq_nonneg _ (by omega)
    linarith [ha_nonneg (m + 1)]
  exact ⟨hQ, ha_le_Q.trans hQ, by linarith⟩

/-- **Lemma 4.2 (Mode Gradient Bound, all dimensions `d ≥ 2`):**
    From `(P1)` (`perp m = (2m + d - 1) a_m - (2m + d - 3) b_m`), `grad m = perp m + a_m + b_m`,
    `b 0 = 0`, `a_m ≤ M_s²`, and (for `d = 2, m ≥ 1`) `b_m ≤ a_m`, we get the uniform mode
    gradient bound `grad m ≤ (2m + d + 2) M_s²`. -/
theorem lemma_4_2_mode_grad_bound (d m : ℕ) (hd : 2 ≤ d) (M_s a_m b_m perp_m grad_m : ℝ)
    (hb_nonneg : 0 ≤ b_m)
    (hb0 : m = 0 → b_m = 0)
    (hd2_b : d = 2 → 1 ≤ m → b_m ≤ a_m)
    (hP1 : perp_m = (2 * (m : ℝ) + (d : ℝ) - 1) * a_m - (2 * (m : ℝ) + (d : ℝ) - 3) * b_m)
    (hgrad : grad_m = perp_m + a_m + b_m)
    (ha_le : a_m ≤ M_s ^ 2) :
    grad_m ≤ (2 * (m : ℝ) + (d : ℝ) + 2) * M_s ^ 2 := by
  have hgrad_eq : grad_m = (2 * (m : ℝ) + (d : ℝ)) * a_m - (2 * (m : ℝ) + (d : ℝ) - 4) * b_m := by
    linarith
  rw [hgrad_eq]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd_ge : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hMs2 : 0 ≤ M_s ^ 2 := sq_nonneg M_s
  by_cases hm0 : m = 0
  · rw [hb0 hm0]
    simp only [mul_zero, sub_zero]
    nlinarith
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm1R : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
    by_cases hd2 : d = 2
    · subst hd2
      have hba := hd2_b rfl hm1
      have hcoeff : (0 : ℝ) ≤ 2 * (m : ℝ) + (2 : ℕ) - 4 := by push_cast; linarith
      nlinarith
    · have hd3 : 3 ≤ d := by omega
      have hd3R : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd3
      have hcoeff : (0 : ℝ) ≤ 2 * (m : ℝ) + (d : ℝ) - 4 := by linarith
      nlinarith

end Lemma42

/-! ## Section 3: Proposition 4.3 — Weak Sequential Compactness & Two-Radius Weak Limit `(B2)` -/

section Proposition43

/-- Generic Cantor diagonalization for a countable family of asymptotic subsequence properties
    `P i ψ` (stable under taking further subsequences and under shifting by `+ k`). -/
theorem cantor_diagonal_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hsub : ∀ (i : ℕ) (ψ α : ℕ → ℕ), StrictMono ψ → StrictMono α → P i ψ → P i (ψ ∘ α))
    (hshift : ∀ (i : ℕ) (ψ : ℕ → ℕ) (k : ℕ), P i (fun n => ψ (n + k)) → P i ψ)
    (hex : ∀ (i : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ α : ℕ → ℕ, StrictMono α ∧ P i (ψ ∘ α)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ℕ, P i φ := by
  have hstep : ∀ (i : ℕ) (p : { ψ : ℕ → ℕ // StrictMono ψ }),
      { q : { ψ : ℕ → ℕ // StrictMono ψ } //
        (∃ α, StrictMono α ∧ q.1 = p.1 ∘ α) ∧ P i q.1 } := by
    intro i p
    have h := hex i p.1 p.2
    let α := Classical.choose h
    have hα := Classical.choose_spec h
    exact ⟨⟨p.1 ∘ α, p.2.comp hα.1⟩, ⟨α, hα.1, rfl⟩, hα.2⟩
  let seq : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ (fun i prev => (hstep i prev).1)
  have hseq_P : ∀ i : ℕ, P i (seq (i + 1)).1 := fun i => (hstep i (seq i)).2.2
  have hseq_sub_one : ∀ i : ℕ, ∃ α, StrictMono α ∧ (seq (i + 1)).1 = (seq i).1 ∘ α :=
    fun i => (hstep i (seq i)).2.1
  have hseq_sub : ∀ i j : ℕ, i ≤ j → ∃ α, StrictMono α ∧ (seq j).1 = (seq i).1 ∘ α := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ k hik ih =>
      rcases ih with ⟨α, hα, hα_eq⟩
      rcases hseq_sub_one k with ⟨β, hβ, hβ_eq⟩
      refine ⟨α ∘ β, hα.comp hβ, ?_⟩
      rw [hβ_eq, hα_eq]
      rfl
  let φ : ℕ → ℕ := fun n => (seq (n + 1)).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ ?_
    intro n
    rcases hseq_sub_one (n + 1) with ⟨α, hα, hα_eq⟩
    have h_id_le : n + 1 ≤ α (n + 1) := hα.id_le (n + 1)
    have hlt : n < α (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) h_id_le
    change (seq (n + 1)).1 n < (seq (n + 2)).1 (n + 1)
    rw [hα_eq, Function.comp_apply]
    exact (seq (n + 1)).2 hlt
  refine ⟨φ, hφ_mono, ?_⟩
  intro i
  have htail : ∀ n : ℕ, ∃ k : ℕ, φ (n + i) = (seq (i + 1)).1 k := by
    intro n
    rcases hseq_sub (i + 1) (n + i + 1) (by omega) with ⟨α, _, hα_eq⟩
    refine ⟨α (n + i), ?_⟩
    change (seq (n + i + 1)).1 (n + i) = _
    rw [hα_eq, Function.comp_apply]
  let γ : ℕ → ℕ := fun n => Classical.choose (htail n)
  have hγ_eq : ∀ n : ℕ, φ (n + i) = (seq (i + 1)).1 (γ n) :=
    fun n => Classical.choose_spec (htail n)
  have hγ_mono : StrictMono γ := by
    intro a b hab
    have hlt : φ (a + i) < φ (b + i) := hφ_mono (by omega)
    rw [hγ_eq a, hγ_eq b] at hlt
    exact (seq (i + 1)).2.lt_iff_lt.mp hlt
  have hPi_shift : P i (fun n => φ (n + i)) := by
    have hcomp : (fun n => φ (n + i)) = (seq (i + 1)).1 ∘ γ := funext hγ_eq
    rw [hcomp]
    exact hsub i (seq (i + 1)).1 γ (seq (i + 1)).2 hγ_mono (hseq_P i)
  exact hshift i φ i hPi_shift

/-- **Weak sequential compactness in ANY complex Hilbert space `E`** (with ZERO separability
    assumption!): every norm-bounded sequence `u : ℕ → E` has a weakly convergent subsequence
    `u ∘ φ ⇀ v` with `‖v‖ ≤ M`. -/
theorem hilbert_weak_seq_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : ℕ → E) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : E), StrictMono φ ∧ ‖v‖ ≤ M ∧
      ∀ z : E, Tendsto (fun n => ⟪z, u (φ n)⟫_ℂ) atTop (𝓝 ⟪z, v⟫_ℂ) := by
  -- Step 1: Diagonalize the bounded complex sequences `n ↦ ⟪u k, u n⟫_ℂ` for all `k : ℕ`
  have hdiag : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, ∃ c : ℂ, Tendsto (fun n => ⟪u k, u (φ n)⟫_ℂ) atTop (𝓝 c) := by
    refine cantor_diagonal_subseq
      (fun k ψ => ∃ c : ℂ, Tendsto (fun n => ⟪u k, u (ψ n)⟫_ℂ) atTop (𝓝 c)) ?_ ?_ ?_
    · intro k ψ α _ hα ⟨c, hc⟩
      exact ⟨c, hc.comp hα.tendsto_atTop⟩
    · intro k ψ m ⟨c, hc⟩
      exact ⟨c, (tendsto_add_atTop_iff_nat m).mp hc⟩
    · intro k ψ _
      have hmem : ∀ n, ⟪u k, u (ψ n)⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (M ^ 2) := by
        intro n
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖⟪u k, u (ψ n)⟫_ℂ‖
            ≤ ‖u k‖ * ‖u (ψ n)‖ := norm_inner_le_norm _ _
          _ ≤ M * M := mul_le_mul (hbound k) (hbound (ψ n)) (norm_nonneg _) hM
          _ = M ^ 2 := by ring
      rcases (isCompact_closedBall (0 : ℂ) (M ^ 2)).tendsto_subseq hmem with ⟨c, _, α, hα, hc⟩
      exact ⟨α, hα, c, hc⟩
  rcases hdiag with ⟨φ, hφ, hlim_uk⟩
  -- Step 2: Convergence of `n ↦ ⟪u (φ n), z⟫_ℂ` for all `z ∈ span {u k}`
  set S₀ : Submodule ℂ E := Submodule.span ℂ (Set.range u)
  set S : Submodule ℂ E := S₀.topologicalClosure
  have hconv_span : ∀ z ∈ S₀, ∃ c : ℂ, Tendsto (fun n => ⟪u (φ n), z⟫_ℂ) atTop (𝓝 c) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨k, rfl⟩
      rcases hlim_uk k with ⟨c, hc⟩
      refine ⟨star c, ?_⟩
      have hconj : (fun n => ⟪u (φ n), u k⟫_ℂ) = fun n => star ⟪u k, u (φ n)⟫_ℂ := by
        ext n; exact (inner_conj_symm (u (φ n)) (u k)).symm
      rw [hconj]
      exact (continuous_star.tendsto c).comp hc
    · exact ⟨0, by simp⟩
    · intro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      simp_rw [inner_add_right]
      exact hcx.add hcy
    · intro a x _ ⟨cx, hcx⟩
      refine ⟨a * cx, ?_⟩
      simp_rw [inner_smul_right]
      exact hcx.const_mul a
  -- Step 3: Convergence of `n ↦ ⟪u (φ n), z⟫_ℂ` for all `z ∈ S = closure S₀` via Cauchy criterion
  have hconv_cl : ∀ z ∈ S, ∃ c : ℂ, Tendsto (fun n => ⟪u (φ n), z⟫_ℂ) atTop (𝓝 c) := by
    intro z hz
    suffices hcauchy : CauchySeq (fun n => ⟪u (φ n), z⟫_ℂ) from
      cauchySeq_tendsto_of_complete hcauchy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcl : z ∈ closure (S₀ : Set E) := hz
    have hM1 : 0 < M + 1 := by linarith
    rcases Metric.mem_closure_iff.mp hcl (ε / (3 * (M + 1))) (by positivity) with ⟨y, hy, hdist⟩
    rcases hconv_span y hy with ⟨cy, hcy⟩
    have hy_cauchy : CauchySeq (fun n => ⟪u (φ n), y⟫_ℂ) := hcy.cauchySeq
    rcases Metric.cauchySeq_iff.mp hy_cauchy (ε / 3) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsplit : ⟪u (φ m), z⟫_ℂ - ⟪u (φ n), z⟫_ℂ =
        ⟪u (φ m), z - y⟫_ℂ + (⟪u (φ m), y⟫_ℂ - ⟪u (φ n), y⟫_ℂ) + ⟪u (φ n), y - z⟫_ℂ := by
      simp only [inner_sub_right]; ring
    rw [hsplit]
    have h1 : ‖⟪u (φ m), z - y⟫_ℂ‖ < ε / 3 := by
      have hle : ‖⟪u (φ m), z - y⟫_ℂ‖ ≤ M * dist z y := by
        calc ‖⟪u (φ m), z - y⟫_ℂ‖
            ≤ ‖u (φ m)‖ * ‖z - y‖ := norm_inner_le_norm _ _
          _ = ‖u (φ m)‖ * dist z y := by rw [dist_eq_norm]
          _ ≤ M * dist z y := mul_le_mul_of_nonneg_right (hbound (φ m)) dist_nonneg
      have hlt : M * dist z y < (M + 1) * (ε / (3 * (M + 1))) := by
        have hlt1 : M * dist z y ≤ (M + 1) * dist z y :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        have hlt2 : (M + 1) * dist z y < (M + 1) * (ε / (3 * (M + 1))) :=
          mul_lt_mul_of_pos_left hdist hM1
        linarith
      have hsimp : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by field_simp [hM1.ne']
      linarith
    have h2 : ‖⟪u (φ m), y⟫_ℂ - ⟪u (φ n), y⟫_ℂ‖ < ε / 3 := by
      rw [← dist_eq_norm]; exact hN m hm n hn
    have h3 : ‖⟪u (φ n), y - z⟫_ℂ‖ < ε / 3 := by
      have hle : ‖⟪u (φ n), y - z⟫_ℂ‖ ≤ M * dist z y := by
        calc ‖⟪u (φ n), y - z⟫_ℂ‖
            ≤ ‖u (φ n)‖ * ‖y - z‖ := norm_inner_le_norm _ _
          _ = ‖u (φ n)‖ * dist z y := by rw [← dist_eq_norm, dist_comm]
          _ ≤ M * dist z y := mul_le_mul_of_nonneg_right (hbound (φ n)) dist_nonneg
      have hlt : M * dist z y < (M + 1) * (ε / (3 * (M + 1))) := by
        have hlt1 : M * dist z y ≤ (M + 1) * dist z y :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        have hlt2 : (M + 1) * dist z y < (M + 1) * (ε / (3 * (M + 1))) :=
          mul_lt_mul_of_pos_left hdist hM1
        linarith
      have hsimp : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by field_simp [hM1.ne']
      linarith
    calc ‖⟪u (φ m), z - y⟫_ℂ + (⟪u (φ m), y⟫_ℂ - ⟪u (φ n), y⟫_ℂ) + ⟪u (φ n), y - z⟫_ℂ‖
        ≤ ‖⟪u (φ m), z - y⟫_ℂ + (⟪u (φ m), y⟫_ℂ - ⟪u (φ n), y⟫_ℂ)‖ + ‖⟪u (φ n), y - z⟫_ℂ‖ :=
          norm_add_le _ _
      _ ≤ ‖⟪u (φ m), z - y⟫_ℂ‖ + ‖⟪u (φ m), y⟫_ℂ - ⟪u (φ n), y⟫_ℂ‖ + ‖⟪u (φ n), y - z⟫_ℂ‖ := by
          linarith [norm_add_le (⟪u (φ m), z - y⟫_ℂ) (⟪u (φ m), y⟫_ℂ - ⟪u (φ n), y⟫_ℂ)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Step 4: Orthogonal decomposition `E = S ⊕ Sᗮ` extends convergence to ALL `z : E`
  have : CompleteSpace S := S₀.isClosed_topologicalClosure.completeSpace_coe
  have hconv_all : ∀ z : E, ∃ c : ℂ, Tendsto (fun n => ⟪u (φ n), z⟫_ℂ) atTop (𝓝 c) := by
    intro z
    set zS : E := S.starProjection z
    have hzS_mem : zS ∈ S := S.starProjection_apply_mem z
    have hzperp : z - zS ∈ Sᗮ := S.sub_starProjection_mem_orthogonal z
    rcases hconv_cl zS hzS_mem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have heq : (fun n => ⟪u (φ n), z⟫_ℂ) = fun n => ⟪u (φ n), zS⟫_ℂ := by
      ext n
      have hu_mem : u (φ n) ∈ S :=
        Submodule.le_topologicalClosure S₀ (Submodule.subset_span ⟨φ n, rfl⟩)
      have hzero : ⟪u (φ n), z - zS⟫_ℂ = 0 := hzperp (u (φ n)) hu_mem
      rw [inner_sub_right] at hzero
      exact sub_eq_zero.mp hzero
    rw [heq]
    exact hc
  -- Step 5: Define the bounded linear functional `L z = lim_n ⟪u (φ n), z⟫_ℂ` and apply Riesz
  let fL : E → ℂ := fun z => Classical.choose (hconv_all z)
  have hfL : ∀ z : E, Tendsto (fun n => ⟪u (φ n), z⟫_ℂ) atTop (𝓝 (fL z)) :=
    fun z => Classical.choose_spec (hconv_all z)
  have hfL_add : ∀ x y : E, fL (x + y) = fL x + fL y := by
    intro x y
    have h1 := hfL (x + y)
    have h2 : Tendsto (fun n => ⟪u (φ n), x + y⟫_ℂ) atTop (𝓝 (fL x + fL y)) := by
      simp_rw [inner_add_right]
      exact (hfL x).add (hfL y)
    exact tendsto_nhds_unique h1 h2
  have hfL_smul : ∀ (a : ℂ) (x : E), fL (a • x) = a * fL x := by
    intro a x
    have h1 := hfL (a • x)
    have h2 : Tendsto (fun n => ⟪u (φ n), a • x⟫_ℂ) atTop (𝓝 (a * fL x)) := by
      simp_rw [inner_smul_right]
      exact (hfL x).const_mul a
    exact tendsto_nhds_unique h1 h2
  have hfL_bound : ∀ z : E, ‖fL z‖ ≤ M * ‖z‖ := by
    intro z
    refine le_of_tendsto (tendsto_norm.comp (hfL z)) (Eventually.of_forall fun n => ?_)
    calc ‖⟪u (φ n), z⟫_ℂ‖
        ≤ ‖u (φ n)‖ * ‖z‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right (hbound (φ n)) (norm_nonneg z)
  let L : StrongDual ℂ E :=
    LinearMap.mkContinuous
      { toFun := fL
        map_add' := hfL_add
        map_smul' := hfL_smul }
      M hfL_bound
  let v : E := (InnerProductSpace.toDual ℂ E).symm L
  have hv_inner : ∀ z : E, ⟪v, z⟫_ℂ = fL z := fun z => by
    change InnerProductSpace.toDual ℂ E v z = L z
    simp [v]
  have hv_norm : ‖v‖ ≤ M := by
    have hsq : ‖v‖ ^ 2 ≤ M * ‖v‖ := by
      have h1 : ‖v‖ ^ 2 = ‖⟪v, v⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      rw [h1, hv_inner v]
      exact hfL_bound v
    by_cases hv0 : ‖v‖ = 0
    · linarith
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      nlinarith
  refine ⟨φ, v, hφ, hv_norm, ?_⟩
  intro z
  have hconj : (fun n => ⟪z, u (φ n)⟫_ℂ) = fun n => star ⟪u (φ n), z⟫_ℂ := by
    ext n; exact (inner_conj_symm z (u (φ n))).symm
  rw [hconj, ← inner_conj_symm z v, hv_inner z]
  exact (continuous_star.tendsto (fL z)).comp (hfL z)

/-- **Simultaneous weak sequential compactness across a countable family of complex Hilbert
    spaces `E : ℕ → Type*`** (with ZERO separability assumptions!). -/
theorem hilbert_weak_seq_compact_family (E : ℕ → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ∀ i, ℕ → E i) (M : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) (hbound : ∀ i n, ‖u i n‖ ≤ M i) :
    ∃ (φ : ℕ → ℕ) (v : ∀ i, E i), StrictMono φ ∧ (∀ i, ‖v i‖ ≤ M i) ∧
      ∀ i (z : E i), Tendsto (fun n => ⟪z, u i (φ n)⟫_ℂ) atTop (𝓝 ⟪z, v i⟫_ℂ) := by
  have hdiag : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ℕ, ∃ vi : E i, ‖vi‖ ≤ M i ∧
        ∀ z : E i, Tendsto (fun n => ⟪z, u i (φ n)⟫_ℂ) atTop (𝓝 ⟪z, vi⟫_ℂ) := by
    refine cantor_diagonal_subseq
      (fun i ψ => ∃ vi : E i, ‖vi‖ ≤ M i ∧
        ∀ z : E i, Tendsto (fun n => ⟪z, u i (ψ n)⟫_ℂ) atTop (𝓝 ⟪z, vi⟫_ℂ)) ?_ ?_ ?_
    · intro i ψ α _ hα ⟨vi, hvi_norm, hvi⟩
      exact ⟨vi, hvi_norm, fun z => (hvi z).comp hα.tendsto_atTop⟩
    · intro i ψ k ⟨vi, hvi_norm, hvi⟩
      exact ⟨vi, hvi_norm, fun z => (tendsto_add_atTop_iff_nat k).mp (hvi z)⟩
    · intro i ψ _
      rcases hilbert_weak_seq_compact (fun n => u i (ψ n)) (M i) (hM i) (fun n => hbound i (ψ n))
        with ⟨α, vi, hα, hvi_norm, hvi⟩
      exact ⟨α, hα, vi, hvi_norm, hvi⟩
  rcases hdiag with ⟨φ, hφ, hex⟩
  exact ⟨φ, fun i => Classical.choose (hex i), hφ,
    fun i => (Classical.choose_spec (hex i)).1,
    fun i => (Classical.choose_spec (hex i)).2⟩

/-- Nonnegativity of `r3 k` for all `k ≥ 1`. -/
lemma r3_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ r3 k := by
  unfold r3
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hden : 0 < 2 * (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-- Summability of `PolyhedralBilliards.PestovCore.r3` via `r3_le_inv_two_cube` and `Real.summable_nat_pow_inv`
    for `p = 3`. -/
theorem r3_summable : Summable r3 := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun k : ℕ => (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
    have h3 : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h3).mul_left (1 / 2)
  refine Summable.of_nonneg_of_le (fun k => r3_nonneg (k + 1) (by omega)) (fun k => ?_) hp
  have hle := r3_le_inv_two_cube (k + 1) (by omega)
  have heq : 1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 3) = (1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    ring
  linarith

/-- Uniform boundedness + dense-set vanishing helper (for `ε_ℓ ‖∇_x (S_{ε_ℓ} w)‖ → 0`). -/
theorem uniform_bounded_dense_tendsto_zero {H H' : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H']
    (T : ℕ → H →L[ℂ] H') (C : ℝ) (hC : 0 ≤ C)
    (hnorm : ∀ ℓ, ‖T ℓ‖ ≤ C)
    (D : Set H) (hD : Dense D)
    (hvanish : ∀ φ ∈ D, Tendsto (fun ℓ => T ℓ φ) atTop (𝓝 0))
    (w : H) :
    Tendsto (fun ℓ => T ℓ w) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  have hcl : w ∈ closure D := by rw [hD.closure_eq]; exact Set.mem_univ w
  rcases Metric.mem_closure_iff.mp hcl (ε / (2 * (C + 1))) (by positivity) with ⟨φ, hφD, hdist⟩
  rcases Metric.tendsto_atTop.mp (hvanish φ hφD) (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun ℓ hℓ => ?_⟩
  rw [dist_zero_right]
  have h1 : ‖T ℓ (w - φ)‖ < ε / 2 := by
    calc ‖T ℓ (w - φ)‖
        ≤ ‖T ℓ‖ * ‖w - φ‖ := (T ℓ).le_opNorm (w - φ)
      _ ≤ C * dist w φ := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hnorm ℓ) dist_nonneg
      _ ≤ (C + 1) * dist w φ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hdist hC1
      _ = ε / 2 := by field_simp [hC1.ne']
  have h2 : ‖T ℓ φ‖ < ε / 2 := by
    have := hN ℓ hℓ
    rwa [dist_zero_right] at this
  have hsplit : T ℓ w = T ℓ (w - φ) + T ℓ φ := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  calc ‖T ℓ (w - φ) + T ℓ φ‖
      ≤ ‖T ℓ (w - φ)‖ + ‖T ℓ φ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma ip_right_tendsto {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    {u : ℕ → E'} {v : E'} (huv : ∀ z : E', Tendsto (fun n => ⟪z, u n⟫_ℂ) atTop (𝓝 ⟪z, v⟫_ℂ))
    (x : E') : Tendsto (fun n => ip x (u n)) atTop (𝓝 (ip x v)) := by
  have h := (continuous_star.tendsto ⟪x, v⟫_ℂ).comp (huv x)
  have hlim : star ⟪x, v⟫_ℂ = ip x v := by
    rw [Complex.star_def, inner_conj_symm]; rfl
  rw [hlim] at h
  exact h.congr fun n => by
    change star ⟪x, u n⟫_ℂ = ip x (u n)
    rw [Complex.star_def, inner_conj_symm]; rfl

/-- **Proposition 4.3 (`prop:B2`) — Two-Radius Bilinear Weak Limit:**
    Given raw bounded sequences in complex Hilbert spaces (with zero separability assumptions)
    satisfying the unweighted two-radius identity:
    `2 ⟨𝒟_m(w_n), 𝒟_m(w_ℓ)⟩ - 2 R_m(w_n, w_ℓ) = ⟨A w_n, L_m w_ℓ⟩ + ⟨L_m(S_{ε_ℓ} w_n), A g_{ε_ℓ}⟩ - C_m(w_n, w_ℓ)`,
    extracts a simultaneous weakly convergent subsequence `φ` across all modes and energy spaces,
    passes `n → ∞` at fixed `ℓ` and then `ℓ → ∞` (using dominated convergence on `R_m` and
    vanishing of the two defect pairings), and deduces the exact `(B2)` identity for every `m : ℕ`:
    `‖𝒟_m(w)‖² - ∑' k, r (k + m + 2) * ‖X_+ w_{k + m + 2}‖² = Re ⟨i λ w_{m + 1}, X_+ w_m⟩`. -/
theorem proposition_4_3_two_radius_B2
    {H H_tot H_A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot] [CompleteSpace H_tot]
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    (ℋ : ℕ → Type*)
    [∀ m, NormedAddCommGroup (ℋ m)] [∀ m, InnerProductSpace ℂ (ℋ m)] [∀ m, CompleteSpace (ℋ m)]
    (lam M_s H_w B : ℝ) (hMs : 0 ≤ M_s) (hHw : 0 ≤ H_w) (hB : 0 ≤ B)
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    -- Remainder weights `r` (`r = 0` for `d = 2, d ≥ 4`; `r = r3` for `d = 3`)
    (r : ℕ → ℝ) (hr_nonneg : ∀ k ≥ 2, 0 ≤ r k) (hr_sum : Summable r)
    -- Sequence of total fields `w_tot n`, modes `w_n j`, raising derivatives `Xp_n j`,
    -- and positive energy vectors `D_m n : ℋ m`
    (w_tot : ℕ → H_tot) (hw_tot_bound : ∀ n, ‖w_tot n‖ ≤ H_w)
    (w_n Xp_n : ℕ → ℕ → H)
    (hw_bound : ∀ n j, ‖w_n n j‖ ≤ H_w)
    (hXp_bound : ∀ n j, ‖Xp_n n j‖ ≤ M_s)
    (D_m : ∀ m, ℕ → ℋ m) (hD_bound : ∀ m n, ‖D_m m n‖ ≤ M_s)
    -- Defect vectors and continuous linear smoothing-multiplier operators `L_m ∘ S_{ε_ℓ}`
    (A_w A_g : ℕ → H_A)
    (L_m_w : ℕ → ℕ → H_A)
    (L_m_S : ℕ → ℕ → H_tot →L[ℂ] H_A)
    (hAw_bound : ∀ n, ‖A_w n‖ ≤ B * ε n)
    (hAg_bound : ∀ ℓ, ‖A_g ℓ‖ ≤ B * ε ℓ)
    -- `ε_ℓ ‖∇_x (S_{ε_ℓ} w)‖ → 0` for any `w` (or bounded by `grad_S m ℓ w` with `ε_ℓ * grad_S → 0`)
    (grad_S : ℕ → ℕ → H_tot → ℝ)
    (hLmS_bound : ∀ m ℓ (u : H_tot), ‖L_m_S m ℓ u‖ ≤ Real.sqrt 2 * grad_S m ℓ u)
    (hgrad_S_tendsto : ∀ m (u : H_tot), Tendsto (fun ℓ => ε ℓ * grad_S m ℓ u) atTop (𝓝 0))
    -- Unweighted two-radius bilinear identity for every `m, n, ℓ`
    (htwo_radius : ∀ m n ℓ,
      2 * ip (D_m m n) (D_m m ℓ) -
        2 * (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
              ip (Xp_n n (k + m + 2)) (Xp_n ℓ (k + m + 2))) =
      ip (A_w n) (L_m_w m ℓ) +
        ip (L_m_S m ℓ (w_tot n)) (A_g ℓ) -
        CForm lam (w_n n) (Xp_n n) (w_n ℓ) (Xp_n ℓ) m) :
    ∃ (φ : ℕ → ℕ) (w_tot_lim : H_tot) (w_lim Xp_lim : ℕ → H) (D_lim : ∀ m, ℋ m),
      StrictMono φ ∧
      ‖w_tot_lim‖ ≤ H_w ∧
      (∀ j, ‖w_lim j‖ ≤ H_w) ∧
      (∀ j, ‖Xp_lim j‖ ≤ M_s) ∧
      (∀ m, ‖D_lim m‖ ≤ M_s) ∧
      (∀ z : H_tot, Tendsto (fun n => ⟪z, w_tot (φ n)⟫_ℂ) atTop (𝓝 ⟪z, w_tot_lim⟫_ℂ)) ∧
      (∀ j (z : H), Tendsto (fun n => ⟪z, w_n (φ n) j⟫_ℂ) atTop (𝓝 ⟪z, w_lim j⟫_ℂ)) ∧
      (∀ j (z : H), Tendsto (fun n => ⟪z, Xp_n (φ n) j⟫_ℂ) atTop (𝓝 ⟪z, Xp_lim j⟫_ℂ)) ∧
      (∀ m (z : ℋ m), Tendsto (fun n => ⟪z, D_m m (φ n)⟫_ℂ) atTop (𝓝 ⟪z, D_lim m⟫_ℂ)) ∧
      (∀ m : ℕ,
        ‖D_lim m‖ ^ 2 - ∑' k : ℕ, r (k + m + 2) * ‖Xp_lim (k + m + 2)‖ ^ 2 =
          (ip ((Complex.I * (lam : ℂ)) • w_lim (m + 1)) (Xp_lim m)).re) := by
  -- Step 1: Extract a single subsequence `φ = φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄` simultaneously converging
  -- weakly for `w_tot`, `w_n j`, `Xp_n j`, and `D_m m` (works across independent universes!).
  rcases hilbert_weak_seq_compact w_tot H_w hHw hw_tot_bound
    with ⟨φ₁, w_tot_lim, hφ₁, hw_tot_lim_norm, hw_tot_weak₁⟩
  rcases hilbert_weak_seq_compact_family (fun _ : ℕ => H) (fun j n => w_n (φ₁ n) j)
      (fun _ => H_w) (fun _ => hHw) (fun j n => hw_bound (φ₁ n) j)
    with ⟨φ₂, w_lim, hφ₂, hw_lim_norm, hw_weak₂⟩
  rcases hilbert_weak_seq_compact_family (fun _ : ℕ => H) (fun j n => Xp_n (φ₁ (φ₂ n)) j)
      (fun _ => M_s) (fun _ => hMs) (fun j n => hXp_bound (φ₁ (φ₂ n)) j)
    with ⟨φ₃, Xp_lim, hφ₃, hXp_lim_norm, hXp_weak₃⟩
  rcases hilbert_weak_seq_compact_family ℋ (fun m n => D_m m (φ₁ (φ₂ (φ₃ n))))
      (fun _ => M_s) (fun _ => hMs) (fun m n => hD_bound m (φ₁ (φ₂ (φ₃ n))))
    with ⟨φ₄, D_lim, hφ₄, hD_lim_norm, hD_weak₄⟩
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hw_tot_weak : ∀ z : H_tot,
      Tendsto (fun n => ⟪z, w_tot (φ n)⟫_ℂ) atTop (𝓝 ⟪z, w_tot_lim⟫_ℂ) := fun z =>
    (hw_tot_weak₁ z).comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  have hw_weak : ∀ j (z : H),
      Tendsto (fun n => ⟪z, w_n (φ n) j⟫_ℂ) atTop (𝓝 ⟪z, w_lim j⟫_ℂ) := fun j z =>
    (hw_weak₂ j z).comp (hφ₃.comp hφ₄).tendsto_atTop
  have hXp_weak : ∀ j (z : H),
      Tendsto (fun n => ⟪z, Xp_n (φ n) j⟫_ℂ) atTop (𝓝 ⟪z, Xp_lim j⟫_ℂ) := fun j z =>
    (hXp_weak₃ j z).comp hφ₄.tendsto_atTop
  have hD_weak : ∀ m (z : ℋ m),
      Tendsto (fun n => ⟪z, D_m m (φ n)⟫_ℂ) atTop (𝓝 ⟪z, D_lim m⟫_ℂ) := hD_weak₄
  refine ⟨φ, w_tot_lim, w_lim, Xp_lim, D_lim, hφ, hw_tot_lim_norm, hw_lim_norm, hXp_lim_norm,
    hD_lim_norm, hw_tot_weak, hw_weak, hXp_weak, hD_weak, ?_⟩
  -- Step 2: Fix `m : ℕ`, pass `n → ∞` at fixed `ℓ`, then `ℓ → ∞`!
  intro m
  have hr_shift_sum : Summable (fun k : ℕ => r (k + m + 2) * M_s ^ 2) := by
    have h1 : Summable (fun k : ℕ => r (k + (m + 2))) := (summable_nat_add_iff (m + 2)).mpr hr_sum
    have h2 : Summable (fun k : ℕ => r (k + m + 2)) := by
      refine h1.congr (fun k => ?_); ring_nf
    exact h2.mul_right (M_s ^ 2)
  -- Step 2a: At fixed `ℓ`, pass `n → ∞` along `φ n` in `htwo_radius m (φ n) (φ ℓ)`
  have hstep1 : ∀ ℓ : ℕ,
      2 * ip (D_lim m) (D_m m (φ ℓ)) -
        2 * (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
              ip (Xp_lim (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2))) =
      ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ)) -
        CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m := by
    intro ℓ
    -- LHS limit as `n → ∞`:
    have hD_lim_n : Tendsto (fun n => 2 * ip (D_m m (φ n)) (D_m m (φ ℓ))) atTop
        (𝓝 (2 * ip (D_lim m) (D_m m (φ ℓ)))) :=
      (hD_weak m (D_m m (φ ℓ))).const_mul 2
    have hR_lim_n : Tendsto
        (fun n => ∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
            ip (Xp_n (φ n) (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2)))
        atTop
        (𝓝 (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
            ip (Xp_lim (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2)))) := by
      refine tendsto_tsum_of_dominated_convergence hr_shift_sum ?_ ?_
      · intro k
        exact (hXp_weak (k + m + 2) (Xp_n (φ ℓ) (k + m + 2))).const_mul
          ((r (k + m + 2) : ℝ) : ℂ)
      · refine Eventually.of_forall (fun n k => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hr_nonneg (k + m + 2) (by omega))]
        have hip_le : ‖ip (Xp_n (φ n) (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2))‖ ≤ M_s ^ 2 := by
          unfold ip
          calc ‖⟪Xp_n (φ ℓ) (k + m + 2), Xp_n (φ n) (k + m + 2)⟫_ℂ‖
              ≤ ‖Xp_n (φ ℓ) (k + m + 2)‖ * ‖Xp_n (φ n) (k + m + 2)‖ := norm_inner_le_norm _ _
            _ ≤ M_s * M_s :=
                mul_le_mul (hXp_bound (φ ℓ) _) (hXp_bound (φ n) _) (norm_nonneg _) hMs
            _ = M_s ^ 2 := by ring
        exact mul_le_mul_of_nonneg_left hip_le (hr_nonneg (k + m + 2) (by omega))
    have hlhs_n := hD_lim_n.sub (hR_lim_n.const_mul 2)
    -- RHS limit as `n → ∞`:
    -- Term 1: `ip (A_w (φ n)) (L_m_w m (φ ℓ)) → 0`
    have hAw_lim : Tendsto (fun n => ip (A_w (φ n)) (L_m_w m (φ ℓ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_n : ∀ n, ‖ip (A_w (φ n)) (L_m_w m (φ ℓ))‖ ≤
          (B * ‖L_m_w m (φ ℓ)‖) * ε (φ n) := by
        intro n
        unfold ip
        calc ‖⟪L_m_w m (φ ℓ), A_w (φ n)⟫_ℂ‖
            ≤ ‖L_m_w m (φ ℓ)‖ * ‖A_w (φ n)‖ := norm_inner_le_norm _ _
          _ ≤ ‖L_m_w m (φ ℓ)‖ * (B * ε (φ n)) :=
              mul_le_mul_of_nonneg_left (hAw_bound (φ n)) (norm_nonneg _)
          _ = (B * ‖L_m_w m (φ ℓ)‖) * ε (φ n) := by ring
      refine squeeze_zero (fun _ => norm_nonneg _) hbound_n ?_
      simpa using (hε_zero.comp hφ.tendsto_atTop).const_mul (B * ‖L_m_w m (φ ℓ)‖)
    -- Term 2: `ip (L_m_S m (φ ℓ) (w_tot (φ n))) (A_g (φ ℓ)) → ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ))`
    have hLmS_lim : Tendsto (fun n => ip (L_m_S m (φ ℓ) (w_tot (φ n))) (A_g (φ ℓ))) atTop
        (𝓝 (ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ)))) := by
      have hadj : ∀ x : H_tot,
          ip (L_m_S m (φ ℓ) x) (A_g (φ ℓ)) = ⟪(L_m_S m (φ ℓ)).adjoint (A_g (φ ℓ)), x⟫_ℂ := by
        intro x
        unfold ip
        exact (ContinuousLinearMap.adjoint_inner_left (L_m_S m (φ ℓ)) x (A_g (φ ℓ))).symm
      simp_rw [hadj]
      exact hw_tot_weak ((L_m_S m (φ ℓ)).adjoint (A_g (φ ℓ)))
    -- Term 3: `CForm lam (w_n (φ n)) (Xp_n (φ n)) (w_n (φ ℓ)) (Xp_n (φ ℓ)) m → CForm ...`
    have hC_lim_n : Tendsto
        (fun n => CForm lam (w_n (φ n)) (Xp_n (φ n)) (w_n (φ ℓ)) (Xp_n (φ ℓ)) m)
        atTop (𝓝 (CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m)) := by
      unfold CForm
      exact ((hXp_weak m (w_n (φ ℓ) (m + 1))).const_mul _).sub
        ((hw_weak (m + 1) (Xp_n (φ ℓ) m)).const_mul _)
    have hrhs_n : Tendsto
        (fun n => ip (A_w (φ n)) (L_m_w m (φ ℓ)) +
            ip (L_m_S m (φ ℓ) (w_tot (φ n))) (A_g (φ ℓ)) -
            CForm lam (w_n (φ n)) (Xp_n (φ n)) (w_n (φ ℓ)) (Xp_n (φ ℓ)) m)
        atTop
        (𝓝 (0 + ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ)) -
            CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m)) :=
      (hAw_lim.add hLmS_lim).sub hC_lim_n
    rw [zero_add] at hrhs_n
    have heq_fn : (fun n => 2 * ip (D_m m (φ n)) (D_m m (φ ℓ)) -
        2 * (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
              ip (Xp_n (φ n) (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2)))) =
      (fun n => ip (A_w (φ n)) (L_m_w m (φ ℓ)) +
        ip (L_m_S m (φ ℓ) (w_tot (φ n))) (A_g (φ ℓ)) -
        CForm lam (w_n (φ n)) (Xp_n (φ n)) (w_n (φ ℓ)) (Xp_n (φ ℓ)) m) :=
      funext fun n => htwo_radius m (φ n) (φ ℓ)
    rw [heq_fn] at hlhs_n
    exact tendsto_nhds_unique hlhs_n hrhs_n
  -- Step 2b: Now pass `ℓ → ∞` in `hstep1 ℓ`!
  have hD_lim_l : Tendsto (fun ℓ => 2 * ip (D_lim m) (D_m m (φ ℓ))) atTop
      (𝓝 (2 * ip (D_lim m) (D_lim m))) :=
    (ip_right_tendsto (hD_weak m) (D_lim m)).const_mul 2
  have hR_lim_l : Tendsto
      (fun ℓ => ∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
          ip (Xp_lim (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2)))
      atTop
      (𝓝 (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
          ip (Xp_lim (k + m + 2)) (Xp_lim (k + m + 2)))) := by
    refine tendsto_tsum_of_dominated_convergence hr_shift_sum ?_ ?_
    · intro k
      exact (ip_right_tendsto (hXp_weak (k + m + 2)) (Xp_lim (k + m + 2))).const_mul
        ((r (k + m + 2) : ℝ) : ℂ)
    · refine Eventually.of_forall (fun ℓ k => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr_nonneg (k + m + 2) (by omega))]
      have hip_le : ‖ip (Xp_lim (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2))‖ ≤ M_s ^ 2 := by
        unfold ip
        calc ‖⟪Xp_n (φ ℓ) (k + m + 2), Xp_lim (k + m + 2)⟫_ℂ‖
            ≤ ‖Xp_n (φ ℓ) (k + m + 2)‖ * ‖Xp_lim (k + m + 2)‖ := norm_inner_le_norm _ _
          _ ≤ M_s * M_s :=
              mul_le_mul (hXp_bound (φ ℓ) _) (hXp_lim_norm _) (norm_nonneg _) hMs
          _ = M_s ^ 2 := by ring
      exact mul_le_mul_of_nonneg_left hip_le (hr_nonneg (k + m + 2) (by omega))
  have hlhs_l := hD_lim_l.sub (hR_lim_l.const_mul 2)
  -- Defect term `ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ)) → 0`
  have hAg_lim : Tendsto (fun ℓ => ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_l : ∀ ℓ, ‖ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ))‖ ≤
        (Real.sqrt 2 * B) * (ε (φ ℓ) * grad_S m (φ ℓ) w_tot_lim) := by
      intro ℓ
      unfold ip
      calc ‖⟪A_g (φ ℓ), L_m_S m (φ ℓ) w_tot_lim⟫_ℂ‖
          ≤ ‖A_g (φ ℓ)‖ * ‖L_m_S m (φ ℓ) w_tot_lim‖ := norm_inner_le_norm _ _
        _ ≤ (B * ε (φ ℓ)) * (Real.sqrt 2 * grad_S m (φ ℓ) w_tot_lim) :=
            mul_le_mul (hAg_bound (φ ℓ)) (hLmS_bound m (φ ℓ) w_tot_lim) (norm_nonneg _)
              (mul_nonneg hB (hε_pos (φ ℓ)).le)
        _ = (Real.sqrt 2 * B) * (ε (φ ℓ) * grad_S m (φ ℓ) w_tot_lim) := by ring
    refine squeeze_zero (fun _ => norm_nonneg _) hbound_l ?_
    simpa using ((hgrad_S_tendsto m w_tot_lim).comp hφ.tendsto_atTop).const_mul (Real.sqrt 2 * B)
  -- `CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m → CForm lam w_lim Xp_lim w_lim Xp_lim m`
  have hC_lim_l : Tendsto
      (fun ℓ => CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m)
      atTop (𝓝 (CForm lam w_lim Xp_lim w_lim Xp_lim m)) := by
    unfold CForm
    exact ((ip_right_tendsto (hw_weak (m + 1)) (Xp_lim m)).const_mul _).sub
      ((ip_right_tendsto (hXp_weak m) (w_lim (m + 1))).const_mul _)
  have hrhs_l : Tendsto
      (fun ℓ => ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ)) -
          CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m)
      atTop (𝓝 (0 - CForm lam w_lim Xp_lim w_lim Xp_lim m)) :=
    hAg_lim.sub hC_lim_l
  rw [zero_sub] at hrhs_l
  have heq_l : (fun ℓ => 2 * ip (D_lim m) (D_m m (φ ℓ)) -
      2 * (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
            ip (Xp_lim (k + m + 2)) (Xp_n (φ ℓ) (k + m + 2)))) =
    (fun ℓ => ip (L_m_S m (φ ℓ) w_tot_lim) (A_g (φ ℓ)) -
      CForm lam w_lim Xp_lim (w_n (φ ℓ)) (Xp_n (φ ℓ)) m) :=
    funext hstep1
  rw [heq_l] at hlhs_l
  have hB2_complex :
      2 * ip (D_lim m) (D_lim m) -
        2 * (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) *
              ip (Xp_lim (k + m + 2)) (Xp_lim (k + m + 2))) =
      - CForm lam w_lim Xp_lim w_lim Xp_lim m :=
    tendsto_nhds_unique hlhs_l hrhs_l
  -- Simplify via `ip_self_eq_norm_sq` and `CForm_diag` and take real parts!
  rw [ip_self_eq_norm_sq, CForm_diag] at hB2_complex
  have hR_real :
      (∑' k : ℕ, ((r (k + m + 2) : ℝ) : ℂ) * ip (Xp_lim (k + m + 2)) (Xp_lim (k + m + 2))) =
      ((∑' k : ℕ, r (k + m + 2) * ‖Xp_lim (k + m + 2)‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ k : ℕ,
        ((r (k + m + 2) : ℝ) : ℂ) * ip (Xp_lim (k + m + 2)) (Xp_lim (k + m + 2)) =
        ((r (k + m + 2) * ‖Xp_lim (k + m + 2)‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [ip_self_eq_norm_sq]
      push_cast; ring
    simp_rw [hterm]
    exact (Complex.ofReal_tsum _).symm
  rw [hR_real, ← Complex.ofReal_pow] at hB2_complex
  have hre := congrArg Complex.re hB2_complex
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, sub_zero] at hre
  linarith

/-- Direct `d = 3` specialization of Proposition 4.3 with `r = PolyhedralBilliards.PestovCore.r3`. -/
theorem proposition_4_3_two_radius_B2_d3
    {H H_tot H_A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot] [CompleteSpace H_tot]
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
    (ℋ : ℕ → Type*)
    [∀ m, NormedAddCommGroup (ℋ m)] [∀ m, InnerProductSpace ℂ (ℋ m)] [∀ m, CompleteSpace (ℋ m)]
    (lam M_s H_w B : ℝ) (hMs : 0 ≤ M_s) (hHw : 0 ≤ H_w) (hB : 0 ≤ B)
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (w_tot : ℕ → H_tot) (hw_tot_bound : ∀ n, ‖w_tot n‖ ≤ H_w)
    (w_n Xp_n : ℕ → ℕ → H)
    (hw_bound : ∀ n j, ‖w_n n j‖ ≤ H_w)
    (hXp_bound : ∀ n j, ‖Xp_n n j‖ ≤ M_s)
    (D_m : ∀ m, ℕ → ℋ m) (hD_bound : ∀ m n, ‖D_m m n‖ ≤ M_s)
    (A_w A_g : ℕ → H_A) (L_m_w : ℕ → ℕ → H_A) (L_m_S : ℕ → ℕ → H_tot →L[ℂ] H_A)
    (hAw_bound : ∀ n, ‖A_w n‖ ≤ B * ε n) (hAg_bound : ∀ ℓ, ‖A_g ℓ‖ ≤ B * ε ℓ)
    (grad_S : ℕ → ℕ → H_tot → ℝ)
    (hLmS_bound : ∀ m ℓ (u : H_tot), ‖L_m_S m ℓ u‖ ≤ Real.sqrt 2 * grad_S m ℓ u)
    (hgrad_S_tendsto : ∀ m (u : H_tot), Tendsto (fun ℓ => ε ℓ * grad_S m ℓ u) atTop (𝓝 0))
    (htwo_radius : ∀ m n ℓ,
      2 * ip (D_m m n) (D_m m ℓ) -
        2 * (∑' k : ℕ, ((r3 (k + m + 2) : ℝ) : ℂ) *
              ip (Xp_n n (k + m + 2)) (Xp_n ℓ (k + m + 2))) =
      ip (A_w n) (L_m_w m ℓ) +
        ip (L_m_S m ℓ (w_tot n)) (A_g ℓ) -
        CForm lam (w_n n) (Xp_n n) (w_n ℓ) (Xp_n ℓ) m) :
    ∃ (φ : ℕ → ℕ) (w_tot_lim : H_tot) (w_lim Xp_lim : ℕ → H) (D_lim : ∀ m, ℋ m),
      StrictMono φ ∧
      ‖w_tot_lim‖ ≤ H_w ∧
      (∀ j, ‖w_lim j‖ ≤ H_w) ∧
      (∀ j, ‖Xp_lim j‖ ≤ M_s) ∧
      (∀ m, ‖D_lim m‖ ≤ M_s) ∧
      (∀ z : H_tot, Tendsto (fun n => ⟪z, w_tot (φ n)⟫_ℂ) atTop (𝓝 ⟪z, w_tot_lim⟫_ℂ)) ∧
      (∀ j (z : H), Tendsto (fun n => ⟪z, w_n (φ n) j⟫_ℂ) atTop (𝓝 ⟪z, w_lim j⟫_ℂ)) ∧
      (∀ j (z : H), Tendsto (fun n => ⟪z, Xp_n (φ n) j⟫_ℂ) atTop (𝓝 ⟪z, Xp_lim j⟫_ℂ)) ∧
      (∀ m (z : ℋ m), Tendsto (fun n => ⟪z, D_m m (φ n)⟫_ℂ) atTop (𝓝 ⟪z, D_lim m⟫_ℂ)) ∧
      (∀ m : ℕ,
        ‖D_lim m‖ ^ 2 - ∑' k : ℕ, r3 (k + m + 2) * ‖Xp_lim (k + m + 2)‖ ^ 2 =
          (ip ((Complex.I * (lam : ℂ)) • w_lim (m + 1)) (Xp_lim m)).re) :=
  proposition_4_3_two_radius_B2 ℋ lam M_s H_w B hMs hHw hB ε hε_pos hε_zero
    r3 (fun k hk => r3_nonneg k (by omega)) r3_summable
    w_tot hw_tot_bound w_n Xp_n hw_bound hXp_bound D_m hD_bound
    A_w A_g L_m_w L_m_S hAw_bound hAg_bound grad_S hLmS_bound hgrad_S_tendsto htwo_radius

end Proposition43

/-! ## Section 4: Lemma 4.4 — Mode-by-Mode Logarithmic-Capacity `H^{1,0}` Transfer -/

section Lemma44

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

omit [NormedSpace ℂ E] in
/-- Helper: if `0 ≤ ψ_n ≤ 1` a.e., `ψ_n → 1` a.e., and `v ∈ L^2(μ; E)`, then
    `(ψ_n - 1) • v → 0` strongly in `L^2(μ; E)` (both in `eLpNorm` and in `∫ ‖·‖²`). -/
lemma l2_cutoff_smul_tendsto_zero (ψ : ℕ → X → ℝ) (v : X → E)
    (hψ_meas : ∀ n, AEStronglyMeasurable (ψ n) μ)
    (hψ_bounds : ∀ n, ∀ᵐ x ∂μ, 0 ≤ ψ n x ∧ ψ n x ≤ 1)
    (hψ_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 1))
    (hv : MemLp v 2 μ) :
    Tendsto (fun n => eLpNorm (fun x => (ψ n x - 1 : ℝ) • v x) 2 μ) atTop (𝓝 0) := by
  have hint_dom : Integrable (fun x => ‖v x‖ ^ 2) μ := hv.integrable_norm_pow (by norm_num)
  have hmeas_n : ∀ n, AEStronglyMeasurable (fun x => ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2) μ := by
    intro n
    have h1 : AEStronglyMeasurable (fun x => (ψ n x - 1 : ℝ) • v x) μ :=
      ((hψ_meas n).sub aestronglyMeasurable_const).smul hv.aestronglyMeasurable
    exact (h1.norm).pow 2
  have hdom_n : ∀ n, ∀ᵐ x ∂μ, ‖‖(ψ n x - 1 : ℝ) • v x‖ ^ 2‖ ≤ ‖v x‖ ^ 2 := by
    intro n
    filter_upwards [hψ_bounds n] with x ⟨h0, h1⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
    have habs : |ψ n x - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have habs2 : |ψ n x - 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ψ n x - 1)]
    nlinarith [sq_nonneg ‖v x‖]
  have hlim_ae : ∀ᵐ x ∂μ, Tendsto (fun n => ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hψ_tendsto] with x hx
    have hsub : Tendsto (fun n => ψ n x - 1) atTop (𝓝 (1 - 1)) := hx.sub tendsto_const_nhds
    rw [sub_self] at hsub
    have hsmul : Tendsto (fun n => (ψ n x - 1 : ℝ) • v x) atTop (𝓝 ((0 : ℝ) • v x)) :=
      hsub.smul_const (v x)
    rw [zero_smul] at hsmul
    simpa using (hsmul.norm.pow 2)
  have hint_zero : Tendsto (fun n => ∫ x, ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖v x‖ ^ 2)
      hmeas_n hint_dom hdom_n hlim_ae
  -- Convert `∫ ‖f_n‖² → 0` to `eLpNorm f_n 2 μ → 0`
  have heLp_eq : ∀ n, eLpNorm (fun x => (ψ n x - 1 : ℝ) • v x) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2 ∂μ)) := by
    intro n
    have hmem_n : MemLp (fun x => (ψ n x - 1 : ℝ) • v x) 2 μ := by
      refine hv.of_le (((hψ_meas n).sub aestronglyMeasurable_const).smul hv.aestronglyMeasurable) ?_
      filter_upwards [hψ_bounds n] with x ⟨h0, h1⟩
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |ψ n x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [norm_nonneg (v x)]
    have hsq : eLpNorm (fun x => (ψ n x - 1 : ℝ) • v x) 2 μ ^ 2 =
        ENNReal.ofReal (∫ x, ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2 ∂μ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hmem_n.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      rw [ofReal_integral_eq_lintegral_ofReal
        (hmem_n.integrable_norm_pow (by norm_num))
        (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1; ext x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hne_top : eLpNorm (fun x => (ψ n x - 1 : ℝ) • v x) 2 μ ≠ ∞ := hmem_n.eLpNorm_lt_top.ne
    have htoReal_sq : (eLpNorm (fun x => (ψ n x - 1 : ℝ) • v x) 2 μ).toReal ^ 2 =
        ∫ x, ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2 ∂μ := by
      rw [← ENNReal.toReal_pow, hsq, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    rw [← ENNReal.ofReal_toReal hne_top, ← htoReal_sq, Real.sqrt_sq ENNReal.toReal_nonneg]
  simp_rw [heLp_eq]
  have hsqrt : Tendsto (fun n => Real.sqrt (∫ x, ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hint_zero
    simpa [Function.comp_def] using h
  have hof : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (∫ x, ‖(ψ n x - 1 : ℝ) • v x‖ ^ 2 ∂μ)))
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
    simpa [Function.comp_def] using h
  exact hof

/-- **Lemma 4.4(a):** `ψ_n u → u` strongly in `L^2(μ)`. -/
theorem lemma_4_4_l2_cutoff_tendsto (ψ : ℕ → X → ℝ) (u : X → ℂ)
    (hψ_meas : ∀ n, AEStronglyMeasurable (ψ n) μ)
    (hψ_bounds : ∀ n, ∀ᵐ x ∂μ, 0 ≤ ψ n x ∧ ψ n x ≤ 1)
    (hψ_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 1))
    (hu : MemLp u 2 μ) :
    Tendsto (fun n => eLpNorm (fun x => (ψ n x : ℂ) * u x - u x) 2 μ) atTop (𝓝 0) := by
  have heq : ∀ n, (fun x => (ψ n x : ℂ) * u x - u x) = fun x => (ψ n x - 1 : ℝ) • u x := by
    intro n; ext x
    rw [Complex.real_smul]; push_cast; ring
  simp_rw [heq]
  exact l2_cutoff_smul_tendsto_zero ψ u hψ_meas hψ_bounds hψ_tendsto hu

/-- **Lemma 4.4(b):** Exact `L^2` product-rule inequality
    `‖∇_x (ψ_n u) - ∇_x u‖_2 ≤ ‖(ψ_n - 1) ∇_x u‖_2 + H ‖∇_x ψ_n‖_2`. -/
theorem lemma_4_4_grad_le (ψ : X → ℝ) (u : X → ℂ) (grad_u grad_ψ : X → E) (H : ℝ) (hH : 0 ≤ H)
    (hu_meas : AEStronglyMeasurable u μ)
    (hgψ_meas : AEStronglyMeasurable grad_ψ μ)
    (hu_bound : ∀ᵐ x ∂μ, ‖u x‖ ≤ H) :
    eLpNorm (fun x => (ψ x : ℝ) • grad_u x + u x • grad_ψ x - grad_u x) 2 μ ≤
      eLpNorm (fun x => (ψ x - 1 : ℝ) • grad_u x) 2 μ +
        ENNReal.ofReal H * eLpNorm grad_ψ 2 μ := by
  have hsplit : (fun x => (ψ x : ℝ) • grad_u x + u x • grad_ψ x - grad_u x) =
      (fun x => (ψ x - 1 : ℝ) • grad_u x) + (fun x => u x • grad_ψ x) := by
    ext x
    simp only [Pi.add_apply, sub_smul, one_smul]
    abel
  rw [hsplit]
  have htri : eLpNorm ((fun x => (ψ x - 1 : ℝ) • grad_u x) + (fun x => u x • grad_ψ x)) 2 μ ≤
      eLpNorm (fun x => (ψ x - 1 : ℝ) • grad_u x) 2 μ + eLpNorm (fun x => u x • grad_ψ x) 2 μ :=
    eLpNorm_add_le one_le_two
  have hterm2 : eLpNorm (fun x => u x • grad_ψ x) 2 μ ≤ ENNReal.ofReal H * eLpNorm grad_ψ 2 μ := by
    have hpt : ∀ᵐ x ∂μ, ‖u x • grad_ψ x‖ ≤ ‖H • grad_ψ x‖ := by
      filter_upwards [hu_bound] with x hx
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hH]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    calc eLpNorm (fun x => u x • grad_ψ x) 2 μ
        ≤ eLpNorm (fun x => H • grad_ψ x) 2 μ := eLpNorm_mono_ae (hu_meas.smul hgψ_meas) hpt
      _ = ‖H‖ₑ * eLpNorm grad_ψ 2 μ := eLpNorm_const_smul H grad_ψ 2 μ
      _ = ENNReal.ofReal H * eLpNorm grad_ψ 2 μ := by
          rw [Real.eNorm_eq_ofReal hH]
  exact htri.trans (add_le_add le_rfl hterm2)

/-- **Lemma 4.4 (`lem:mode-transfer`, bundled):** Mode-by-mode logarithmic-capacity `H^{1,0}`
    transfer: `ψ_n u → u` and `∇_x (ψ_n u) → ∇_x u` strongly in `L^2(μ)`. -/
theorem lemma_4_4_mode_transfer (ψ : ℕ → X → ℝ) (grad_ψ : ℕ → X → E)
    (u : X → ℂ) (grad_u : X → E) (H : ℝ) (hH : 0 ≤ H)
    (hψ_meas : ∀ n, AEStronglyMeasurable (ψ n) μ)
    (hψ_bounds : ∀ n, ∀ᵐ x ∂μ, 0 ≤ ψ n x ∧ ψ n x ≤ 1)
    (hψ_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n => ψ n x) atTop (𝓝 1))
    (hgψ_meas : ∀ n, AEStronglyMeasurable (grad_ψ n) μ)
    (hgψ_tendsto : Tendsto (fun n => eLpNorm (grad_ψ n) 2 μ) atTop (𝓝 0))
    (hu : MemLp u 2 μ) (hu_bound : ∀ᵐ x ∂μ, ‖u x‖ ≤ H)
    (hgu : MemLp grad_u 2 μ) :
    Tendsto (fun n => eLpNorm (fun x => (ψ n x : ℂ) * u x - u x) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => (ψ n x : ℝ) • grad_u x + u x • grad_ψ n x - grad_u x) 2 μ)
      atTop (𝓝 0) := by
  refine ⟨lemma_4_4_l2_cutoff_tendsto ψ u hψ_meas hψ_bounds hψ_tendsto hu, ?_⟩
  have hterm1 : Tendsto (fun n => eLpNorm (fun x => (ψ n x - 1 : ℝ) • grad_u x) 2 μ)
      atTop (𝓝 0) :=
    l2_cutoff_smul_tendsto_zero ψ grad_u hψ_meas hψ_bounds hψ_tendsto hgu
  have hterm2 : Tendsto (fun n => ENNReal.ofReal H * eLpNorm (grad_ψ n) 2 μ) atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal H) hgψ_tendsto
      (Or.inr (ENNReal.ofReal_ne_top (r := H)))
    simpa using hmul
  have hsum : Tendsto
      (fun n => eLpNorm (fun x => (ψ n x - 1 : ℝ) • grad_u x) 2 μ +
          ENNReal.ofReal H * eLpNorm (grad_ψ n) 2 μ)
      atTop (𝓝 (0 + 0)) :=
    hterm1.add hterm2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun n => ?_)
  exact lemma_4_4_grad_le (ψ n) u grad_u (grad_ψ n) H hH hu.aestronglyMeasurable
    (hgψ_meas n) hu_bound

end Lemma44

/-! ## Section 5: Theorem 1.2(a) Closure (All Dimensions `d = 2`, `d = 3`, `d ≥ 4`) & Final Limits -/

section Theorem12a

/-! ### Part 5.1: Explicit `d = 3` Tail Limit `(2J + 2) ∑'_{k ≥ J+1} r3 k → 0` -/

/-- Explicit telescoping bound for `J ≥ 1`:
    `∑' k : ℕ, 1 / (k + J + 1 : ℝ)^3 ≤ 1 / ((J + 1) * J)`. -/
lemma inv_cube_tail_le (J : ℕ) (hJ : 1 ≤ J) :
    ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3)) ≤ 1 / (((J : ℝ) + 1) * (J : ℝ)) := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  -- Telescoping series `t k = 1 / (k + J) - 1 / (k + J + 1)` has sum `1 / J`
  let t : ℕ → ℝ := fun k => 1 / ((k + J : ℕ) : ℝ) - 1 / ((k + J + 1 : ℕ) : ℝ)
  have ht_partial : ∀ N : ℕ, ∑ k ∈ Finset.range N, t k = 1 / (J : ℝ) - 1 / ((N + J : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [t]
      push_cast
      ring
  have ht_hasSum : HasSum t (1 / (J : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [ht_partial]
      have h0 : Tendsto (fun N : ℕ => 1 / ((N + J : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hcomp : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + (J : ℝ))) atTop (𝓝 0) := by
          refine squeeze_zero (fun N => by positivity) (fun N => ?_) h
          have hle : (N : ℝ) + 1 ≤ (N : ℝ) + (J : ℝ) := by
            have : (1 : ℝ) ≤ J := Nat.one_le_cast.mpr hJ
            linarith
          exact one_div_le_one_div_of_le (by positivity) hle
        simpa [Nat.cast_add] using hcomp
      simpa using tendsto_const_nhds.sub h0
    · intro k
      dsimp only [t]
      have hk1 : (0 : ℝ) < (k + J : ℕ) := Nat.cast_pos.mpr (by omega)
      have hle : ((k + J : ℕ) : ℝ) ≤ ((k + J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have := one_div_le_one_div_of_le hk1 hle
      linarith
  have hsum_cube : Summable (fun k : ℕ => 1 / (((k + J + 1 : ℕ) : ℝ) ^ 3)) := by
    have h3 : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift := (summable_nat_add_iff (J + 1)).mpr h3
    refine hshift.congr (fun k => ?_)
    have heq : k + (J + 1) = k + J + 1 := by omega
    rw [heq, one_div]
  have hdom : ∀ k : ℕ, 1 / (((k + J + 1 : ℕ) : ℝ) ^ 3) ≤ (1 / ((J : ℝ) + 1)) * t k := by
    intro k
    dsimp only [t]
    have h1 : (0 : ℝ) < ((k + J : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((k + J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_eq : 1 / ((k + J : ℕ) : ℝ) - 1 / ((k + J + 1 : ℕ) : ℝ) =
        1 / (((k + J : ℕ) : ℝ) * ((k + J + 1 : ℕ) : ℝ)) := by
      have hdiff : ((k + J + 1 : ℕ) : ℝ) - ((k + J : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, hdiff]
    rw [ht_eq, one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hle1 : (J : ℝ) + 1 ≤ ((k + J + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle2 : ((k + J : ℕ) : ℝ) ≤ ((k + J + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hprod : ((J : ℝ) + 1) * ((k + J : ℕ) : ℝ) ≤ ((k + J + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    nlinarith
  calc ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3))
      ≤ ∑' k : ℕ, (1 / ((J : ℝ) + 1)) * t k :=
        hsum_cube.tsum_le_tsum hdom (ht_hasSum.summable.mul_left _)
    _ = (1 / ((J : ℝ) + 1)) * ∑' k : ℕ, t k := tsum_mul_left
    _ = (1 / ((J : ℝ) + 1)) * (1 / (J : ℝ)) := by rw [ht_hasSum.tsum_eq]
    _ = 1 / (((J : ℝ) + 1) * (J : ℝ)) := by rw [one_div_mul_one_div]

/-- Explicit tail limit `(J + 1) * ∑'_{k ≥ J+1} (1 / k^3) → 0` as `J → ∞`. -/
theorem inv_cube_tail_mul_tendsto_zero :
    Tendsto (fun J : ℕ => ((J : ℝ) + 1) * ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun J : ℕ => 1 / (J : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine squeeze_zero' (Eventually.of_forall fun J => ?_) ?_ hinv
  · exact mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
    have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
    calc ((J : ℝ) + 1) * ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3))
        ≤ ((J : ℝ) + 1) * (1 / (((J : ℝ) + 1) * (J : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_cube_tail_le J hJ) hJ1_pos.le
      _ = 1 / (J : ℝ) := by field_simp [hJ1_pos.ne', hJ_pos.ne']

/-- Explicit `d = 3` remainder tail limit `(2J + 2) * ∑'_{k ≥ J+1} r3 k → 0` as `J → ∞`. -/
theorem r3_tail_mul_tendsto_zero :
    Tendsto (fun J : ℕ => (2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun J => ?_) (fun J => ?_) inv_cube_tail_mul_tendsto_zero
  · exact mul_nonneg (by positivity) (tsum_nonneg fun k => r3_nonneg (k + J + 1) (by omega))
  · have hsum_r3 : Summable (fun k : ℕ => r3 (k + J + 1)) := by
      have h := (summable_nat_add_iff (J + 1)).mpr r3_summable
      refine h.congr (fun k => ?_); congr 1
    have hsum_cube : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3))) := by
      have h3 : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      have hshift := ((summable_nat_add_iff (J + 1)).mpr h3).mul_left (1 / 2)
      refine hshift.congr (fun k => ?_)
      have heq : k + (J + 1) = k + J + 1 := by omega
      simp [heq, one_div]
    have hle : ∑' k : ℕ, r3 (k + J + 1) ≤
        (1 / 2 : ℝ) * ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3)) := by
      rw [← tsum_mul_left]
      refine hsum_r3.tsum_le_tsum (fun k => ?_) hsum_cube
      have h := r3_le_inv_two_cube (k + J + 1) (by omega)
      have heq : 1 / (2 * ((k + J + 1 : ℕ) : ℝ) ^ 3) =
          (1 / 2 : ℝ) * (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3)) := by ring
      linarith
    have hfac : 0 ≤ 2 * (J : ℝ) + 2 := by positivity
    calc (2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1)
        ≤ (2 * (J : ℝ) + 2) * ((1 / 2 : ℝ) * ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left hle hfac
      _ = ((J : ℝ) + 1) * ∑' k : ℕ, (1 / (((k + J + 1 : ℕ) : ℝ) ^ 3)) := by ring

/-- From `(P2)` and `0 ≤ perp k`, derive `0 ≤ a k - b k` for all `d ≥ 4` and `k ≥ 1`. -/
lemma diff_nonneg_of_P2_d_ge_4 (d k : ℕ) (hd : 4 ≤ d) (hk : 1 ≤ k) (a b p : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hP2 : p = ((k : ℝ) * (2 * k + d) / (k + 1)) * a -
               (((k : ℝ) + d - 2) * (2 * k + d - 4) / (k + d - 3)) * b) :
    0 ≤ a - b := by
  have hP3 := pestov_P2_to_P3 d k (by omega) hk a b p hP2
  have hdR : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h1 : 0 < (k : ℝ) + 1 := by linarith
  have h2 : 0 < (k : ℝ) + d - 2 := by linarith
  have h3 : 0 < 2 * (k : ℝ) + d - 4 := by linarith
  have h4 : 0 ≤ (k : ℝ) + d - 3 := by linarith
  have hrhs_nn : 0 ≤ (((k : ℝ) + d - 3) / (((k : ℝ) + d - 2) * (2 * k + d - 4))) * p := by
    positivity
  have hcoeff_nn : 0 ≤ ((d : ℝ) - 4) * ((d : ℝ) - 2) /
      (((k : ℝ) + 1) * ((k : ℝ) + d - 2) * (2 * k + d - 4)) := by
    have h4a : 0 ≤ (d : ℝ) - 4 := by linarith
    have h4b : 0 ≤ (d : ℝ) - 2 := by linarith
    positivity
  nlinarith

/-- From `(P2)` at `d = 3` and `0 ≤ perp k`, derive `-(r3 k * a) ≤ a - b` for all `k ≥ 1`. -/
lemma diff_ge_neg_r3_of_P2_d3 (k : ℕ) (hk : 1 ≤ k) (a b p : ℝ) (hp : 0 ≤ p)
    (hP2 : p = ((k : ℝ) * (2 * k + 3) / (k + 1)) * a -
               (((k : ℝ) + 1) * (2 * k - 1) / (k : ℝ)) * b) :
    -(r3 k * a) ≤ a - b := by
  have hP3 := pestov_P3_d3 k hk a b p hP2
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hden : 0 < ((k : ℝ) + 1) * (2 * k - 1) := by nlinarith
  have hrhs_nn : 0 ≤ ((k : ℝ) / (((k : ℝ) + 1) * (2 * k - 1))) * p := by positivity
  unfold r3
  linarith

/-! ### Part 5.2: Closure of Theorem 1.2(a) in All Dimensions `d = 2`, `d = 3`, `d ≥ 4` -/

section DimensionClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Helper: boundary term `Re ⟨i λ w_{J+1}, X_+ w_J⟩ → 0` as `J → ∞` when `∑ ‖w_j‖² < ∞` and
    `‖X_+ w_J‖² ≤ M_s²`. -/
lemma boundary_term_tendsto_zero (lam M_s : ℝ) (hMs : 0 ≤ M_s) (w Xp : ℕ → H)
    (hbound : ∀ k, ‖Xp k‖ ^ 2 ≤ M_s ^ 2)
    (hw_sum : Summable (fun j => ‖w j‖ ^ 2)) :
    Tendsto (fun J : ℕ => (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re) atTop (𝓝 0) := by
  have hXp_le : ∀ k, ‖Xp k‖ ≤ M_s := fun k => by
    have := hbound k
    nlinarith [norm_nonneg (Xp k)]
  have hw_zero : Tendsto (fun J : ℕ => ‖w (J + 1)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun J : ℕ => ‖w (J + 1)‖ ^ 2) atTop (𝓝 0) :=
      (hw_sum.tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
    have hrt : Tendsto (fun J : ℕ => Real.sqrt (‖w (J + 1)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_)
    (by simpa using hw_zero.const_mul (|lam| * M_s))
  rw [Real.norm_eq_abs]
  calc |(ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re|
      ≤ ‖ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Xp J‖ * ‖(Complex.I * (lam : ℂ)) • w (J + 1)‖ := by
        unfold ip; exact norm_inner_le_norm _ _
    _ = ‖Xp J‖ * (|lam| * ‖w (J + 1)‖) := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ M_s * (|lam| * ‖w (J + 1)‖) :=
        mul_le_mul_of_nonneg_right (hXp_le J) (mul_nonneg (abs_nonneg lam) (norm_nonneg _))
    _ = |lam| * M_s * ‖w (J + 1)‖ := by ring

/-- **Theorem 1.2(a) Closure — Case `d = 2`:**
    Applies `PestovCore.finite_M_step_B_d2` + `PestovCore.finite_M_rhs` + `PestovCore.mode_ibp_real`,
    sends `J → ∞`, proves `∑' j, grad j ≤ λ² ‖w‖²`, and concludes `perp_total = 0`. -/
theorem theorem_1_2_a_closure_d2 (lam M_s perp_total : ℝ) (hMs : 0 ≤ M_s)
    (w Xp Xm : ℕ → H) (grad : ℕ → ℝ)
    (hg0 : grad 0 = 2 * ‖Xp 0‖ ^ 2)
    (hgj : ∀ j ≥ 1, grad j = 4 * ‖Xp j‖ ^ 2)
    (hB2 : ∀ m : ℕ, ‖Xp m‖ ^ 2 + ‖Xp (m + 1)‖ ^ 2 =
      (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re)
    (hadj : ∀ m : ℕ, ip (w (m + 1)) (Xp m) = -ip (Xm (m + 1)) (w m))
    (heig0 : Xm 1 = (Complex.I * (lam : ℂ)) • w 0)
    (heig : ∀ j ≥ 1, Xp (j - 1) + Xm (j + 1) = (Complex.I * (lam : ℂ)) • w j)
    (hbound : ∀ k, ‖Xp k‖ ^ 2 ≤ M_s ^ 2)
    (hw_sum : Summable (fun j => ‖w j‖ ^ 2))
    (hpythag : perp_total + lam ^ 2 * (∑' j, ‖w j‖ ^ 2) = ∑' j, grad j)
    (hperp_nonneg : 0 ≤ perp_total) :
    Summable grad ∧ (∑' j, grad j ≤ lam ^ 2 * ∑' j, ‖w j‖ ^ 2) ∧ perp_total = 0 := by
  set a : ℕ → ℝ := fun k => ‖Xp k‖ ^ 2
  set W : ℝ := ∑' j, ‖w j‖ ^ 2
  have hibp : ∀ m, (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re =
      (ip ((Complex.I * (lam : ℂ)) • w m) (Xm (m + 1))).re :=
    fun m => mode_ibp_real lam w Xp Xm m (hadj m)
  have hgrad_nn : ∀ j, 0 ≤ grad j := by
    intro j
    rcases j with _ | j
    · rw [hg0]; positivity
    · rw [hgj (j + 1) (by omega)]; positivity
  have hstep : ∀ J : ℕ,
      ∑ j ∈ Finset.range (J + 1), grad j ≤
        lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
          (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re := by
    intro J
    have hL := finite_M_step_B_d2 a grad hg0 hgj J
    have hR := finite_M_rhs lam w Xp Xm hibp heig0 heig J
    have heq : ∑ m ∈ Finset.range (J + 1), (a m + a (m + 1)) =
        ∑ m ∈ Finset.range (J + 1), (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re :=
      Finset.sum_congr rfl fun m _ => hB2 m
    have ha_nn : 0 ≤ a (J + 1) := sq_nonneg _
    linarith
  have hrhs_tendsto : Tendsto
      (fun J : ℕ => lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
        (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re)
      atTop (𝓝 (lam ^ 2 * W)) := by
    have h1 : Tendsto (fun J : ℕ => lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2)
        atTop (𝓝 (lam ^ 2 * W)) :=
      ((hw_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul (lam ^ 2)
    simpa using h1.add (boundary_term_tendsto_zero lam M_s hMs w Xp hbound hw_sum)
  -- Partial sums of `grad` are bounded above, hence `Summable grad`
  rcases Metric.tendsto_atTop.mp hrhs_tendsto 1 one_pos with ⟨N₀, hN₀⟩
  let B₀ : ℝ := max (lam ^ 2 * W + 1)
    (Finset.sup' (Finset.range (N₀ + 1)) ⟨0, by simp⟩ (fun n => ∑ j ∈ Finset.range n, grad j))
  have hsum_grad : Summable grad := by
    refine summable_of_sum_range_le hgrad_nn (c := B₀) (fun n => ?_)
    by_cases hn : n ≤ N₀
    · exact le_trans (Finset.le_sup' (f := fun k => ∑ j ∈ Finset.range k, grad j)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    · rcases n with _ | J
      · omega
      · have hJ : N₀ ≤ J := by omega
        have hclose := hN₀ J hJ
        rw [Real.dist_eq] at hclose
        have hrhs_le : lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
            (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re ≤ lam ^ 2 * W + 1 := by
          linarith [(le_abs_self _).trans hclose.le]
        exact ((hstep J).trans hrhs_le).trans (le_max_left _ _)
  have htsum_le : ∑' j, grad j ≤ lam ^ 2 * W := by
    have hlhs_tendsto : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1), grad j)
        atTop (𝓝 (∑' j, grad j)) :=
      (hsum_grad.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall hstep)
  exact ⟨hsum_grad, htsum_le, by linarith⟩

/-- **Theorem 1.2(a) Closure — Case `d ≥ 4`:**
    Applies `PestovCore.finite_M_step_B_d_ge_3` + `PestovCore.finite_M_rhs` + nonnegativity of tail
    `a_k - b_k ≥ 0`, sends `J → ∞` to deduce `(4.8)`, and applies
    `PestovCore.step2_parseval_cancellation` to conclude `perp_total = 0`. -/
theorem theorem_1_2_a_closure_d_ge_4 (d : ℕ) (hd : 4 ≤ d) (lam M_s perp_total : ℝ) (hMs : 0 ≤ M_s)
    (w Xp Xm : ℕ → H) (perp : ℕ → ℝ)
    (hb0 : ‖Xm 0‖ ^ 2 = 0)
    (hperp_nn : ∀ k, 0 ≤ perp k)
    (hP1 : ∀ k : ℕ, perp k =
      (2 * (k : ℝ) + (d : ℝ) - 1) * ‖Xp k‖ ^ 2 - (2 * (k : ℝ) + (d : ℝ) - 3) * ‖Xm k‖ ^ 2)
    (hdiff_nn : ∀ k ≥ 2, 0 ≤ ‖Xp k‖ ^ 2 - ‖Xm k‖ ^ 2)
    (hdiff_sum : Summable (fun k => ‖Xp (k + 2)‖ ^ 2 - ‖Xm (k + 2)‖ ^ 2))
    (hB2 : ∀ m : ℕ,
      ‖Xp m‖ ^ 2 + ‖Xp (m + 1)‖ ^ 2 +
        (∑' k, (‖Xp (k + m + 2)‖ ^ 2 - ‖Xm (k + m + 2)‖ ^ 2)) =
      (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re)
    (hadj : ∀ m : ℕ, ip (w (m + 1)) (Xp m) = -ip (Xm (m + 1)) (w m))
    (heig0 : Xm 1 = (Complex.I * (lam : ℂ)) • w 0)
    (heig : ∀ j ≥ 1, Xp (j - 1) + Xm (j + 1) = (Complex.I * (lam : ℂ)) • w j)
    (hbound : ∀ k, ‖Xp k‖ ^ 2 ≤ M_s ^ 2)
    (hw_sum : Summable (fun j => ‖w j‖ ^ 2))
    (hpythag : perp_total + lam ^ 2 * (∑' j, ‖w j‖ ^ 2) =
      ∑' k, (perp k + ‖Xp k‖ ^ 2 + ‖Xm k‖ ^ 2))
    (hperp_total_nn : 0 ≤ perp_total) :
    Summable perp ∧ Summable (fun k => ‖Xm k‖ ^ 2) ∧ Summable (fun k => ‖Xp k‖ ^ 2) ∧
    (∑' k, perp k) + 2 * (∑' k, ‖Xm k‖ ^ 2) ≤ lam ^ 2 * (∑' j, ‖w j‖ ^ 2) ∧
    (∑' k, ‖Xp k‖ ^ 2 = ∑' k, ‖Xm k‖ ^ 2) ∧ perp_total = 0 := by
  set a : ℕ → ℝ := fun k => ‖Xp k‖ ^ 2
  set b : ℕ → ℝ := fun k => ‖Xm k‖ ^ 2
  set W : ℝ := ∑' j, ‖w j‖ ^ 2
  set T : ℕ → ℝ := fun m => ∑' k, (a (k + m + 2) - b (k + m + 2))
  have hibp : ∀ m, (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re =
      (ip ((Complex.I * (lam : ℂ)) • w m) (Xm (m + 1))).re :=
    fun m => mode_ibp_real lam w Xp Xm m (hadj m)
  have hT_sum : ∀ m : ℕ, Summable (fun k => a (k + m + 2) - b (k + m + 2)) := by
    intro m
    have h := (summable_nat_add_iff m).mpr hdiff_sum
    refine h.congr (fun k => ?_)
    dsimp only [a, b]
  have hT_shift : ∀ m : ℕ, T m = (a (m + 2) - b (m + 2)) + T (m + 1) := by
    intro m
    dsimp only [T]
    have h := (hT_sum m).tsum_eq_zero_add
    have heq : (∑' k, (a (k + 1 + m + 2) - b (k + 1 + m + 2))) =
        ∑' k, (a (k + (m + 1) + 2) - b (k + (m + 1) + 2)) :=
      tsum_congr fun k => by congr 1 <;> congr 1 <;> omega
    rw [h, zero_add, heq]
  -- `m = 0` balance: `E 0 = b 1`
  have hm0 : a 0 + a 1 + T 0 = b 1 := by
    have h0 := hB2 0
    have hr := m0_rhs lam w Xp Xm (hibp 0) heig0
    dsimp only [T, a, b] at h0 ⊢
    simp only [add_zero] at h0 ⊢
    linarith [hr.1, hr.2]
  -- Step B inequality for every `J ≥ 1`
  have hstep : ∀ J ≥ 1,
      ∑ k ∈ Finset.range (J + 1), (perp k + 2 * b k) ≤
        lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
          (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re := by
    intro J hJ
    have hL := finite_M_step_B_d_ge_3 (d : ℝ) a b perp T hb0 hP1 hT_shift J
    have hR := finite_M_rhs lam w Xp Xm hibp heig0 heig J
    have heq : ∑ m ∈ Finset.range (J + 1), (a m + a (m + 1) + T m) =
        ∑ m ∈ Finset.range (J + 1), (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re :=
      Finset.sum_congr rfl fun m _ => hB2 m
    -- Replace `∑_{k ∈ Ico 1 (J+1)} b k` with `∑_{k ∈ range (J+1)} b k` since `b 0 = 0`
    have hb_ico : ∑ k ∈ Finset.Ico 1 (J + 1), b k = ∑ k ∈ Finset.range (J + 1), b k := by
      have hsplit : Finset.range (J + 1) = insert 0 (Finset.Ico 1 (J + 1)) := by
        ext x; simp [Finset.mem_Ico]; omega
      have hb0' : b 0 = 0 := hb0
      rw [hsplit, Finset.sum_insert (by simp), hb0', zero_add]
    have htail_nn : 0 ≤ (a (J + 1) - b (J + 1)) + T J := by
      have h1 : 0 ≤ a (J + 1) - b (J + 1) := hdiff_nn (J + 1) (by omega)
      have h2 : 0 ≤ T J := tsum_nonneg fun k => hdiff_nn (k + J + 2) (by omega)
      linarith
    have hcoeff_nn : 0 ≤ 2 * (J : ℝ) + (d : ℝ) - 1 := by
      have hdR : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
      linarith [Nat.cast_nonneg (α := ℝ) J]
    have hmul_nn : 0 ≤ (2 * (J : ℝ) + (d : ℝ) - 1) * ((a (J + 1) - b (J + 1)) + T J) :=
      mul_nonneg hcoeff_nn htail_nn
    have hbJ1_nn : 0 ≤ b (J + 1) := sq_nonneg _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only at hL
    rw [hm0, hb_ico, heq] at hL
    linarith
  have hrhs_tendsto : Tendsto
      (fun J : ℕ => lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
        (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re)
      atTop (𝓝 (lam ^ 2 * W)) := by
    have h1 : Tendsto (fun J : ℕ => lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2)
        atTop (𝓝 (lam ^ 2 * W)) :=
      ((hw_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul (lam ^ 2)
    simpa using h1.add (boundary_term_tendsto_zero lam M_s hMs w Xp hbound hw_sum)
  have hterm_nn : ∀ k, 0 ≤ perp k + 2 * b k := fun k => by
    have := hperp_nn k; have : 0 ≤ b k := sq_nonneg _; linarith
  -- Partial sums of `perp + 2 b` are bounded above, hence `Summable (perp + 2 b)`
  rcases Metric.tendsto_atTop.mp hrhs_tendsto 1 one_pos with ⟨N₀, hN₀⟩
  let N₁ : ℕ := max N₀ 1
  let B₀ : ℝ := max (lam ^ 2 * W + 1)
    (Finset.sup' (Finset.range (N₁ + 2)) ⟨0, by simp⟩
      (fun n => ∑ k ∈ Finset.range n, (perp k + 2 * b k)))
  have hsum_pb : Summable (fun k => perp k + 2 * b k) := by
    refine summable_of_sum_range_le hterm_nn (c := B₀) (fun n => ?_)
    by_cases hn : n ≤ N₁ + 1
    · exact le_trans (Finset.le_sup' (f := fun m => ∑ k ∈ Finset.range m, (perp k + 2 * b k))
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    · rcases n with _ | J
      · omega
      · have hJ1 : 1 ≤ J := by omega
        have hJN0 : N₀ ≤ J := by omega
        have hclose := hN₀ J hJN0
        rw [Real.dist_eq] at hclose
        have hrhs_le : lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
            (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re ≤ lam ^ 2 * W + 1 := by
          linarith [(le_abs_self _).trans hclose.le]
        exact ((hstep J hJ1).trans hrhs_le).trans (le_max_left _ _)
  have hsum_perp : Summable perp :=
    Summable.of_nonneg_of_le hperp_nn (fun k => by have : 0 ≤ b k := sq_nonneg _; linarith) hsum_pb
  have hsum_2b : Summable (fun k => 2 * b k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by linarith [hperp_nn k]) hsum_pb
  have hsum_b : Summable b := by
    simpa [mul_comm] using hsum_2b.mul_left (1 / 2 : ℝ)
  have h48 : (∑' k, perp k) + 2 * (∑' k, b k) ≤ lam ^ 2 * W := by
    have hlhs_tendsto : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range (J + 1), (perp k + 2 * b k))
        atTop (𝓝 (∑' k, (perp k + 2 * b k))) :=
      (hsum_pb.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hle := le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
      (by filter_upwards [eventually_ge_atTop 1] with J hJ; exact hstep J hJ)
    rw [hsum_perp.tsum_add hsum_2b, tsum_mul_left] at hle
    exact hle
  have hm0' : a 0 + a 1 + (∑' k, (a (k + 2) - b (k + 2))) = b 1 := by
    simpa [T] using hm0
  rcases step2_parseval_cancellation lam W perp_total a b perp hb0 hsum_perp hsum_b hdiff_sum
    h48 hm0' hpythag hperp_total_nn with ⟨hsum_a, ha_eq_b, hperp_zero⟩
  exact ⟨hsum_perp, hsum_b, hsum_a, h48, ha_eq_b, hperp_zero⟩

/-- **Theorem 1.2(a) Closure — Case `d = 3`:**
    Applies `PestovCore.finite_M_step_B_d_ge_3` + `PestovCore.finite_M_rhs`, bounds the negative
    tail by `M_s² * (2J + 2) * ∑'_{k ≥ J+1} r3 k → 0` (via `r3_tail_mul_tendsto_zero`),
    deduces `(4.8)`, and applies `PestovCore.step2_parseval_cancellation` to conclude
    `perp_total = 0`. -/
theorem theorem_1_2_a_closure_d3 (lam M_s perp_total : ℝ) (hMs : 0 ≤ M_s)
    (w Xp Xm : ℕ → H) (perp : ℕ → ℝ)
    (hb0 : ‖Xm 0‖ ^ 2 = 0)
    (hperp_nn : ∀ k, 0 ≤ perp k)
    (hP1 : ∀ k : ℕ, perp k =
      (2 * (k : ℝ) + 3 - 1) * ‖Xp k‖ ^ 2 - (2 * (k : ℝ) + 3 - 3) * ‖Xm k‖ ^ 2)
    (hP3_ge : ∀ k ≥ 1, -(r3 k * ‖Xp k‖ ^ 2) ≤ ‖Xp k‖ ^ 2 - ‖Xm k‖ ^ 2)
    (hdiff_sum : Summable (fun k => ‖Xp (k + 2)‖ ^ 2 - ‖Xm (k + 2)‖ ^ 2))
    (hB2 : ∀ m : ℕ,
      ‖Xp m‖ ^ 2 + ‖Xp (m + 1)‖ ^ 2 +
        (∑' k, (‖Xp (k + m + 2)‖ ^ 2 - ‖Xm (k + m + 2)‖ ^ 2)) =
      (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re)
    (hadj : ∀ m : ℕ, ip (w (m + 1)) (Xp m) = -ip (Xm (m + 1)) (w m))
    (heig0 : Xm 1 = (Complex.I * (lam : ℂ)) • w 0)
    (heig : ∀ j ≥ 1, Xp (j - 1) + Xm (j + 1) = (Complex.I * (lam : ℂ)) • w j)
    (hbound : ∀ k, ‖Xp k‖ ^ 2 ≤ M_s ^ 2)
    (hw_sum : Summable (fun j => ‖w j‖ ^ 2))
    (hpythag : perp_total + lam ^ 2 * (∑' j, ‖w j‖ ^ 2) =
      ∑' k, (perp k + ‖Xp k‖ ^ 2 + ‖Xm k‖ ^ 2))
    (hperp_total_nn : 0 ≤ perp_total) :
    Summable perp ∧ Summable (fun k => ‖Xm k‖ ^ 2) ∧ Summable (fun k => ‖Xp k‖ ^ 2) ∧
    (∑' k, perp k) + 2 * (∑' k, ‖Xm k‖ ^ 2) ≤ lam ^ 2 * (∑' j, ‖w j‖ ^ 2) ∧
    (∑' k, ‖Xp k‖ ^ 2 = ∑' k, ‖Xm k‖ ^ 2) ∧ perp_total = 0 := by
  set a : ℕ → ℝ := fun k => ‖Xp k‖ ^ 2
  set b : ℕ → ℝ := fun k => ‖Xm k‖ ^ 2
  set W : ℝ := ∑' j, ‖w j‖ ^ 2
  set T : ℕ → ℝ := fun m => ∑' k, (a (k + m + 2) - b (k + m + 2))
  have hibp : ∀ m, (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re =
      (ip ((Complex.I * (lam : ℂ)) • w m) (Xm (m + 1))).re :=
    fun m => mode_ibp_real lam w Xp Xm m (hadj m)
  have hT_sum : ∀ m : ℕ, Summable (fun k => a (k + m + 2) - b (k + m + 2)) := by
    intro m
    have h := (summable_nat_add_iff m).mpr hdiff_sum
    refine h.congr (fun k => ?_)
    dsimp only [a, b]
  have hT_shift : ∀ m : ℕ, T m = (a (m + 2) - b (m + 2)) + T (m + 1) := by
    intro m
    dsimp only [T]
    have h := (hT_sum m).tsum_eq_zero_add
    have heq : (∑' k, (a (k + 1 + m + 2) - b (k + 1 + m + 2))) =
        ∑' k, (a (k + (m + 1) + 2) - b (k + (m + 1) + 2)) :=
      tsum_congr fun k => by congr 1 <;> congr 1 <;> omega
    rw [h, zero_add, heq]
  have hm0 : a 0 + a 1 + T 0 = b 1 := by
    have h0 := hB2 0
    have hr := m0_rhs lam w Xp Xm (hibp 0) heig0
    dsimp only [T, a, b] at h0 ⊢
    simp only [add_zero] at h0 ⊢
    linarith [hr.1, hr.2]
  -- Lower bound on the tail `(a (J + 1) - b (J + 1)) + T J` via `- M_s² * ∑'_{k ≥ J+1} r3 k`
  have htail_lower : ∀ J ≥ 1,
      -(M_s ^ 2 * ∑' k : ℕ, r3 (k + J + 1)) ≤ (a (J + 1) - b (J + 1)) + T J := by
    intro J hJ
    have hsum_tail : Summable (fun k : ℕ => a (k + J + 1) - b (k + J + 1)) := by
      have h := (summable_nat_add_iff (J - 1)).mpr hdiff_sum
      refine h.congr (fun k => ?_)
      have heq : k + (J - 1) + 2 = k + J + 1 := by omega
      rw [heq]
    have hsplit_tail : (a (J + 1) - b (J + 1)) + T J =
        ∑' k : ℕ, (a (k + J + 1) - b (k + J + 1)) := by
      have h := hsum_tail.tsum_eq_zero_add
      dsimp only [T]
      have heq : (∑' k : ℕ, (a (k + 1 + J + 1) - b (k + 1 + J + 1))) =
          ∑' k : ℕ, (a (k + J + 2) - b (k + J + 2)) := by
        congr 1; ext k; congr 1 <;> congr 1 <;> omega
      simp only [zero_add] at h
      linarith
    rw [hsplit_tail, ← tsum_mul_left, ← tsum_neg]
    have hsum_r3_shift : Summable (fun k : ℕ => -(M_s ^ 2 * r3 (k + J + 1))) := by
      have h := (summable_nat_add_iff (J + 1)).mpr r3_summable
      have h' : Summable (fun k : ℕ => r3 (k + J + 1)) := by
        refine h.congr (fun k => ?_); congr 1
      exact (h'.mul_left (M_s ^ 2)).neg
    refine hsum_r3_shift.tsum_le_tsum (fun k => ?_) hsum_tail
    have h1 := hP3_ge (k + J + 1) (by omega)
    have h2 : r3 (k + J + 1) * a (k + J + 1) ≤ M_s ^ 2 * r3 (k + J + 1) := by
      rw [mul_comm (M_s ^ 2)]
      exact mul_le_mul_of_nonneg_left (hbound (k + J + 1)) (r3_nonneg (k + J + 1) (by omega))
    linarith
  -- Step B inequality for every `J ≥ 1`
  have hstep : ∀ J ≥ 1,
      ∑ k ∈ Finset.range (J + 1), (perp k + 2 * b k) ≤
        lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
          (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re +
          M_s ^ 2 * ((2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1)) := by
    intro J hJ
    have hL := finite_M_step_B_d_ge_3 (3 : ℝ) a b perp T hb0 hP1 hT_shift J
    have hR := finite_M_rhs lam w Xp Xm hibp heig0 heig J
    have heq : ∑ m ∈ Finset.range (J + 1), (a m + a (m + 1) + T m) =
        ∑ m ∈ Finset.range (J + 1), (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re :=
      Finset.sum_congr rfl fun m _ => hB2 m
    have hb_ico : ∑ k ∈ Finset.Ico 1 (J + 1), b k = ∑ k ∈ Finset.range (J + 1), b k := by
      have hsplit : Finset.range (J + 1) = insert 0 (Finset.Ico 1 (J + 1)) := by
        ext x; simp [Finset.mem_Ico]; omega
      have hb0' : b 0 = 0 := hb0
      rw [hsplit, Finset.sum_insert (by simp), hb0', zero_add]
    have hcoeff_nn : 0 ≤ 2 * (J : ℝ) + 2 := by positivity
    have hmul_tail : -(M_s ^ 2 * ((2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1))) ≤
        (2 * (J : ℝ) + 3 - 1) * ((a (J + 1) - b (J + 1)) + T J) := by
      have h := mul_le_mul_of_nonneg_left (htail_lower J hJ) hcoeff_nn
      linarith
    have hbJ1_nn : 0 ≤ b (J + 1) := sq_nonneg _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only at hL
    rw [hm0, hb_ico, heq] at hL
    linarith
  have hrhs_tendsto : Tendsto
      (fun J : ℕ => lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
        (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re +
        M_s ^ 2 * ((2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1)))
      atTop (𝓝 (lam ^ 2 * W)) := by
    have h1 : Tendsto (fun J : ℕ => lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2)
        atTop (𝓝 (lam ^ 2 * W)) :=
      ((hw_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul (lam ^ 2)
    have h2 := boundary_term_tendsto_zero lam M_s hMs w Xp hbound hw_sum
    have h3 : Tendsto (fun J : ℕ => M_s ^ 2 * ((2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1)))
        atTop (𝓝 0) := by
      simpa using r3_tail_mul_tendsto_zero.const_mul (M_s ^ 2)
    simpa using (h1.add h2).add h3
  have hterm_nn : ∀ k, 0 ≤ perp k + 2 * b k := fun k => by
    have := hperp_nn k; have : 0 ≤ b k := sq_nonneg _; linarith
  rcases Metric.tendsto_atTop.mp hrhs_tendsto 1 one_pos with ⟨N₀, hN₀⟩
  let N₁ : ℕ := max N₀ 1
  let B₀ : ℝ := max (lam ^ 2 * W + 1)
    (Finset.sup' (Finset.range (N₁ + 2)) ⟨0, by simp⟩
      (fun n => ∑ k ∈ Finset.range n, (perp k + 2 * b k)))
  have hsum_pb : Summable (fun k => perp k + 2 * b k) := by
    refine summable_of_sum_range_le hterm_nn (c := B₀) (fun n => ?_)
    by_cases hn : n ≤ N₁ + 1
    · exact le_trans (Finset.le_sup' (f := fun m => ∑ k ∈ Finset.range m, (perp k + 2 * b k))
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    · rcases n with _ | J
      · omega
      · have hJ1 : 1 ≤ J := by omega
        have hJN0 : N₀ ≤ J := by omega
        have hclose := hN₀ J hJN0
        rw [Real.dist_eq] at hclose
        have hrhs_le : lam ^ 2 * ∑ j ∈ Finset.range (J + 1), ‖w j‖ ^ 2 +
            (ip ((Complex.I * (lam : ℂ)) • w (J + 1)) (Xp J)).re +
            M_s ^ 2 * ((2 * (J : ℝ) + 2) * ∑' k : ℕ, r3 (k + J + 1)) ≤ lam ^ 2 * W + 1 := by
          linarith [(le_abs_self _).trans hclose.le]
        exact ((hstep J hJ1).trans hrhs_le).trans (le_max_left _ _)
  have hsum_perp : Summable perp :=
    Summable.of_nonneg_of_le hperp_nn (fun k => by have : 0 ≤ b k := sq_nonneg _; linarith) hsum_pb
  have hsum_2b : Summable (fun k => 2 * b k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by linarith [hperp_nn k]) hsum_pb
  have hsum_b : Summable b := by
    simpa [mul_comm] using hsum_2b.mul_left (1 / 2 : ℝ)
  have h48 : (∑' k, perp k) + 2 * (∑' k, b k) ≤ lam ^ 2 * W := by
    have hlhs_tendsto : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range (J + 1), (perp k + 2 * b k))
        atTop (𝓝 (∑' k, (perp k + 2 * b k))) :=
      (hsum_pb.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hle := le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
      (by filter_upwards [eventually_ge_atTop 1] with J hJ; exact hstep J hJ)
    rw [hsum_perp.tsum_add hsum_2b, tsum_mul_left] at hle
    exact hle
  have hm0' : a 0 + a 1 + (∑' k, (a (k + 2) - b (k + 2))) = b 1 := by
    simpa [T] using hm0
  rcases step2_parseval_cancellation lam W perp_total a b perp hb0 hsum_perp hsum_b hdiff_sum
    h48 hm0' hpythag hperp_total_nn with ⟨hsum_a, ha_eq_b, hperp_zero⟩
  exact ⟨hsum_perp, hsum_b, hsum_a, h48, ha_eq_b, hperp_zero⟩

/-- **Theorem 1.2(a) Closure — Unified All-Dimensions Theorem (`d ≥ 2`):**
    Dispatches cleanly to `d = 2`, `d = 3`, and `d ≥ 4`, concluding `perp_total = 0` in every
    dimension `d ≥ 2` from `(B2)`, `(P1)`, `(P2)`, `mode_ibp_real`, and `Aw = 0`. -/
theorem theorem_1_2_a_closure (d : ℕ) (hd : 2 ≤ d) (lam M_s perp_total : ℝ) (hMs : 0 ≤ M_s)
    (w Xp Xm : ℕ → H) (perp grad : ℕ → ℝ)
    (hb0 : ‖Xm 0‖ ^ 2 = 0)
    (hperp_nn : ∀ k, 0 ≤ perp k)
    (hP1 : ∀ k : ℕ, perp k =
      (2 * (k : ℝ) + (d : ℝ) - 1) * ‖Xp k‖ ^ 2 - (2 * (k : ℝ) + (d : ℝ) - 3) * ‖Xm k‖ ^ 2)
    (hgrad_def : ∀ k : ℕ, grad k = perp k + ‖Xp k‖ ^ 2 + ‖Xm k‖ ^ 2)
    (hP2_d2 : d = 2 → ∀ k ≥ 1, ‖Xp k‖ ^ 2 = ‖Xm k‖ ^ 2)
    (hP2_d_ge_3 : 3 ≤ d → ∀ k ≥ 1,
      perp k = ((k : ℝ) * (2 * k + d) / (k + 1)) * ‖Xp k‖ ^ 2 -
        (((k : ℝ) + d - 2) * (2 * k + d - 4) / (k + d - 3)) * ‖Xm k‖ ^ 2)
    (hdiff_sum : Summable (fun k => ‖Xp (k + 2)‖ ^ 2 - ‖Xm (k + 2)‖ ^ 2))
    (hB2 : ∀ m : ℕ,
      ‖Xp m‖ ^ 2 + ‖Xp (m + 1)‖ ^ 2 +
        (∑' k, (‖Xp (k + m + 2)‖ ^ 2 - ‖Xm (k + m + 2)‖ ^ 2)) =
      (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re)
    (hadj : ∀ m : ℕ, ip (w (m + 1)) (Xp m) = -ip (Xm (m + 1)) (w m))
    (heig0 : Xm 1 = (Complex.I * (lam : ℂ)) • w 0)
    (heig : ∀ j ≥ 1, Xp (j - 1) + Xm (j + 1) = (Complex.I * (lam : ℂ)) • w j)
    (hbound : ∀ k, ‖Xp k‖ ^ 2 ≤ M_s ^ 2)
    (hw_sum : Summable (fun j => ‖w j‖ ^ 2))
    (hpythag : perp_total + lam ^ 2 * (∑' j, ‖w j‖ ^ 2) = ∑' k, grad k)
    (hperp_total_nn : 0 ≤ perp_total) :
    perp_total = 0 := by
  by_cases hd2 : d = 2
  · subst hd2
    have hg0 : grad 0 = 2 * ‖Xp 0‖ ^ 2 := by
      have h0 := hP1 0
      have hg := hgrad_def 0
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_ofNat, hb0] at h0 hg
      linarith
    have hgj : ∀ j ≥ 1, grad j = 4 * ‖Xp j‖ ^ 2 := by
      intro j hj
      have h1 := hP1 j
      have hg := hgrad_def j
      have h2 := hP2_d2 rfl j hj
      push_cast at h1
      rw [← h2] at h1 hg
      linarith
    have hB2_d2 : ∀ m : ℕ, ‖Xp m‖ ^ 2 + ‖Xp (m + 1)‖ ^ 2 =
        (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re := by
      intro m
      have hm := hB2 m
      have hzero : (∑' k, (‖Xp (k + m + 2)‖ ^ 2 - ‖Xm (k + m + 2)‖ ^ 2)) = 0 := by
        have h0 : ∀ k, ‖Xp (k + m + 2)‖ ^ 2 - ‖Xm (k + m + 2)‖ ^ 2 = 0 := fun k => by
          rw [hP2_d2 rfl (k + m + 2) (by omega), sub_self]
        simp_rw [h0, tsum_zero]
      rw [hzero, add_zero] at hm
      exact hm
    exact (theorem_1_2_a_closure_d2 lam M_s perp_total hMs w Xp Xm grad hg0 hgj hB2_d2
      hadj heig0 heig hbound hw_sum hpythag hperp_total_nn).2.2
  · by_cases hd3 : d = 3
    · subst hd3
      have hP1' : ∀ k : ℕ, perp k =
          (2 * (k : ℝ) + 3 - 1) * ‖Xp k‖ ^ 2 - (2 * (k : ℝ) + 3 - 3) * ‖Xm k‖ ^ 2 := by
        intro k; simpa using hP1 k
      have hP3_ge : ∀ k ≥ 1, -(r3 k * ‖Xp k‖ ^ 2) ≤ ‖Xp k‖ ^ 2 - ‖Xm k‖ ^ 2 := by
        intro k hk
        have hP2k := hP2_d_ge_3 (by omega) k hk
        have hP2k' : perp k = ((k : ℝ) * (2 * k + 3) / (k + 1)) * ‖Xp k‖ ^ 2 -
            (((k : ℝ) + 1) * (2 * k - 1) / (k : ℝ)) * ‖Xm k‖ ^ 2 := by
          push_cast at hP2k
          convert hP2k using 1
          ring_nf
        exact diff_ge_neg_r3_of_P2_d3 k hk (‖Xp k‖ ^ 2) (‖Xm k‖ ^ 2) (perp k) (hperp_nn k) hP2k'
      have hpythag' : perp_total + lam ^ 2 * (∑' j, ‖w j‖ ^ 2) =
          ∑' k, (perp k + ‖Xp k‖ ^ 2 + ‖Xm k‖ ^ 2) := by
        simpa only [hgrad_def] using hpythag
      exact (theorem_1_2_a_closure_d3 lam M_s perp_total hMs w Xp Xm perp hb0 hperp_nn
        hP1' hP3_ge hdiff_sum hB2 hadj heig0 heig hbound hw_sum hpythag' hperp_total_nn).2.2.2.2.2
    · have hd4 : 4 ≤ d := by omega
      have hdiff_nn : ∀ k ≥ 2, 0 ≤ ‖Xp k‖ ^ 2 - ‖Xm k‖ ^ 2 := by
        intro k hk
        exact diff_nonneg_of_P2_d_ge_4 d k hd4 (by omega) (‖Xp k‖ ^ 2) (‖Xm k‖ ^ 2) (perp k)
          (sq_nonneg _) (hperp_nn k) (hP2_d_ge_3 (by omega) k (by omega))
      have hpythag' : perp_total + lam ^ 2 * (∑' j, ‖w j‖ ^ 2) =
          ∑' k, (perp k + ‖Xp k‖ ^ 2 + ‖Xm k‖ ^ 2) := by
        simpa only [hgrad_def] using hpythag
      exact (theorem_1_2_a_closure_d_ge_4 d hd4 lam M_s perp_total hMs w Xp Xm perp hb0 hperp_nn
        hP1 hdiff_nn hdiff_sum hB2 hadj heig0 heig hbound hw_sum hpythag' hperp_total_nn).2.2.2.2.2

end DimensionClosure

/-! ### Part 5.3: Final `s ↓ 0` and Truncation `f_N = f 1_{|f| ≤ N} → f` Distributional Limits -/

section DistributionalLimits

variable {SM : Type*} [MeasurableSpace SM] {ν : Measure SM}

/-- Bounded multiplication operator `h ↦ m · h` on `Lp ℂ 2 ν` for an `L^∞`-bounded measurable
    weight `m : SM → ℂ` (e.g., `m z = i λ v_j(z)` with `‖m z‖ ≤ |λ|`). -/
noncomputable def mulBoundedOp (m : SM → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_meas : AEStronglyMeasurable m ν) (hm_bound : ∀ᵐ z ∂ν, ‖m z‖ ≤ C) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  have hmem : ∀ h : Lp ℂ 2 ν, MemLp (fun z => m z * h z) 2 ν := fun h => by
    have hbound_ae : ∀ᵐ z ∂ν, ‖m z * h z‖ ≤ ‖C • h z‖ := by
      filter_upwards [hm_bound] with z hmz
      rw [norm_mul, norm_smul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hmz (norm_nonneg _)
    exact ((Lp.memLp h).const_smul C).of_le (hm_meas.mul (Lp.aestronglyMeasurable h)) hbound_ae
  LinearMap.mkContinuous
    { toFun := fun h => (hmem h).toLp (fun z => m z * h z)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (f + g)), MemLp.coeFn_toLp (hmem f),
          MemLp.coeFn_toLp (hmem g), Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with z h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h4, h5, h2, h3]
        ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (c • f)), MemLp.coeFn_toLp (hmem f),
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hmem f).toLp _)] with z h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
        rw [h1, h3, h4, h2]
        ring }
    C
    (fun h => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def]
      have heLp : eLpNorm ((hmem h).toLp (fun z => m z * h z)) 2 ν ≤
          ENNReal.ofReal C * eLpNorm h 2 ν := by
        rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (hmem h))]
        have hpt : ∀ᵐ z ∂ν, ‖m z * h z‖ ≤ ‖C • h z‖ := by
          filter_upwards [hm_bound] with z hmz
          rw [norm_mul, norm_smul, Real.norm_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right hmz (norm_nonneg _)
        calc eLpNorm (fun z => m z * h z) 2 ν
            ≤ eLpNorm (fun z => C • h z) 2 ν :=
              eLpNorm_mono_ae (hm_meas.mul (Lp.aestronglyMeasurable h)) hpt
          _ = ‖C‖ₑ * eLpNorm h 2 ν := eLpNorm_const_smul C h 2 ν
          _ = ENNReal.ofReal C * eLpNorm h 2 ν := by rw [Real.eNorm_eq_ofReal hC]
      have hne_top : ENNReal.ofReal C * eLpNorm h 2 ν ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h)
      have htoReal := ENNReal.toReal_mono hne_top heLp
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htoReal)

/-- Distributional gradient identity `∂_j h = M_v h` tested against a family `T` of pairs
    `(φ, ∂_j φ)` in `Lp ℂ 2 ν`: `⟪∂_j φ, h⟫_ℂ = - ⟪φ, M_v h⟫_ℂ`. -/
def SatisfiesDistributionalGrad (M_v : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (T : Set (Lp ℂ 2 ν × Lp ℂ 2 ν)) (h : Lp ℂ 2 ν) : Prop :=
  ∀ p ∈ T, ⟪p.2, h⟫_ℂ = -⟪p.1, M_v h⟫_ℂ

/-- **Distributional `L^2` Closure (`s ↓ 0` and `N → ∞`):**
    If `h_i → f` in `Lp ℂ 2 ν` along any nontrivial filter `l` (e.g., `𝓝[>] (0 : ℝ)` for `s ↓ 0`,
    or `atTop` for `N → ∞`) and each `h_i` satisfies `∇_x h_i = i λ v h_i` distributionally,
    then `f` satisfies `∇_x f = i λ v f` distributionally. -/
theorem distributional_grad_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (M_v : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (T : Set (Lp ℂ 2 ν × Lp ℂ 2 ν))
    (h : ι → Lp ℂ 2 ν) (f : Lp ℂ 2 ν)
    (h_tendsto : Tendsto h l (𝓝 f))
    (h_dist : ∀ᶠ i in l, SatisfiesDistributionalGrad M_v T (h i)) :
    SatisfiesDistributionalGrad M_v T f := by
  intro p hp
  have h1 : Tendsto (fun i => ⟪p.2, h i⟫_ℂ) l (𝓝 ⟪p.2, f⟫_ℂ) :=
    ((innerSL ℂ p.2).continuous.tendsto f).comp h_tendsto
  have h2 : Tendsto (fun i => -⟪p.1, M_v (h i)⟫_ℂ) l (𝓝 (-⟪p.1, M_v f⟫_ℂ)) :=
    ((((innerSL ℂ p.1).comp M_v).continuous.neg).tendsto f).comp h_tendsto
  have heq : (fun i => ⟪p.2, h i⟫_ℂ) =ᶠ[l] (fun i => -⟪p.1, M_v (h i)⟫_ℂ) :=
    h_dist.mono fun i hi => hi p hp
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- `L^∞` truncation `f_N = f · 1_{|f| ≤ N}` in `Lp ℂ 2 ν`. -/
lemma lpTrunc_memLp (f : Lp ℂ 2 ν) (N : ℕ) :
    MemLp (fun z => if ‖f z‖ ≤ (N : ℝ) then f z else 0) 2 ν := by
  have hf_meas : AEStronglyMeasurable f ν := Lp.aestronglyMeasurable f
  set f₀ : SM → ℂ := hf_meas.mk f
  have hf₀_meas : Measurable f₀ := hf_meas.stronglyMeasurable_mk.measurable
  have hf_eq : (f : SM → ℂ) =ᵐ[ν] f₀ := hf_meas.ae_eq_mk
  have hset : MeasurableSet { z : SM | ‖f₀ z‖ ≤ (N : ℝ) } :=
    measurableSet_le hf₀_meas.norm measurable_const
  have hind : AEStronglyMeasurable
      ({ z : SM | ‖f₀ z‖ ≤ (N : ℝ) }.indicator f₀) ν :=
    hf₀_meas.aestronglyMeasurable.indicator hset
  have hae_eq : ({ z : SM | ‖f₀ z‖ ≤ (N : ℝ) }.indicator f₀) =ᵐ[ν]
      (fun z => if ‖f z‖ ≤ (N : ℝ) then f z else 0) := by
    filter_upwards [hf_eq] with z hz
    simp only [Set.indicator, Set.mem_ofPred_eq, hz]
  refine (Lp.memLp f).of_le (hind.congr hae_eq) (Eventually.of_forall fun z => ?_)
  split_ifs <;> simp [norm_nonneg]

noncomputable def lpTrunc (f : Lp ℂ 2 ν) (N : ℕ) : Lp ℂ 2 ν :=
  (lpTrunc_memLp f N).toLp (fun z => if ‖f z‖ ≤ (N : ℝ) then f z else 0)

lemma lpTrunc_coeFn (f : Lp ℂ 2 ν) (N : ℕ) :
    (lpTrunc f N : SM → ℂ) =ᵐ[ν] fun z => if ‖f z‖ ≤ (N : ℝ) then f z else 0 :=
  MemLp.coeFn_toLp (lpTrunc_memLp f N)

/-- Truncation `f_N = f 1_{|f| ≤ N}` satisfies the pointwise a.e. `L^∞` bound `‖f_N‖_∞ ≤ N`. -/
theorem lpTrunc_ae_norm_le (f : Lp ℂ 2 ν) (N : ℕ) :
    ∀ᵐ z ∂ν, ‖(lpTrunc f N) z‖ ≤ (N : ℝ) := by
  filter_upwards [lpTrunc_coeFn f N] with z hz
  rw [hz]
  split_ifs with h
  · exact h
  · simp

/-- Truncation preserves Koopman eigenspaces: if `f ∈ Φ.eigenspace lam`, then
    `f_N = f 1_{|f| ≤ N} ∈ Φ.eigenspace lam`. -/
theorem lpTrunc_mem_eigenspace [IsProbabilityMeasure ν]
    (Φ : MeasurePreservingFlow SM ν) (lam : ℝ) (f : Lp ℂ 2 ν) (N : ℕ)
    (hf : f ∈ Φ.eigenspace lam) :
    lpTrunc f N ∈ Φ.eigenspace lam := by
  intro t
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (lpTrunc f N) (Φ.measurePreserving t)
  have h2 := (Φ.measurePreserving t).quasiMeasurePreserving.ae (lpTrunc_coeFn f N)
  have h3 := Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) (lpTrunc f N)
  have h4 := lpTrunc_coeFn f N
  have h5 : (fun z => f (Φ.flow t z)) =ᵐ[ν]
      (fun z => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * f z) := by
    have heig := hf t
    have ha := Lp.coeFn_compMeasurePreserving f (Φ.measurePreserving t)
    have hb := Lp.coeFn_smul (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) f
    have hc : (Φ.koopmanOp t f : SM → ℂ) =ᵐ[ν]
        (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) • f : Lp ℂ 2 ν) := by
      rw [heig]
    filter_upwards [ha, hb, hc] with z hza hzb hzc
    change (Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t) f) z = _ at hzc
    rw [hza, Function.comp_apply] at hzc
    rw [hzc, hzb, Pi.smul_apply, smul_eq_mul]
  have hexp_norm : ‖Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
    have : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
  change (Lp.compMeasurePreserving (Φ.flow t) (Φ.measurePreserving t) (lpTrunc f N)) z = _
  rw [hz1, Function.comp_apply, hz2, hz3, Pi.smul_apply, smul_eq_mul, hz4, hz5]
  rw [norm_mul, hexp_norm, one_mul]
  split_ifs <;> ring

/-- Strong `L^2` convergence of truncations `f_N = f 1_{|f| ≤ N} → f` as `N → ∞`. -/
theorem lpTrunc_tendsto_L2 (f : Lp ℂ 2 ν) :
    Tendsto (fun N : ℕ => lpTrunc f N) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ N : ℕ, ‖lpTrunc f N - f‖ ^ 2 =
      ∫ z, (if ‖f z‖ ≤ (N : ℝ) then (0 : ℝ) else ‖f z‖ ^ 2) ∂ν := by
    intro N
    have h1 : ‖lpTrunc f N - f‖ ^ 2 = ∫ z, ‖(lpTrunc f N - f : Lp ℂ 2 ν) z‖ ^ 2 ∂ν := by
      rw [← Complex.ofReal_inj]
      have hi := L2.inner_def (𝕜 := ℂ) (lpTrunc f N - f) (lpTrunc f N - f)
      have hs : ⟪lpTrunc f N - f, lpTrunc f N - f⟫_ℂ =
          ((‖lpTrunc f N - f‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [← hs, hi]
      have h3 : (fun z => ⟪(lpTrunc f N - f : Lp ℂ 2 ν) z,
          (lpTrunc f N - f : Lp ℂ 2 ν) z⟫_ℂ) =
          fun z => ((‖(lpTrunc f N - f : Lp ℂ 2 ν) z‖ ^ 2 : ℝ) : ℂ) := by
        ext z; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [h3]
      exact Complex.ofRealCLM.integral_comp_comm
        ((Lp.memLp (lpTrunc f N - f)).integrable_norm_pow (by norm_num))
    rw [h1]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (lpTrunc f N) f, lpTrunc_coeFn f N] with z hsub htr
    rw [hsub, Pi.sub_apply, htr]
    split_ifs <;> simp
  have hint_dom : Integrable (fun z => ‖f z‖ ^ 2) ν :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have hmeas_N : ∀ N : ℕ,
      AEStronglyMeasurable (fun z => if ‖f z‖ ≤ (N : ℝ) then (0 : ℝ) else ‖f z‖ ^ 2) ν := by
    intro N
    have hmeas_sub := (Lp.aestronglyMeasurable (lpTrunc f N - f)).norm.pow 2
    refine hmeas_sub.congr ?_
    filter_upwards [Lp.coeFn_sub (lpTrunc f N) f, lpTrunc_coeFn f N] with z hsub htr
    simp only [Pi.pow_apply]
    rw [hsub, Pi.sub_apply, htr]
    split_ifs <;> simp
  have hdom_N : ∀ N : ℕ, ∀ᵐ z ∂ν,
      ‖if ‖f z‖ ≤ (N : ℝ) then (0 : ℝ) else ‖f z‖ ^ 2‖ ≤ ‖f z‖ ^ 2 := by
    intro N
    refine Eventually.of_forall (fun z => ?_)
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hlim_ae : ∀ᵐ z ∂ν,
      Tendsto (fun N : ℕ => if ‖f z‖ ≤ (N : ℝ) then (0 : ℝ) else ‖f z‖ ^ 2) atTop (𝓝 0) := by
    refine Eventually.of_forall (fun z => ?_)
    rcases exists_nat_ge ‖f z‖ with ⟨N₀, hN₀⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hle : ‖f z‖ ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
    simp [hle]
  have hsq_zero : Tendsto (fun N : ℕ => ‖lpTrunc f N - f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    simpa using tendsto_integral_of_dominated_convergence (fun z => ‖f z‖ ^ 2)
      hmeas_N hint_dom hdom_N hlim_ae
  have hrt : Tendsto (fun N : ℕ => Real.sqrt (‖lpTrunc f N - f‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa [Real.sqrt_sq (norm_nonneg _)] using hrt

/-- **Final `s ↓ 0` + `N → ∞` Closure for Unbounded `L^2` Eigenfunctions:**
    If for every truncation `f_N = f 1_{|f| ≤ N}` there is a family `h_{N, s} → f_N` in `L^2`
    as `s ↓ 0` satisfying `∇_x h_{N, s} = i λ v h_{N, s}` distributionally, then `f` itself
    satisfies `∇_x f = i λ v f` distributionally. -/
theorem theorem_1_2_a_unbounded_distributional
    (M_v : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (T : Set (Lp ℂ 2 ν × Lp ℂ 2 ν))
    (f : Lp ℂ 2 ν)
    (h_approx : ∀ N : ℕ, ∃ h : ℝ → Lp ℂ 2 ν,
      Tendsto h (𝓝[>] 0) (𝓝 (lpTrunc f N)) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), SatisfiesDistributionalGrad M_v T (h s)) :
    SatisfiesDistributionalGrad M_v T f := by
  have h_trunc_dist : ∀ N : ℕ, SatisfiesDistributionalGrad M_v T (lpTrunc f N) := by
    intro N
    rcases h_approx N with ⟨h, hh_tendsto, hh_dist⟩
    exact distributional_grad_limit M_v T h (lpTrunc f N) hh_tendsto hh_dist
  exact distributional_grad_limit M_v T (lpTrunc f) f (lpTrunc_tendsto_L2 f)
    (Eventually.of_forall h_trunc_dist)

end DistributionalLimits

end Theorem12a

end PolyhedralBilliards

end

