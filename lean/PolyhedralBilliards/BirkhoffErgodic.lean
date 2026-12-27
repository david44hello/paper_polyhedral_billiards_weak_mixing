-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HaarCocycle
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Nat.Set
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Pointwise and Mean Ergodic Theorems for Flows with Trivial Nonzero Point Spectrum

Portions of Section 1 (discrete Birkhoff pointwise ergodic theorem) are adapted from
LMLExplore (`LMLExplore/Dynamics/BirkhoffSum/Pointwise.lean`, `Basic.lean`),
Copyright (c) 2026 LMLExplore contributors, released under the Apache License 2.0
(itself adapted from `RemyDegenne/evalues_research`).

This module collects the ergodic-theoretic infrastructure shared by the uniform distribution,
container-filling, multi-particle, and ergodic-component results
(Theorem 1.1 and Corollaries 1.4, 5.3, 5.5, and 5.6):

1. Discrete Birkhoff pointwise ergodic theorem on a probability space
   (`ae_tendsto_birkhoffAverage_condExp_fin`), using Mathlib's maximal ergodic theorem
   (`setIntegral_birkhoffSumSup_nonneg`).
2. `L²` identification of conditional expectation onto `MeasurableSpace.invariants T`
   via orthogonality (`condExp_invariants_ae_eq_of_orth`).
3. Discrete-to-continuous invariance (`mem_eigenspace_zero_of_koopmanOp_one_eq`):
   for a strongly continuous measure-preserving flow with no nonzero eigenfrequencies,
   every `U_1`-invariant `L²` function is `U_t`-invariant for all `t ∈ ℝ`.
4. Continuous-time pointwise Birkhoff theorem for right-continuous bounded trajectory
   observables (`tendsto_timeAvg_of_no_nonzero_eig`).
5. Continuous-time von Neumann mean ergodic theorem on `L²`
   (`tendsto_timeAvg_orthogonalProjection`) and continuous-time density-one diagonalization
   (`HasDensityOne`, `exists_densityOne_of_countable_cesaro_zero`).
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexConjugate Topology Classical
open MeasureTheory Set Metric Filter

/-! ## Section 1: Discrete Birkhoff Pointwise Ergodic Theorem -/

section DiscreteBirkhoff

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α}

private lemma birkhoffSum_indicator_inv {M : Type*} [AddCommMonoid M] {s : Set α}
    (hs : T ⁻¹' s = s) (f : α → M) (n : ℕ) :
    birkhoffSum T (s.indicator f) n = s.indicator (birkhoffSum T f n) := by
  have hmem (k : ℕ) (x : α) : T^[k] x ∈ s ↔ x ∈ s := by
    rw [← mem_preimage, preimage_iterate_eq, Function.iterate_fixed hs k]
  ext x
  by_cases hx : x ∈ s <;> simp [birkhoffSum, indicator, hmem, hx]

private lemma bddAbove_range_birkhoffSum_apply_iff_local (T : α → α) (f : α → ℝ) (x : α) :
    BddAbove (range fun n ↦ birkhoffSum T f n (T x)) ↔
      BddAbove (range fun n ↦ birkhoffSum T f n x) := by
  have h : range (fun n ↦ birkhoffSum T f (n + 1) x) =
      OrderIso.addLeft (f x) '' range fun n ↦ birkhoffSum T f n (T x) := by
    rw [← range_comp]
    exact congrArg range (funext fun n ↦ birkhoffSum_succ_apply' T f n x)
  rw [← (OrderIso.addLeft (f x)).bddAbove_image, ← h,
    ← Nat.range_of_succ fun n ↦ birkhoffSum T f n x, bddAbove_union]
  simp [Function.comp_def]

private lemma ae_bddAbove_birkhoffSum_local (hT : MeasurePreserving T μ μ) {f : α → ℝ}
    (hf : Integrable f μ)
    (hneg : ∀ s, MeasurableSet s → T ⁻¹' s = s → μ s ≠ 0 → ∫ x in s, f x ∂μ < 0) :
    ∀ᵐ x ∂μ, BddAbove (range fun n ↦ birkhoffSum T f n x) := by
  obtain ⟨f', hfm, hff'⟩ := hf.aestronglyMeasurable
  suffices h : ∀ᵐ x ∂μ, BddAbove (range fun n ↦ birkhoffSum T f' n x) by
    filter_upwards [h, ae_all_iff.2 (hT.quasiMeasurePreserving.birkhoffSum_ae_eq_of_ae_eq hff')]
      with x hx hx'
    simpa only [hx'] using hx
  set s := {x | BddAbove (range fun n ↦ birkhoffSum T f' n x)}ᶜ with hs_def
  have hsm : MeasurableSet s := (measurableSet_bddAbove_range fun n ↦
    measurable_birkhoffSum hT.measurable hfm.measurable).compl
  have hs : T ⁻¹' s = s := by
    ext x
    simp [hs_def, bddAbove_range_birkhoffSum_apply_iff_local]
  have hset : {x | 0 < birkhoffSumSup T (s.indicator f') x} = s := by
    ext x
    simp only [birkhoffSumSup, birkhoffSum_indicator_inv hs, mem_ofPred_eq, lt_iSup_iff,
      EReal.coe_pos]
    by_cases hx : x ∈ s
    · have hx' : ¬ BddAbove (range fun n ↦ birkhoffSum T f' n x) := by simpa [hs_def] using hx
      simp only [indicator_of_mem hx, hx, iff_true]
      by_contra! hle
      exact hx' ⟨0, forall_mem_range.2 hle⟩
    · simp [hx]
  have h := setIntegral_birkhoffSumSup_nonneg μ hT ((hf.congr hff').indicator hsm)
  rw [hset, setIntegral_indicator hsm, inter_self,
    ← integral_congr_ae (ae_restrict_of_ae hff')] at h
  rw [ae_iff, ← compl_ofPred, ← hs_def]
  by_contra h0
  exact (hneg s hsm hs h0).not_ge h

private lemma ae_eventually_birkhoffAverage_lt_fin [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ)
    (hneg : ∀ s, MeasurableSet s → T ⁻¹' s = s → ∫ x in s, f x ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, birkhoffAverage ℝ T f n x < ε := by
  have hbdd (k : ℕ) : ∀ᵐ x ∂μ,
      BddAbove (range fun n ↦ birkhoffSum T (f - fun _ ↦ 1 / ((k : ℝ) + 1)) n x) := by
    refine ae_bddAbove_birkhoffSum_local hT (hf.sub (integrable_const _)) fun s hsm hs h0 ↦ ?_
    have hpos : 0 < μ.real s * (1 / ((k : ℝ) + 1)) :=
      mul_pos (ENNReal.toReal_pos h0 (measure_ne_top _ _)) (by positivity)
    simp only [Pi.sub_apply]
    rw [integral_sub hf.integrableOn (integrable_const _).integrableOn, setIntegral_const,
      smul_eq_mul]
    linarith [hneg s hsm hs]
  filter_upwards [ae_all_iff.2 hbdd] with x hx ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨C, hC⟩ := hx k
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (half_pos hε),
    eventually_ne_atTop 0] with n hn hn0
  have hle : birkhoffAverage ℝ T (f - fun _ ↦ 1 / ((k : ℝ) + 1)) n x ≤ C / n := by
    rw [birkhoffAverage, smul_eq_mul, inv_mul_eq_div]
    gcongr
    exact hC (mem_range_self n)
  rw [birkhoffAverage_sub_apply, birkhoffAverage_const ℝ T _ (Nat.cast_ne_zero.2 hn0)] at hle
  linarith

private lemma ae_eventually_birkhoffAverage_lt_condExp_add_fin [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n in atTop,
      birkhoffAverage ℝ T f n x < μ[f | MeasurableSpace.invariants T] x + ε := by
  have hE : μ[f | MeasurableSpace.invariants T] ∘ T = μ[f | MeasurableSpace.invariants T] :=
    MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  filter_upwards [ae_eventually_birkhoffAverage_lt_fin hT (hf.sub integrable_condExp) fun s hsm hs ↦ by
    simp only [Pi.sub_apply]
    rw [integral_sub hf.integrableOn integrable_condExp.integrableOn,
      setIntegral_condExp (MeasurableSpace.invariants_le T) hf
        (MeasurableSpace.measurableSet_invariants.2 ⟨hsm, hs⟩), sub_self]] with x hx ε hε
  filter_upwards [hx ε hε, eventually_ne_atTop 0] with n hn hn0
  rw [birkhoffAverage_sub_apply,
    birkhoffAverage_apply_of_comp_eq ℝ hE (Nat.cast_ne_zero.2 hn0)] at hn
  linarith

/-- **Birkhoff's pointwise ergodic theorem** on a finite measure space. -/
theorem ae_tendsto_birkhoffAverage_condExp_fin [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  filter_upwards [ae_eventually_birkhoffAverage_lt_condExp_add_fin hT hf,
    ae_eventually_birkhoffAverage_lt_condExp_add_fin hT hf.neg,
    condExp_neg f (MeasurableSpace.invariants T)] with x hx1 hx2 hx3
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hx1 ε hε, hx2 ε hε] with n hn1 hn2
  rw [birkhoffAverage_neg_apply, hx3, Pi.neg_apply] at hn2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every integrable `T`-a.e.-invariant real function equals its conditional expectation onto
    `MeasurableSpace.invariants T` almost everywhere. -/
lemma ae_eq_condExp_invariants_of_comp_ae [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ)
    (hinv : (g ∘ T) =ᵐ[μ] g) :
    g =ᵐ[μ] μ[g | MeasurableSpace.invariants T] := by
  have hiter : ∀ k : ℕ, (fun x => g (T^[k] x)) =ᵐ[μ] g := by
    intro k
    induction k with
    | zero => exact EventuallyEq.rfl
    | succ k ih =>
      filter_upwards [hT.quasiMeasurePreserving.ae ih, hinv] with x hx1 hx2
      rw [Function.iterate_succ_apply, hx1]
      exact hx2
  have havg : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → birkhoffAverage ℝ T g n x = g x := by
    filter_upwards [ae_all_iff.mpr hiter] with x hx n hn
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hsum : ∑ k ∈ Finset.range n, g (T^[k] x) = (n : ℝ) * g x := by
      calc ∑ k ∈ Finset.range n, g (T^[k] x)
          = ∑ _k ∈ Finset.range n, g x := Finset.sum_congr rfl fun k _ => hx k
        _ = (n : ℝ) * g x := by simp
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  filter_upwards [havg, ae_tendsto_birkhoffAverage_condExp_fin hT hg] with x h1 h2
  have htend_const : Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (h1 n hn).symm)
  exact tendsto_nhds_unique htend_const h2

/-- If `f, g ∈ L²(μ; ℝ)`, `g ∘ T =ᵐ g`, and `f - g` is orthogonal in `L²` to every `T`-invariant
    `h ∈ L²(μ; ℝ)`, then `μ[f | invariants T] =ᵐ g`. -/
theorem condExp_invariants_ae_eq_of_orth [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hg_inv : (g ∘ T) =ᵐ[μ] g)
    (horth : ∀ h : α → ℝ, MemLp h 2 μ → (h ∘ T) =ᵐ[μ] h →
      ∫ x, (f x - g x) * h x ∂μ = 0) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] g := by
  set e : α → ℝ := μ[f | MeasurableSpace.invariants T]
  set g' : α → ℝ := μ[g | MeasurableSpace.invariants T]
  have hle := MeasurableSpace.invariants_le T
  have he_lp : MemLp e 2 μ := hf.condExp one_le_two
  have hg'_lp : MemLp g' 2 μ := hg.condExp one_le_two
  have hgg' : g =ᵐ[μ] g' := ae_eq_condExp_invariants_of_comp_ae hT (hg.integrable one_le_two) hg_inv
  set w : α → ℝ := fun x => e x - g' x
  have hw_meas : StronglyMeasurable[MeasurableSpace.invariants T] w :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_condExp
  have hw_lp : MemLp w 2 μ := he_lp.sub hg'_lp
  have hw_inv : (w ∘ T) =ᵐ[μ] w :=
    EventuallyEq.of_eq (MeasurableSpace.comp_eq_of_measurable_invariants hw_meas.measurable)
  have h1 : ∫ x, (f x - g x) * w x ∂μ = 0 := horth w hw_lp hw_inv
  -- Show `∫ (e - f) * w = 0` using `condExp_mul_of_stronglyMeasurable_right`!
  have hfw_int : Integrable (fun x => f x * w x) μ := hf.integrable_mul hw_lp
  have hew_int : Integrable (fun x => e x * w x) μ := he_lp.integrable_mul hw_lp
  have hg'w_int : Integrable (fun x => g' x * w x) μ := hg'_lp.integrable_mul hw_lp
  have hcond_mul : μ[fun x => f x * w x | MeasurableSpace.invariants T] =ᵐ[μ]
      fun x => e x * w x :=
    condExp_mul_of_stronglyMeasurable_right hw_meas hfw_int (hf.integrable one_le_two)
  have hfe_w : ∫ x, e x * w x ∂μ = ∫ x, f x * w x ∂μ := by
    rw [← integral_congr_ae hcond_mul, integral_condExp hle]
  have hfg'_w : ∫ x, (f x - g' x) * w x ∂μ = 0 := by
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hgg'] with x hx
    rw [hx]
  have hsq : ∫ x, w x * w x ∂μ = 0 := by
    have hsub : (fun x => w x * w x) =
        fun x => (e x * w x - f x * w x) + (f x - g' x) * w x := by
      ext x; simp only [w]; ring
    rw [hsub,
      integral_add (f := fun x => e x * w x - f x * w x) (g := fun x => (f x - g' x) * w x)
        (hew_int.sub hfw_int) ((hf.sub hg'_lp).integrable_mul hw_lp),
      integral_sub hew_int hfw_int, hfe_w, sub_self, zero_add, hfg'_w]
  have hw0 : (fun x => w x * w x) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => mul_self_nonneg (w x))
      (hw_lp.integrable_mul hw_lp)).mp hsq
  filter_upwards [hw0, hgg'] with x hwx hxg
  have : w x = 0 := mul_self_eq_zero.mp hwx
  have : e x = g' x := sub_eq_zero.mp this
  exact this.trans hxg.symm

end DiscreteBirkhoff

/-! ## Section 2: Discrete-to-Continuous Invariance When Nonzero Point Spectrum Is Empty -/

section DiscreteToContinuous

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- If `Φ` is a strongly continuous measure-preserving flow with no nonzero eigenfrequencies
    (`∀ lam ≠ 0, Φ.eigenspace lam = ⊥`), then every `U_1`-invariant `L²` function is invariant
    under `U_t` for all `t ∈ ℝ`. -/
theorem mem_eigenspace_zero_of_koopmanOp_one_eq
    (Φ : MeasurePreservingFlow X μ)
    (hstrong : Φ.StronglyContinuousKoopman)
    (hno_nz : ∀ lam : ℝ, lam ≠ 0 → Φ.eigenspace lam = ⊥)
    {g : Lp ℂ 2 μ} (hg1 : Φ.koopmanOp 1 g = g) :
    g ∈ Φ.eigenspace 0 := by
  have hg_per : ∀ s : ℝ, Φ.koopmanOp (s + 1) g = Φ.koopmanOp s g := fun s => by
    rw [add_comm, haar_koopmanOp_add, hg1]
  -- Define the `n`-th Fourier mode `g_n := ∫ s in 0..1, exp (-2π i n s) • U_s g` in `Lp ℂ 2 μ`.
  have hmode_cont : ∀ n : ℤ,
      Continuous (fun s : ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g) := fun n =>
    Continuous.smul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      (hstrong g)
  have hmode_per : ∀ (n : ℤ) (s : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((s + 1 : ℝ) : ℂ)) • Φ.koopmanOp (s + 1) g =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g := by
    intro n s
    rw [hg_per s]
    congr 1
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
    have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
      have h : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, mul_one]
  have hmode_zero : ∀ n : ℤ, n ≠ 0 →
      (∫ s in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g) = 0 := by
    intro n hn
    set gn : Lp ℂ 2 μ := ∫ s in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g
    have hgn_eig : gn ∈ Φ.eigenspace (2 * Real.pi * (n : ℝ)) := by
      intro t
      have hint : IntervalIntegrable
          (fun s : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g)
          volume 0 1 := (hmode_cont n).intervalIntegrable 0 1
      rw [show Φ.koopmanOp t gn = ∫ s in (0 : ℝ)..1,
            Φ.koopmanOp t (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g) from
            ((Φ.koopmanOp t).intervalIntegral_comp_comm hint).symm]
      have hcongr : ∀ s : ℝ,
          Φ.koopmanOp t (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g) =
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) •
            (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((s + t : ℝ) : ℂ)) •
              Φ.koopmanOp (s + t) g) := by
        intro s
        rw [map_smul, ← haar_koopmanOp_add Φ s t g, smul_smul, ← Complex.exp_add]
        congr 2
        push_cast; ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_smul]
      congr 1
      rw [intervalIntegral.integral_comp_add_right
        (fun u : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ)) • Φ.koopmanOp u g) t]
      have hper : Function.Periodic
          (fun u : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ)) • Φ.koopmanOp u g) 1 :=
        hmode_per n
      have hshift := hper.intervalIntegral_add_eq t 0
      rw [add_comm (1 : ℝ) t]
      simpa [gn] using hshift
    have hlam_ne : 2 * Real.pi * (n : ℝ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    rw [hno_nz _ hlam_ne] at hgn_eig
    exact hgn_eig
  -- Now for every `h : Lp ℂ 2 μ`, `s ↦ ⟪h, U_s g⟫_ℂ` is continuous, `1`-periodic, and has all
  -- nonzero Fourier coefficients equal to `0`, hence is constant!
  have hinner_const : ∀ (h : Lp ℂ 2 μ) (t : ℝ), ⟪h, Φ.koopmanOp t g⟫_ℂ = ⟪h, g⟫_ℂ := by
    intro h t
    let ψ : ℝ → ℂ := fun s => ⟪h, Φ.koopmanOp s g⟫_ℂ
    have hψ_cont : Continuous ψ := Continuous.inner continuous_const (hstrong g)
    have hψ_per : Function.Periodic ψ 1 := fun s => by simp only [ψ, hg_per s]
    haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let Ψ : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hψ_per.lift, hψ_cont.quotient_liftOn' _⟩
    have hcoeff_zero : ∀ n : ℤ, n ≠ 0 → AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ n = 0 := by
      intro n hn
      rw [AddCircle.fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (a := (0 : ℝ))]
      simp only [inv_one, one_smul, zero_add]
      have hfun : ∀ s : ℝ,
          AddCircle.fourier (T := (1 : ℝ)) (-n) (s : AddCircle (1 : ℝ)) • Ψ (s : AddCircle (1 : ℝ)) =
          innerSL ℂ h (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) • Φ.koopmanOp s g) := by
        intro s
        simp only [Ψ, ContinuousMap.coe_mk, Function.Periodic.lift_coe, ψ, AddCircle.fourier_coe_apply,
          innerSL_apply_apply, inner_smul_right, smul_eq_mul]
        congr 2
        push_cast; ring
      simp_rw [hfun]
      rw [(innerSL ℂ h).intervalIntegral_comp_comm ((hmode_cont n).intervalIntegrable 0 1),
        hmode_zero n hn, map_zero]
      simp
    have hsumm : Summable (AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      exact hcoeff_zero n (Finset.notMem_singleton.mp hn)
    have hval : ∀ s : ℝ, Ψ (s : AddCircle (1 : ℝ)) = AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ 0 := by
      intro s
      have hhas := AddCircle.hasSum_fourier_series_apply_of_summable hsumm (s : AddCircle (1 : ℝ))
      have hhas' : HasSum (fun n : ℤ => AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ n •
          AddCircle.fourier (T := (1 : ℝ)) n (s : AddCircle (1 : ℝ)))
          (AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ 0) := by
        have h0 : (AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ 0) =
            ∑ n ∈ ({0} : Finset ℤ), AddCircle.fourierCoeff (T := (1 : ℝ)) Ψ n •
              AddCircle.fourier (T := (1 : ℝ)) n (s : AddCircle (1 : ℝ)) := by
          simp
        rw [h0]
        refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
        rw [hcoeff_zero n (Finset.notMem_singleton.mp hn), zero_smul]
      exact hhas.unique hhas'
    have ht := hval t
    have h0 := hval 0
    have hEq : Ψ (t : AddCircle (1 : ℝ)) = Ψ ((0 : ℝ) : AddCircle (1 : ℝ)) := ht.trans h0.symm
    change hψ_per.lift (t : AddCircle (1 : ℝ)) = hψ_per.lift ((0 : ℝ) : AddCircle (1 : ℝ)) at hEq
    rw [hψ_per.lift_coe, hψ_per.lift_coe] at hEq
    simpa only [ψ, haar_koopmanOp_zero] using hEq
  intro t
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
  apply ext_inner_left ℂ
  intro h
  exact hinner_const h t

end DiscreteToContinuous

/-! ## Section 3: Continuous-Time Birkhoff Theorem for Right-Continuous Observables -/

section ContinuousBirkhoff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Dyadic right-step approximation shows that any family `γ : ℝ → X → ℝ` that is
    right-continuous in `s` for a.e. `x` and `AEStronglyMeasurable` in `x` for each `s`
    is jointly `AEStronglyMeasurable` on `[0, 1] × X`. -/
lemma aestronglyMeasurable_prod_of_rightContinuous
    (γ : ℝ → X → ℝ)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable (γ s) μ)
    (hrc : ∀ᵐ x ∂μ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun u => γ u x) (𝓝[≥] s) (𝓝 (γ s x))) :
    AEStronglyMeasurable (Function.uncurry γ)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) := by
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  -- For each `N : ℕ`, define the piecewise-constant-in-`s` approximation on `2^N` dyadic bins.
  let mk : ℝ → X → ℝ := fun s => (hmeas s).mk (γ s)
  have hmk_meas : ∀ s : ℝ, StronglyMeasurable (mk s) := fun s => (hmeas s).stronglyMeasurable_mk
  have hmk_ae : ∀ s : ℝ, γ s =ᵐ[μ] mk s := fun s => (hmeas s).ae_eq_mk
  let gridPt : ℕ → ℕ → ℝ := fun N j => ((j + 1 : ℕ) : ℝ) / (2 ^ N : ℝ)
  let approx : ℕ → ℝ × X → ℝ := fun N p =>
    if p.1 = 1 then mk 1 p.2
    else ∑ j ∈ Finset.range (2 ^ N),
      (Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j)).indicator
        (fun _ => mk (gridPt N j) p.2) p.1
  have happrox_meas : ∀ N : ℕ, StronglyMeasurable (approx N) := by
    intro N
    refine StronglyMeasurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((hmk_meas 1).comp_measurable measurable_snd) ?_
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (2 ^ N)) fun j _ => ?_
    have hind : MeasurableSet ((Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j)) ×ˢ (Set.univ : Set X)) :=
      measurableSet_Ico.prod MeasurableSet.univ
    have heq : (fun p : ℝ × X =>
        (Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j)).indicator (fun _ => mk (gridPt N j) p.2) p.1) =
        ((Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j)) ×ˢ (Set.univ : Set X)).indicator
          (fun p => mk (gridPt N j) p.2) := by
      ext ⟨s, x⟩
      by_cases hs : s ∈ Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j) <;> simp [hs]
    rw [heq]
    exact ((hmk_meas (gridPt N j)).comp_measurable measurable_snd).indicator hind
  -- Countably many grid points `s = 1` and `gridPt N j`: `γ s x = mk s x` simultaneously for a.e. `x`!
  have hae_grid : ∀ᵐ x ∂μ, γ 1 x = mk 1 x ∧ ∀ N j : ℕ, γ (gridPt N j) x = mk (gridPt N j) x := by
    have h1 : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ j : ℕ, γ (gridPt N j) x = mk (gridPt N j) x :=
      ae_all_iff.mpr fun N => ae_all_iff.mpr fun j => hmk_ae (gridPt N j)
    filter_upwards [hmk_ae 1, h1] with x h1x hgrid
    exact ⟨h1x, hgrid⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N => (happrox_meas N).aestronglyMeasurable) ?_
  have hae_prod : ∀ᵐ p ∂(ν₀.prod μ),
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun u => γ u p.2) (𝓝[≥] s) (𝓝 (γ s p.2))) ∧
      (γ 1 p.2 = mk 1 p.2 ∧ ∀ N j : ℕ, γ (gridPt N j) p.2 = mk (gridPt N j) p.2) := by
    have hfst : ∀ᵐ p ∂(ν₀.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hsnd1 : ∀ᵐ p ∂(ν₀.prod μ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun u => γ u p.2) (𝓝[≥] s) (𝓝 (γ s p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae hrc
    have hsnd2 : ∀ᵐ p ∂(ν₀.prod μ),
        γ 1 p.2 = mk 1 p.2 ∧ ∀ N j : ℕ, γ (gridPt N j) p.2 = mk (gridPt N j) p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae_grid
    filter_upwards [hfst, hsnd1, hsnd2] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hae_prod] with ⟨s, x⟩ ⟨hs_icc, hx_rc, hx1, hxgrid⟩
  by_cases hs1 : s = 1
  · subst hs1
    simp only [approx, ↓reduceIte, Function.uncurry_apply_pair, ← hx1]
    exact tendsto_const_nhds
  · have hs_lt : s < 1 := lt_of_le_of_ne hs_icc.2 hs1
    have hseq : ∀ N : ℕ, ∃ j : ℕ, j < 2 ^ N ∧
        s ∈ Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j) ∧ approx N (s, x) = γ (gridPt N j) x := by
      intro N
      have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
      let j : ℕ := Nat.floor (s * (2 ^ N : ℝ))
      have hj_le : (j : ℝ) ≤ s * (2 ^ N : ℝ) := Nat.floor_le (mul_nonneg hs_icc.1 h2pos.le)
      have hj_lt : s * (2 ^ N : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_bound : j < 2 ^ N := by
        have : (j : ℝ) < (2 ^ N : ℝ) := by nlinarith
        exact_mod_cast this
      have hs_mem : s ∈ Set.Ico ((j : ℝ) / (2 ^ N : ℝ)) (gridPt N j) := by
        refine ⟨(div_le_iff₀ h2pos).mpr hj_le, ?_⟩
        simp only [gridPt, Nat.cast_add, Nat.cast_one]
        exact (lt_div_iff₀ h2pos).mpr hj_lt
      refine ⟨j, hj_bound, hs_mem, ?_⟩
      simp only [approx, hs1, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [Set.indicator_of_mem hs_mem, ← hxgrid N j]
      · intro k _ hkj
        have hnot : s ∉ Set.Ico ((k : ℝ) / (2 ^ N : ℝ)) (gridPt N k) := by
          rintro ⟨hk1, hk2⟩
          have h1 : (k : ℝ) ≤ s * (2 ^ N : ℝ) := (div_le_iff₀ h2pos).mp hk1
          have h2 : s * (2 ^ N : ℝ) < (k : ℝ) + 1 := by
            simp only [gridPt, Nat.cast_add, Nat.cast_one] at hk2
            exact (lt_div_iff₀ h2pos).mp hk2
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
            linarith
          · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            linarith
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj_bound) hnot
    choose j hj_lt hj_mem hj_eq using hseq
    have hpt_tendsto : Tendsto (fun N => gridPt N (j N)) atTop (𝓝[≥] s) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun N => (hj_mem N).2.le⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
      have hlo := (hj_mem N).1
      have hhi := (hj_mem N).2
      have hdiff : gridPt N (j N) - s ≤ 1 / (2 ^ N : ℝ) := by
        simp only [gridPt, Nat.cast_add, Nat.cast_one]
        have : ((j N : ℝ) + 1) / (2 ^ N : ℝ) - (j N : ℝ) / (2 ^ N : ℝ) = 1 / (2 ^ N : ℝ) := by ring
        linarith
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hhi.le)]
      have hpow : (1 / (2 ^ N : ℝ)) ≤ (1 / 2 : ℝ) ^ N₀ := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hN)
      linarith
    have hcomp := (hx_rc s hs_icc).comp hpt_tendsto
    exact hcomp.congr (fun N => (hj_eq N).symm)

/-- **Continuous-time Birkhoff ergodic theorem** for bounded right-continuous trajectory observables
    of a strongly continuous measure-preserving flow with no nonzero eigenfrequencies. -/
theorem tendsto_timeAvg_of_no_nonzero_eig
    (Φ : MeasurePreservingFlow X μ)
    (hstrong : Φ.StronglyContinuousKoopman)
    (hno_nz : ∀ lam : ℝ, lam ≠ 0 → Φ.eigenspace lam = ⊥)
    (F g : X → ℝ) (γ : ℝ → X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF_meas : AEStronglyMeasurable F μ)
    (hF_bdd : ∀ᵐ x ∂μ, |F x| ≤ C)
    (hg_lp : MemLp g 2 μ)
    (hg_inv : ∀ t : ℝ, (g ∘ Φ.flow t) =ᵐ[μ] g)
    (horth : ∀ h : Lp ℂ 2 μ, h ∈ Φ.eigenspace 0 →
      ∫ x, ((F x - g x : ℝ) : ℂ) * conj (h x) ∂μ = 0)
    (hγ_bdd : ∀ᵐ x ∂μ, ∀ t ≥ (0 : ℝ), |γ t x| ≤ C)
    (hγ_rc : ∀ᵐ x ∂μ, ∀ s ≥ (0 : ℝ), Tendsto (fun u => γ u x) (𝓝[≥] s) (𝓝 (γ s x)))
    (hγ_int : ∀ᵐ x ∂μ, ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun t => γ t x) volume 0 T)
    (hγ_ae : ∀ t : ℝ, (fun x => γ t x) =ᵐ[μ] (fun x => F (Φ.flow t x)))
    (hγ_shift : ∀ᵐ x ∂μ, ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      γ ((n : ℝ) + s) x = γ s ((Φ.flow 1)^[n] x)) :
    ∀ᵐ x ∂μ, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, γ t x) atTop (𝓝 (g x)) := by
  let T₁ : X → X := Φ.flow 1
  have hT₁ : MeasurePreserving T₁ μ μ := Φ.measurePreserving 1
  let F₁ : X → ℝ := fun x => ∫ s in (0 : ℝ)..1, γ s x
  have hγ_meas_s : ∀ s : ℝ, AEStronglyMeasurable (γ s) μ := fun s =>
    (hF_meas.comp_quasiMeasurePreserving (Φ.measurePreserving s).quasiMeasurePreserving).congr
      (hγ_ae s).symm
  have hγ_prod_meas : AEStronglyMeasurable (Function.uncurry γ)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) :=
    aestronglyMeasurable_prod_of_rightContinuous γ hγ_meas_s
      (hγ_rc.mono fun x hx s hs => hx s hs.1)
  have hγ_prod_bdd : ∀ᵐ p ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ),
      ‖Function.uncurry γ p‖ ≤ C := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae hγ_bdd] with p hp1 hp2
    change ‖γ p.1 p.2‖ ≤ C
    rw [Real.norm_eq_abs]
    exact hp2 p.1 hp1.1
  have hγ_prod_int : Integrable (Function.uncurry γ)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) :=
    Integrable.of_bound hγ_prod_meas C hγ_prod_bdd
  -- `F₁` agrees a.e. with `x ↦ ∫ s in Icc 0 1, γ s x`, hence is measurable and bounded by `C`.
  have hF₁_eq_set : ∀ x, F₁ x = ∫ s in Set.Icc (0 : ℝ) 1, γ s x := fun x => by
    simp only [F₁, intervalIntegral.integral_of_le zero_le_one]
    exact (integral_Icc_eq_integral_Ioc (f := fun s => γ s x)).symm
  have hF₁_meas : AEStronglyMeasurable F₁ μ := by
    have h := hγ_prod_int.integral_prod_right.aestronglyMeasurable
    refine h.congr (Eventually.of_forall fun x => (hF₁_eq_set x).symm)
  have hF₁_bdd : ∀ᵐ x ∂μ, ‖F₁ x‖ ≤ C := by
    filter_upwards [hγ_bdd, hγ_int] with x hbdd _
    change ‖∫ s in (0 : ℝ)..1, γ s x‖ ≤ C
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hle := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun s => γ s x) (C := C)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simpa [Real.norm_eq_abs] using hbdd s hs.1.le)
    simpa [Real.volume_Ioc] using hle
  have hF₁_lp : MemLp F₁ 2 μ := MemLp.of_bound hF₁_meas C hF₁_bdd
  -- Show `μ[F₁ | invariants T₁] =ᵐ g` via `condExp_invariants_ae_eq_of_orth` + `mem_eigenspace_zero_of_koopmanOp_one_eq`!
  have hcond : μ[F₁ | MeasurableSpace.invariants T₁] =ᵐ[μ] g := by
    refine condExp_invariants_ae_eq_of_orth hT₁ hF₁_lp hg_lp (hg_inv 1) fun h hh_lp hh_inv => ?_
    -- Lift `h : X → ℝ` to `hC : Lp ℂ 2 μ`, prove `hC ∈ Φ.eigenspace 0`!
    have hhC_lp : MemLp (fun x => (h x : ℂ)) 2 μ :=
      hh_lp.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x => by simp)
    let hC : Lp ℂ 2 μ := hhC_lp.toLp (fun x => (h x : ℂ))
    have hhC_coe : (hC : X → ℂ) =ᵐ[μ] fun x => (h x : ℂ) := hhC_lp.coeFn_toLp
    have hhC_U1 : Φ.koopmanOp 1 hC = hC := by
      apply Lp.ext
      filter_upwards [coeFn_koopmanOp Φ 1 hC, hhC_coe, hT₁.quasiMeasurePreserving.ae hhC_coe,
        hh_inv] with x h1 h2 h3 h4
      rw [h1, h3, h2]
      exact congrArg Complex.ofReal h4
    have hhC_eig : hC ∈ Φ.eigenspace 0 :=
      mem_eigenspace_zero_of_koopmanOp_one_eq Φ hstrong hno_nz hhC_U1
    have hh_inv_all : ∀ s : ℝ, (fun x => h (Φ.flow s x)) =ᵐ[μ] h := fun s => by
      have hs := hhC_eig s
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] at hs
      filter_upwards [coeFn_koopmanOp Φ s hC, hhC_coe,
        (Φ.measurePreserving s).quasiMeasurePreserving.ae hhC_coe,
        Lp.ext_iff.mp hs] with x h1 h2 h3 h4
      exact Complex.ofReal_injective (by rw [← h3, ← h1, h4, h2])
    have horth_real : ∫ x, (F x - g x) * h x ∂μ = 0 := by
      have hc := horth hC hhC_eig
      have hre : ∫ x, (((F x - g x) * h x : ℝ) : ℂ) ∂μ = 0 := by
        rw [← hc]
        refine integral_congr_ae ?_
        filter_upwards [hhC_coe] with x hx
        rw [hx, Complex.conj_ofReal]
        push_cast; ring
      have hof : ∫ x, (((F x - g x) * h x : ℝ) : ℂ) ∂μ =
          ((∫ x, (F x - g x) * h x ∂μ : ℝ) : ℂ) := integral_ofReal
      rw [hof] at hre
      exact Complex.ofReal_eq_zero.mp hre
    -- Now use Fubini on `[0, 1] × X` to swap `∫_X (∫_0^1 γ(s, x) ds) h(x) dμ(x)`!
    have hprod_mul_int : Integrable (fun p : ℝ × X => γ p.1 p.2 * h p.2)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × X => γ p.1 p.2 * h p.2)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) :=
        hγ_prod_meas.mul (hh_lp.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      have hdom : Integrable (fun p : ℝ × X => C * |h p.2|)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ) :=
        ((hh_lp.integrable one_le_two).abs.const_mul C).comp_snd (volume.restrict (Set.Icc (0 : ℝ) 1))
      refine hdom.mono' hm ?_
      filter_upwards [hγ_prod_bdd] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      have hp' : |γ p.1 p.2| ≤ C := by simpa [Function.uncurry, Real.norm_eq_abs] using hp
      exact mul_le_mul_of_nonneg_right hp' (abs_nonneg _)
    have hswap : ∫ x, F₁ x * h x ∂μ = ∫ s in Set.Icc (0 : ℝ) 1, (∫ x, γ s x * h x ∂μ) := by
      have h1 : ∫ x, F₁ x * h x ∂μ = ∫ x, (∫ s in Set.Icc (0 : ℝ) 1, γ s x * h x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change F₁ x * h x = ∫ s in Set.Icc (0 : ℝ) 1, γ s x * h x
        rw [hF₁_eq_set x, ← integral_mul_const]
      rw [h1]
      exact (integral_prod_symm (fun p : ℝ × X => γ p.1 p.2 * h p.2) hprod_mul_int).symm.trans
        (integral_prod (fun p : ℝ × X => γ p.1 p.2 * h p.2) hprod_mul_int)
    have hF_lp : MemLp F 2 μ :=
      MemLp.of_bound hF_meas C (hF_bdd.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
    have hslice : ∀ s : ℝ, ∫ x, γ s x * h x ∂μ = ∫ x, F x * h x ∂μ := fun s => by
      have h1 : ∫ x, γ s x * h x ∂μ = ∫ x, F (Φ.flow s x) * h (Φ.flow s x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hγ_ae s, hh_inv_all s] with x h1 h2
        rw [h1, h2]
      rw [h1]
      have hmap := integral_map (Φ.measurable_flow s).aemeasurable
        (f := fun x => F x * h x) (by
          rw [(Φ.measurePreserving s).map_eq]
          exact (hF_lp.integrable_mul hh_lp).aestronglyMeasurable)
      rw [(Φ.measurePreserving s).map_eq] at hmap
      exact hmap.symm
    have hF₁h : ∫ x, F₁ x * h x ∂μ = ∫ x, F x * h x ∂μ := by
      rw [hswap]
      simp_rw [hslice]
      rw [setIntegral_const, smul_eq_mul]
      simp
    calc ∫ x, (F₁ x - g x) * h x ∂μ
        = (∫ x, F₁ x * h x ∂μ) - (∫ x, g x * h x ∂μ) := by
          simp_rw [sub_mul]
          exact integral_sub (hF₁_lp.integrable_mul hh_lp) (hg_lp.integrable_mul hh_lp)
      _ = (∫ x, F x * h x ∂μ) - (∫ x, g x * h x ∂μ) := by rw [hF₁h]
      _ = ∫ x, (F x - g x) * h x ∂μ := by
          simp_rw [sub_mul]
          exact (integral_sub (hF_lp.integrable_mul hh_lp) (hg_lp.integrable_mul hh_lp)).symm
      _ = 0 := horth_real
  -- Apply discrete Birkhoff to `T₁` and `F₁`, and pass from `N = ⌊T⌋` to real `T → ∞`!
  have hbirk := ae_tendsto_birkhoffAverage_condExp_fin hT₁ (hF₁_lp.integrable one_le_two)
  filter_upwards [hbirk, hcond, hγ_bdd, hγ_int, hγ_shift] with x hbx hcx hbx_bdd hbx_int hshift
  rw [hcx] at hbx
  -- For `n : ℕ`, `∫ t in 0..n, γ t x = ∑ k < n, F₁ (T₁^[k] x)`.
  have hsum_eq : ∀ N : ℕ, ∫ t in (0 : ℝ)..(N : ℝ), γ t x = birkhoffSum T₁ F₁ N x := by
    intro N
    induction N with
    | zero => simp [birkhoffSum]
    | succ N ih =>
      have hsplit : (∫ t in (0 : ℝ)..(N : ℝ), γ t x) + (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), γ t x) =
          ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), γ t x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hbx_int (N : ℝ) (Nat.cast_nonneg N))
          ((hbx_int ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg (N + 1))).mono_set
            (Set.uIcc_subset_uIcc
              (Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg N, by exact_mod_cast Nat.le_succ N⟩))
              (Set.right_mem_uIcc (a := (0 : ℝ)) (b := ((N + 1 : ℕ) : ℝ)))))
      rw [← hsplit, ih, birkhoffSum_succ]
      congr 1
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hcomp := intervalIntegral.integral_comp_add_left (fun t => γ t x) (N : ℝ) (a := (0 : ℝ)) (b := 1)
      rw [add_zero] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact hshift N s hs
  -- Pass from `N = ⌊T⌋₊` to continuous `T → ∞`.
  rw [Metric.tendsto_nhds] at hbx ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbx (ε / 3) (by positivity))
  -- Choose `T₀ ≥ max (N₀ + 1) (3 * (C + 1) / ε + 1)`.
  set M : ℝ := max ((N₀ : ℝ) + 1) (3 * (C + 1) / ε + 1)
  filter_upwards [eventually_ge_atTop M] with T hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hT_ge
  let N : ℕ := Nat.floor T
  have hN_le : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_lt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hN_ge : N₀ ≤ N := by
    have h1 : (N₀ : ℝ) + 1 ≤ T := le_trans (le_max_left _ _) hT_ge
    have : (N₀ : ℝ) < (N : ℝ) + 1 := by linarith
    have : N₀ < N + 1 := by exact_mod_cast this
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : (N₀ : ℝ) + 1 ≤ T := le_trans (le_max_left _ _) hT_ge
    linarith
  have hsplit : ∫ t in (0 : ℝ)..T, γ t x =
      (∫ t in (0 : ℝ)..(N : ℝ), γ t x) + (∫ t in (N : ℝ)..T, γ t x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hbx_int N (Nat.cast_nonneg N))
      ((hbx_int T hT_pos.le).mono_set
        (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg N, hN_le⟩))
          Set.right_mem_uIcc))).symm
  have htail : |∫ t in (N : ℝ)..T, γ t x| ≤ C := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ)) (b := T)
      (f := fun t => γ t x) (C := C) fun t ht => by
        rw [Set.uIoc_of_le hN_le] at ht
        simpa [Real.norm_eq_abs] using hbx_bdd t (le_trans (Nat.cast_nonneg N) ht.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hN_le)] at hle
    exact le_trans hle (by nlinarith)
  have hbirk_N : |birkhoffAverage ℝ T₁ F₁ N x - g x| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ N hN_ge
  have hbirk_bdd : |birkhoffAverage ℝ T₁ F₁ N x| ≤ C := by
    rw [birkhoffAverage, smul_eq_mul, ← hsum_eq N, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (N : ℝ))
      (f := fun t => γ t x) (C := C) fun t ht => by
        rw [Set.uIoc_of_le (Nat.cast_nonneg N)] at ht
        simpa [Real.norm_eq_abs] using hbx_bdd t ht.1.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hle
    calc (N : ℝ)⁻¹ * |∫ t in (0 : ℝ)..(N : ℝ), γ t x|
        ≤ (N : ℝ)⁻¹ * (C * (N : ℝ)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN_pos.le)
      _ = C := by field_simp [hN_pos.ne']
  have hratio : |((N : ℝ) / T) - 1| ≤ 1 / T := by
    have hsub : (N : ℝ) / T - 1 = -(T - (N : ℝ)) / T := by field_simp [hT_pos.ne']; ring
    rw [hsub, abs_div, abs_neg, abs_of_pos hT_pos, abs_of_nonneg (sub_nonneg.mpr hN_le)]
    exact div_le_div_of_nonneg_right (by linarith) hT_pos.le
  have hterm1 : T⁻¹ * (∫ t in (0 : ℝ)..(N : ℝ), γ t x) =
      ((N : ℝ) / T) * birkhoffAverage ℝ T₁ F₁ N x := by
    rw [hsum_eq N, birkhoffAverage, smul_eq_mul]
    field_simp [hT_pos.ne', hN_pos.ne']
  have hT_big : 3 * (C + 1) / ε < T :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hT_ge)
  have hCT : C / T < ε / 3 := by
    rw [div_lt_iff₀ hT_pos]
    have h1 : 3 * (C + 1) < T * ε := (div_lt_iff₀ hε).mp hT_big
    linarith
  have hmain_eq : T⁻¹ * (∫ t in (0 : ℝ)..T, γ t x) - g x =
      (((N : ℝ) / T) - 1) * birkhoffAverage ℝ T₁ F₁ N x +
      (birkhoffAverage ℝ T₁ F₁ N x - g x) +
      T⁻¹ * (∫ t in (N : ℝ)..T, γ t x) := by
    rw [hsplit, mul_add, hterm1]
    ring
  rw [Real.dist_eq, hmain_eq]
  have h1 : |(((N : ℝ) / T) - 1) * birkhoffAverage ℝ T₁ F₁ N x| ≤ C / T := by
    rw [abs_mul]
    calc |((N : ℝ) / T) - 1| * |birkhoffAverage ℝ T₁ F₁ N x|
        ≤ (1 / T) * C := mul_le_mul hratio hbirk_bdd (abs_nonneg _) (by positivity)
      _ = C / T := by ring
  have h2 : |T⁻¹ * ∫ t in (N : ℝ)..T, γ t x| ≤ C / T := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right htail hT_pos.le
  calc |(((N : ℝ) / T) - 1) * birkhoffAverage ℝ T₁ F₁ N x +
          (birkhoffAverage ℝ T₁ F₁ N x - g x) +
          T⁻¹ * ∫ t in (N : ℝ)..T, γ t x|
      ≤ |(((N : ℝ) / T) - 1) * birkhoffAverage ℝ T₁ F₁ N x| +
          |birkhoffAverage ℝ T₁ F₁ N x - g x| +
          |T⁻¹ * ∫ t in (N : ℝ)..T, γ t x| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end ContinuousBirkhoff

/-! ## Section 4: Continuous-Time Mean Ergodic Theorem and Density-One Diagonalization -/

section MeanErgodicAndDensityOne

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- `Φ.eigenspace 0` is a closed subspace of `Lp ℂ 2 μ`. -/
lemma isClosed_eigenspace_zero (Φ : MeasurePreservingFlow X μ) :
    IsClosed (Φ.eigenspace 0 : Set (Lp ℂ 2 μ)) := by
  have heq : (Φ.eigenspace 0 : Set (Lp ℂ 2 μ)) =
      ⋂ t : ℝ, { f : Lp ℂ 2 μ | Φ.koopmanOp t f = f } := by
    ext f
    simp [MeasurePreservingFlow.eigenspace]
  rw [heq]
  exact isClosed_iInter fun t => isClosed_eq (Φ.koopmanOp t).continuous continuous_id

/-- **Continuous-time von Neumann Mean Ergodic Theorem**: for a strongly continuous unitary
    Koopman flow on `L²(X, μ)`, the time averages `T⁻¹ • ∫_0^T U_t g dt` converge in `L²` to
    the orthogonal projection of `g` onto `Φ.eigenspace 0`. -/
theorem tendsto_timeAvg_orthogonalProjection
    (Φ : MeasurePreservingFlow X μ) (hstrong : Φ.StronglyContinuousKoopman) (g : Lp ℂ 2 μ) :
    letI : CompleteSpace (Φ.eigenspace 0) :=
      (isClosed_eigenspace_zero Φ).completeSpace_coe
    Tendsto (fun T : ℝ => (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t g) atTop
      (𝓝 ((Φ.eigenspace 0).starProjection g : Lp ℂ 2 μ)) := by
  letI : CompleteSpace (Φ.eigenspace 0) :=
    (isClosed_eigenspace_zero Φ).completeSpace_coe
  set M : Submodule ℂ (Lp ℂ 2 μ) := Φ.eigenspace 0
  -- Let `N` be the closed linear span of `{U_s h - h : s ∈ ℝ, h ∈ L²}`.
  set S : Set (Lp ℂ 2 μ) := { y | ∃ (s : ℝ) (h : Lp ℂ 2 μ), y = Φ.koopmanOp s h - h }
  set N : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ S).topologicalClosure
  -- Show `M = Nᗮ`, hence `Mᗮ = N`.
  have hN_orth : Nᗮ = M := by
    ext x
    constructor
    · intro hx t
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
      apply ext_inner_left ℂ
      intro h
      have hmem : Φ.koopmanOp (-t) h - h ∈ N :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨-t, h, rfl⟩)
      have horth := hx (Φ.koopmanOp (-t) h - h) hmem
      rw [inner_sub_left, ← koopmanOp_adjoint Φ t, ContinuousLinearMap.adjoint_inner_left] at horth
      exact sub_eq_zero.mp horth
    · intro hx y hy
      -- `y ↦ ⟪y, x⟫_ℂ` is continuous and vanishes on `S`, hence on `N`.
      have hker : N ≤ (innerSL ℂ x).ker := by
        -- Use continuous linear functional `y ↦ ⟪x, y⟫_ℂ`!
        have hsub : Submodule.span ℂ S ≤ (innerSL ℂ x).ker := by
          rw [Submodule.span_le]
          rintro _ ⟨s, h, rfl⟩
          change ⟪x, Φ.koopmanOp s h - h⟫_ℂ = 0
          rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
            koopmanOp_adjoint Φ s]
          have hxs := hx (-s)
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] at hxs
          rw [hxs, sub_self]
        have hcl : IsClosed ((innerSL ℂ x).ker : Set (Lp ℂ 2 μ)) :=
          isClosed_eq (innerSL ℂ x).continuous continuous_const
        exact (Submodule.span ℂ S).topologicalClosure_minimal hsub hcl
      have := hker hy
      change ⟪x, y⟫_ℂ = 0 at this
      rw [← inner_conj_symm, this, map_zero]
  -- Helper: time-average operator norm bound `‖T⁻¹ • ∫_0^T U_t f dt‖ ≤ ‖f‖` for `T > 0`.
  have havg_norm : ∀ (f : Lp ℂ 2 μ) {T : ℝ}, 0 < T →
      ‖(T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t f‖ ≤ ‖f‖ := by
    intro f T hT
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
    have hle : ‖∫ t in (0 : ℝ)..T, Φ.koopmanOp t f‖ ≤ ‖f‖ * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
        change ‖Φ.koopmanIsometry t f‖ ≤ ‖f‖
        rw [(Φ.koopmanIsometry t).norm_map f]
    rw [sub_zero, abs_of_pos hT] at hle
    calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, Φ.koopmanOp t f‖
        ≤ T⁻¹ * (‖f‖ * T) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)
      _ = ‖f‖ := by field_simp [hT.ne']
  -- Step 1: On `M`, time averages equal `x` identically for `T > 0`.
  have hM_tendsto : ∀ x ∈ M,
      Tendsto (fun T : ℝ => (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t x) atTop (𝓝 x) := by
    intro x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hcongr : ∀ t : ℝ, Φ.koopmanOp t x = x := fun t => by
      have := hx t
      simpa using this
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const, sub_zero, ← algebraMap_smul ℂ T x]
    change x = (T : ℂ)⁻¹ • (T : ℂ) • x
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne'), one_smul]
  -- Step 2: On any generator `y = U_s h - h ∈ S`, time averages tend to `0`.
  have hS_tendsto : ∀ y ∈ S,
      Tendsto (fun T : ℝ => (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t y) atTop (𝓝 0) := by
    rintro _ ⟨s, h, rfl⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (max 0 (2 * |s| * ‖h‖ / ε))] with T hT
    have hT_pos : 0 < T := lt_of_le_of_lt (le_max_left _ _) hT
    have hT_big : 2 * |s| * ‖h‖ / ε < T := lt_of_le_of_lt (le_max_right _ _) hT
    have hint1 : IntervalIntegrable (fun t => Φ.koopmanOp (t + s) h) volume 0 T :=
      ((hstrong h).comp (continuous_id.add continuous_const)).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun t => Φ.koopmanOp t h) volume 0 T :=
      (hstrong h).intervalIntegrable 0 T
    have hsub : ∫ t in (0 : ℝ)..T, Φ.koopmanOp t (Φ.koopmanOp s h - h) =
        (∫ u in T..(T + s), Φ.koopmanOp u h) - (∫ u in (0 : ℝ)..s, Φ.koopmanOp u h) := by
      have h1 : ∀ t : ℝ, Φ.koopmanOp t (Φ.koopmanOp s h - h) =
          Φ.koopmanOp (t + s) h - Φ.koopmanOp t h := fun t => by
        rw [map_sub, ← haar_koopmanOp_add Φ s t h, add_comm]
      simp_rw [h1]
      rw [intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_comp_add_right (fun u => Φ.koopmanOp u h) s, zero_add]
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        ((hstrong h).intervalIntegrable (μ := volume) 0 s)
        ((hstrong h).intervalIntegrable (μ := volume) s (T + s))
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        ((hstrong h).intervalIntegrable (μ := volume) 0 T)
        ((hstrong h).intervalIntegrable (μ := volume) T (T + s))
      -- `∫_s^{T+s} - ∫_0^T = (∫_0^{T+s} - ∫_0^s) - ∫_0^T = ∫_T^{T+s} - ∫_0^s`
      have hA : ∫ u in s..(T + s), Φ.koopmanOp u h =
          (∫ u in (0 : ℝ)..(T + s), Φ.koopmanOp u h) - (∫ u in (0 : ℝ)..s, Φ.koopmanOp u h) :=
        eq_sub_of_add_eq' hadd1
      have hB : ∫ u in (0 : ℝ)..(T + s), Φ.koopmanOp u h =
          (∫ u in (0 : ℝ)..T, Φ.koopmanOp u h) + (∫ u in T..(T + s), Φ.koopmanOp u h) :=
        hadd2.symm
      rw [hA, hB]
      abel
    rw [dist_zero_right, hsub, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hT_pos.le]
    have hb1 : ‖∫ u in T..(T + s), Φ.koopmanOp u h‖ ≤ ‖h‖ * |s| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + s)
        (f := fun u => Φ.koopmanOp u h) (C := ‖h‖) fun u _ => by
          change ‖Φ.koopmanIsometry u h‖ ≤ ‖h‖; rw [(Φ.koopmanIsometry u).norm_map h]
      simpa using this
    have hb2 : ‖∫ u in (0 : ℝ)..s, Φ.koopmanOp u h‖ ≤ ‖h‖ * |s| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun u => Φ.koopmanOp u h) (C := ‖h‖) fun u _ => by
          change ‖Φ.koopmanIsometry u h‖ ≤ ‖h‖; rw [(Φ.koopmanIsometry u).norm_map h]
      simpa using this
    have hsum_b : ‖(∫ u in T..(T + s), Φ.koopmanOp u h) - (∫ u in (0 : ℝ)..s, Φ.koopmanOp u h)‖ ≤
        2 * |s| * ‖h‖ := by
      calc ‖(∫ u in T..(T + s), Φ.koopmanOp u h) - (∫ u in (0 : ℝ)..s, Φ.koopmanOp u h)‖
          ≤ ‖∫ u in T..(T + s), Φ.koopmanOp u h‖ + ‖∫ u in (0 : ℝ)..s, Φ.koopmanOp u h‖ :=
            norm_sub_le _ _
        _ ≤ ‖h‖ * |s| + ‖h‖ * |s| := add_le_add hb1 hb2
        _ = 2 * |s| * ‖h‖ := by ring
    calc T⁻¹ * ‖(∫ u in T..(T + s), Φ.koopmanOp u h) - (∫ u in (0 : ℝ)..s, Φ.koopmanOp u h)‖
        ≤ T⁻¹ * (2 * |s| * ‖h‖) := mul_le_mul_of_nonneg_left hsum_b (inv_nonneg.mpr hT_pos.le)
      _ < ε := by
        rw [inv_mul_eq_div, div_lt_iff₀ hT_pos]
        exact mul_comm T ε ▸ (div_lt_iff₀ hε).mp hT_big
  -- Step 3: Extend from `S` to `Submodule.span ℂ S` and then to its closure `N`.
  have hspan_tendsto : ∀ y ∈ Submodule.span ℂ S,
      Tendsto (fun T : ℝ => (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t y) atTop (𝓝 0) := by
    intro y hy
    refine Submodule.span_induction (fun z hz => hS_tendsto z hz) ?_ ?_ ?_ hy
    · simp only [map_zero, intervalIntegral.integral_zero, smul_zero]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      have heq : ∀ T : ℝ, (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t (x + y) =
          (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t x) +
          (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t y) := fun T => by
        simp_rw [map_add]
        rw [intervalIntegral.integral_add ((hstrong x).intervalIntegrable 0 T)
          ((hstrong y).intervalIntegrable 0 T), smul_add]
      have h1 := hx.add hy
      rw [add_zero] at h1
      exact h1.congr fun T => (heq T).symm
    · intro c x _ hx
      have heq : ∀ T : ℝ, (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t (c • x) =
          c • ((T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t x) := fun T => by
        simp_rw [map_smul]
        rw [intervalIntegral.integral_smul, smul_comm]
      have h1 := hx.const_smul c
      rw [smul_zero] at h1
      exact h1.congr fun T => (heq T).symm
  have hN_tendsto : ∀ y ∈ N,
      Tendsto (fun T : ℝ => (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t y) atTop (𝓝 0) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hy_cl : y ∈ closure (Submodule.span ℂ S : Set (Lp ℂ 2 μ)) := hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy_cl (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp (hspan_tendsto z hz) (ε / 2) (half_pos hε),
      eventually_gt_atTop (0 : ℝ)] with T hTz hTpos
    have hsplit : (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t y =
        (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t (y - z)) +
        (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t z) := by
      have : ∀ t : ℝ, Φ.koopmanOp t y = Φ.koopmanOp t (y - z) + Φ.koopmanOp t z := fun t => by
        rw [← map_add, sub_add_cancel]
      simp_rw [this]
      rw [intervalIntegral.integral_add ((hstrong (y - z)).intervalIntegrable 0 T)
        ((hstrong z).intervalIntegrable 0 T), smul_add]
    rw [dist_zero_right, hsplit]
    calc ‖(T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t (y - z)) +
            (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t z)‖
        ≤ ‖(T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t (y - z)‖ +
            ‖(T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t z‖ := norm_add_le _ _
      _ ≤ ‖y - z‖ + ‖(T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t z‖ :=
          add_le_add (havg_norm (y - z) hTpos) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [← dist_eq_norm]) (by simpa [dist_zero_right] using hTz)
      _ = ε := add_halves ε
  -- Step 4: Decompose `g = p + r` with `p = M.starProjection g ∈ M` and `r = g - p ∈ Mᗮ = N`.
  set p : Lp ℂ 2 μ := (M.starProjection g : Lp ℂ 2 μ)
  set r : Lp ℂ 2 μ := g - p
  have hr_mem : r ∈ N := by
    have hr_orth : r ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal g
    rw [← hN_orth] at hr_orth
    have : CompleteSpace N := (Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).completeSpace_coe
    rwa [Submodule.orthogonal_orthogonal] at hr_orth
  have hsum : ∀ T : ℝ, (T⁻¹ : ℂ) • ∫ t in (0 : ℝ)..T, Φ.koopmanOp t g =
      (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t p) +
      (T⁻¹ : ℂ) • (∫ t in (0 : ℝ)..T, Φ.koopmanOp t r) := fun T => by
    have : ∀ t : ℝ, Φ.koopmanOp t g = Φ.koopmanOp t p + Φ.koopmanOp t r := fun t => by
      rw [← map_add]; simp [r]
    simp_rw [this]
    rw [intervalIntegral.integral_add ((hstrong p).intervalIntegrable 0 T)
      ((hstrong r).intervalIntegrable 0 T), smul_add]
  have hp_mem : p ∈ M := Submodule.starProjection_apply_mem M g
  simpa [hsum] using (hM_tendsto p hp_mem).add (hN_tendsto r hr_mem)

/-- A measurable subset `J ⊆ [0, ∞)` has density one if `T⁻¹ * Leb(J ∩ [0, T]) → 1` as `T → ∞`. -/
def HasDensityOne (J : Set ℝ) : Prop :=
  J ⊆ Set.Ici (0 : ℝ) ∧ MeasurableSet J ∧
  Tendsto (fun T : ℝ => T⁻¹ * (volume (J ∩ Set.Icc (0 : ℝ) T)).toReal) atTop (𝓝 1)

/-- **Continuous-time density-one diagonalization**: if a countable family of nonnegative
    continuous functions `g n : ℝ → ℝ` satisfies `T⁻¹ ∫_0^T g n t dt → 0` for every `n`, then
    there is a single measurable set `J ⊆ [0, ∞)` of density one along which `g n t → 0` for
    every `n`. -/
theorem exists_densityOne_of_countable_cesaro_zero
    (g : ℕ → ℝ → ℝ)
    (hnonneg : ∀ n t, 0 ≤ g n t)
    (hcont : ∀ n, Continuous (g n))
    (hcesaro : ∀ n, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, g n t) atTop (𝓝 0)) :
    ∃ J : Set ℝ, HasDensityOne J ∧
      ∀ n : ℕ, Tendsto (g n) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  let h : ℕ → ℝ → ℝ := fun k t => ∑ n ∈ Finset.range (k + 1), g n t
  have hh_nonneg : ∀ k t, 0 ≤ h k t := fun k t => Finset.sum_nonneg fun n _ => hnonneg n t
  have hh_cont : ∀ k, Continuous (h k) := fun k => by
    induction k with
    | zero => simpa [h] using hcont 0
    | succ k ih =>
      have heq : h (k + 1) = fun t => h k t + g (k + 1) t := by
        ext t; simp [h, Finset.sum_range_succ]
      rw [heq]; exact ih.add (hcont (k + 1))
  have hh_cesaro : ∀ k, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, h k t) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero => simpa [h] using hcesaro 0
    | succ k ih =>
      have heq : ∀ T : ℝ, T⁻¹ * ∫ t in (0 : ℝ)..T, h (k + 1) t =
          (T⁻¹ * ∫ t in (0 : ℝ)..T, h k t) + (T⁻¹ * ∫ t in (0 : ℝ)..T, g (k + 1) t) := fun T => by
        have hpt : (fun t => h (k + 1) t) = fun t => h k t + g (k + 1) t := by
          ext t; simp [h, Finset.sum_range_succ]
        rw [hpt, intervalIntegral.integral_add ((hh_cont k).intervalIntegrable 0 T)
          ((hcont (k + 1)).intervalIntegrable 0 T), mul_add]
      simp_rw [heq]
      simpa using ih.add (hcesaro (k + 1))
  -- Bad set `B k := {t ≥ 0 | h k t ≥ 1 / (k + 1)}` has density `0`.
  let B : ℕ → Set ℝ := fun k => if k = 0 then ∅ else { t | 0 ≤ t ∧ 1 / ((k : ℝ) + 1) ≤ h k t }
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k => by
    dsimp only [B]
    split_ifs
    · exact MeasurableSet.empty
    · exact measurableSet_Ici.inter (measurableSet_le measurable_const (hh_cont k).measurable)
  have hB_dens0 : ∀ k : ℕ,
      Tendsto (fun T : ℝ => T⁻¹ * (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal) atTop (𝓝 0) := by
    intro k
    by_cases hk0 : k = 0
    · simp [B, hk0]
    · have hupper : Tendsto (fun T : ℝ => ((k : ℝ) + 1) * (T⁻¹ * ∫ t in (0 : ℝ)..T, h k t)) atTop (𝓝 0) := by
        simpa using (hh_cesaro k).const_mul ((k : ℝ) + 1)
      refine squeeze_zero' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        positivity) (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hmarkov : (1 / ((k : ℝ) + 1)) * (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal ≤
            ∫ t in (0 : ℝ)..T, h k t := by
          have hint_icc : IntegrableOn (h k) (Set.Icc (0 : ℝ) T) volume :=
            (hh_cont k).continuousOn.integrableOn_Icc
          have hsub : B k ∩ Set.Icc (0 : ℝ) T ⊆ Set.Icc (0 : ℝ) T := Set.inter_subset_right
          have hmeas_int : MeasurableSet (B k ∩ Set.Icc (0 : ℝ) T) := (hB_meas k).inter measurableSet_Icc
          have hle1 : ∫ t in (B k ∩ Set.Icc (0 : ℝ) T), (1 / ((k : ℝ) + 1)) ≤
              ∫ t in (B k ∩ Set.Icc (0 : ℝ) T), h k t := by
            refine setIntegral_mono_on (integrableOn_const (by
              exact (lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne))
              (hint_icc.mono_set hsub) hmeas_int fun t ht => ?_
            have htk : t ∈ B k := ht.1
            simp only [B, hk0, ↓reduceIte, Set.mem_ofPred_eq] at htk
            exact htk.2
          have hle2 : ∫ t in (B k ∩ Set.Icc (0 : ℝ) T), h k t ≤ ∫ t in Set.Icc (0 : ℝ) T, h k t :=
            setIntegral_mono_set hint_icc (Eventually.of_forall fun t => hh_nonneg k t)
              (Eventually.of_forall fun t ht => hsub ht)
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm] at hle1
          rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
          exact hle1.trans hle2
        have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal ≤
            ((k : ℝ) + 1) * ∫ t in (0 : ℝ)..T, h k t := by
          have := mul_le_mul_of_nonneg_left hmarkov hpos_k.le
          have hcancel : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) * (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal) =
              (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal := by field_simp [hpos_k.ne']
          linarith
        calc T⁻¹ * (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal
            ≤ T⁻¹ * (((k : ℝ) + 1) * ∫ t in (0 : ℝ)..T, h k t) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT.le)
          _ = ((k : ℝ) + 1) * (T⁻¹ * ∫ t in (0 : ℝ)..T, h k t) := by ring) hupper
  -- Inductively pick `0 = R 0 < R 1 < R 2 < ...` such that `R (k+1) ≥ max (2*(k+1)*R k + 1) (k+1)`
  -- and for all `T ≥ R (k+1)`, both `B k` and `B (k+1)` have density `≤ 1 / (k + 1)` on `[0, T]`.
  have hnext : ∀ (k : ℕ) (r : ℝ), ∃ r' : ℝ,
      max (2 * ((k : ℝ) + 1) * r + 1) ((k : ℝ) + 1) < r' ∧
      ∀ T ≥ r', T⁻¹ * (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal ≤ 1 / ((k : ℝ) + 1) ∧
        T⁻¹ * (volume (B (k + 1) ∩ Set.Icc (0 : ℝ) T)).toReal ≤ 1 / ((k : ℝ) + 1) := by
    intro k r
    have h1 := Metric.tendsto_nhds.mp (hB_dens0 k) (1 / ((k : ℝ) + 1)) (by positivity)
    have h2 := Metric.tendsto_nhds.mp (hB_dens0 (k + 1)) (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp h1
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp h2
    refine ⟨max (max M₁ M₂) (max (2 * ((k : ℝ) + 1) * r + 1) ((k : ℝ) + 1)) + 1,
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _), fun T hT => ?_⟩
    have hTM₁ : M₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith)
    have hTM₂ : M₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith)
    have hb1 := hM₁ T hTM₁
    have hb2 := hM₂ T hTM₂
    rw [Real.dist_eq, sub_zero] at hb1 hb2
    exact ⟨(le_abs_self _).trans hb1.le, (le_abs_self _).trans hb2.le⟩
  let R : ℕ → ℝ := Nat.rec 0 fun k rk => Classical.choose (hnext k rk)
  have hR_zero : R 0 = 0 := rfl
  have hR_step : ∀ k : ℕ,
      max (2 * ((k : ℝ) + 1) * R k + 1) ((k : ℝ) + 1) < R (k + 1) ∧
      ∀ T ≥ R (k + 1), T⁻¹ * (volume (B k ∩ Set.Icc (0 : ℝ) T)).toReal ≤ 1 / ((k : ℝ) + 1) ∧
        T⁻¹ * (volume (B (k + 1) ∩ Set.Icc (0 : ℝ) T)).toReal ≤ 1 / ((k : ℝ) + 1) :=
    fun k => Classical.choose_spec (hnext k (R k))
  have hR_nonneg : ∀ k : ℕ, 0 ≤ R k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk := (hR_step k).1
      have : (k : ℝ) + 1 < R (k + 1) := lt_of_le_of_lt (le_max_right _ _) hk
      linarith
  have hR_strictMono : StrictMono R := strictMono_nat_of_lt_succ fun k => by
    have hk := (hR_step k).1
    have h1 : 2 * ((k : ℝ) + 1) * R k + 1 < R (k + 1) := lt_of_le_of_lt (le_max_left _ _) hk
    have hRk : 0 ≤ R k := hR_nonneg k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hR_ge_nat : ∀ k : ℕ, (k : ℝ) ≤ R k := by
    intro k
    cases k with
    | zero => simp [hR_zero]
    | succ k =>
      have := lt_of_le_of_lt (le_max_right _ _) (hR_step k).1
      exact_mod_cast this.le
  -- Define bad set `E := ⋃ k, B k ∩ [R k, R (k+1))`, and `J := [0, ∞) \ E`.
  let E : Set ℝ := ⋃ k : ℕ, B k ∩ Set.Ico (R k) (R (k + 1))
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun k => (hB_meas k).inter measurableSet_Ico
  let J : Set ℝ := Set.Ici (0 : ℝ) \ E
  have hJ_sub : J ⊆ Set.Ici (0 : ℝ) := Set.sdiff_subset
  have hJ_meas : MeasurableSet J := measurableSet_Ici.diff hE_meas
  -- Show `T⁻¹ * vol(E ∩ [0, T]) → 0`, hence `T⁻¹ * vol(J ∩ [0, T]) → 1`.
  have hE_dens0 : Tendsto (fun T : ℝ => T⁻¹ * (volume (E ∩ Set.Icc (0 : ℝ) T)).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (3 / ε)
    let M : ℝ := R (max m₀ 2)
    filter_upwards [eventually_ge_atTop M] with T hT_ge
    have hT_pos : 0 < T := by
      have : (2 : ℝ) ≤ R (max m₀ 2) := by
        calc (2 : ℝ) ≤ ((max m₀ 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right m₀ 2
          _ ≤ R (max m₀ 2) := hR_ge_nat _
      linarith
    -- Find `m` with `R m ≤ T < R (m + 1)`.
    have hex_m : ∃ m : ℕ, R m ≤ T ∧ T < R (m + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt T
      have hTn : T < R n := lt_of_lt_of_le hn (hR_ge_nat n)
      clear hn
      induction n with
      | zero => rw [hR_zero] at hTn; linarith
      | succ n ih =>
        rcases le_or_gt (R n) T with hle | hgt
        · exact ⟨n, hle, hTn⟩
        · exact ih hgt
    obtain ⟨m, hRm_le, hT_lt⟩ := hex_m
    have hm_ge : max m₀ 2 ≤ m := by
      by_contra hlt
      push Not at hlt
      have : m + 1 ≤ max m₀ 2 := by omega
      have := hR_strictMono.monotone this
      linarith
    have hm_ge2 : 2 ≤ m := le_trans (le_max_right _ _) hm_ge
    have hm_ge_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hm_ge
    -- Key cover: `E ∩ [0, T] ⊆ [0, R (m - 1)] ∪ (B (m - 1) ∩ [0, T]) ∪ (B m ∩ [0, T])`.
    have hcover : E ∩ Set.Icc (0 : ℝ) T ⊆
        Set.Icc (0 : ℝ) (R (m - 1)) ∪ (B (m - 1) ∩ Set.Icc (0 : ℝ) T) ∪ (B m ∩ Set.Icc (0 : ℝ) T) := by
      rintro t ⟨htE, ht0, htT⟩
      rcases Set.mem_iUnion.mp htE with ⟨k, htkB, htk_lo, htk_hi⟩
      by_cases hk1 : k + 1 ≤ m - 1
      · left; left
        exact ⟨ht0, le_trans htk_hi.le (hR_strictMono.monotone hk1)⟩
      · by_cases hk2 : k = m - 1
        · left; right; exact ⟨hk2 ▸ htkB, ht0, htT⟩
        · by_cases hk3 : k = m
          · right; exact ⟨hk3 ▸ htkB, ht0, htT⟩
          · exfalso
            have hk_ge : m + 1 ≤ k := by omega
            have := hR_strictMono.monotone hk_ge
            linarith
    have hfin1 : volume (Set.Icc (0 : ℝ) (R (m - 1))) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hfin2 : volume (B (m - 1) ∩ Set.Icc (0 : ℝ) T) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hfin3 : volume (B m ∩ Set.Icc (0 : ℝ) T) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hvol_le : (volume (E ∩ Set.Icc (0 : ℝ) T)).toReal ≤
        R (m - 1) + (volume (B (m - 1) ∩ Set.Icc (0 : ℝ) T)).toReal +
        (volume (B m ∩ Set.Icc (0 : ℝ) T)).toReal := by
      have h1 : volume (E ∩ Set.Icc (0 : ℝ) T) ≤
          volume (Set.Icc (0 : ℝ) (R (m - 1))) +
          volume (B (m - 1) ∩ Set.Icc (0 : ℝ) T) +
          volume (B m ∩ Set.Icc (0 : ℝ) T) := by
        calc volume (E ∩ Set.Icc (0 : ℝ) T)
            ≤ volume ((Set.Icc (0 : ℝ) (R (m - 1)) ∪ (B (m - 1) ∩ Set.Icc (0 : ℝ) T)) ∪
                (B m ∩ Set.Icc (0 : ℝ) T)) := measure_mono hcover
          _ ≤ volume (Set.Icc (0 : ℝ) (R (m - 1)) ∪ (B (m - 1) ∩ Set.Icc (0 : ℝ) T)) +
                volume (B m ∩ Set.Icc (0 : ℝ) T) := measure_union_le _ _
          _ ≤ _ := add_le_add (measure_union_le _ _) le_rfl
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) h1
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
        ENNReal.toReal_add hfin1 hfin2, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (hR_nonneg (m - 1))] at hto
      exact hto
    have hm1_succ : (m - 1) + 1 = m := by omega
    have hstep := hR_step (m - 1)
    rw [hm1_succ] at hstep
    have hRm_big : 2 * (((m - 1 : ℕ) : ℝ) + 1) * R (m - 1) + 1 < R m :=
      lt_of_le_of_lt (le_max_left _ _) hstep.1
    have hcast_m : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
      have : (m - 1 : ℕ) + 1 = m := hm1_succ
      exact_mod_cast this
    rw [hcast_m] at hRm_big hstep
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hb_prev : T⁻¹ * (volume (B (m - 1) ∩ Set.Icc (0 : ℝ) T)).toReal ≤ 1 / (m : ℝ) :=
      (hstep.2 T hRm_le).1
    have hb_curr : T⁻¹ * (volume (B m ∩ Set.Icc (0 : ℝ) T)).toReal ≤ 1 / (m : ℝ) :=
      (hstep.2 T hRm_le).2
    have hb_init : T⁻¹ * R (m - 1) ≤ 1 / (m : ℝ) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ hT_pos hm_pos, one_mul]
      have : 0 ≤ R (m - 1) := hR_nonneg (m - 1)
      nlinarith
    have h3m : 3 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : 3 / ε < (m₀ : ℝ) := hm₀
      have h2 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_m0
      have h3 : 3 < (m₀ : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc T⁻¹ * (volume (E ∩ Set.Icc (0 : ℝ) T)).toReal
        ≤ T⁻¹ * (R (m - 1) + (volume (B (m - 1) ∩ Set.Icc (0 : ℝ) T)).toReal +
            (volume (B m ∩ Set.Icc (0 : ℝ) T)).toReal) :=
          mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hT_pos.le)
      _ = T⁻¹ * R (m - 1) + T⁻¹ * (volume (B (m - 1) ∩ Set.Icc (0 : ℝ) T)).toReal +
            T⁻¹ * (volume (B m ∩ Set.Icc (0 : ℝ) T)).toReal := by ring
      _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) := by linarith
      _ = 3 / (m : ℝ) := by ring
      _ < ε := h3m
  have hJ_dens1 : Tendsto (fun T : ℝ => T⁻¹ * (volume (J ∩ Set.Icc (0 : ℝ) T)).toReal) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ => 1 - T⁻¹ * (volume (E ∩ Set.Icc (0 : ℝ) T)).toReal) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hE_dens0
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hdisj : Disjoint (J ∩ Set.Icc (0 : ℝ) T) (E ∩ Set.Icc (0 : ℝ) T) :=
      Set.disjoint_left.mpr fun t htJ htE => htJ.1.2 htE.1
    have hunion : (J ∩ Set.Icc (0 : ℝ) T) ∪ (E ∩ Set.Icc (0 : ℝ) T) = Set.Icc (0 : ℝ) T := by
      ext t
      simp only [Set.mem_union, Set.mem_inter_iff, J, Set.mem_sdiff, Set.mem_Ici, Set.mem_Icc]
      tauto
    have hadd := measure_union (μ := volume) hdisj (hE_meas.inter measurableSet_Icc)
    rw [hunion] at hadd
    have hfinJ : volume (J ∩ Set.Icc (0 : ℝ) T) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hfinE : volume (E ∩ Set.Icc (0 : ℝ) T) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfinJ hfinE, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT.le] at hto
    have hsub : (volume (J ∩ Set.Icc (0 : ℝ) T)).toReal = T - (volume (E ∩ Set.Icc (0 : ℝ) T)).toReal := by
      linarith
    rw [hsub, mul_sub, inv_mul_cancel₀ hT.ne']
  -- Show `g n t → 0` along `atTop ⊓ 𝓟 J` for every `n : ℕ`.
  refine ⟨J, ⟨hJ_sub, hJ_meas, hJ_dens1⟩, fun n => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
  let K : ℕ := max (max n k₀) 1
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (R K)] with t ht htJ
  have hex_m : ∃ m : ℕ, R m ≤ t ∧ t < R (m + 1) := by
    have ht0 : 0 ≤ t := htJ.1
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htn : t < R n := lt_of_lt_of_le hn (hR_ge_nat n)
    clear hn
    induction n with
    | zero => rw [hR_zero] at htn; linarith
    | succ n ih =>
      rcases le_or_gt (R n) t with hle | hgt
      · exact ⟨n, hle, htn⟩
      · exact ih hgt
  obtain ⟨m, hRm_le, ht_lt⟩ := hex_m
  have hm_ge_K : K ≤ m := by
    by_contra hlt
    push Not at hlt
    have := hR_strictMono.monotone (show m + 1 ≤ K by omega)
    linarith
  have hm_ne0 : m ≠ 0 := by
    have : 1 ≤ K := le_max_right _ _
    omega
  have ht_not_Bm : t ∉ B m := fun htB =>
    htJ.2 (Set.mem_iUnion.mpr ⟨m, htB, hRm_le, ht_lt⟩)
  simp only [B, hm_ne0, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_le] at ht_not_Bm
  have hhm_lt : h m t < 1 / ((m : ℝ) + 1) := ht_not_Bm htJ.1
  have hn_mem : n ∈ Finset.range (m + 1) := by
    have : n ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    exact Finset.mem_range.mpr (by omega)
  have hgn_le : g n t ≤ h m t :=
    Finset.single_le_sum (fun j _ => hnonneg j t) hn_mem
  have hm_le_eps : 1 / ((m : ℝ) + 1) < ε := by
    have hk0_le : k₀ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge_K
    have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk0_le 1)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n t)]
  linarith

end MeanErgodicAndDensityOne

end PolyhedralBilliards
end
