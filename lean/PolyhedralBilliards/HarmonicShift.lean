-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.RadialMollifierHarm

/-! # Bounded shifts of the spherical harmonic modes -/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

section RadialMollifier

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

include hne hν_chart in
lemma shiftVecOp_term_mem (m : ℕ) (γ : ℕ → ℝ) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) (j : ℕ) :
    (if m ≤ j then ((γ j : ℝ) : ℂ) •
      (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0) ∈
      harmSubspace M (j + 1) := by
  split_ifs
  · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (projHarmonic_mem M (j + 1) _) ?_)
    unfold vecXm; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel_right, ContinuousLinearMap.comp_apply]
    exact projHarmonic_mem M (j + 1) _
  · exact Submodule.zero_mem _

include hne hν_chart in
lemma shiftVecOp_summable_and_norm (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ) (hγ : ∀ j, |γ j| ≤ C₀)
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    Summable (fun j : ℕ => if m ≤ j then ((γ j : ℝ) : ℂ) •
      (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0) ∧
    ‖∑' j : ℕ, (if m ≤ j then ((γ j : ℝ) : ℂ) •
      (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)‖ ≤
      Real.sqrt 2 * C₀ * ‖G‖ := by
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg (γ 0)) (hγ 0)
  have hterm_sq :
      Summable (fun j => ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2) ∧
      (∑' j, (‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2)) ≤ ‖G‖ ^ 2 := by
    have hpar := projHarmonicVec_parseval M hne hν_chart G
    have hle : ∀ j : ℕ, ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 ≤
        ‖projHarmonicVec M j G‖ ^ 2 := fun j => by
      have hX_le : ‖vecGeodesicX M (projHarmonicVec M j G)‖ ^ 2 ≤ ‖projHarmonicVec M j G‖ ^ 2 :=
        by rw [norm_sq_eq_vecGeodesicX_add_vecGradPerp M (projHarmonicVec M j G)]; exact le_add_of_nonneg_right (sq_nonneg _)
      have hpyth : ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 ≤
          ‖vecGeodesicX M (projHarmonicVec M j G)‖ ^ 2 := by
        have hparX := projHarmonic_parseval M hne hν_chart (vecGeodesicX M (projHarmonicVec M j G))
        by_cases hj0 : j = 0
        · subst hj0; simp [vecXm]
          have h1 := hparX.1.le_tsum 1 (fun k _ => sq_nonneg _)
          rw [hparX.2.1] at h1; exact h1
        · have hsub : ‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2 =
              ∑ k ∈ ({j + 1, j - 1} : Finset ℕ), ‖projHarmonic M k (vecGeodesicX M (projHarmonicVec M j G))‖ ^ 2 := by
            rw [Finset.sum_pair (by omega : j + 1 ≠ j - 1)]; unfold vecXp vecXm; simp [hj0]
          rw [hsub]
          have h1 := hparX.1.sum_le_tsum {j + 1, j - 1} (fun k _ => sq_nonneg _)
          rw [hparX.2.1] at h1; exact h1
      exact hpyth.trans hX_le
    have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hle hpar.1
    exact ⟨hsum, (hsum.tsum_le_tsum hle hpar.1).trans_eq hpar.2⟩
  have hsb := shiftOp_summable_and_bound m γ C₀ (fun j => vecXp M j (projHarmonicVec M j G))
    (fun j => vecXm M j (projHarmonicVec M j G)) hγ hterm_sq.1
  have hsq : Summable (fun j : ℕ => ‖if m ≤ j then ((γ j : ℝ) : ℂ) •
      (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0‖ ^ 2) := by
    have h1 := (summable_nat_add_iff 1).mpr hsb.1
    refine h1.congr fun j => ?_
    by_cases hj : m ≤ j
    · rw [if_pos hj, shiftOp_succ_of_le m γ _ _ hj]
    · rw [if_neg hj, shiftOp_of_le m γ _ _ (by omega)]
  have horth : ∀ i j : ℕ, i ≠ j →
      ⟪(if m ≤ i then ((γ i : ℝ) : ℂ) • (vecXp M i (projHarmonicVec M i G) - vecXm M (i + 2) (projHarmonicVec M (i + 2) G)) else 0),
       (if m ≤ j then ((γ j : ℝ) : ℂ) • (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)⟫_ℂ = 0 :=
    fun i j hij => harmSubspace_orthogonal M hne hν_chart (by omega : i + 1 ≠ j + 1)
      (shiftVecOp_term_mem M hne hν_chart m γ G i) (shiftVecOp_term_mem M hne hν_chart m γ G j)
  have hpyth_s : ∀ s : Finset ℕ,
      ‖∑ j ∈ s, (if m ≤ j then ((γ j : ℝ) : ℂ) • (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)‖ ^ 2 =
      ∑ j ∈ s, ‖if m ≤ j then ((γ j : ℝ) : ℂ) • (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0‖ ^ 2 := fun s => by
    have hC : ((‖∑ j ∈ s, (if m ≤ j then ((γ j : ℝ) : ℂ) • (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ s, ((‖if m ≤ j then ((γ j : ℝ) : ℂ) • (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← ip_self_eq_norm_sq]; change ⟪_, _⟫_ℂ = _; rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm) (fun h => absurd hi h)]
      exact (ip_self_eq_norm_sq _).trans (by rw [Complex.ofReal_pow])
    have hre := congrArg Complex.re hC; simpa only [← Complex.ofReal_sum, Complex.ofReal_re] using hre
  have hsummable : Summable (fun j : ℕ => if m ≤ j then ((γ j : ℝ) : ℂ) •
      (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0) := by
    rw [summable_iff_vanishing_norm]; intro ε hε
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2) (by positivity)
    refine ⟨s₀, fun s hs => ?_⟩
    have hlt := hs₀ s hs
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hpyth_s s] at hlt
    nlinarith [norm_nonneg (∑ j ∈ s, (if m ≤ j then ((γ j : ℝ) : ℂ) • (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0))]
  refine ⟨hsummable, ?_⟩
  have htsum_sq : ‖∑' j : ℕ, (if m ≤ j then ((γ j : ℝ) : ℂ) •
        (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)‖ ^ 2 =
      ∑' j : ℕ, ‖if m ≤ j then ((γ j : ℝ) : ℂ) •
        (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0‖ ^ 2 :=
    tendsto_nhds_unique (((hsummable.hasSum.tendsto_sum_nat).norm.pow 2).congr fun N => hpyth_s (Finset.range N))
      hsq.hasSum.tendsto_sum_nat
  have hsq_le : ‖∑' j : ℕ, (if m ≤ j then ((γ j : ℝ) : ℂ) •
        (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)‖ ^ 2 ≤
      (Real.sqrt 2 * C₀ * ‖G‖) ^ 2 := by
    rw [htsum_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have heq_s : ∑' j : ℕ, ‖if m ≤ j then ((γ j : ℝ) : ℂ) •
          (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0‖ ^ 2 =
        ∑' k : ℕ, ‖shiftOp m γ (fun j => vecXp M j (projHarmonicVec M j G))
          (fun j => vecXm M j (projHarmonicVec M j G)) k‖ ^ 2 := by
      have hsplit := hsb.1.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, shiftOp_of_le m γ _ _ (Nat.zero_le m), norm_zero, zero_pow two_ne_zero, zero_add] at hsplit
      rw [← hsplit]; refine tsum_congr fun j => ?_
      by_cases hj : m ≤ j
      · rw [if_pos hj, shiftOp_succ_of_le m γ _ _ hj]
      · rw [if_neg hj, shiftOp_of_le m γ _ _ (by omega)]
    rw [heq_s]
    calc _ ≤ 2 * C₀ ^ 2 * ∑' j, (‖vecXp M j (projHarmonicVec M j G)‖ ^ 2 + ‖vecXm M j (projHarmonicVec M j G)‖ ^ 2) := hsb.2
      _ ≤ 2 * C₀ ^ 2 * ‖G‖ ^ 2 := mul_le_mul_of_nonneg_left hterm_sq.2 (by positivity)
  have hrhs_nn : 0 ≤ Real.sqrt 2 * C₀ * ‖G‖ := by positivity
  nlinarith [norm_nonneg (∑' j : ℕ, (if m ≤ j then ((γ j : ℝ) : ℂ) •
    (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0))]

include hne hν_chart in
/-- Bounded shift operator `L_m^{(γ)} : Lp ℂ^d 2 ν →L[ℂ] Lp ℂ 2 ν`. -/
noncomputable def shiftVecOp (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ) (hγ : ∀ j, |γ j| ≤ C₀) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun G => ∑' j : ℕ, (if m ≤ j then ((γ j : ℝ) : ℂ) •
        (vecXp M j (projHarmonicVec M j G) - vecXm M (j + 2) (projHarmonicVec M (j + 2) G)) else 0)
      map_add' := fun G₁ G₂ => by
        rw [← (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G₁).1.tsum_add
          (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G₂).1]
        refine tsum_congr fun j => ?_
        split_ifs
        · simp only [map_add, smul_sub, smul_add]; abel
        · simp
      map_smul' := fun α G => by
        simp only [RingHom.id_apply]
        rw [← (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G).1.tsum_const_smul]
        refine tsum_congr fun j => ?_
        split_ifs
        · simp only [map_smul, RingHom.id_apply]; rw [← smul_sub, smul_comm]
        · simp }
    (Real.sqrt 2 * C₀)
    (fun G => by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G).2)

include hne hν_chart in
lemma shiftVecOp_norm_le (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ) (hγ : ∀ j, |γ j| ≤ C₀)
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    ‖shiftVecOp M hne hν_chart m γ C₀ hγ G‖ ≤ Real.sqrt 2 * C₀ * ‖G‖ := by
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg (γ 0)) (hγ 0)
  exact (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G).2

include hne hν_chart in
/-- Exact inner product against `shiftVecOp`: matches the RHS of `bilinear_B1_infinite`! -/
lemma ip_shiftVecOp_eq_tsum (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ) (hγ : ∀ j, |γ j| ≤ C₀)
    (A : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    ip A (shiftVecOp M hne hν_chart m γ C₀ hγ G) =
      ∑' j : ℕ, ip (projHarmonic M (j + m + 1) A)
        (shiftOp m γ (fun k => vecXp M k (projHarmonicVec M k G))
          (fun k => vecXm M k (projHarmonicVec M k G)) (j + m + 1)) := by
  have hsum := (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G).1
  let term : ℕ → Lp ℂ 2 ν := fun k =>
    if m ≤ k then ((γ k : ℝ) : ℂ) • (vecXp M k (projHarmonicVec M k G) - vecXm M (k + 2) (projHarmonicVec M (k + 2) G)) else 0
  have hsum_ip : HasSum (fun k : ℕ => ip A (term k)) (ip A (shiftVecOp M hne hν_chart m γ C₀ hγ G)) := by
    have hL : Continuous (fun x : Lp ℂ 2 ν => ip A x) := Continuous.inner continuous_id continuous_const
    have hmap : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, ip A (term k)) atTop
        (𝓝 (ip A (shiftVecOp M hne hν_chart m γ C₀ hγ G))) := by
      have h1 := (hL.tendsto _).comp hsum.hasSum
      refine h1.congr fun s => ?_
      change ip A (∑ k ∈ s, term k) = ∑ k ∈ s, ip A (term k)
      unfold ip; exact sum_inner _ _ _
    exact hmap
  have hsplit := hsum_ip.summable.sum_add_tsum_nat_add m
  have hhead : ∑ k ∈ Finset.range m, ip A (term k) = 0 := Finset.sum_eq_zero fun k hk => by
    have hlt : ¬ (m ≤ k) := by rw [Finset.mem_range] at hk; omega
    simp [term, hlt, ip]
  rw [hhead, zero_add, hsum_ip.tsum_eq] at hsplit
  rw [← hsplit]
  refine tsum_congr fun j => ?_
  have hge : m ≤ j + m := Nat.le_add_left m j
  have hmem : term (j + m) ∈ harmSubspace M (j + m + 1) := shiftVecOp_term_mem M hne hν_chart m γ G (j + m)
  have hP : projHarmonic M (j + m + 1) (term (j + m)) = term (j + m) := projHarmonic_eq_self_of_mem M hmem
  have hip_eq : ip A (term (j + m)) = ip (projHarmonic M (j + m + 1) A) (term (j + m)) := by
    unfold ip
    calc ⟪term (j + m), A⟫_ℂ = ⟪projHarmonic M (j + m + 1) (term (j + m)), A⟫_ℂ := by rw [hP]
      _ = ⟪term (j + m), projHarmonic M (j + m + 1) A⟫_ℂ := projHarmonic_self_adjoint M (j + m + 1) _ _
  rw [hip_eq]; congr 1
  dsimp only [term]; rw [if_pos hge, shiftOp_succ_of_le m γ _ _ hge]

include hne hν_chart in
/-- Exact conjugate inner product `ip (shiftVecOp m γ G) A` (matches the second half of `bilinear_B1_infinite`). -/
lemma ip_shiftVecOp_left_eq_tsum (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ) (hγ : ∀ j, |γ j| ≤ C₀)
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) (A : Lp ℂ 2 ν) :
    ip (shiftVecOp M hne hν_chart m γ C₀ hγ G) A =
      ∑' j : ℕ, ip (shiftOp m γ (fun k => vecXp M k (projHarmonicVec M k G))
          (fun k => vecXm M k (projHarmonicVec M k G)) (j + m + 1))
        (projHarmonic M (j + m + 1) A) := by
  have h1 := congrArg conj (ip_shiftVecOp_eq_tsum M hne hν_chart m γ C₀ hγ A G)
  have hconj_ip : ∀ x y : Lp ℂ 2 ν, conj (ip x y) = ip y x := fun x y => inner_conj_symm x y
  rw [hconj_ip, Complex.conj_tsum] at h1
  rw [h1]; exact tsum_congr fun j => hconj_ip _ _

include hne hν_chart in
/-- **Commutation `mollifyOp ε (shiftVecOp m γ G) = shiftVecOp m γ (mollifyVecOp ε G)`!** -/
theorem mollifyOp_shiftVecOp_comm {ε : ℝ} (hε : 0 < ε) (m : ℕ) (γ : ℕ → ℝ) (C₀ : ℝ)
    (hγ : ∀ j, |γ j| ≤ C₀) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    mollifyOp M hne hν_chart ε hε (shiftVecOp M hne hν_chart m γ C₀ hγ G) =
      shiftVecOp M hne hν_chart m γ C₀ hγ (mollifyVecOp M hne hν_chart ε hε G) := by
  have hsum1 := (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ G).1
  have hsum2 := (shiftVecOp_summable_and_norm M hne hν_chart m γ C₀ hγ (mollifyVecOp M hne hν_chart ε hε G)).1
  have hL := ((mollifyOp M hne hν_chart ε hε).continuous.tendsto _).comp hsum1.hasSum.tendsto_sum_nat
  have hR := hsum2.hasSum.tendsto_sum_nat
  have hterm : ∀ k : ℕ,
      mollifyOp M hne hν_chart ε hε (if m ≤ k then ((γ k : ℝ) : ℂ) •
        (vecXp M k (projHarmonicVec M k G) - vecXm M (k + 2) (projHarmonicVec M (k + 2) G)) else 0) =
      if m ≤ k then ((γ k : ℝ) : ℂ) •
        (vecXp M k (projHarmonicVec M k (mollifyVecOp M hne hν_chart ε hε G)) -
         vecXm M (k + 2) (projHarmonicVec M (k + 2) (mollifyVecOp M hne hν_chart ε hε G))) else 0 := fun k => by
    split_ifs
    · rw [map_smul, map_sub]; congr 1; congr 1
      · unfold vecXp; simp only [ContinuousLinearMap.comp_apply]
        rw [← projHarmonic_mollifyOp_comm M hne hν_chart hε, ← vecGeodesicX_mollifyVecOp M hne hν_chart hε,
          ← projHarmonicVec_mollifyVecOp_comm M hne hν_chart hε]
      · unfold vecXm; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel_right, ContinuousLinearMap.comp_apply]
        rw [← projHarmonic_mollifyOp_comm M hne hν_chart hε, ← vecGeodesicX_mollifyVecOp M hne hν_chart hε,
          ← projHarmonicVec_mollifyVecOp_comm M hne hν_chart hε]
    · exact map_zero _
  refine tendsto_nhds_unique (hL.congr fun N => ?_) hR
  simp only [Function.comp_apply, map_sum, hterm]


end RadialMollifier

end PolyhedralBilliards

end

