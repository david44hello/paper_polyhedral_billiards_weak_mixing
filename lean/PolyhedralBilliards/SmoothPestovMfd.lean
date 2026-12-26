-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.HarmonicBundle
public import PolyhedralBilliards.SphericalHarmonicsPestov
public import PolyhedralBilliards.LocalPlaneWave
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Covariant `L²` Vector Bundle, Weak Spatial Gradients, and Smooth Pestov System on `SM°`

Implements Section 3 on any compact oriented flat polyhedral cone `d`-manifold `M : FlatConeMfd d hd`
(`d ≥ 2`):
1. Complexified `O(d)` action `orthApplyC` on `ℂ^d = EuclideanSpace ℂ (Fin d)` and covariant
   representation of `L²(SM°; π_M^* TM° ⊗ ℂ)` via the measurable `frameChart` frame as
   `Lp (EuclideanSpace ℂ (Fin d)) 2 ν`.
2. Bounded first-order fiber operators `vecGeodesicX`, `vecGradPerp`, `vecXp`, `vecXm`,
   `gradVHarmOp`, and `vecHodgeDiv0` acting continuously on `Lp (EuclideanSpace ℂ (Fin d)) 2 ν`,
   automatically preserving both weak and strong convergence.
3. Weak spatial gradient predicate `HasWeakGrad M ν u G`, its uniqueness, weak/strong closedness,
   product rule with `IsSmoothCompactOnM`, and direct implication of `HasDistGradPlaneWave`.
4. Smooth compactly supported scalar/tangential submodules `SmoothScalarSubmodule` and
   `SmoothTanVecSubmodule`, instantiation of `FlatPestovSystem` and `HarmonicMode`, and the
   all-dimension Pestov identities `(P1)`, `(P2)`, `(P3)`, `(P3-d3)`, and `(P2-d2)`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter PolyhedralBilliards.PestovCore

/-! ## Section 1: Complexified `O(d)` Action on `EuclideanSpace ℂ (Fin d)` -/

section ComplexOrthAction

/-- Complexified orthogonal transformation `R_ℂ : ℂ^d →ₗ[ℂ] ℂ^d` for `R ∈ O(ℝ^d)`. -/
noncomputable def orthApplyCLinear {d : ℕ} (R : OrthGroup (EuclideanVec d)) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun w := WithLp.toLp 2 (fun a : Fin d => ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * w b)
  map_add' u v := by
    ext a
    simp only [PiLp.toLp_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext a
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

lemma orthApplyCLinear_apply {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (w : EuclideanSpace ℂ (Fin d)) (a : Fin d) :
    orthApplyCLinear R w a = ∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * w b := rfl

lemma orthApplyCLinear_realVec {d : ℕ} (R : OrthGroup (EuclideanVec d)) (v : EuclideanVec d) :
    orthApplyCLinear R (WithLp.toLp 2 (fun a => (v a : ℂ))) =
      WithLp.toLp 2 (fun a => (orthApply R v a : ℂ)) := by
  ext a
  rw [orthApplyCLinear_apply]
  simp only [PiLp.toLp_apply]
  have hv : v = ∑ b : Fin d, v b • eVec d b := (sum_coord_smul_eVec v).symm
  conv_rhs => rw [hv]
  have hmap : orthApply R (∑ b : Fin d, v b • eVec d b) =
      ∑ b : Fin d, v b • orthApply R (eVec d b) := by
    change R.1.val (∑ b : Fin d, v b • eVec d b) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => map_smul R.1.val _ _
  rw [hmap]
  have hsum : (∑ b : Fin d, v b • orthApply R (eVec d b)) a =
      ∑ b : Fin d, v b * orthApply R (eVec d b) a := by
    change EuclideanSpace.proj a (∑ b : Fin d, v b • orthApply R (eVec d b)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => by simp [EuclideanSpace.proj]
  rw [hsum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_mul]; ring

lemma orthApplyCLinear_one {d : ℕ} (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyCLinear (1 : OrthGroup (EuclideanVec d)) w = w := by
  ext a
  rw [orthApplyCLinear_apply]
  simp only [haar_orthApply_one, eVec_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma orthApplyCLinear_mul {d : ℕ} (R₁ R₂ : OrthGroup (EuclideanVec d))
    (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyCLinear (R₁ * R₂) w = orthApplyCLinear R₁ (orthApplyCLinear R₂ w) := by
  ext a
  rw [orthApplyCLinear_apply, orthApplyCLinear_apply]
  simp_rw [orthApplyCLinear_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hvec : orthApply R₂ (eVec d c) = ∑ b : Fin d, (orthApply R₂ (eVec d c) b) • eVec d b :=
    (sum_coord_smul_eVec _).symm
  have h1 : orthApply (R₁ * R₂) (eVec d c) =
      ∑ b : Fin d, (orthApply R₂ (eVec d c) b) • orthApply R₁ (eVec d b) := by
    conv_lhs => rw [haar_orthApply_mul, hvec]
    change R₁.1.val (∑ b : Fin d, (orthApply R₂ (eVec d c) b) • eVec d b) =
      ∑ b : Fin d, (orthApply R₂ (eVec d c) b) • R₁.1.val (eVec d b)
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => map_smul R₁.1.val _ _
  rw [h1]
  have hsum : (∑ b : Fin d, orthApply R₂ (eVec d c) b • orthApply R₁ (eVec d b)) a =
      ∑ b : Fin d, orthApply R₂ (eVec d c) b * orthApply R₁ (eVec d b) a := by
    change EuclideanSpace.proj a (∑ b : Fin d, orthApply R₂ (eVec d c) b • orthApply R₁ (eVec d b)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => by simp [EuclideanSpace.proj]
  rw [hsum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_mul]; ring

lemma orthApplyCLinear_inner {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (u w : EuclideanSpace ℂ (Fin d)) :
    ⟪orthApplyCLinear R u, orthApplyCLinear R w⟫_ℂ = ⟪u, w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [orthApplyCLinear_apply, RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal]
  have hcol : ∀ b c : Fin d,
      ∑ a : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * ((orthApply R (eVec d c) a : ℝ) : ℂ) =
      if b = c then 1 else 0 := by
    intro b c
    have hcast : ∑ a : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * ((orthApply R (eVec d c) a : ℝ) : ℂ) =
        ((∑ a : Fin d, orthApply R (eVec d b) a * orthApply R (eVec d c) a : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => (Complex.ofReal_mul _ _).symm
    rw [hcast]
    have hreal : ∑ a : Fin d, orthApply R (eVec d b) a * orthApply R (eVec d c) a =
        ⟪orthApply R (eVec d b), orthApply R (eVec d c)⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hreal, haar_orthApply_inner]
    have hbc : ⟪eVec d b, eVec d c⟫_ℝ = if b = c then 1 else 0 := by
      rw [eVec, eVec, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [hbc]
    split_ifs <;> simp
  calc ∑ a : Fin d, (∑ c : Fin d, ((orthApply R (eVec d c) a : ℝ) : ℂ) * w c) *
          (∑ b : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * conj (u b))
      = ∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d,
          (((orthApply R (eVec d b) a : ℝ) : ℂ) * ((orthApply R (eVec d c) a : ℝ) : ℂ)) *
            (w c * conj (u b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ c : Fin d, ∑ b : Fin d,
          (∑ a : Fin d, ((orthApply R (eVec d b) a : ℝ) : ℂ) * ((orthApply R (eVec d c) a : ℝ) : ℂ)) *
            (w c * conj (u b)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ c : Fin d, ∑ b : Fin d, (if b = c then (1 : ℂ) else 0) * (w c * conj (u b)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [hcol b c]
    _ = ∑ c : Fin d, w c * conj (u c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [hbc]
        · intro h; exact absurd (Finset.mem_univ c) h

/-- Complexified orthogonal transformation as a `ℂ`-linear isometry equivalence `ℂ^d ≃ₗᵢ[ℂ] ℂ^d`. -/
noncomputable def orthApplyC {d : ℕ} (R : OrthGroup (EuclideanVec d)) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun := orthApplyCLinear R
  invFun := orthApplyCLinear R⁻¹
  map_add' := (orthApplyCLinear R).map_add'
  map_smul' := (orthApplyCLinear R).map_smul'
  left_inv w := by rw [← orthApplyCLinear_mul, inv_mul_cancel, orthApplyCLinear_one]
  right_inv w := by rw [← orthApplyCLinear_mul, mul_inv_cancel, orthApplyCLinear_one]
  norm_map' w := by
    have h := orthApplyCLinear_inner R w w
    have hre_norm : ∀ z : EuclideanSpace ℂ (Fin d), (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z => by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z]
      norm_cast
    have hre := congrArg Complex.re h
    rw [hre_norm, hre_norm] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

lemma orthApplyC_apply {d : ℕ} (R : OrthGroup (EuclideanVec d)) (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyC R w = orthApplyCLinear R w := rfl

@[simp] lemma orthApplyC_one {d : ℕ} (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyC (1 : OrthGroup (EuclideanVec d)) w = w := by
  rw [orthApplyC_apply]; exact orthApplyCLinear_one w

@[simp] lemma orthApplyC_mul {d : ℕ} (R₁ R₂ : OrthGroup (EuclideanVec d))
    (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyC (R₁ * R₂) w = orthApplyC R₁ (orthApplyC R₂ w) := by
  simp only [orthApplyC_apply]; exact orthApplyCLinear_mul R₁ R₂ w

@[simp] lemma orthApplyC_inv_apply {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyC R⁻¹ (orthApplyC R w) = w := by rw [← orthApplyC_mul, inv_mul_cancel, orthApplyC_one]

@[simp] lemma orthApplyC_apply_inv {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (w : EuclideanSpace ℂ (Fin d)) :
    orthApplyC R (orthApplyC R⁻¹ w) = w := by rw [← orthApplyC_mul, mul_inv_cancel, orthApplyC_one]

lemma orthApplyC_inner {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (u w : EuclideanSpace ℂ (Fin d)) :
    ⟪orthApplyC R u, orthApplyC R w⟫_ℂ = ⟪u, w⟫_ℂ := by
  simp only [orthApplyC_apply]; exact orthApplyCLinear_inner R u w

/-- Pairing of a rotated real unit vector with a rotated complex vector is rotation-invariant! -/
lemma sum_orthSphere_orthApplyC {d : ℕ} (R : OrthGroup (EuclideanVec d))
    (v : EuclideanVec d) (w : EuclideanSpace ℂ (Fin d)) :
    ∑ a : Fin d, ((orthApply R v a : ℝ) : ℂ) * orthApplyC R w a =
      ∑ a : Fin d, (v a : ℂ) * w a := by
  let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => (v a : ℂ))
  have h1 : orthApplyC R vC = WithLp.toLp 2 (fun a => (orthApply R v a : ℂ)) := by
    rw [orthApplyC_apply]; exact orthApplyCLinear_realVec R v
  have h2 := orthApplyC_inner R vC w
  rw [h1, PiLp.inner_apply, PiLp.inner_apply] at h2
  simp only [PiLp.toLp_apply, RCLike.inner_apply, Complex.conj_ofReal] at h2
  calc ∑ a : Fin d, ((orthApply R v a : ℝ) : ℂ) * orthApplyC R w a
      = ∑ a : Fin d, orthApplyC R w a * ((orthApply R v a : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = ∑ a : Fin d, w a * (v a : ℂ) := by simpa only [vC, PiLp.toLp_apply, Complex.conj_ofReal] using h2
    _ = ∑ a : Fin d, (v a : ℂ) * w a := by
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _

end ComplexOrthAction

/-! ## Section 2: Covariant `L²` Vector Bundle and Bounded Fiber Operators -/

section L2VecBundle

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Canonical measurable velocity coordinate `v_frame z ∈ S^{d-1}` in the `frameChart` frame. -/
noncomputable def frameVel (z : UnitTangent M) : Metric.sphere (0 : EuclideanVec d) 1 :=
  (utChartEquiv M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
    ⟨z, mem_frameChart_source M (utProj M z)⟩).2

lemma measurable_frameVel : Measurable (frameVel M) := by
  -- Piece by piece on `S(framePiece M n)` where `frameChart = atlasSeq M n`!
  intro s hs
  have heq : frameVel M ⁻¹' s =
      ⋃ n : ℕ, ({ z : UnitTangent M | utProj M z ∈ framePiece M n } ∩
        Subtype.val '' ((fun z : utChartDomain M (atlasSeq M n) =>
          (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) z).2) ⁻¹' s)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image, Subtype.exists]
    constructor
    · intro hz
      refine ⟨frameIdx M (utProj M z), rfl, z, mem_frameChart_source M (utProj M z), ?_, rfl⟩
      exact hz
    · rintro ⟨n, hn, w, hw, hws, rfl⟩
      have hidx : frameIdx M (utProj M w) = n := hn
      have heq_s : ∀ (k₁ k₂ : ℕ) (h₁ : (utProj M w).1 ∈ (atlasSeq M k₁).source)
          (h₂ : (utProj M w).1 ∈ (atlasSeq M k₂).source), k₁ = k₂ →
          (utChartEquiv M (atlasSeq M k₁) (atlasSeq_mem M k₁) ⟨w, h₁⟩).2 =
          (utChartEquiv M (atlasSeq M k₂) (atlasSeq_mem M k₂) ⟨w, h₂⟩).2 := by
        rintro k₁ _ h₁ h₂ rfl; rfl
      have hfv : frameVel M w = (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) ⟨w, hw⟩).2 :=
        heq_s (frameIdx M (utProj M w)) n (mem_frameChart_source M (utProj M w)) hw hidx
      rw [hfv]; exact hws
  rw [heq]
  refine MeasurableSet.iUnion fun n => ?_
  refine ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable).inter ?_
  have hcont : Continuous (fun z : utChartDomain M (atlasSeq M n) =>
      (utChartEquiv M (atlasSeq M n) (atlasSeq_mem M n) z).2) := by
    change Continuous (fun z : utChartDomain M (atlasSeq M n) =>
      (utChartHomeomorph M (atlasSeq M n) (atlasSeq_mem M n) z).2)
    exact continuous_snd.comp (utChartHomeomorph M (atlasSeq M n) (atlasSeq_mem M n)).continuous
  exact (MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M (atlasSeq M n)).measurableSet).measurableSet_image.mpr
    (hcont.measurable hs)

/-- Transition rotation from `frameChart M (utProj M z)` to a chart `c ∈ M.charts`. -/
noncomputable def frameToChartRot (c : FlatChart M.core.Carrier M.core.Sigma d)
    (z : UnitTangent M) : OrthGroup (EuclideanVec d) :=
  chartRot M (frameChart M (utProj M z)) c (utProj M z).1

lemma measurable_frameToChartRot_apply (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    {G : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hG : Measurable G) :
    Measurable (fun z : UnitTangent M =>
      if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (G z) else 0) := by
  -- On each `S(framePiece M n ∩ c.source)`, `chartRot (atlasSeq M n) c` is locally constant!
  have hloc : ∀ (n : ℕ), Measurable (fun z : UnitTangent M =>
      if (utProj M z).1 ∈ (atlasSeq M n).source ∩ c.source then
        orthApplyC (chartRot M (atlasSeq M n) c (utProj M z).1) (G z)
      else 0) := by
    intro n
    set cₙ := atlasSeq M n
    have hcₙ := atlasSeq_mem M n
    -- Cover `cₙ.source ∩ c.source` by countably many open balls where `chartRot` is constant!
    let S : Set (Set M.core.Carrier) :=
      { U | ∃ (p : M.core.Carrier) (r : ℝ), 0 < r ∧ U = Metric.ball p r ∧
          U ⊆ cₙ.source ∩ c.source ∧ ∀ y ∈ U, chartRot M cₙ c y = chartRot M cₙ c p }
    obtain ⟨T, hTcount, hTS, hTeq⟩ := TopologicalSpace.isOpen_sUnion_countable S (by
      rintro _ ⟨_, _, _, rfl, _, _⟩; exact Metric.isOpen_ball)
    have hcov : cₙ.source ∩ c.source = ⋃₀ T := by
      rw [hTeq]; ext p
      constructor
      · intro hp
        obtain ⟨r, hr, hsub, hconst⟩ := chartRot_locally_const M hcₙ hc hp
        exact ⟨Metric.ball p r, ⟨p, r, hr, rfl, hsub, hconst⟩, Metric.mem_ball_self hr⟩
      · rintro ⟨U, ⟨_, _, _, rfl, hsub, _⟩, hpU⟩; exact hsub hpU
    by_cases hTne : T.Nonempty
    · obtain ⟨U, hU_eq⟩ := hTcount.exists_eq_range hTne
      have hU_spec : ∀ k : ℕ, ∃ (p : M.core.Carrier) (r : ℝ), 0 < r ∧ U k = Metric.ball p r ∧
          U k ⊆ cₙ.source ∩ c.source ∧ ∀ y ∈ U k, chartRot M cₙ c y = chartRot M cₙ c p :=
        fun k => hTS (hU_eq ▸ Set.mem_range_self k)
      let D : ℕ → Set M.core.Carrier := fun k => U k \ ⋃ m < k, U m
      have hD_meas : ∀ k, MeasurableSet (D k) := fun k => by
        have hUo : ∀ m, IsOpen (U m) := fun m => by
          obtain ⟨_, _, _, heq, _, _⟩ := hU_spec m; rw [heq]; exact Metric.isOpen_ball
        exact (hUo k).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ => (hUo m).measurableSet)
      have hD_union : ⋃ k, D k = cₙ.source ∩ c.source := by
        rw [hcov, hU_eq, Set.sUnion_range]
        ext p; simp only [Set.mem_iUnion, D, Set.mem_sdiff, not_exists]
        exact ⟨fun ⟨k, hk, _⟩ => ⟨k, hk⟩, fun h => ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩⟩
      let rotAt : ℕ → OrthGroup (EuclideanVec d) := fun k =>
        chartRot M cₙ c (Classical.choose (hU_spec k))
      have hconst_D : ∀ k (y : M.core.Carrier), y ∈ D k → chartRot M cₙ c y = rotAt k := by
        intro k y hy
        have hsp := Classical.choose_spec (hU_spec k)
        exact (Classical.choose_spec hsp).2.2.2 y hy.1
      intro s hs
      have hpre : (fun z : UnitTangent M =>
            if (utProj M z).1 ∈ cₙ.source ∩ c.source then
              orthApplyC (chartRot M cₙ c (utProj M z).1) (G z) else 0) ⁻¹' s =
          (if (0 : EuclideanSpace ℂ (Fin d)) ∈ s then
            { z : UnitTangent M | (utProj M z).1 ∉ cₙ.source ∩ c.source } else ∅) ∪
          ⋃ k : ℕ, ({ z : UnitTangent M | (utProj M z).1 ∈ D k } ∩
            (fun z => orthApplyC (rotAt k) (G z)) ⁻¹' s) := by
        ext z
        by_cases hz : (utProj M z).1 ∈ cₙ.source ∩ c.source
        · have hzU : ∃ k, (utProj M z).1 ∈ D k := by rwa [← Set.mem_iUnion, hD_union]
          rcases hzU with ⟨k, hk⟩
          have hnot_other : ∀ m, (utProj M z).1 ∈ D m → m = k := by
            intro m hm
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hk.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hm.1⟩)
            · exact hm.2 (Set.mem_iUnion₂.mpr ⟨k, hgt, hk.1⟩)
          simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_union]
          have hfalse_left : z ∉ (if (0 : EuclideanSpace ℂ (Fin d)) ∈ s then
              { z : UnitTangent M | (utProj M z).1 ∉ cₙ.source ∩ c.source } else ∅) := by
            by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
            · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; exact not_not.mpr hz
            · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; exact Set.notMem_empty z
          rw [or_iff_right hfalse_left]
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hmem; exact ⟨k, hk, by rw [← hconst_D k _ hk]; exact hmem⟩
          · rintro ⟨m, hm, hmem⟩
            have hmk := hnot_other m hm
            subst hmk; rwa [hconst_D m _ hm]
        · have hnotD : ∀ k, (utProj M z).1 ∉ D k := fun k hk =>
            hz (hD_union ▸ Set.mem_iUnion.mpr ⟨k, hk⟩)
          simp only [Set.mem_preimage, hz, ↓reduceIte]
          simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
            hnotD, false_and, exists_false, or_false]
          by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
          · rw [if_pos h0]; exact iff_of_true h0 hz
          · rw [if_neg h0]; exact iff_of_false h0 (Set.notMem_empty z)
      rw [hpre]
      refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k => ?_)
      · split_ifs
        · exact ((cₙ.isOpen_source.inter c.isOpen_source).measurableSet.compl).preimage
            (continuous_subtypeVal.comp (continuous_utProj M)).measurable
        · exact MeasurableSet.empty
      · exact ((hD_meas k).preimage (continuous_subtypeVal.comp (continuous_utProj M)).measurable).inter
          (((orthApplyC (rotAt k)).continuous.measurable.comp hG) hs)
    · have hempty : cₙ.source ∩ c.source = ∅ := by
        rw [hcov]; simp [Set.not_nonempty_iff_eq_empty.mp hTne]
      have hzero : (fun z : UnitTangent M =>
          if (utProj M z).1 ∈ cₙ.source ∩ c.source then
            orthApplyC (chartRot M cₙ c (utProj M z).1) (G z) else 0) = fun _ => 0 := by
        ext z; simp [hempty]
      rw [hzero]; exact measurable_const
  -- Now stitch `framePiece M n` over `n : ℕ`
  intro s hs
  have heq : (fun z : UnitTangent M =>
        if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (G z) else 0) ⁻¹' s =
      ⋃ n : ℕ, ({ z : UnitTangent M | utProj M z ∈ framePiece M n } ∩
        (fun z : UnitTangent M =>
          if (utProj M z).1 ∈ (atlasSeq M n).source ∩ c.source then
            orthApplyC (chartRot M (atlasSeq M n) c (utProj M z).1) (G z) else 0) ⁻¹' s) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨frameIdx M (utProj M z), rfl, ?_⟩
      have hsrc : (utProj M z).1 ∈ (atlasSeq M (frameIdx M (utProj M z))).source :=
        mem_frameChart_source M (utProj M z)
      by_cases hzc : (utProj M z).1 ∈ c.source
      · simp only [hzc, ↓reduceIte, Set.mem_inter_iff, hsrc, and_true] at hz ⊢
        exact hz
      · simp only [hzc, ↓reduceIte, Set.mem_inter_iff, and_false] at hz ⊢
        exact hz
    · rintro ⟨n, hn, hzn⟩
      have hidx : frameIdx M (utProj M z) = n := hn
      have hsrc : (utProj M z).1 ∈ (atlasSeq M n).source := hidx ▸ mem_frameChart_source M (utProj M z)
      have hfc : frameChart M (utProj M z) = atlasSeq M n := by unfold frameChart; rw [hidx]
      unfold frameToChartRot; rw [hfc]
      by_cases hzc : (utProj M z).1 ∈ c.source
      · simp only [hzc, ↓reduceIte, Set.mem_inter_iff, hsrc, and_true] at hzn ⊢; exact hzn
      · simp only [hzc, ↓reduceIte, Set.mem_inter_iff, and_false] at hzn ⊢; exact hzn
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable).inter (hloc n hs)

/-- Chart coordinate pullback `G_c : ℝ^d × S^{d-1} → ℂ^d` of `G : UnitTangent M → ℂ^d`
    represented in the `frameChart` frame, rotated into chart `c ∈ M.charts`. -/
noncomputable def vecChartPullback
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d))
    (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) : EuclideanSpace ℂ (Fin d) :=
  if hy : q.1 ∈ c.target then
    orthApplyC (frameToChartRot M c (utChartInv M c hc q.1 hy q.2))
      (G (utChartInv M c hc q.1 hy q.2))
  else 0

lemma vecChartPullback_memLp {ν : Measure (UnitTangent M)}
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    MemLp (vecChartPullback M c hc G) 2 ((volume.restrict c.target).prod (sphereProbMeasure d)) := by
  have : NeZero d := neZero_of_two_le hd
  set G₀ : UnitTangent M → EuclideanSpace ℂ (Fin d) := (Lp.aestronglyMeasurable G).mk G
  have hG₀_meas : Measurable G₀ := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hG_eq : (G : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] G₀ := (Lp.aestronglyMeasurable G).ae_eq_mk
  let H : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
    if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (G z) else 0
  let H₀ : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
    if (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z) (G₀ z) else 0
  have hH₀_meas : Measurable H₀ := measurable_frameToChartRot_apply M c hc hG₀_meas
  have hH_ae : H =ᵐ[ν] H₀ := by
    filter_upwards [hG_eq] with z hz
    dsimp only [H, H₀]; rw [hz]
  have hH_mem : MemLp H 2 ν := by
    refine (Lp.memLp G).of_le (hH₀_meas.aestronglyMeasurable.congr hH_ae.symm)
      (Eventually.of_forall fun z => ?_)
    dsimp only [H]
    split_ifs
    · rw [(orthApplyC _).norm_map]
    · simp [norm_nonneg]
  set HLp : Lp (EuclideanSpace ℂ (Fin d)) 2 ν := hH_mem.toLp H
  have hpb := chartPullbackFn_memLp M hne hν_chart c hc HLp
  have hae : chartPullbackFn M c hc HLp =ᵐ[(volume.restrict c.target).prod (sphereProbMeasure d)]
      vecChartPullback M c hc G := by
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc (MemLp.coeFn_toLp hH_mem)] with q hq
    rw [hq]
    by_cases hy : q.1 ∈ c.target
    · simp only [chartPullbackFn, vecChartPullback, hy, ↓reduceDIte, H,
        utChartInv_mem_domain M c hc q.1 hy q.2, ↓reduceIte]
    · simp only [chartPullbackFn, vecChartPullback, hy, ↓reduceDIte]
  exact hpb.ae_eq hae

/-- Bounded fiberwise geodesic derivative `G ↦ v · G` from `Lp ℂ^d 2 ν` to `Lp ℂ 2 ν` (norm `≤ 1`). -/
noncomputable def vecGeodesicX {ν : Measure (UnitTangent M)} :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν :=
  have hmem : ∀ G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν,
      MemLp (fun z : UnitTangent M => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * G z a) 2 ν := by
    intro G
    have hsm : AEStronglyMeasurable (fun z : UnitTangent M =>
        ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * G z a) ν := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_
      have hv_m : Measurable (fun z : UnitTangent M => ((frameVel M z).1 a : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((EuclideanSpace.proj a).continuous.measurable.comp
            (continuous_subtypeVal.measurable.comp (measurable_frameVel M)))
      have hG_m : AEStronglyMeasurable (fun z : UnitTangent M => G z a) ν :=
        (EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G)
      exact hv_m.aestronglyMeasurable.mul hG_m
    refine (Lp.memLp G).of_le hsm (Eventually.of_forall fun z => ?_)
    -- Cauchy-Schwarz in `ℂ^d`: `‖∑ v_a G_a‖ ≤ ‖v‖ * ‖G z‖ = ‖G z‖`
    let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => ((frameVel M z).1 a : ℂ))
    have hvC_norm : ‖vC‖ = 1 := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_one]
      congr 1
      have h1 : ∀ a : Fin d, ‖vC a‖ ^ 2 = ((frameVel M z).1 a) ^ 2 := fun a => by
        simp [vC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [h1, sum_coord_sq_eq_norm_sq, mem_sphere_zero_iff_norm.mp (frameVel M z).2, one_pow]
    have hinner : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * G z a = ⟪vC, G z⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [vC, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hinner]
    calc ‖⟪vC, G z⟫_ℂ‖ ≤ ‖vC‖ * ‖G z‖ := norm_inner_le_norm _ _
      _ = ‖G z‖ := by rw [hvC_norm, one_mul]
  LinearMap.mkContinuous
    { toFun := fun G => (hmem G).toLp (fun z => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * G z a)
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (G₁ + G₂)), MemLp.coeFn_toLp (hmem G₁),
          MemLp.coeFn_toLp (hmem G₂), Lp.coeFn_add G₁ G₂,
          Lp.coeFn_add ((hmem G₁).toLp _) ((hmem G₂).toLp _)] with z h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h4, h5, h2, h3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by simp [mul_add]
      map_smul' := fun c G => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (c • G)), MemLp.coeFn_toLp (hmem G),
          Lp.coeFn_smul c G, Lp.coeFn_smul c ((hmem G).toLp _)] with z h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
        rw [h1, h3, h4, h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp [PiLp.smul_apply]; ring }
    1
    (fun G => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hmem G))]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hmem G).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable G)]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow ?_ (by positivity)) (by positivity)
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => ((frameVel M z).1 a : ℂ))
      have hvC_norm : ‖vC‖ = 1 := by
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_one]; congr 1
        have h1 : ∀ a : Fin d, ‖vC a‖ ^ 2 = ((frameVel M z).1 a) ^ 2 := fun a => by
          simp [vC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [h1, sum_coord_sq_eq_norm_sq, mem_sphere_zero_iff_norm.mp (frameVel M z).2, one_pow]
      have hinner : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * G z a = ⟪vC, G z⟫_ℂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun a _ => by simp [vC, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      rw [hinner]
      calc ‖⟪vC, G z⟫_ℂ‖ ≤ ‖vC‖ * ‖G z‖ := norm_inner_le_norm _ _
        _ = ‖G z‖ := by rw [hvC_norm, one_mul])

lemma vecGeodesicX_coeFn {ν : Measure (UnitTangent M)} (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    (vecGeodesicX M G : UnitTangent M → ℂ) =ᵐ[ν]
      fun z => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * G z a := by
  dsimp only [vecGeodesicX, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Bounded transverse spatial gradient projection `G ↦ G - (v · G) v` on `Lp ℂ^d 2 ν` (norm `≤ 1`). -/
noncomputable def vecGradPerp {ν : Measure (UnitTangent M)} :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  have hmem : ∀ G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν,
      MemLp (fun z : UnitTangent M => WithLp.toLp 2 (fun a : Fin d =>
        G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ))) 2 ν := by
    intro G
    have hsm : AEStronglyMeasurable (fun z : UnitTangent M => WithLp.toLp 2 (fun a : Fin d =>
        G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ))) ν := by
      have hcont : Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanSpace ℂ (Fin d) =>
          WithLp.toLp 2 (fun a : Fin d =>
            p.2 a - (∑ b : Fin d, (p.1.1 b : ℂ) * p.2 b) * (p.1.1 a : ℂ))) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
        have hc1 : Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanSpace ℂ (Fin d) => p.2 a) :=
          (EuclideanSpace.proj a).continuous.comp continuous_snd
        have hc2 : Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanSpace ℂ (Fin d) =>
            ∑ b : Fin d, (p.1.1 b : ℂ) * p.2 b) := by
          have hterm : ∀ b : Fin d, Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanSpace ℂ (Fin d) =>
              (p.1.1 b : ℂ) * p.2 b) := fun b =>
            (Complex.continuous_ofReal.comp ((EuclideanSpace.proj b).continuous.comp
              (continuous_subtypeVal.comp continuous_fst))).mul
              ((EuclideanSpace.proj b).continuous.comp continuous_snd)
          exact Finset.induction_on (Finset.univ : Finset (Fin d)) (by simp [continuous_const])
            fun b s hb ih => by simp only [Finset.sum_insert hb]; exact (hterm b).add ih
        have hc3 : Continuous (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanSpace ℂ (Fin d) =>
            (p.1.1 a : ℂ)) :=
          Complex.continuous_ofReal.comp ((EuclideanSpace.proj a).continuous.comp
            (continuous_subtypeVal.comp continuous_fst))
        exact hc1.sub (hc2.mul hc3)
      exact hcont.comp_aestronglyMeasurable ((measurable_frameVel M).aestronglyMeasurable.prodMk
        (Lp.aestronglyMeasurable G))
    refine (Lp.memLp G).of_le hsm (Eventually.of_forall fun z => ?_)
    -- Pointwise Pythagorean: `‖G z - (v · G z) v‖² + ‖v · G z‖² = ‖G z‖²`, so `‖·‖ ≤ ‖G z‖`!
    let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => ((frameVel M z).1 a : ℂ))
    have hvC_norm : ‖vC‖ = 1 := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_one]; congr 1
      have h1 : ∀ a : Fin d, ‖vC a‖ ^ 2 = ((frameVel M z).1 a) ^ 2 := fun a => by
        simp [vC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [h1, sum_coord_sq_eq_norm_sq, mem_sphere_zero_iff_norm.mp (frameVel M z).2, one_pow]
    have hinner : ∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b = ⟪vC, G z⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun b _ => by simp [vC, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    have hvec_eq : WithLp.toLp 2 (fun a : Fin d =>
        G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ)) =
        G z - ⟪vC, G z⟫_ℂ • vC := by
      ext a; simp [vC, hinner]
    rw [hvec_eq]
    have horth : ⟪G z - ⟪vC, G z⟫_ℂ • vC, ⟪vC, G z⟫_ℂ • vC⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hvC_norm]
      simp [mul_comm]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (G z - ⟪vC, G z⟫_ℂ • vC) (⟪vC, G z⟫_ℂ • vC) horth
    rw [sub_add_cancel] at hpyth
    nlinarith [norm_nonneg (G z - ⟪vC, G z⟫_ℂ • vC), norm_nonneg (G z), norm_nonneg (⟪vC, G z⟫_ℂ • vC)]
  LinearMap.mkContinuous
    { toFun := fun G => (hmem G).toLp (fun z => WithLp.toLp 2 (fun a : Fin d =>
        G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ)))
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (G₁ + G₂)), MemLp.coeFn_toLp (hmem G₁),
          MemLp.coeFn_toLp (hmem G₂), Lp.coeFn_add G₁ G₂,
          Lp.coeFn_add ((hmem G₁).toLp _) ((hmem G₂).toLp _)] with z h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h4, h5, h2, h3]
        ext a; simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib, add_mul]; ring
      map_smul' := fun c G => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (c • G)), MemLp.coeFn_toLp (hmem G),
          Lp.coeFn_smul c G, Lp.coeFn_smul c ((hmem G).toLp _)] with z h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h3, h4, h2]
        ext a; simp only [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
        have hsum : ∑ b : Fin d, ((frameVel M z).1 b : ℂ) * (c * G z b) =
            c * ∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsum]; ring }
    1
    (fun G => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hmem G))]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (hmem G).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable G)]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow ?_ (by positivity)) (by positivity)
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => ((frameVel M z).1 a : ℂ))
      have hvC_norm : ‖vC‖ = 1 := by
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_one]; congr 1
        have h1 : ∀ a : Fin d, ‖vC a‖ ^ 2 = ((frameVel M z).1 a) ^ 2 := fun a => by
          simp [vC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [h1, sum_coord_sq_eq_norm_sq, mem_sphere_zero_iff_norm.mp (frameVel M z).2, one_pow]
      have hinner : ∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b = ⟪vC, G z⟫_ℂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun b _ => by simp [vC, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
      have hvec_eq : WithLp.toLp 2 (fun a : Fin d =>
          G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ)) =
          G z - ⟪vC, G z⟫_ℂ • vC := by ext a; simp [vC, hinner]
      rw [hvec_eq]
      have horth : ⟪G z - ⟪vC, G z⟫_ℂ • vC, ⟪vC, G z⟫_ℂ • vC⟫_ℂ = 0 := by
        rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hvC_norm]; simp [mul_comm]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
        (G z - ⟪vC, G z⟫_ℂ • vC) (⟪vC, G z⟫_ℂ • vC) horth
      rw [sub_add_cancel] at hpyth
      nlinarith [norm_nonneg (G z - ⟪vC, G z⟫_ℂ • vC), norm_nonneg (G z), norm_nonneg (⟪vC, G z⟫_ℂ • vC)])

lemma vecGradPerp_coeFn {ν : Measure (UnitTangent M)} (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    (vecGradPerp M G : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      fun z => WithLp.toLp 2 (fun a : Fin d =>
        G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ)) := by
  dsimp only [vecGradPerp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Exact `L²` Pythagorean identity `‖G‖² = ‖vecGeodesicX G‖² + ‖vecGradPerp G‖²`! -/
theorem norm_sq_eq_vecGeodesicX_add_vecGradPerp {ν : Measure (UnitTangent M)}
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    ‖G‖ ^ 2 = ‖vecGeodesicX M G‖ ^ 2 + ‖vecGradPerp M G‖ ^ 2 := by
  have hnorm_sq_C : ∀ x : Lp ℂ 2 ν, ‖x‖ ^ 2 = ∫ z, ‖x z‖ ^ 2 ∂ν := fun x => by
    rw [← Complex.ofReal_inj]
    have h1 := L2.inner_def (𝕜 := ℂ) x x
    have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x, Complex.ofReal_pow]; rfl
    rw [h2, h1]
    have h3 : (fun z => ⟪x z, x z⟫_ℂ) = fun z => ((‖x z‖ ^ 2 : ℝ) : ℂ) := by
      ext z; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x z), Complex.ofReal_pow]; rfl
    rw [h3]
    exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp x).integrable_norm_pow (by norm_num))
  have hnorm_sq_V : ∀ x : Lp (EuclideanSpace ℂ (Fin d)) 2 ν, ‖x‖ ^ 2 = ∫ z, ‖x z‖ ^ 2 ∂ν := fun x => by
    rw [← Complex.ofReal_inj]
    have h1 := L2.inner_def (𝕜 := ℂ) x x
    have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x, Complex.ofReal_pow]; rfl
    rw [h2, h1]
    have h3 : (fun z => ⟪x z, x z⟫_ℂ) = fun z => ((‖x z‖ ^ 2 : ℝ) : ℂ) := by
      ext z; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x z), Complex.ofReal_pow]; rfl
    rw [h3]
    exact Complex.ofRealCLM.integral_comp_comm ((Lp.memLp x).integrable_norm_pow (by norm_num))
  rw [hnorm_sq_V G, hnorm_sq_C (vecGeodesicX M G), hnorm_sq_V (vecGradPerp M G),
    ← integral_add ((Lp.memLp (vecGeodesicX M G)).integrable_norm_pow (by norm_num))
      ((Lp.memLp (vecGradPerp M G)).integrable_norm_pow (by norm_num))]
  apply integral_congr_ae
  filter_upwards [vecGeodesicX_coeFn M G, vecGradPerp_coeFn M G] with z hX hP
  rw [hX, hP]
  let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => ((frameVel M z).1 a : ℂ))
  have hvC_norm : ‖vC‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_one]; congr 1
    have h1 : ∀ a : Fin d, ‖vC a‖ ^ 2 = ((frameVel M z).1 a) ^ 2 := fun a => by
      simp [vC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [h1, sum_coord_sq_eq_norm_sq, mem_sphere_zero_iff_norm.mp (frameVel M z).2, one_pow]
  have hinner : ∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b = ⟪vC, G z⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ => by simp [vC, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hvec_eq : WithLp.toLp 2 (fun a : Fin d =>
      G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ)) =
      G z - ⟪vC, G z⟫_ℂ • vC := by ext a; simp [vC, hinner]
  rw [hvec_eq, hinner]
  have horth : ⟪G z - ⟪vC, G z⟫_ℂ • vC, ⟪vC, G z⟫_ℂ • vC⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hvC_norm]; simp [mul_comm]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    (G z - ⟪vC, G z⟫_ℂ • vC) (⟪vC, G z⟫_ℂ • vC) horth
  simp_rw [← sq] at hpyth
  rw [sub_add_cancel, norm_smul, hvC_norm, mul_one] at hpyth
  linarith

/-- Bounded raising/lowering spatial derivative operators on `Lp ℂ^d 2 ν`. -/
noncomputable def vecXp {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν] (j : ℕ) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (projHarmonic M (j + 1)).comp (vecGeodesicX M)

noncomputable def vecXm {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν] (j : ℕ) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp ℂ 2 ν :=
  if j = 0 then 0 else (projHarmonic M (j - 1)).comp (vecGeodesicX M)

/-- Pointwise spherical gradient `∇^v (homogZeroExt k p)` of a homogeneous polynomial `p` on `S^{d-1}`. -/
noncomputable def polyGradV {d : ℕ} (k : ℕ) (p : MvPolynomial (Fin d) ℂ)
    (v : Metric.sphere (0 : EuclideanVec d) 1) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun a : Fin d => gradV (fun _ w => homogZeroExt k p w) 0 v.1 a)

lemma contDiff_evalPolyVec {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalPolyVec p) := by
  refine MvPolynomial.induction_on (motive := fun q => ContDiff ℝ (⊤ : ℕ∞) (evalPolyVec q)) p
    (fun c => by
      have : (evalPolyVec (MvPolynomial.C c) : EuclideanVec d → ℂ) = fun _ => c := by
        ext v; simp [evalPolyVec]
      rw [this]; exact contDiff_const)
    (fun p q hp hq => by
      have : evalPolyVec (p + q) = fun v => evalPolyVec p v + evalPolyVec q v := by
        ext v; simp [evalPolyVec, map_add]
      rw [this]; exact hp.add hq)
    (fun p a hp => by
      have : evalPolyVec (p * MvPolynomial.X a) = fun v => evalPolyVec p v * (v a : ℂ) := by
        ext v; simp [evalPolyVec, map_mul]
      rw [this]
      exact hp.mul (Complex.ofRealCLM.contDiff.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) a).contDiff))

lemma contDiffOn_homogZeroExt {d : ℕ} (k : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (homogZeroExt k p) ({0}ᶜ : Set (EuclideanVec d)) := by
  intro v hv
  have hv0 : v ≠ 0 := hv
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanVec d => ‖w‖) v := contDiffAt_norm ℝ hv0
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanVec d => (‖w‖ ^ k)⁻¹) v :=
    (hnorm.pow k).inv (pow_ne_zero k (norm_ne_zero_iff.mpr hv0))
  have hsmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : EuclideanVec d => ((‖w‖ ^ k)⁻¹ : ℝ) • evalPolyVec p w) v :=
    hpow.smul (contDiff_evalPolyVec p).contDiffAt
  exact hsmul.contDiffWithinAt

lemma continuous_polyGradV {d : ℕ} (k : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    Continuous (polyGradV k p) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  have hcd : ContDiffOn ℝ (1 : WithTop ℕ∞) (homogZeroExt k p) ({0}ᶜ : Set (EuclideanVec d)) :=
    (contDiffOn_homogZeroExt k p).of_le (by simp)
  have hcont_fd : ContinuousOn (fderiv ℝ (homogZeroExt k p)) ({0}ᶜ : Set (EuclideanVec d)) :=
    hcd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
  have hcont_a : ContinuousOn (fun w : EuclideanVec d => fderiv ℝ (homogZeroExt k p) w (eVec d a))
      ({0}ᶜ : Set (EuclideanVec d)) :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp_continuousOn hcont_fd
  refine hcont_a.comp_continuous continuous_subtypeVal fun v => ?_
  intro h0
  have hv1 := mem_sphere_zero_iff_norm.mp v.2
  rw [h0, norm_zero] at hv1
  norm_num at hv1

lemma exists_bound_polyGradV {d : ℕ} (k : ℕ) (p : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Metric.sphere (0 : EuclideanVec d) 1, ‖polyGradV k p v‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_polyGradV k p).norm.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun v => ?_⟩
  have := hC v (Set.mem_univ v)
  rw [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact this.trans (le_max_left C 0)

/-- Pointwise evaluation of `∇^v (P_k u)` in the `frameChart` frame. -/
noncomputable def gradVHarmRaw {ν : Measure (UnitTangent M)} (k : ℕ) (u : Lp ℂ 2 ν)
    (z : UnitTangent M) : EuclideanSpace ℂ (Fin d) :=
  let u₀ := (Lp.aestronglyMeasurable u).mk u
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  ∑ α : Fin (harmDim d k),
    (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
      conj (evalPolyVec (harmBasisPoly d k α) w.1) *
        chartPullbackFn M c hc u₀ (c.toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
      polyGradV k (harmBasisPoly d k α) (frameVel M z)

lemma gradVHarmRaw_memLp_and_bound {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp ℂ 2 ν),
      MemLp (gradVHarmRaw M k u) 2 ν ∧
      (eLpNorm (gradVHarmRaw M k u) 2 ν).toReal ≤ C * ‖u‖ := by
  have : NeZero d := neZero_of_two_le hd
  have hB1 : ∀ α : Fin (harmDim d k), ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : Metric.sphere (0 : EuclideanVec d) 1, ‖evalPolyVec (harmBasisPoly d k α) v.1‖ ≤ C :=
    fun α => exists_bound_evalPolyVec_sphere d (harmBasisPoly d k α)
  have hB2 : ∀ α : Fin (harmDim d k), ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : Metric.sphere (0 : EuclideanVec d) 1, ‖polyGradV k (harmBasisPoly d k α) v‖ ≤ C :=
    fun α => exists_bound_polyGradV k (harmBasisPoly d k α)
  let B₁ : Fin (harmDim d k) → ℝ := fun α => Classical.choose (hB1 α)
  let B₂ : Fin (harmDim d k) → ℝ := fun α => Classical.choose (hB2 α)
  have hB₁_nn : ∀ α, 0 ≤ B₁ α := fun α => (Classical.choose_spec (hB1 α)).1
  have hB₁_le : ∀ α (v : Metric.sphere (0 : EuclideanVec d) 1),
      ‖evalPolyVec (harmBasisPoly d k α) v.1‖ ≤ B₁ α := fun α => (Classical.choose_spec (hB1 α)).2
  have hB₂_nn : ∀ α, 0 ≤ B₂ α := fun α => (Classical.choose_spec (hB2 α)).1
  have hB₂_le : ∀ α (v : Metric.sphere (0 : EuclideanVec d) 1),
      ‖polyGradV k (harmBasisPoly d k α) v‖ ≤ B₂ α := fun α => (Classical.choose_spec (hB2 α)).2
  set C : ℝ := ∑ α : Fin (harmDim d k), B₁ α * B₂ α
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun α _ => mul_nonneg (hB₁_nn α) (hB₂_nn α)
  refine ⟨C, hC_nn, fun u => ?_⟩
  set u₀ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu_eq : (u : UnitTangent M → ℂ) =ᵐ[ν] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  -- Measurability of `gradVHarmRaw M k u` via piecewise measurability on `S(framePiece M n)`
  have hmeas_piece : ∀ n : ℕ, Measurable (fun z : UnitTangent M =>
      if hz : (utProj M z).1 ∈ (atlasSeq M n).source then
        ∑ α : Fin (harmDim d k),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d k α) w.1) *
              chartPullbackFn M (atlasSeq M n) (atlasSeq_mem M n) u₀
                ((atlasSeq M n).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
            polyGradV k (harmBasisPoly d k α) (frameVel M z)
      else 0) := by
    intro n
    set cₙ := atlasSeq M n
    have hcₙ := atlasSeq_mem M n
    have hpb_meas : Measurable (chartPullbackFn M cₙ hcₙ u₀) := measurable_chartPullbackFn M cₙ hcₙ hu₀_meas
    let coeff : Fin (harmDim d k) → EuclideanVec d → ℂ := fun α y =>
      ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
        conj (evalPolyVec (harmBasisPoly d k α) w.1) * chartPullbackFn M cₙ hcₙ u₀ (y, w)
        ∂(sphereProbMeasure d)
    have hcoeff_meas : ∀ α, Measurable (coeff α) := fun α =>
      (((Complex.continuous_conj.comp (polyToSphereC (harmBasisPoly d k α)).continuous).comp continuous_snd).stronglyMeasurable.mul
        hpb_meas.stronglyMeasurable).integral_prod_right.measurable
    let g_dom : utChartDomain M cₙ → EuclideanSpace ℂ (Fin d) := fun z =>
      ∑ α : Fin (harmDim d k),
        coeff α ((utChartHomeomorph M cₙ hcₙ z).1.1) • polyGradV k (harmBasisPoly d k α) (frameVel M z.1)
    have hg_meas : Measurable g_dom := by
      refine Finset.measurable_sum _ fun α _ => ?_
      have h1 : Measurable (fun z : utChartDomain M cₙ => coeff α ((utChartHomeomorph M cₙ hcₙ z).1.1)) :=
        (hcoeff_meas α).comp (continuous_subtypeVal.measurable.comp
          (continuous_fst.measurable.comp (utChartHomeomorph M cₙ hcₙ).continuous.measurable))
      have h2 : Measurable (fun z : utChartDomain M cₙ => polyGradV k (harmBasisPoly d k α) (frameVel M z.1)) :=
        (continuous_polyGradV k (harmBasisPoly d k α)).measurable.comp
          ((measurable_frameVel M).comp continuous_subtypeVal.measurable)
      exact h1.smul h2
    have hemb := MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M cₙ).measurableSet
    intro s hs
    by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
    · have heq : (fun z : UnitTangent M => if hz : (utProj M z).1 ∈ cₙ.source then
            ∑ α : Fin (harmDim d k), coeff α (cₙ.toFun (utProj M z).1) •
              polyGradV k (harmBasisPoly d k α) (frameVel M z) else 0) ⁻¹' s =
          (utChartDomain M cₙ)ᶜ ∪ Subtype.val '' (g_dom ⁻¹' s) := by
        ext z; by_cases hz : (utProj M z).1 ∈ cₙ.source
        · simp only [Set.mem_preimage, hz, ↓reduceDIte, Set.mem_union, Set.mem_compl_iff,
            utChartDomain, Set.mem_ofPred_eq, not_true_eq_false, false_or, Set.mem_image, Subtype.exists]
          exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
        · simp [hz, h0, utChartDomain]
      rw [heq]
      exact (isOpen_utChartDomain M cₙ).measurableSet.compl.union (hemb.measurableSet_image.mpr (hg_meas hs))
    · have heq : (fun z : UnitTangent M => if hz : (utProj M z).1 ∈ cₙ.source then
            ∑ α : Fin (harmDim d k), coeff α (cₙ.toFun (utProj M z).1) •
              polyGradV k (harmBasisPoly d k α) (frameVel M z) else 0) ⁻¹' s =
          Subtype.val '' (g_dom ⁻¹' s) := by
        ext z; by_cases hz : (utProj M z).1 ∈ cₙ.source
        · simp only [Set.mem_preimage, hz, ↓reduceDIte, Set.mem_image, Subtype.exists]
          exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
        · simp only [Set.mem_preimage, hz, ↓reduceDIte, h0, Set.mem_image, Subtype.exists,
            false_iff, not_exists]
          rintro w hw ⟨_, he⟩; subst he; exact hz hw
      rw [heq]; exact hemb.measurableSet_image.mpr (hg_meas hs)
  have hmeas_raw : Measurable (gradVHarmRaw M k u) := by
    intro s hs
    have heq : gradVHarmRaw M k u ⁻¹' s =
        ⋃ n : ℕ, ({ z : UnitTangent M | utProj M z ∈ framePiece M n } ∩
          (fun z : UnitTangent M => if hz : (utProj M z).1 ∈ (atlasSeq M n).source then
            ∑ α : Fin (harmDim d k),
              (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d k α) w.1) *
                  chartPullbackFn M (atlasSeq M n) (atlasSeq_mem M n) u₀
                    ((atlasSeq M n).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
                polyGradV k (harmBasisPoly d k α) (frameVel M z)
          else 0) ⁻¹' s) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hz
        refine ⟨frameIdx M (utProj M z), rfl, ?_⟩
        have hsrc : (utProj M z).1 ∈ (atlasSeq M (frameIdx M (utProj M z))).source :=
          mem_frameChart_source M (utProj M z)
        simp only [hsrc, ↓reduceDIte]
        exact hz
      · rintro ⟨n, hn, hzn⟩
        have hidx : frameIdx M (utProj M z) = n := hn
        have hsrc : (utProj M z).1 ∈ (atlasSeq M n).source := hidx ▸ mem_frameChart_source M (utProj M z)
        simp only [hsrc, ↓reduceDIte] at hzn
        unfold gradVHarmRaw frameChart
        have hrew : ∀ (k₁ k₂ : ℕ), k₁ = k₂ →
            (∑ α : Fin (harmDim d k),
              (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d k α) w.1) *
                  chartPullbackFn M (atlasSeq M k₁) (atlasSeq_mem M k₁) u₀
                    ((atlasSeq M k₁).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
                polyGradV k (harmBasisPoly d k α) (frameVel M z)) =
            (∑ α : Fin (harmDim d k),
              (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d k α) w.1) *
                  chartPullbackFn M (atlasSeq M k₂) (atlasSeq_mem M k₂) u₀
                    ((atlasSeq M k₂).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
                polyGradV k (harmBasisPoly d k α) (frameVel M z)) := by
          rintro k₁ _ rfl; rfl
        rw [hrew _ n hidx]; exact hzn
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable).inter (hmeas_piece n hs)
  -- Pointwise L² bound on each disjoint `S(framePiece M n)` via `lintegral_chart_domain`!
  let S_n : ℕ → Set (UnitTangent M) := fun n => { z : UnitTangent M | utProj M z ∈ framePiece M n }
  have hS_meas : ∀ n, MeasurableSet (S_n n) := fun n =>
    (measurableSet_framePiece M n).preimage (continuous_utProj M).measurable
  have hS_disj : Pairwise (Function.onFun Disjoint S_n) := fun i j hij =>
    Set.disjoint_left.mpr fun z hi hj => hij (hi.symm.trans hj)
  have hS_union : ⋃ n, S_n n = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨frameIdx M (utProj M z), rfl⟩
  have hpiece_le : ∀ n : ℕ,
      ∫⁻ z in S_n n, ‖gradVHarmRaw M k u z‖ₑ ^ (2 : ℝ) ∂ν ≤
        ENNReal.ofReal (C ^ 2) * ∫⁻ z in S_n n, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
    intro n
    set cₙ := atlasSeq M n
    have hcₙ := atlasSeq_mem M n
    set μₙ : Measure (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      (volume.restrict cₙ.target).prod (sphereProbMeasure d)
    set E_n : Set (EuclideanVec d) := cₙ.toFun '' (Subtype.val '' framePiece M n)
    have hS_sub : S_n n ⊆ utChartDomain M cₙ := fun z hz => by
      have hidx : frameIdx M (utProj M z) = n := hz
      change (utProj M z).1 ∈ (atlasSeq M n).source
      rw [← hidx]; exact mem_frameChart_source M (utProj M z)
    have hE_meas : MeasurableSet E_n := by
      have heq : E_n = cₙ.target ∩ cₙ.invFun ⁻¹' (Subtype.val '' framePiece M n) := by
        ext y
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have hidx : frameIdx M x = n := hx
          have hxs : x.1 ∈ cₙ.source := by change x.1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M x
          exact ⟨cₙ.mapsTo hxs, by rw [Set.mem_preimage, cₙ.left_inv x.1 hxs]; exact ⟨x, hx, rfl⟩⟩
        · rintro ⟨hyt, x, hx, hxy⟩
          exact ⟨x.1, ⟨x, hx, rfl⟩, by rw [hxy, cₙ.right_inv y hyt]⟩
      rw [heq]
      have hfp_m : MeasurableSet (Subtype.val '' framePiece M n : Set M.core.Carrier) :=
        (MeasurableEmbedding.subtypeVal (s := { x : M.core.Carrier | x ∉ M.core.Sigma })
          M.core.isClosed_Sigma.isOpen_compl.measurableSet).measurableSet_image.mpr
          (measurableSet_framePiece M n)
      have hinv_m : Measurable (fun y : { y : EuclideanVec d // y ∈ cₙ.target } => cₙ.invFun y.1) :=
        (cₙ.continuousOn_invFun.comp_continuous continuous_subtypeVal fun y => y.2).measurable
      have heq2 : cₙ.target ∩ cₙ.invFun ⁻¹' (Subtype.val '' framePiece M n) =
          Subtype.val '' ((fun y : { y : EuclideanVec d // y ∈ cₙ.target } => cₙ.invFun y.1) ⁻¹'
            (Subtype.val '' framePiece M n)) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨h1, h2⟩ => ⟨y, h1, h2, rfl⟩, fun ⟨y', hy', h2, he⟩ => by subst he; exact ⟨hy', h2⟩⟩
      rw [heq2]
      exact (MeasurableEmbedding.subtypeVal cₙ.isOpen_target.measurableSet).measurableSet_image.mpr (hinv_m hfp_m)
    -- Rewrite LHS via `lintegral_chart_domain`
    set uₙ := chartPullbackFn M cₙ hcₙ u₀
    have huₙ_meas : Measurable uₙ := measurable_chartPullbackFn M cₙ hcₙ hu₀_meas
    let F_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℝ≥0∞ := fun q =>
      if q.1 ∈ E_n then
        ‖∑ α : Fin (harmDim d k),
          (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)) •
            polyGradV k (harmBasisPoly d k α) q.2‖ₑ ^ (2 : ℝ)
      else 0
    have hF_meas : Measurable F_n := by
      refine Measurable.ite (hE_meas.preimage measurable_fst) ?_ measurable_const
      refine (Finset.measurable_sum _ fun α _ => ?_).eNorm.pow_const (2 : ℝ)
      have h1 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
            conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)) := by
        have h1' : Measurable (fun y : EuclideanVec d =>
            ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
              conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (y, w) ∂(sphereProbMeasure d)) :=
          (((Complex.continuous_conj.comp (polyToSphereC (harmBasisPoly d k α)).continuous).comp continuous_snd).stronglyMeasurable.mul
            huₙ_meas.stronglyMeasurable).integral_prod_right (ν := sphereProbMeasure d) |>.measurable
        exact h1'.comp measurable_fst
      have h2 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          polyGradV k (harmBasisPoly d k α) q.2) :=
        (continuous_polyGradV k (harmBasisPoly d k α)).measurable.comp measurable_snd
      exact h1.smul h2
    have hmem_E_iff : ∀ (z : UnitTangent M) (hz : (utProj M z).1 ∈ cₙ.source),
        cₙ.toFun (utProj M z).1 ∈ E_n ↔ z ∈ S_n n := fun z hz => by
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hto⟩
        have hidx : frameIdx M x = n := hx
        have hxs : x.1 ∈ cₙ.source := by change x.1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M x
        have heqx : x = utProj M z := Subtype.ext (by rw [← cₙ.left_inv x.1 hxs, ← cₙ.left_inv _ hz, hto])
        change utProj M z ∈ framePiece M n; rw [← heqx]; exact hx
      · intro hzS; exact ⟨(utProj M z).1, ⟨utProj M z, hzS, rfl⟩, rfl⟩
    have hlhs_eq : ∫⁻ z in S_n n, ‖gradVHarmRaw M k u z‖ₑ ^ (2 : ℝ) ∂ν =
        (M.core.vol Set.univ)⁻¹ * ∫⁻ q, F_n q ∂μₙ := by
      rw [← lintegral_chart_domain M hν_chart cₙ hcₙ F_n hF_meas]
      rw [← lintegral_indicator (hS_meas n), ← lintegral_indicator (isOpen_utChartDomain M cₙ).measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hzS : z ∈ S_n n
      · have hz : (utProj M z).1 ∈ cₙ.source := hS_sub hzS
        rw [Set.indicator_of_mem hzS, Set.indicator_of_mem (show z ∈ utChartDomain M cₙ from hz)]
        simp only [hz, ↓reduceDIte, F_n, utChartFwd, (hmem_E_iff z hz).mpr hzS, ↓reduceIte]
        have hidx : frameIdx M (utProj M z) = n := hzS
        have hvel : frameVel M z = (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2 := by
          unfold frameVel frameChart
          have heq_v : ∀ (k₁ k₂ : ℕ) (h₁ : (utProj M z).1 ∈ (atlasSeq M k₁).source)
              (h₂ : (utProj M z).1 ∈ (atlasSeq M k₂).source), k₁ = k₂ →
              (utChartEquiv M (atlasSeq M k₁) (atlasSeq_mem M k₁) ⟨z, h₁⟩).2 =
              (utChartEquiv M (atlasSeq M k₂) (atlasSeq_mem M k₂) ⟨z, h₂⟩).2 := by
            rintro k₁ _ h₁ h₂ rfl; rfl
          exact heq_v _ n _ hz hidx
        have hraw : gradVHarmRaw M k u z =
            ∑ α : Fin (harmDim d k),
              (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (cₙ.toFun (utProj M z).1, w)
                ∂(sphereProbMeasure d)) • polyGradV k (harmBasisPoly d k α) (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2 := by
          unfold gradVHarmRaw frameChart
          rw [hvel]
          have hrew : ∀ (k₁ k₂ : ℕ), k₁ = k₂ →
              (∑ α : Fin (harmDim d k),
                (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                  conj (evalPolyVec (harmBasisPoly d k α) w.1) *
                    chartPullbackFn M (atlasSeq M k₁) (atlasSeq_mem M k₁) u₀
                      ((atlasSeq M k₁).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
                  polyGradV k (harmBasisPoly d k α) (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) =
              (∑ α : Fin (harmDim d k),
                (∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                  conj (evalPolyVec (harmBasisPoly d k α) w.1) *
                    chartPullbackFn M (atlasSeq M k₂) (atlasSeq_mem M k₂) u₀
                      ((atlasSeq M k₂).toFun (utProj M z).1, w) ∂(sphereProbMeasure d)) •
                  polyGradV k (harmBasisPoly d k α) (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) := by
            rintro k₁ _ rfl; rfl
          exact hrew _ n hidx
        rw [hraw]
      · rw [Set.indicator_of_notMem hzS]
        by_cases hz : (utProj M z).1 ∈ cₙ.source
        · rw [Set.indicator_of_mem (show z ∈ utChartDomain M cₙ from hz)]
          simp only [hz, ↓reduceDIte, F_n, utChartFwd]
          have hnot : cₙ.toFun (utProj M z).1 ∉ E_n := fun h => hzS ((hmem_E_iff z hz).mp h)
          simp [hnot]
        · rw [Set.indicator_of_notMem (show z ∉ utChartDomain M cₙ from hz)]
    have hrhs_eq : ∫⁻ z in S_n n, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν =
        (M.core.vol Set.univ)⁻¹ * ∫⁻ q, (if q.1 ∈ E_n then ‖uₙ q‖ₑ ^ (2 : ℝ) else 0) ∂μₙ := by
      have hm_rhs : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          if q.1 ∈ E_n then ‖uₙ q‖ₑ ^ (2 : ℝ) else 0) :=
        Measurable.ite (hE_meas.preimage measurable_fst) (huₙ_meas.eNorm.pow_const (2 : ℝ)) measurable_const
      rw [← lintegral_chart_domain M hν_chart cₙ hcₙ _ hm_rhs]
      rw [← lintegral_indicator (hS_meas n), ← lintegral_indicator (isOpen_utChartDomain M cₙ).measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hzS : z ∈ S_n n
      · have hz : (utProj M z).1 ∈ cₙ.source := hS_sub hzS
        rw [Set.indicator_of_mem hzS, Set.indicator_of_mem (show z ∈ utChartDomain M cₙ from hz)]
        have hmt : (utChartFwd M cₙ hcₙ z hz).1 ∈ cₙ.target := cₙ.mapsTo hz
        have hmemE : (utChartFwd M cₙ hcₙ z hz).1 ∈ E_n := (hmem_E_iff z hz).mpr hzS
        simp only [hz, ↓reduceDIte, hmemE, ↓reduceIte, uₙ, chartPullbackFn, hmt]
        exact congrArg (fun w => ‖u₀ w‖ₑ ^ (2 : ℝ)) (utChartInv_utChartFwd M cₙ hcₙ z hz).symm
      · rw [Set.indicator_of_notMem hzS]
        by_cases hz : (utProj M z).1 ∈ cₙ.source
        · rw [Set.indicator_of_mem (show z ∈ utChartDomain M cₙ from hz)]
          simp only [hz, ↓reduceDIte, utChartFwd]
          have hnot : cₙ.toFun (utProj M z).1 ∉ E_n := fun h => hzS ((hmem_E_iff z hz).mp h)
          simp [hnot]
        · rw [Set.indicator_of_notMem (show z ∉ utChartDomain M cₙ from hz)]
    rw [hlhs_eq, hrhs_eq, ← mul_assoc, mul_comm (ENNReal.ofReal (C ^ 2)), mul_assoc]
    gcongr
    -- Pointwise bound on `F_n q` by `C² * ∫⁻ w, ‖uₙ (q.1, w)‖ₑ² dσ`!
    have hpt : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        F_n q ≤ ENNReal.ofReal (C ^ 2) *
          (if q.1 ∈ E_n then ∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) else 0) := by
      intro q
      dsimp only [F_n]
      split_ifs with hq
      · have hnorm_le :
            ‖∑ α : Fin (harmDim d k),
              (∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)) •
                polyGradV k (harmBasisPoly d k α) q.2‖ₑ ≤
            ENNReal.ofReal C * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
          have hsum_le : ‖∑ α : Fin (harmDim d k),
              (∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)) •
                polyGradV k (harmBasisPoly d k α) q.2‖ₑ ≤
              ∑ α : Fin (harmDim d k),
                ‖(∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)) •
                  polyGradV k (harmBasisPoly d k α) q.2‖ₑ := by
            rw [← ofReal_norm]
            calc ENNReal.ofReal ‖∑ α : Fin (harmDim d k), _‖
                ≤ ENNReal.ofReal (∑ α : Fin (harmDim d k), ‖_‖) := ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
              _ = ∑ α : Fin (harmDim d k), ‖_‖ₑ := by
                  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
                  refine Finset.sum_congr rfl fun α _ => ofReal_norm _
          refine hsum_le.trans ?_
          have hterm_le : ∀ α : Fin (harmDim d k),
              ‖(∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)) •
                polyGradV k (harmBasisPoly d k α) q.2‖ₑ ≤
              ENNReal.ofReal (B₁ α * B₂ α) * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
            intro α
            rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
            have he2 : ‖polyGradV k (harmBasisPoly d k α) q.2‖ₑ ≤ ENNReal.ofReal (B₂ α) := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB₂_le α q.2)
            have he1 : ‖∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)‖ₑ ≤
                ENNReal.ofReal (B₁ α) * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
              calc ‖∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w) ∂(sphereProbMeasure d)‖ₑ
                  ≤ ∫⁻ w, ‖conj (evalPolyVec (harmBasisPoly d k α) w.1) * uₙ (q.1, w)‖ₑ ∂(sphereProbMeasure d) :=
                    eNorm_integral_le_lintegral_eNorm _
                _ ≤ ∫⁻ w, ENNReal.ofReal (B₁ α) * ‖uₙ (q.1, w)‖ₑ ∂(sphereProbMeasure d) := by
                    refine lintegral_mono fun w => ?_
                    rw [eNorm_mul, ← ofReal_norm, Complex.norm_conj]
                    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hB₁_le α w)) zero_le
                _ = ENNReal.ofReal (B₁ α) * ∫⁻ w, ‖uₙ (q.1, w)‖ₑ ∂(sphereProbMeasure d) :=
                    lintegral_const_mul'' _ (huₙ_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable
                _ ≤ ENNReal.ofReal (B₁ α) * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                    gcongr
                    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereProbMeasure d)
                      Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ≥0∞))
                      (g := fun w => ‖uₙ (q.1, w)‖ₑ) aemeasurable_const
                      (huₙ_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable
                    simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ] using hH
            calc _ ≤ (ENNReal.ofReal (B₁ α) * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ)) *
                  ENNReal.ofReal (B₂ α) := mul_le_mul' he1 he2
              _ = ENNReal.ofReal (B₁ α * B₂ α) * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                  rw [ENNReal.ofReal_mul (hB₁_nn α)]; ring
          calc ∑ α : Fin (harmDim d k), _ ≤ ∑ α : Fin (harmDim d k),
                ENNReal.ofReal (B₁ α * B₂ α) * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun α _ => hterm_le α
            _ = ENNReal.ofReal C * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ) := by
                rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun α _ => mul_nonneg (hB₁_nn α) (hB₂_nn α))]
        calc _ ≤ (ENNReal.ofReal C * (∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow hnorm_le (by norm_num)
          _ = ENNReal.ofReal (C ^ 2) * ∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                ENNReal.rpow_two, ← ENNReal.ofReal_pow hC_nn]
              norm_num
      · simp
    calc ∫⁻ q, F_n q ∂μₙ
        ≤ ∫⁻ q, ENNReal.ofReal (C ^ 2) *
            (if q.1 ∈ E_n then ∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) else 0) ∂μₙ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (C ^ 2) * ∫⁻ q,
            (if q.1 ∈ E_n then ∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) else 0) ∂μₙ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C ^ 2) * ∫⁻ q, (if q.1 ∈ E_n then ‖uₙ q‖ₑ ^ (2 : ℝ) else 0) ∂μₙ := by
          congr 1
          have hm1 : Measurable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
              if q.1 ∈ E_n then ∫⁻ w, ‖uₙ (q.1, w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) else 0) :=
            (Measurable.ite hE_meas (huₙ_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_right'
              measurable_const).comp measurable_fst
          rw [lintegral_prod _ hm1.aemeasurable]
          simp only [lintegral_const, measure_univ, mul_one]
          rw [lintegral_prod _ (Measurable.ite (hE_meas.preimage measurable_fst)
            (huₙ_meas.eNorm.pow_const (2 : ℝ)) measurable_const).aemeasurable]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ E_n <;> simp [hy]
  -- Sum `hpiece_le` over `n : ℕ`!
  have htotal : ∫⁻ z, ‖gradVHarmRaw M k u z‖ₑ ^ (2 : ℝ) ∂ν ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
    have hsplit1 : ∫⁻ z, ‖gradVHarmRaw M k u z‖ₑ ^ (2 : ℝ) ∂ν =
        ∑' n : ℕ, ∫⁻ z in S_n n, ‖gradVHarmRaw M k u z‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [← lintegral_iUnion hS_meas hS_disj, hS_union, Measure.restrict_univ]
    have hsplit2 : ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν =
        ∑' n : ℕ, ∫⁻ z in S_n n, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [← lintegral_iUnion hS_meas hS_disj, hS_union, Measure.restrict_univ]
    rw [hsplit1, hsplit2, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hpiece_le
  have heLp_le : eLpNorm (gradVHarmRaw M k u) 2 ν ≤ ENNReal.ofReal C * eLpNorm u 2 ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas_raw.aestronglyMeasurable,
      eLpNorm_congr_ae hu_eq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hu₀_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ z, ‖gradVHarmRaw M k u z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (C ^ 2) * ∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow htotal (by norm_num)
      _ = ENNReal.ofReal C * (∫⁻ z, ‖u₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hC_nn,
            ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
          norm_num
  have hne_top : ENNReal.ofReal C * eLpNorm u 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (lt_of_le_of_lt heLp_le hne_top.lt_top), ?_⟩
  rw [Lp.norm_def]
  calc (eLpNorm (gradVHarmRaw M k u) 2 ν).toReal
      ≤ (ENNReal.ofReal C * eLpNorm u 2 ν).toReal := ENNReal.toReal_mono hne_top heLp_le
    _ = C * (eLpNorm u 2 ν).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn]

/-- Bounded spherical gradient operator `∇^v ∘ P_k : Lp ℂ 2 ν →L[ℂ] Lp ℂ^d 2 ν`! -/
noncomputable def gradVHarmOp {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (k : ℕ) : Lp ℂ 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  haveI : NeZero d := neZero_of_two_le hd
  have hspec := Classical.choose_spec (gradVHarmRaw_memLp_and_bound M hne hν_chart k)
  let C := Classical.choose (gradVHarmRaw_memLp_and_bound M hne hν_chart k)
  have hmem : ∀ u : Lp ℂ 2 ν, MemLp (gradVHarmRaw M k u) 2 ν := fun u => (hspec.2 u).1
  have hae_add : ∀ u v : Lp ℂ 2 ν, gradVHarmRaw M k (u + v) =ᵐ[ν] fun z => gradVHarmRaw M k u z + gradVHarmRaw M k v z := by
    intro u v
    set uv : Lp ℂ 2 ν := u + v
    have h1 := (Lp.aestronglyMeasurable uv).ae_eq_mk
    have h2 := (Lp.aestronglyMeasurable u).ae_eq_mk
    have h3 := (Lp.aestronglyMeasurable v).ae_eq_mk
    have h4 := Lp.coeFn_add u v
    have hsum_ae : ((Lp.aestronglyMeasurable uv).mk uv : UnitTangent M → ℂ) =ᵐ[ν]
        fun z => (Lp.aestronglyMeasurable u).mk u z + (Lp.aestronglyMeasurable v).mk v z := by
      filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
      rw [← hz1, show (uv : UnitTangent M → ℂ) z = (u + v : Lp ℂ 2 ν) z from rfl, hz4, Pi.add_apply, hz2, hz3]
    -- Show equality a.e. on every `S(framePiece M n)`
    have hchart : ∀ n : ℕ, ∀ᵐ z ∂(ν.restrict { z | utProj M z ∈ framePiece M n }),
        gradVHarmRaw M k (u + v) z = gradVHarmRaw M k u z + gradVHarmRaw M k v z := by
      intro n
      set cₙ := atlasSeq M n
      have hcₙ := atlasSeq_mem M n
      set μₙ := (volume.restrict cₙ.target).prod (sphereProbMeasure d)
      have hpb_eq := chartPullbackFn_ae_eq M hne hν_chart cₙ hcₙ hsum_ae
      have hslice_eq := Measure.ae_ae_of_ae_prod hpb_eq
      -- Also a.e. slice of `u₀` and `v₀` is `L¹(σ)`
      have hu_mem : MemLp (chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u)) 2 μₙ :=
        (chartPullbackFn_memLp M hne hν_chart cₙ hcₙ u).ae_eq (chartPullbackFn_ae_eq M hne hν_chart cₙ hcₙ h2)
      have hv_mem : MemLp (chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v)) 2 μₙ :=
        (chartPullbackFn_memLp M hne hν_chart cₙ hcₙ v).ae_eq (chartPullbackFn_ae_eq M hne hν_chart cₙ hcₙ h3)
      have hu_sl : ∀ᵐ y ∂(volume.restrict cₙ.target),
          Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) (y, w)) (sphereProbMeasure d) := by
        have h1' : Integrable (fun q => ‖chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) q‖ ^ 2) μₙ :=
          hu_mem.integrable_norm_pow (by norm_num)
        filter_upwards [h1'.prod_right_ae] with y hy
        have hm : Measurable (fun w => chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) (y, w)) :=
          (measurable_chartPullbackFn M cₙ hcₙ (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable).comp
            ((measurable_const (a := y)).prodMk measurable_id)
        have hmem_y : MemLp (fun w => chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) (y, w)) 2 (sphereProbMeasure d) := by
          rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat]
          refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hy.2))
          refine lintegral_mono fun w => ?_
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            Real.eNorm_eq_ofReal (sq_nonneg _)]
        exact hmem_y.integrable one_le_two
      have hv_sl : ∀ᵐ y ∂(volume.restrict cₙ.target),
          Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v) (y, w)) (sphereProbMeasure d) := by
        have h1' : Integrable (fun q => ‖chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v) q‖ ^ 2) μₙ :=
          hv_mem.integrable_norm_pow (by norm_num)
        filter_upwards [h1'.prod_right_ae] with y hy
        have hm : Measurable (fun w => chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v) (y, w)) :=
          (measurable_chartPullbackFn M cₙ hcₙ (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable).comp
            ((measurable_const (a := y)).prodMk measurable_id)
        have hmem_y : MemLp (fun w => chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v) (y, w)) 2 (sphereProbMeasure d) := by
          rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat]
          refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt ?_ hy.2))
          refine lintegral_mono fun w => ?_
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            Real.eNorm_eq_ofReal (sq_nonneg _)]
        exact hmem_y.integrable one_le_two
      have hbad_y : volume.restrict cₙ.target { y | ¬ (∀ α : Fin (harmDim d k),
          ∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) *
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable uv).mk uv) (y, w) ∂(sphereProbMeasure d) =
          (∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) *
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) (y, w) ∂(sphereProbMeasure d)) +
          (∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) *
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v) (y, w) ∂(sphereProbMeasure d))) } = 0 := by
        rw [← ae_iff]
        filter_upwards [hslice_eq, hu_sl, hv_sl, ae_restrict_mem cₙ.isOpen_target.measurableSet] with y hy_eq hyu hyv hyc
        intro α
        obtain ⟨Cp, hCp_nn, hCp⟩ := exists_bound_evalPolyVec_sphere d (harmBasisPoly d k α)
        have hint_u : Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec (harmBasisPoly d k α) w.1) *
              chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) (y, w)) (sphereProbMeasure d) := by
          refine (hyu.norm.const_mul Cp).mono'
            ((Complex.continuous_conj.comp (polyToSphereC _).continuous).aestronglyMeasurable.mul hyu.aestronglyMeasurable)
            (Eventually.of_forall fun w => ?_)
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hCp w) (norm_nonneg _)
        have hint_v : Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
            conj (evalPolyVec (harmBasisPoly d k α) w.1) *
              chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable v).mk v) (y, w)) (sphereProbMeasure d) := by
          refine (hyv.norm.const_mul Cp).mono'
            ((Complex.continuous_conj.comp (polyToSphereC _).continuous).aestronglyMeasurable.mul hyv.aestronglyMeasurable)
            (Eventually.of_forall fun w => ?_)
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hCp w) (norm_nonneg _)
        rw [← integral_add hint_u hint_v]
        apply integral_congr_ae
        filter_upwards [hy_eq] with w hw
        simp only [chartPullbackFn, hyc, ↓reduceDIte] at hw ⊢
        rw [hw, mul_add]
      -- Pull `hbad_y` back to `ν.restrict S_n`
      obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hbad_y
      have hN_int : (volume.prod (sphereProbMeasure d)) ((N ∩ cₙ.target) ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, ← Measure.restrict_apply hN_meas, hN_zero, zero_mul]
      have hν_null : ν { z | ∃ (hz : (utProj M z).1 ∈ cₙ.source),
          (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) ∈ (N ∩ cₙ.target) ×ˢ Set.univ } = 0 := by
        rw [hν_chart cₙ hcₙ _ ((hN_meas.inter cₙ.isOpen_target.measurableSet).prod MeasurableSet.univ)
          (Set.prod_mono Set.inter_subset_right subset_rfl), hN_int, mul_zero]
      rw [ae_iff, Measure.restrict_apply' (s := { z | utProj M z ∈ framePiece M n })
        ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable)]
      refine measure_mono_null ?_ hν_null
      intro z ⟨hz_neq, hz_fp⟩
      have hidx : frameIdx M (utProj M z) = n := hz_fp
      have hz_src : (utProj M z).1 ∈ cₙ.source := by
        change (utProj M z).1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M (utProj M z)
      refine ⟨hz_src, ⟨hN_sub ?_, cₙ.mapsTo hz_src⟩, Set.mem_univ _⟩
      intro hall
      apply hz_neq
      unfold gradVHarmRaw frameChart
      have hrew : ∀ (k₁ k₂ : ℕ) (w : Lp ℂ 2 ν), k₁ = k₂ →
          (∑ α : Fin (harmDim d k),
            (∫ ω, conj (evalPolyVec (harmBasisPoly d k α) ω.1) *
              chartPullbackFn M (atlasSeq M k₁) (atlasSeq_mem M k₁) ((Lp.aestronglyMeasurable w).mk w)
                ((atlasSeq M k₁).toFun (utProj M z).1, ω) ∂(sphereProbMeasure d)) •
              polyGradV k (harmBasisPoly d k α) (frameVel M z)) =
          (∑ α : Fin (harmDim d k),
            (∫ ω, conj (evalPolyVec (harmBasisPoly d k α) ω.1) *
              chartPullbackFn M (atlasSeq M k₂) (atlasSeq_mem M k₂) ((Lp.aestronglyMeasurable w).mk w)
                ((atlasSeq M k₂).toFun (utProj M z).1, ω) ∂(sphereProbMeasure d)) •
              polyGradV k (harmBasisPoly d k α) (frameVel M z)) := by
        rintro k₁ _ _ rfl; rfl
      rw [hrew _ n uv hidx, hrew _ n u hidx, hrew _ n v hidx, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by rw [hall α, add_smul]
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : { z | ¬ gradVHarmRaw M k (u + v) z = gradVHarmRaw M k u z + gradVHarmRaw M k v z } ⊆
        ⋃ n : ℕ, ({ z | ¬ gradVHarmRaw M k (u + v) z = gradVHarmRaw M k u z + gradVHarmRaw M k v z } ∩
          { z | utProj M z ∈ framePiece M n }) := fun z hz =>
      Set.mem_iUnion.mpr ⟨frameIdx M (utProj M z), hz, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hn := hchart n
    rw [ae_iff, Measure.restrict_apply' (s := { z | utProj M z ∈ framePiece M n })
      ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable)] at hn
    exact hn
  have hae_smul : ∀ (a : ℂ) (u : Lp ℂ 2 ν), gradVHarmRaw M k (a • u) =ᵐ[ν] fun z => a • gradVHarmRaw M k u z := by
    intro a u
    set au : Lp ℂ 2 ν := a • u
    have h1 := (Lp.aestronglyMeasurable au).ae_eq_mk
    have h2 := (Lp.aestronglyMeasurable u).ae_eq_mk
    have h3 := Lp.coeFn_smul a u
    have hsm_ae : ((Lp.aestronglyMeasurable au).mk au : UnitTangent M → ℂ) =ᵐ[ν]
        fun z => a * (Lp.aestronglyMeasurable u).mk u z := by
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      rw [← hz1, show (au : UnitTangent M → ℂ) z = (a • u : Lp ℂ 2 ν) z from rfl, hz3, Pi.smul_apply, smul_eq_mul, hz2]
    have hchart : ∀ n : ℕ, ∀ᵐ z ∂(ν.restrict { z | utProj M z ∈ framePiece M n }),
        gradVHarmRaw M k (a • u) z = a • gradVHarmRaw M k u z := by
      intro n
      set cₙ := atlasSeq M n
      have hcₙ := atlasSeq_mem M n
      have hpb_eq := chartPullbackFn_ae_eq M hne hν_chart cₙ hcₙ hsm_ae
      have hslice_eq := Measure.ae_ae_of_ae_prod hpb_eq
      have hbad_y : volume.restrict cₙ.target { y | ¬ (∀ α : Fin (harmDim d k),
          ∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) *
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable au).mk au) (y, w) ∂(sphereProbMeasure d) =
          a * ∫ w, conj (evalPolyVec (harmBasisPoly d k α) w.1) *
            chartPullbackFn M cₙ hcₙ ((Lp.aestronglyMeasurable u).mk u) (y, w) ∂(sphereProbMeasure d)) } = 0 := by
        rw [← ae_iff]
        filter_upwards [hslice_eq, ae_restrict_mem cₙ.isOpen_target.measurableSet] with y hy_eq hyc
        intro α
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hy_eq] with w hw
        simp only [chartPullbackFn, hyc, ↓reduceDIte] at hw ⊢
        rw [hw]; ring
      obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hbad_y
      have hN_int : (volume.prod (sphereProbMeasure d)) ((N ∩ cₙ.target) ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, ← Measure.restrict_apply hN_meas, hN_zero, zero_mul]
      have hν_null : ν { z | ∃ (hz : (utProj M z).1 ∈ cₙ.source),
          (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) ∈ (N ∩ cₙ.target) ×ˢ Set.univ } = 0 := by
        rw [hν_chart cₙ hcₙ _ ((hN_meas.inter cₙ.isOpen_target.measurableSet).prod MeasurableSet.univ)
          (Set.prod_mono Set.inter_subset_right subset_rfl), hN_int, mul_zero]
      rw [ae_iff, Measure.restrict_apply' (s := { z | utProj M z ∈ framePiece M n })
        ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable)]
      refine measure_mono_null ?_ hν_null
      intro z ⟨hz_neq, hz_fp⟩
      have hidx : frameIdx M (utProj M z) = n := hz_fp
      have hz_src : (utProj M z).1 ∈ cₙ.source := by
        change (utProj M z).1 ∈ (atlasSeq M n).source; rw [← hidx]; exact mem_frameChart_source M (utProj M z)
      refine ⟨hz_src, ⟨hN_sub ?_, cₙ.mapsTo hz_src⟩, Set.mem_univ _⟩
      intro hall
      apply hz_neq
      unfold gradVHarmRaw frameChart
      have hrew : ∀ (k₁ k₂ : ℕ) (w : Lp ℂ 2 ν), k₁ = k₂ →
          (∑ α : Fin (harmDim d k),
            (∫ ω, conj (evalPolyVec (harmBasisPoly d k α) ω.1) *
              chartPullbackFn M (atlasSeq M k₁) (atlasSeq_mem M k₁) ((Lp.aestronglyMeasurable w).mk w)
                ((atlasSeq M k₁).toFun (utProj M z).1, ω) ∂(sphereProbMeasure d)) •
              polyGradV k (harmBasisPoly d k α) (frameVel M z)) =
          (∑ α : Fin (harmDim d k),
            (∫ ω, conj (evalPolyVec (harmBasisPoly d k α) ω.1) *
              chartPullbackFn M (atlasSeq M k₂) (atlasSeq_mem M k₂) ((Lp.aestronglyMeasurable w).mk w)
                ((atlasSeq M k₂).toFun (utProj M z).1, ω) ∂(sphereProbMeasure d)) •
              polyGradV k (harmBasisPoly d k α) (frameVel M z)) := by
        rintro k₁ _ _ rfl; rfl
      rw [hrew _ n au hidx, hrew _ n u hidx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => by rw [hall α, smul_smul]
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : { z | ¬ gradVHarmRaw M k (a • u) z = a • gradVHarmRaw M k u z } ⊆
        ⋃ n : ℕ, ({ z | ¬ gradVHarmRaw M k (a • u) z = a • gradVHarmRaw M k u z } ∩
          { z | utProj M z ∈ framePiece M n }) := fun z hz =>
      Set.mem_iUnion.mpr ⟨frameIdx M (utProj M z), hz, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hn := hchart n
    rw [ae_iff, Measure.restrict_apply' (s := { z | utProj M z ∈ framePiece M n })
      ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable)] at hn
    exact hn
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp (gradVHarmRaw M k u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (u + v)), MemLp.coeFn_toLp (hmem u),
          MemLp.coeFn_toLp (hmem v), Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          hae_add u v] with z h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (a • u)), MemLp.coeFn_toLp (hmem u),
          Lp.coeFn_smul a ((hmem u).toLp _), hae_smul a u] with z h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4] }
    C
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hmem u))]
      exact (hspec.2 u).2)

/-- Bounded fiberwise divergence-free Hodge projection `G ↦ Π_{div=0}(∇^⊥ u_j)` on `Lp ℂ^d 2 ν`
    for `d ≥ 3` and `j ≥ 1`! Automatically continuous in both strong and weak topologies! -/
noncomputable def vecHodgeDiv0 {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (j : ℕ) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  vecGradPerp M -
    ((((j : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (gradVHarmOp M hne hν_chart (j + 1)).comp (vecXp M j) +
    (if 2 ≤ j then
      ((((j + d - 3 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (gradVHarmOp M hne hν_chart (j - 1)).comp (vecXm M j)
    else 0)

/-! ## Section 3: Weak Spatial Gradient `HasWeakGrad` and Link to `HasDistGradPlaneWave` -/

/-- Distributional (weak) spatial gradient `∇_x u = G` on `SM°`: tested chart-by-chart against
    `φ(y) * conj(g(v))` for all `φ ∈ C_c^∞(c.target)` and `g ∈ L²(S^{d-1}, σ)`. -/
def HasWeakGrad {ν : Measure (UnitTangent M)}
    (u : Lp ℂ 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) : Prop :=
  ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (φ : EuclideanVec d → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ c.target →
    ∀ (g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ), MemLp g 2 (sphereProbMeasure d) →
    ∀ a : Fin d,
      - ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          chartPullbackFn M c hc u q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)
          ∂((volume.restrict c.target).prod (sphereProbMeasure d)) =
        ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (vecChartPullback M c hc G q a) * φ q.1 * conj (g q.2)
          ∂((volume.restrict c.target).prod (sphereProbMeasure d))

/-- **Weak closedness of `HasWeakGrad`:** If `u_n ⇀ u` in `Lp ℂ 2 ν`, `G_n ⇀ G` in `Lp ℂ^d 2 ν`,
    and `HasWeakGrad M (u_n) (G_n)`, then `HasWeakGrad M u G`! -/
theorem hasWeakGrad_of_weak_limit {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    (u_seq : ℕ → Lp ℂ 2 ν) (u : Lp ℂ 2 ν)
    (G_seq : ℕ → Lp (EuclideanSpace ℂ (Fin d)) 2 ν) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν)
    (hu_weak : ∀ z : Lp ℂ 2 ν, Tendsto (fun n => ⟪z, u_seq n⟫_ℂ) atTop (𝓝 ⟪z, u⟫_ℂ))
    (hG_weak : ∀ Z : Lp (EuclideanSpace ℂ (Fin d)) 2 ν, Tendsto (fun n => ⟪Z, G_seq n⟫_ℂ) atTop (𝓝 ⟪Z, G⟫_ℂ))
    (hgrad : ∀ n, HasWeakGrad M (u_seq n) (G_seq n)) :
    HasWeakGrad M u G := by
  have : NeZero d := neZero_of_two_le hd
  intro c hc φ hφ_cd hφ_supp hφ_sub g hg a
  set μc := (volume.restrict c.target).prod (sphereProbMeasure d)
  -- Express both sides using inner products against the test fields.
  -- Build scalar test function `ψ₁(z) = conj(fderiv φ (c x) e_a) * g(v_c)` on `S(c.source)`
  let g₀ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[sphereProbMeasure d] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let ψ₁_raw : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
    conj (fderiv ℝ φ q.1 (eVec d a)) * g₀ q.2
  let ψ₂_raw : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanSpace ℂ (Fin d) := fun q =>
    WithLp.toLp 2 (fun b : Fin d => if b = a then conj (φ q.1) * g₀ q.2 else 0)
  have hψ₁_mem : MemLp ψ₁_raw 2 μc := by
    have hfd_cont : Continuous (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
      (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
        ((hφ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hfd_supp : HasCompactSupport (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) := by
      refine HasCompactSupport.comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a))
        (hφ_supp.fderiv ℝ) rfl
    obtain ⟨C₁, hC₁⟩ := hfd_cont.bounded_above_of_compact_support hfd_supp
    have hfin : volume (tsupport (fun y => fderiv ℝ φ y (eVec d a))) < ⊤ := hfd_supp.measure_lt_top
    have hm1 : Measurable ψ₁_raw :=
      ((Complex.continuous_conj.comp hfd_cont).comp continuous_fst).measurable.mul
        (hg₀_meas.comp measurable_snd)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm1.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hpt : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        ‖ψ₁_raw q‖ₑ ^ (2 : ℝ) ≤
        (tsupport (fun y => fderiv ℝ φ y (eVec d a))).indicator (fun _ => ENNReal.ofReal ((max C₁ 0) ^ 2)) q.1 *
          ‖g₀ q.2‖ₑ ^ (2 : ℝ) := by
      intro q
      by_cases hq : q.1 ∈ tsupport (fun y => fderiv ℝ φ y (eVec d a))
      · rw [Set.indicator_of_mem hq]
        dsimp only [ψ₁_raw]
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [ENNReal.rpow_two, ← ofReal_norm, Complex.norm_conj, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hC₁ q.1).trans (le_max_left C₁ 0)) 2)
      · rw [Set.indicator_of_notMem hq, zero_mul]
        dsimp only [ψ₁_raw]
        rw [image_eq_zero_of_notMem_tsupport hq, map_zero, zero_mul]; simp
    calc ∫⁻ q, ‖ψ₁_raw q‖ₑ ^ (2 : ℝ) ∂μc
        ≤ ∫⁻ q, (tsupport (fun y => fderiv ℝ φ y (eVec d a))).indicator
            (fun _ => ENNReal.ofReal ((max C₁ 0) ^ 2)) q.1 * ‖g₀ q.2‖ₑ ^ (2 : ℝ) ∂μc := lintegral_mono hpt
      _ = (∫⁻ y in c.target, (tsupport (fun y => fderiv ℝ φ y (eVec d a))).indicator
            (fun _ => ENNReal.ofReal ((max C₁ 0) ^ 2)) y ∂volume) *
          (∫⁻ v, ‖g₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) := by
          rw [lintegral_prod_mul
            ((measurable_const.indicator (isClosed_tsupport _).measurableSet).aemeasurable)
            (hg₀_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ ?_
          · rw [lintegral_indicator (isClosed_tsupport _).measurableSet, lintegral_const, Measure.restrict_apply_univ]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_of_le_of_lt (Measure.restrict_apply_le c.target _) hfin)
          · have hlt := (hg.ae_eq hg_ae).eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg₀_meas.aestronglyMeasurable] at hlt
            simp only [ENNReal.toReal_ofNat] at hlt
            by_contra htop; rw [not_lt, top_le_iff] at htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
  -- Similarly push `ψ₁_raw` and `ψ₂_raw` to `UnitTangent M` (via `utChartFwd` and `frameToChartRot⁻¹`)
  let T₁_fn : UnitTangent M → ℂ := fun z =>
    if hz : (utProj M z).1 ∈ c.source then ψ₁_raw (utChartFwd M c hc z hz) else 0
  let T₂_fn : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
    if hz : (utProj M z).1 ∈ c.source then
      orthApplyC (frameToChartRot M c z)⁻¹ (ψ₂_raw (utChartFwd M c hc z hz)) else 0
  have hT₁_mem : MemLp T₁_fn 2 ν := by
    have hfd_cont : Continuous (fun y : EuclideanVec d => fderiv ℝ φ y (eVec d a)) :=
      (ContinuousLinearMap.apply ℝ ℂ (eVec d a)).continuous.comp
        ((hφ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hψ₁_meas : Measurable ψ₁_raw :=
      ((Complex.continuous_conj.comp hfd_cont).comp continuous_fst).measurable.mul
        (hg₀_meas.comp measurable_snd)
    have hT₁_meas : Measurable T₁_fn := by
      let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
        fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
      have hfwd_c : Continuous fwd :=
        (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd |>.comp (utChartHomeomorph M c hc).continuous
      have hcomp : Measurable (ψ₁_raw ∘ fwd) := hψ₁_meas.comp hfwd_c.measurable
      have hemb := MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M c).measurableSet
      intro s hs
      by_cases h0 : (0 : ℂ) ∈ s
      · have heq : T₁_fn ⁻¹' s = (utChartDomain M c)ᶜ ∪ Subtype.val '' ((ψ₁_raw ∘ fwd) ⁻¹' s) := by
          ext z; by_cases hz : (utProj M z).1 ∈ c.source
          · simp only [Set.mem_preimage, T₁_fn, hz, ↓reduceDIte, Set.mem_union, Set.mem_compl_iff,
              utChartDomain, Set.mem_ofPred_eq, not_true_eq_false, false_or, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp [T₁_fn, hz, h0, utChartDomain]
        rw [heq]; exact (isOpen_utChartDomain M c).measurableSet.compl.union (hemb.measurableSet_image.mpr (hcomp hs))
      · have heq : T₁_fn ⁻¹' s = Subtype.val '' ((ψ₁_raw ∘ fwd) ⁻¹' s) := by
          ext z; by_cases hz : (utProj M z).1 ∈ c.source
          · simp only [Set.mem_preimage, T₁_fn, hz, ↓reduceDIte, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp only [Set.mem_preimage, T₁_fn, hz, ↓reduceDIte, h0, Set.mem_image, Subtype.exists,
              false_iff, not_exists]
            rintro w hw ⟨_, he⟩; subst he; exact hz hw
        rw [heq]; exact hemb.measurableSet_image.mpr (hcomp hs)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hT₁_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hdom : ∫⁻ z, ‖T₁_fn z‖ₑ ^ (2 : ℝ) ∂ν =
        ∫⁻ z in utChartDomain M c,
          (if hz : (utProj M z).1 ∈ c.source then ‖ψ₁_raw (utChartFwd M c hc z hz)‖ₑ ^ (2 : ℝ) else 0) ∂ν := by
      rw [← lintegral_indicator (isOpen_utChartDomain M c).measurableSet]
      refine lintegral_congr fun z => by by_cases hz : (utProj M z).1 ∈ c.source <;> simp [Set.indicator, utChartDomain, T₁_fn, hz]
    rw [hdom, lintegral_chart_domain M hν_chart c hc _ (hψ₁_meas.eNorm.pow_const (2 : ℝ))]
    have hfin : ∫⁻ q, ‖ψ₁_raw q‖ₑ ^ (2 : ℝ) ∂μc < ⊤ := by
      have hlt := hψ₁_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hψ₁_meas.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (vol_univ_pos M)) hfin
  have hψ₂_mem : MemLp ψ₂_raw 2 μc := by
    obtain ⟨Cφ, hCφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
    have hfin : volume (tsupport φ) < ⊤ := hφ_supp.measure_lt_top
    have hψ₂_meas : Measurable ψ₂_raw := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun b => ?_)
      by_cases hba : b = a
      · subst hba; simp only [↓reduceIte]
        exact ((Complex.continuous_conj.comp hφ_cd.continuous).comp continuous_fst).measurable.mul
          (hg₀_meas.comp measurable_snd)
      · simp [hba, measurable_const]
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hψ₂_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hpt : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
        ‖ψ₂_raw q‖ₑ ^ (2 : ℝ) ≤
        (tsupport φ).indicator (fun _ => ENNReal.ofReal ((max Cφ 0) ^ 2)) q.1 * ‖g₀ q.2‖ₑ ^ (2 : ℝ) := by
      intro q
      have hnorm : ‖ψ₂_raw q‖ = ‖conj (φ q.1) * g₀ q.2‖ := by
        rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg _)]
        congr 1
        dsimp only [ψ₂_raw]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      by_cases hq : q.1 ∈ tsupport φ
      · rw [Set.indicator_of_mem hq, ← ofReal_norm, hnorm, norm_mul, Complex.norm_conj,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hCφ q.1).trans (le_max_left Cφ 0)) 2)
      · rw [Set.indicator_of_notMem hq, zero_mul, ← ofReal_norm, hnorm,
          image_eq_zero_of_notMem_tsupport hq, map_zero, zero_mul, norm_zero]; simp
    calc ∫⁻ q, ‖ψ₂_raw q‖ₑ ^ (2 : ℝ) ∂μc
        ≤ ∫⁻ q, (tsupport φ).indicator (fun _ => ENNReal.ofReal ((max Cφ 0) ^ 2)) q.1 * ‖g₀ q.2‖ₑ ^ (2 : ℝ) ∂μc :=
          lintegral_mono hpt
      _ = (∫⁻ y in c.target, (tsupport φ).indicator (fun _ => ENNReal.ofReal ((max Cφ 0) ^ 2)) y ∂volume) *
          (∫⁻ v, ‖g₀ v‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)) :=
          lintegral_prod_mul ((measurable_const.indicator (isClosed_tsupport φ).measurableSet).aemeasurable)
            (hg₀_meas.eNorm.pow_const (2 : ℝ)).aemeasurable
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ ?_
          · rw [lintegral_indicator (isClosed_tsupport φ).measurableSet, lintegral_const, Measure.restrict_apply_univ]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (Measure.restrict_apply_le c.target _) hfin)
          · have hlt := (hg.ae_eq hg_ae).eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg₀_meas.aestronglyMeasurable] at hlt
            simp only [ENNReal.toReal_ofNat] at hlt
            by_contra htop; rw [not_lt, top_le_iff] at htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
  have hT₂_mem : MemLp T₂_fn 2 ν := by
    have hψ₂_meas : Measurable ψ₂_raw := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun b => ?_)
      by_cases hba : b = a
      · subst hba; simp only [↓reduceIte]
        exact ((Complex.continuous_conj.comp hφ_cd.continuous).comp continuous_fst).measurable.mul
          (hg₀_meas.comp measurable_snd)
      · simp [hba, measurable_const]
    -- `T₂_fn` is obtained by applying `frameToChartRot⁻¹` (which is measurable via the transpose/inverse!)
    let T₂_pre : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
      if hz : (utProj M z).1 ∈ c.source then ψ₂_raw (utChartFwd M c hc z hz) else 0
    have hT₂_pre_meas : Measurable T₂_pre := by
      let fwd : utChartDomain M c → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
        fun z => (c.toFun (utProj M z.1).1, (utChartEquiv M c hc z).2)
      have hfwd_c : Continuous fwd :=
        (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd |>.comp (utChartHomeomorph M c hc).continuous
      have hcomp : Measurable (ψ₂_raw ∘ fwd) := hψ₂_meas.comp hfwd_c.measurable
      have hemb := MeasurableEmbedding.subtypeVal (isOpen_utChartDomain M c).measurableSet
      intro s hs
      by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
      · have heq : T₂_pre ⁻¹' s = (utChartDomain M c)ᶜ ∪ Subtype.val '' ((ψ₂_raw ∘ fwd) ⁻¹' s) := by
          ext z; by_cases hz : (utProj M z).1 ∈ c.source
          · simp only [Set.mem_preimage, T₂_pre, hz, ↓reduceDIte, Set.mem_union, Set.mem_compl_iff,
              utChartDomain, Set.mem_ofPred_eq, not_true_eq_false, false_or, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp [T₂_pre, hz, h0, utChartDomain]
        rw [heq]; exact (isOpen_utChartDomain M c).measurableSet.compl.union (hemb.measurableSet_image.mpr (hcomp hs))
      · have heq : T₂_pre ⁻¹' s = Subtype.val '' ((ψ₂_raw ∘ fwd) ⁻¹' s) := by
          ext z; by_cases hz : (utProj M z).1 ∈ c.source
          · simp only [Set.mem_preimage, T₂_pre, hz, ↓reduceDIte, Set.mem_image, Subtype.exists]
            exact ⟨fun h => ⟨z, hz, h, rfl⟩, fun ⟨w, hw, h, he⟩ => by subst he; exact h⟩
          · simp only [Set.mem_preimage, T₂_pre, hz, ↓reduceDIte, h0, Set.mem_image, Subtype.exists,
              false_iff, not_exists]
            rintro w hw ⟨_, he⟩; subst he; exact hz hw
        rw [heq]; exact hemb.measurableSet_image.mpr (hcomp hs)
    -- Show `T₂_fn` is measurable by noting `(frameToChartRot M c z)⁻¹ = chartRot M c (frameChart M (utProj M z)) (utProj M z).1`
    have hT₂_meas : Measurable T₂_fn := by
      -- On each `S(framePiece M n)`, `T₂_fn` rotates by `chartRot M c (atlasSeq M n)`, which is locally constant!
      have hloc_inv : ∀ n : ℕ, Measurable (fun z : UnitTangent M =>
          if (utProj M z).1 ∈ (atlasSeq M n).source ∩ c.source then
            orthApplyC (chartRot M (atlasSeq M n) c (utProj M z).1)⁻¹ (T₂_pre z) else 0) := by
        intro n
        set cₙ := atlasSeq M n
        have hcₙ := atlasSeq_mem M n
        let S : Set (Set M.core.Carrier) :=
          { U | ∃ (p : M.core.Carrier) (r : ℝ), 0 < r ∧ U = Metric.ball p r ∧
              U ⊆ cₙ.source ∩ c.source ∧ ∀ y ∈ U, chartRot M cₙ c y = chartRot M cₙ c p }
        obtain ⟨T, hTcount, hTS, hTeq⟩ := TopologicalSpace.isOpen_sUnion_countable S (by
          rintro _ ⟨_, _, _, rfl, _, _⟩; exact Metric.isOpen_ball)
        have hcov : cₙ.source ∩ c.source = ⋃₀ T := by
          rw [hTeq]; ext p; constructor
          · intro hp; obtain ⟨r, hr, hsub, hconst⟩ := chartRot_locally_const M hcₙ hc hp
            exact ⟨Metric.ball p r, ⟨p, r, hr, rfl, hsub, hconst⟩, Metric.mem_ball_self hr⟩
          · rintro ⟨U, ⟨_, _, _, rfl, hsub, _⟩, hpU⟩; exact hsub hpU
        by_cases hTne : T.Nonempty
        · obtain ⟨U, hU_eq⟩ := hTcount.exists_eq_range hTne
          have hU_spec : ∀ k : ℕ, ∃ (p : M.core.Carrier) (r : ℝ), 0 < r ∧ U k = Metric.ball p r ∧
              U k ⊆ cₙ.source ∩ c.source ∧ ∀ y ∈ U k, chartRot M cₙ c y = chartRot M cₙ c p :=
            fun k => hTS (hU_eq ▸ Set.mem_range_self k)
          let D : ℕ → Set M.core.Carrier := fun k => U k \ ⋃ m < k, U m
          have hD_meas : ∀ k, MeasurableSet (D k) := fun k => by
            have hUo : ∀ m, IsOpen (U m) := fun m => by
              obtain ⟨_, _, _, heq, _, _⟩ := hU_spec m; rw [heq]; exact Metric.isOpen_ball
            exact (hUo k).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ => (hUo m).measurableSet)
          have hD_union : ⋃ k, D k = cₙ.source ∩ c.source := by
            rw [hcov, hU_eq, Set.sUnion_range]
            ext p; simp only [Set.mem_iUnion, D, Set.mem_sdiff, not_exists]
            exact ⟨fun ⟨k, hk, _⟩ => ⟨k, hk⟩, fun h => ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩⟩
          let rotAt : ℕ → OrthGroup (EuclideanVec d) := fun k =>
            (chartRot M cₙ c (Classical.choose (hU_spec k)))⁻¹
          have hconst_D : ∀ k (y : M.core.Carrier), y ∈ D k → (chartRot M cₙ c y)⁻¹ = rotAt k := by
            intro k y hy
            have hsp := Classical.choose_spec (hU_spec k)
            rw [(Classical.choose_spec hsp).2.2.2 y hy.1]
          intro s hs
          have hpre : (fun z : UnitTangent M =>
                if (utProj M z).1 ∈ cₙ.source ∩ c.source then
                  orthApplyC (chartRot M cₙ c (utProj M z).1)⁻¹ (T₂_pre z) else 0) ⁻¹' s =
              (if (0 : EuclideanSpace ℂ (Fin d)) ∈ s then
                { z : UnitTangent M | (utProj M z).1 ∉ cₙ.source ∩ c.source } else ∅) ∪
              ⋃ k : ℕ, ({ z : UnitTangent M | (utProj M z).1 ∈ D k } ∩
                (fun z => orthApplyC (rotAt k) (T₂_pre z)) ⁻¹' s) := by
            ext z
            by_cases hz : (utProj M z).1 ∈ cₙ.source ∩ c.source
            · have hzU : ∃ k, (utProj M z).1 ∈ D k := by rwa [← Set.mem_iUnion, hD_union]
              rcases hzU with ⟨k, hk⟩
              have hnot_other : ∀ m, (utProj M z).1 ∈ D m → m = k := by
                intro m hm; by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact hk.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hm.1⟩)
                · exact hm.2 (Set.mem_iUnion₂.mpr ⟨k, hgt, hk.1⟩)
              simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_union]
              have hfalse_left : z ∉ (if (0 : EuclideanSpace ℂ (Fin d)) ∈ s then
                  { z : UnitTangent M | (utProj M z).1 ∉ cₙ.source ∩ c.source } else ∅) := by
                by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
                · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; exact not_not.mpr hz
                · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; exact Set.notMem_empty z
              rw [or_iff_right hfalse_left]
              simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
              constructor
              · intro hmem; exact ⟨k, hk, by rw [← hconst_D k _ hk]; exact hmem⟩
              · rintro ⟨m, hm, hmem⟩; have hmk := hnot_other m hm; subst hmk; rwa [hconst_D m _ hm]
            · have hnotD : ∀ k, (utProj M z).1 ∉ D k := fun k hk => hz (hD_union ▸ Set.mem_iUnion.mpr ⟨k, hk⟩)
              simp only [Set.mem_preimage, hz, ↓reduceIte]
              simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
                hnotD, false_and, exists_false, or_false]
              by_cases h0 : (0 : EuclideanSpace ℂ (Fin d)) ∈ s
              · rw [if_pos h0]; exact iff_of_true h0 hz
              · rw [if_neg h0]; exact iff_of_false h0 (Set.notMem_empty z)
          rw [hpre]
          refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k => ?_)
          · split_ifs
            · exact ((cₙ.isOpen_source.inter c.isOpen_source).measurableSet.compl).preimage
                (continuous_subtypeVal.comp (continuous_utProj M)).measurable
            · exact MeasurableSet.empty
          · exact ((hD_meas k).preimage (continuous_subtypeVal.comp (continuous_utProj M)).measurable).inter
              (((orthApplyC (rotAt k)).continuous.measurable.comp hT₂_pre_meas) hs)
        · have hempty : cₙ.source ∩ c.source = ∅ := by rw [hcov]; simp [Set.not_nonempty_iff_eq_empty.mp hTne]
          have hzero : (fun z : UnitTangent M => if (utProj M z).1 ∈ cₙ.source ∩ c.source then
              orthApplyC (chartRot M cₙ c (utProj M z).1)⁻¹ (T₂_pre z) else 0) = fun _ => 0 := by ext z; simp [hempty]
          rw [hzero]; exact measurable_const
      intro s hs
      have heq : T₂_fn ⁻¹' s =
          ⋃ n : ℕ, ({ z : UnitTangent M | utProj M z ∈ framePiece M n } ∩
            (fun z : UnitTangent M => if (utProj M z).1 ∈ (atlasSeq M n).source ∩ c.source then
              orthApplyC (chartRot M (atlasSeq M n) c (utProj M z).1)⁻¹ (T₂_pre z) else 0) ⁻¹' s) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hz
          refine ⟨frameIdx M (utProj M z), rfl, ?_⟩
          have hsrc : (utProj M z).1 ∈ (atlasSeq M (frameIdx M (utProj M z))).source :=
            mem_frameChart_source M (utProj M z)
          by_cases hzc : (utProj M z).1 ∈ c.source
          · simp only [T₂_fn, hzc, ↓reduceDIte, Set.mem_inter_iff, hsrc, and_true, ↓reduceIte,
              T₂_pre, frameToChartRot, frameChart] at hz ⊢; exact hz
          · simp only [T₂_fn, hzc, ↓reduceDIte, Set.mem_inter_iff, and_false, ↓reduceIte] at hz ⊢; exact hz
        · rintro ⟨n, hn, hzn⟩
          have hidx : frameIdx M (utProj M z) = n := hn
          have hsrc : (utProj M z).1 ∈ (atlasSeq M n).source := hidx ▸ mem_frameChart_source M (utProj M z)
          have hfc : frameChart M (utProj M z) = atlasSeq M n := by unfold frameChart; rw [hidx]
          by_cases hzc : (utProj M z).1 ∈ c.source
          · simp only [T₂_fn, hzc, ↓reduceDIte, Set.mem_inter_iff, hsrc, and_true, ↓reduceIte,
              T₂_pre, frameToChartRot, hfc] at hzn ⊢; exact hzn
          · simp only [T₂_fn, hzc, ↓reduceDIte, Set.mem_inter_iff, and_false, ↓reduceIte] at hzn ⊢; exact hzn
      rw [heq]
      exact MeasurableSet.iUnion fun n =>
        ((measurableSet_framePiece M n).preimage (continuous_utProj M).measurable).inter (hloc_inv n hs)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hT₂_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have hdom : ∫⁻ z, ‖T₂_fn z‖ₑ ^ (2 : ℝ) ∂ν =
        ∫⁻ z in utChartDomain M c,
          (if hz : (utProj M z).1 ∈ c.source then ‖ψ₂_raw (utChartFwd M c hc z hz)‖ₑ ^ (2 : ℝ) else 0) ∂ν := by
      rw [← lintegral_indicator (isOpen_utChartDomain M c).measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : (utProj M z).1 ∈ c.source
      · simp only [Set.indicator, utChartDomain, Set.mem_ofPred_eq, hz, ↓reduceIte, ↓reduceDIte, T₂_fn]
        rw [← ofReal_norm, (orthApplyC _).norm_map, ofReal_norm]
      · simp [Set.indicator, utChartDomain, T₂_fn, hz]
    rw [hdom, lintegral_chart_domain M hν_chart c hc _ (hψ₂_meas.eNorm.pow_const (2 : ℝ))]
    have hfin : ∫⁻ q, ‖ψ₂_raw q‖ₑ ^ (2 : ℝ) ∂μc < ⊤ := by
      have hlt := hψ₂_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hψ₂_meas.aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (vol_univ_pos M)) hfin
  set T₁ : Lp ℂ 2 ν := hT₁_mem.toLp T₁_fn
  set T₂ : Lp (EuclideanSpace ℂ (Fin d)) 2 ν := hT₂_mem.toLp T₂_fn
  -- Identify `⟪T₁, w⟫_ℂ` and `⟪T₂, H⟫_ℂ` with the chart integrals!
  have hT₁_ip : ∀ w : Lp ℂ 2 ν,
      ⟪T₁, w⟫_ℂ = (((M.core.vol Set.univ).toReal⁻¹ : ℝ) : ℂ) *
        ∫ q, chartPullbackFn M c hc w q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2) ∂μc := by
    intro w
    rw [L2.inner_def]
    have h1 : ∫ z, ⟪(T₁ : UnitTangent M → ℂ) z, w z⟫_ℂ ∂ν = ∫ z, conj (T₁_fn z) * w z ∂ν := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hT₁_mem] with z hz
      rw [hz, RCLike.inner_apply, mul_comm]
    rw [h1, integral_chart_domain M hne hν_chart c hc _ (fun z hz => by simp [T₁_fn, hz]), Complex.real_smul]
    congr 1
    apply integral_congr_ae
    have hg_prod := Measure.quasiMeasurePreserving_snd (μ := volume.restrict c.target)
      (ν := sphereProbMeasure d) |>.ae hg_ae
    filter_upwards [hg_prod] with q hq
    by_cases hy : q.1 ∈ c.target
    · simp only [hy, ↓reduceDIte, chartPullbackFn, T₁_fn, utChartInv_mem_domain M c hc q.1 hy q.2,
        utChartFwd_utChartInv M c hc q.1 hy q.2, ψ₁_raw, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, hq]
      simp [mul_comm, mul_left_comm]
    · simp [chartPullbackFn, hy]
  have hT₂_ip : ∀ H : Lp (EuclideanSpace ℂ (Fin d)) 2 ν,
      ⟪T₂, H⟫_ℂ = (((M.core.vol Set.univ).toReal⁻¹ : ℝ) : ℂ) *
        ∫ q, (vecChartPullback M c hc H q a) * φ q.1 * conj (g q.2) ∂μc := by
    intro H
    rw [L2.inner_def]
    have h1 : ∫ z, ⟪(T₂ : UnitTangent M → EuclideanSpace ℂ (Fin d)) z, H z⟫_ℂ ∂ν =
        ∫ z, ⟪T₂_fn z, H z⟫_ℂ ∂ν := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hT₂_mem] with z hz; rw [hz]
    rw [h1, integral_chart_domain M hne hν_chart c hc _ (fun z hz => by simp [T₂_fn, hz]), Complex.real_smul]
    congr 1
    apply integral_congr_ae
    have hg_prod := Measure.quasiMeasurePreserving_snd (μ := volume.restrict c.target)
      (ν := sphereProbMeasure d) |>.ae hg_ae
    filter_upwards [hg_prod] with q hq
    by_cases hy : q.1 ∈ c.target
    · simp only [hy, ↓reduceDIte, T₂_fn, vecChartPullback, utChartInv_mem_domain M c hc q.1 hy q.2,
        utChartFwd_utChartInv M c hc q.1 hy q.2]
      rw [← orthApplyC_inner (frameToChartRot M c (utChartInv M c hc q.1 hy q.2)), orthApplyC_apply_inv]
      rw [PiLp.inner_apply, Finset.sum_eq_single a]
      · simp only [ψ₂_raw, PiLp.toLp_apply, ↓reduceIte, RCLike.inner_apply, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, hq]
        ring
      · intro b _ hba; simp [ψ₂_raw, hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp [vecChartPullback, hy]
  -- Now pass `n → ∞` in `-⟪T₁, u_seq n⟫_ℂ = ⟪T₂, G_seq n⟫_ℂ`!
  have heq_n : ∀ n : ℕ, -⟪T₁, u_seq n⟫_ℂ = ⟪T₂, G_seq n⟫_ℂ := fun n => by
    rw [hT₁_ip (u_seq n), hT₂_ip (G_seq n), ← mul_neg, hgrad n c hc φ hφ_cd hφ_supp hφ_sub g hg a]
  have hlim1 : Tendsto (fun n => -⟪T₁, u_seq n⟫_ℂ) atTop (𝓝 (-⟪T₁, u⟫_ℂ)) := (hu_weak T₁).neg
  have hlim2 : Tendsto (fun n => ⟪T₂, G_seq n⟫_ℂ) atTop (𝓝 ⟪T₂, G⟫_ℂ) := hG_weak T₂
  have hlim_eq : -⟪T₁, u⟫_ℂ = ⟪T₂, G⟫_ℂ :=
    tendsto_nhds_unique (hlim1.congr heq_n) hlim2
  rw [hT₁_ip u, hT₂_ip G, ← mul_neg] at hlim_eq
  have hvol_ne : (((M.core.vol Set.univ).toReal⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (vol_univ_toReal_pos M hne).ne')
  exact mul_left_cancel₀ hvol_ne hlim_eq

/-- **Bridge from `HasWeakGrad` + `∇^⊥ u = 0` + `X u = iλ u` to `HasDistGradPlaneWave`:**
    On any open subset `U ⊆ c.target`, if `HasWeakGrad M u G`, `vecGradPerp M G = 0`,
    and `vecGeodesicX M G = (Complex.I * lam) • u`, then `HasDistGradPlaneWave (U) lam (chartPullbackFn M c hc u)`! -/
theorem hasDistGradPlaneWave_of_hasWeakGrad {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hne : FlatBounds M)
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {lam : ℝ} {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (hgrad : HasWeakGrad M u G)
    (hperp0 : vecGradPerp M G = 0)
    (hX : vecGeodesicX M G = (Complex.I * (lam : ℂ)) • u)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (U : Set (EuclideanVec d)) (hU : IsOpen U) (hball : U ⊆ c.target) :
    HasDistGradPlaneWave (U) lam (chartPullbackFn M c hc u) := by
  have : NeZero d := neZero_of_two_le hd
  -- First show `G z a = (i * lam * (frameVel z).1 a) * u z` a.e.
  have hG_eq : ∀ᵐ z ∂ν, G z = WithLp.toLp 2 (fun a : Fin d =>
      (Complex.I * (lam : ℂ)) * u z * ((frameVel M z).1 a : ℂ)) := by
    have h1 := vecGradPerp_coeFn M G
    have h2 := vecGeodesicX_coeFn M G
    have h3 : (vecGradPerp M G : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] 0 := by
      rw [hperp0]; exact Lp.coeFn_zero _ 2 ν
    have h4 : (vecGeodesicX M G : UnitTangent M → ℂ) =ᵐ[ν] fun z => (Complex.I * (lam : ℂ)) * u z := by
      rw [hX]
      filter_upwards [Lp.coeFn_smul (Complex.I * (lam : ℂ)) u] with z hz
      simpa [Pi.smul_apply, smul_eq_mul] using hz
    filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
    have hsub0 : WithLp.toLp 2 (fun a : Fin d =>
        G z a - (∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b) * ((frameVel M z).1 a : ℂ)) = 0 :=
      hz1.symm.trans hz3
    have hX_val : ∑ b : Fin d, ((frameVel M z).1 b : ℂ) * G z b = (Complex.I * (lam : ℂ)) * u z :=
      hz2.symm.trans hz4
    ext a
    have ha := congrArg (fun w : EuclideanSpace ℂ (Fin d) => w a) hsub0
    simp only [PiLp.toLp_apply, PiLp.zero_apply, hX_val] at ha ⊢
    exact sub_eq_zero.mp ha
  -- Pull `hG_eq` to chart `c`: `vecChartPullback M c hc G q a = i * lam * q.2.1 a * chartPullbackFn u q` a.e.!
  have hG_chart : ∀ᵐ q ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
      ∀ a : Fin d, vecChartPullback M c hc G q a =
        Complex.I * (lam : ℂ) * (q.2.1 a : ℂ) * chartPullbackFn M c hc u q := by
    have hzero_ν : (fun z : UnitTangent M => G z - WithLp.toLp 2 (fun a : Fin d =>
        (Complex.I * (lam : ℂ)) * u z * ((frameVel M z).1 a : ℂ))) =ᵐ[ν] 0 := by
      filter_upwards [hG_eq] with z hz; rw [hz, sub_self]; rfl
    filter_upwards [chartPullbackFn_ae_eq M hne hν_chart c hc hzero_ν] with q hq
    intro a
    by_cases hy : q.1 ∈ c.target
    · simp only [chartPullbackFn, hy, ↓reduceDIte] at hq ⊢
      have hGz : G (utChartInv M c hc q.1 hy q.2) = WithLp.toLp 2 (fun b : Fin d =>
          (Complex.I * (lam : ℂ)) * u (utChartInv M c hc q.1 hy q.2) *
            ((frameVel M (utChartInv M c hc q.1 hy q.2)).1 b : ℂ)) := sub_eq_zero.mp hq
      simp only [vecChartPullback, hy, ↓reduceDIte, hGz]
      set z := utChartInv M c hc q.1 hy q.2
      have hzc : (utProj M z).1 ∈ c.source := utChartInv_mem_domain M c hc q.1 hy q.2
      have hrot_v : orthApply (frameToChartRot M c z) (frameVel M z).1 = q.2.1 := by
        have htr := utChartEquiv_transition M (frameChart M (utProj M z)) c
          (frameChart_mem M (utProj M z)) hc z (mem_frameChart_source M (utProj M z)) hzc
        have hvel : (utChartEquiv M c hc ⟨z, hzc⟩).2 = q.2 := by
          unfold z utChartInv; rw [utChartEquiv_utMk_self]
        rw [hvel] at htr
        exact (congrArg Subtype.val htr).symm
      have hsm : WithLp.toLp 2 (fun b : Fin d =>
          (Complex.I * (lam : ℂ)) * u z * ((frameVel M z).1 b : ℂ)) =
          ((Complex.I * (lam : ℂ)) * u z) • WithLp.toLp 2 (fun b : Fin d => ((frameVel M z).1 b : ℂ)) := by
        ext b; simp [mul_comm]
      rw [hsm, map_smul, orthApplyC_apply, orthApplyCLinear_realVec, hrot_v]
      simp only [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
      ring
    · simp [vecChartPullback, chartPullbackFn, hy]
  -- Now verify `HasDistGradPlaneWave (U) lam (chartPullbackFn M c hc u)`!
  intro φ hφ_cd hφ_supp hφ_sub g hg a
  have htest := hgrad c hc φ hφ_cd hφ_supp (hφ_sub.trans hball) g hg a
  -- On `c.target`, both integrands vanish outside `U` (since `tsupport φ ⊆ U`),
  -- so integrating over `U` equals integrating over `c.target`!
  have hrestrict_eq : ∀ (F : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ),
      (∀ q, q.1 ∉ U → F q = 0) →
      ∫ q, F q ∂((volume.restrict (U)).prod (sphereProbMeasure d)) =
      ∫ q, F q ∂((volume.restrict c.target).prod (sphereProbMeasure d)) := by
    intro F hF0
    have h1 : (volume.restrict (U)).prod (sphereProbMeasure d) =
        ((volume.restrict c.target).prod (sphereProbMeasure d)).restrict (U ×ˢ Set.univ) := by
      rw [← Measure.restrict_univ (μ := sphereProbMeasure d), Measure.prod_restrict,
        Measure.prod_restrict, Measure.restrict_restrict_of_subset (Set.prod_mono hball subset_rfl)]
    rw [h1, ← integral_indicator (hU.measurableSet.prod MeasurableSet.univ)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q.1 ∈ U
    · have hq_mem : q ∈ U ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)) :=
        ⟨hq, Set.mem_univ _⟩
      exact Set.indicator_of_mem hq_mem F
    · rw [Set.indicator_of_notMem (by simp [hq]), hF0 q hq]
  have hsupp_fd : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
      q.1 ∉ U →
      chartPullbackFn M c hc u q * fderiv ℝ φ q.1 (EuclideanSpace.single a (1 : ℝ)) * conj (g q.2) = 0 := by
    intro q hq
    have hnot_ts : q.1 ∉ tsupport (fderiv ℝ φ) := fun h =>
      hq (hφ_sub (tsupport_fderiv_subset ℝ h))
    have hfd0 : fderiv ℝ φ q.1 = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
    rw [hfd0]; simp
  have hsupp_φ : ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
      q.1 ∉ U →
      Complex.I * (lam : ℂ) * (q.2.1 a : ℂ) * chartPullbackFn M c hc u q * φ q.1 * conj (g q.2) = 0 := by
    intro q hq
    rw [image_eq_zero_of_notMem_tsupport (fun h => hq (hφ_sub h))]; simp
  rw [hrestrict_eq _ hsupp_fd, hrestrict_eq _ hsupp_φ]
  change - ∫ q, chartPullbackFn M c hc u q * fderiv ℝ φ q.1 (eVec d a) * conj (g q.2)
      ∂((volume.restrict c.target).prod (sphereProbMeasure d)) = _
  rw [htest]
  apply integral_congr_ae
  filter_upwards [hG_chart] with q hq
  rw [hq a]

end L2VecBundle

end PolyhedralBilliards

end
