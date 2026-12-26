-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.RadialMollifierOps
public import PolyhedralBilliards.WeakGradHarmonic
public import PolyhedralBilliards.SpectralRigidity

/-!
# Radial Spatial Mollifier Part 1: Vector Mollifier `mollifyVecOp`, Gradient Commutation, and `L²` Limits (§2.3)

Builds on `RadialMollifierOps` to provide:
1. `ballVecPullback` and `rawMollifyVec` / `mollifyVecOp` (`‖mollifyVecOp ε G‖ ≤ ‖G‖`) on
   `Lp (EuclideanSpace ℂ (Fin d)) 2 ν`, with `vecGeodesicX_mollifyVecOp`:
   `vecGeodesicX M (mollifyVecOp ε G) = mollifyOp ε (vecGeodesicX M G)`.
2. `mollifyGradOp_eq_mollifyVecOp_of_hasWeakGrad`: whenever `HasWeakGrad M u G`,
   `mollifyGradOp ε u = mollifyVecOp ε G`!
3. Strong `L²` convergence as `ε_ℓ ↓ 0`:
   - `mollifyOp_tendsto_L2`: `mollifyOp (ε ℓ) w → w` for all `w : Lp ℂ 2 ν`,
   - `mollifyVecOp_tendsto_L2`: `mollifyVecOp (ε ℓ) G → G` for all `G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν`,
   - `tendsto_mul_mollifyGradOp`: `ε ℓ * ‖mollifyGradOp (ε ℓ) w‖ → 0` for all `w : Lp ℂ 2 ν`!
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter

section RadialMollifierPart1

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)
variable {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
variable (hne : FlatBounds M)
variable (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
  (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
  MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
  ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
        (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
    (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))

/-! ### Part 0: Orthogonal Group Helpers on `ℂ^d` -/

lemma orthApplyC_realVec (Q : OrthGroup (EuclideanVec d)) (v : EuclideanVec d) :
    orthApplyC Q (WithLp.toLp 2 fun a : Fin d => (v a : ℂ)) =
      WithLp.toLp 2 fun a : Fin d => (orthApply Q v a : ℂ) := by
  ext a
  change ∑ b : Fin d, ((orthApply Q (eVec d b) a : ℝ) : ℂ) * (v b : ℂ) = (orthApply Q v a : ℂ)
  conv_rhs => rw [← sum_coord_smul_eVec v]
  have hlin : orthApply Q (∑ b : Fin d, v b • eVec d b) = ∑ b : Fin d, v b • orthApply Q (eVec d b) := by
    change Q.1.val (∑ b, _) = _; rw [map_sum]; exact Finset.sum_congr rfl fun b _ => Q.1.val.map_smul _ _
  rw [hlin]
  have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) a)
    (fun b : Fin d => v b • orthApply Q (eVec d b)) Finset.univ
  change _ = (((EuclideanSpace.proj (𝕜 := ℝ) a) (∑ b : Fin d, v b • orthApply Q (eVec d b)) : ℝ) : ℂ)
  rw [hproj, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = (((v b • orthApply Q (eVec d b)).ofLp a : ℝ) : ℂ)
  rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_comm]

/-! ### Part 1: `ballVecPullback`, `rawMollifyVec`, and `mollifyVecOp` -/

/-- Pullback of a vector field `G : UnitTangent M → ℂ^d` (in the canonical `frameChart` coordinates)
    into the Euclidean frame of a global Euclidean ball `hb` of radius `R` around `x₀`. -/
noncomputable def ballVecPullback {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d))
    (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) : EuclideanSpace ℂ (Fin d) :=
  if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then
    let p := ballPt M hb q.1 hξ
    orthApplyC (ballChartRot M hb q.1 hξ (frameChart M p) (frameChart_mem M p) (mem_frameChart_source M p))⁻¹
      (G (ballTrivMk M hb q.1 hξ q.2))
  else 0

lemma norm_ballVecPullback {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d))
    (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :
    ‖ballVecPullback M hb G q‖ =
      if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then ‖G (ballTrivMk M hb q.1 hξ q.2)‖ else 0 := by
  unfold ballVecPullback
  split_ifs with hξ
  · exact (orthApplyC _).norm_map _
  · exact norm_zero

/-- Joint measurability of `ballVecPullback M hb G`. -/
lemma measurable_ballVecPullback {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {G : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hG : Measurable G) :
    Measurable (ballVecPullback M hb G) := by
  let rawG : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanSpace ℂ (Fin d) := fun q =>
    if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then G (ballTrivMk M hb q.1 hξ q.2) else 0
  have hraw : Measurable rawG := measurable_ballTrivPullback M hb hG
  have hball_pt_cont : Continuous (fun ξ : Metric.ball (0 : EuclideanVec d) R => (ballPt M hb ξ.1 ξ.2).1) :=
    continuous_subtypeVal.comp (Isometry.continuous (fun a b => by
      rw [edist_dist, edist_dist]; exact congrArg ENNReal.ofReal (ballIso_symm_dist M hb a b)))
  have hopen_pull : ∀ (S : Set M.core.Carrier), IsOpen S →
      IsOpen { ξ : EuclideanVec d | ∃ hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R, (ballPt M hb ξ hξ).1 ∈ S } := by
    intro S hS
    have heq : { ξ : EuclideanVec d | ∃ hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R, (ballPt M hb ξ hξ).1 ∈ S } =
        Subtype.val '' { ξ : Metric.ball (0 : EuclideanVec d) R | (ballPt M hb ξ.1 ξ.2).1 ∈ S } := by
      ext ξ; simp only [Set.mem_setOf_eq, Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨hξ, hS'⟩ => ⟨ξ, hξ, hS', rfl⟩, fun ⟨_, hξ, hS', h⟩ => h ▸ ⟨hξ, hS'⟩⟩
    rw [heq]
    exact Metric.isOpen_ball.isOpenMap_subtypeVal _ (hS.preimage hball_pt_cont)
  -- Disjoint Borel partition of `ball 0 R × S^{d-1}` by `frameIdx M (ballPt M hb ξ hξ) = k`!
  let pieceB : ℕ → Set (EuclideanVec d) := fun k =>
    { ξ | ∃ hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R, (ballPt M hb ξ hξ).1 ∈ (atlasSeq M k).source } \
      ⋃ j < k, { ξ | ∃ hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R, (ballPt M hb ξ hξ).1 ∈ (atlasSeq M j).source }
  let pieceQ : ℕ → Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := fun k =>
    pieceB k ×ˢ Set.univ
  have hpQ_meas : ∀ k, MeasurableSet (pieceQ k) := fun k =>
    ((hopen_pull _ (atlasSeq M k).isOpen_source).measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
        (hopen_pull _ (atlasSeq M j).isOpen_source).measurableSet)).prod MeasurableSet.univ
  have hpiece_m : ∀ k : ℕ, Measurable ((pieceQ k).indicator (ballVecPullback M hb G)) := fun k => by
    set c := atlasSeq M k; have hc := atlasSeq_mem M k
    set U_k : Set (EuclideanVec d) :=
      { ξ | ∃ hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R, (ballPt M hb ξ hξ).1 ∈ c.source }
    have hUk_open : IsOpen U_k := hopen_pull c.source c.isOpen_source
    let f_k : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanSpace ℂ (Fin d) := fun q =>
      if hq : q.1 ∈ U_k then
        orthApplyC (ballChartRot M hb q.1 hq.1 c hc hq.2)⁻¹ (rawG q)
      else 0
    have hfk_m : Measurable f_k := by
      -- Cover open `U_k` by countably many open balls where `ballChartRot hb · c` is constant!
      have hloc : ∀ ξ : U_k, ∃ δ > 0, Metric.ball ξ.1 δ ⊆ U_k ∧
          ∃ Q : OrthGroup (EuclideanVec d),
            ∀ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
              q.1 ∈ Metric.ball ξ.1 δ → f_k q = orthApplyC Q⁻¹ (rawG q) := by
        rintro ⟨ξ₀, hξ₀⟩
        obtain ⟨δ, b, hδ, hsub_δ, haff⟩ := Classical.choose_spec (ballChart_local_affine M hb hξ₀.1 hc hξ₀.2).exists
        set Q₀ := ballChartRot M hb ξ₀ hξ₀.1 c hc hξ₀.2
        have hsub_Uk : Metric.ball ξ₀ δ ⊆ U_k := fun ξ' hξ' => ⟨hsub_δ hξ', (haff ξ' hξ').1⟩
        refine ⟨δ, hδ, hsub_Uk, Q₀, fun q hq => ?_⟩
        have hqU : q.1 ∈ U_k := hsub_Uk hq
        dsimp only [f_k]; rw [dite_eq_left hqU]
        have hrot : ballChartRot M hb q.1 hqU.1 c hc hqU.2 = Q₀ := by
          refine (ballChart_local_affine M hb hqU.1 hc hqU.2).unique
            (Classical.choose_spec (ballChart_local_affine M hb hqU.1 hc hqU.2).exists) ?_
          obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q.1 hq
          exact ⟨δ', b, hδ', hsub'.trans hsub_δ, fun z' hz' => haff z' (hsub' hz')⟩
        rw [hrot]
      obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun ξ : U_k => Metric.ball ξ.1 (Classical.choose (hloc ξ))) (fun _ => Metric.isOpen_ball)
      by_cases hS_empty : S = ∅
      · have hfk0 : f_k = fun _ => 0 := funext fun q => by
          have hnot : q.1 ∉ U_k := fun hm => by
            have h1 : q.1 ∈ ⋃ ξ : U_k, Metric.ball ξ.1 (Classical.choose (hloc ξ)) :=
              Set.mem_iUnion.mpr ⟨⟨q.1, hm⟩, Metric.mem_ball_self (Classical.choose_spec (hloc ⟨q.1, hm⟩)).1⟩
            rw [← hS_cov, hS_empty, Set.biUnion_empty] at h1; exact h1
          dsimp only [f_k]; rw [dite_eq_right hnot]
        rw [hfk0]; exact measurable_const
      · obtain ⟨pseq, hpseq⟩ := hS_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hS_empty)
        let W_n : ℕ → Set (EuclideanVec d) := fun j => Metric.ball (pseq j).1 (Classical.choose (hloc (pseq j)))
        let F_n : ℕ → Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) := fun j =>
          (W_n j \ ⋃ i < j, W_n i) ×ˢ Set.univ
        have hFn_meas : ∀ j, MeasurableSet (F_n j) := fun j =>
          (Metric.isOpen_ball.measurableSet.diff
            (MeasurableSet.biUnion (Set.to_countable _) fun i _ => Metric.isOpen_ball.measurableSet)).prod
            MeasurableSet.univ
        have hpiece_fk : ∀ j, Measurable ((F_n j).indicator f_k) := fun j => by
          obtain ⟨Q_j, hQj⟩ := (Classical.choose_spec (hloc (pseq j))).2.2
          have heq : (F_n j).indicator f_k = (F_n j).indicator (fun q => orthApplyC Q_j⁻¹ (rawG q)) := by
            ext q a; by_cases hq : q ∈ F_n j
            · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hQj q hq.1.1]
            · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
          rw [heq]
          exact ((orthApplyC Q_j⁻¹).continuous.measurable.comp hraw).indicator (hFn_meas j)
        have hlim_fk : ∀ q, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (F_n j).indicator f_k q) atTop (𝓝 (f_k q)) := by
          intro q
          by_cases hqU : q.1 ∈ U_k
          · have hmemW : q.1 ∈ ⋃ j : ℕ, W_n j := by
              have h1 : q.1 ∈ ⋃ ξ : U_k, Metric.ball ξ.1 (Classical.choose (hloc ξ)) :=
                Set.mem_iUnion.mpr ⟨⟨q.1, hqU⟩, Metric.mem_ball_self (Classical.choose_spec (hloc ⟨q.1, hqU⟩)).1⟩
              rw [← hS_cov, hpseq, Set.biUnion_range] at h1; exact h1
            rw [Set.mem_iUnion] at hmemW
            let j₀ := Nat.find hmemW
            have hj₀_in : q ∈ F_n j₀ :=
              ⟨⟨Nat.find_spec hmemW, by simp only [Set.mem_iUnion, not_exists]; exact fun i hi => Nat.find_min hmemW hi⟩, trivial⟩
            refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
            rw [Finset.sum_eq_single j₀]
            · exact Set.indicator_of_mem hj₀_in f_k
            · intro j _ hjne; refine Set.indicator_of_notMem (fun hj => ?_) f_k
              rcases lt_or_gt_of_ne hjne with hlt | hgt
              · exact Nat.find_min hmemW hlt hj.1.1
              · exact hj.1.2 (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hgt, Nat.find_spec hmemW⟩⟩)
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · have h0 : f_k q = 0 := by dsimp only [f_k]; rw [dite_eq_right hqU]
            rw [h0]
            refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun j _ => ?_
            refine Set.indicator_of_notMem (fun hj => hqU ?_) f_k
            exact (Classical.choose_spec (hloc (pseq j))).2.1 hj.1.1
        exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun j _ => hpiece_fk j)
          (tendsto_pi_nhds.mpr hlim_fk)
    have heq_ind : (pieceQ k).indicator (ballVecPullback M hb G) = (pieceQ k).indicator f_k := by
      ext q a; by_cases hq : q ∈ pieceQ k
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
        have hqU : q.1 ∈ U_k := hq.1.1
        have hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R := hqU.1
        have hidx : frameIdx M (ballPt M hb q.1 hξ) = k := by
          unfold frameIdx
          rw [Nat.find_eq_iff]
          refine ⟨hqU.2, fun j hj hmem => hq.1.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hξ, hmem⟩⟩)⟩
        have hcongr_rot : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (h₁ : (ballPt M hb q.1 hξ).1 ∈ (atlasSeq M k₁).source)
            (h₂ : (ballPt M hb q.1 hξ).1 ∈ (atlasSeq M k₂).source),
            ballChartRot M hb q.1 hξ (atlasSeq M k₁) (atlasSeq_mem M k₁) h₁ =
              ballChartRot M hb q.1 hξ (atlasSeq M k₂) (atlasSeq_mem M k₂) h₂ := by
          rintro k₁ _ rfl h₁ h₂; rfl
        have hrot_eq := hcongr_rot (frameIdx M (ballPt M hb q.1 hξ)) k hidx (mem_frameChart_source M (ballPt M hb q.1 hξ)) hqU.2
        dsimp only [ballVecPullback, f_k, rawG]
        rw [dite_eq_left hξ, dite_eq_left hqU, dite_eq_left hξ]
        exact congrArg (fun Q : OrthGroup (EuclideanVec d) => (orthApplyC Q⁻¹ (G (ballTrivMk M hb q.1 hξ q.2))).ofLp a) hrot_eq
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
    rw [heq_ind]; exact hfk_m.indicator (hpQ_meas k)
  have hlim_all : ∀ q, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (pieceQ k).indicator (ballVecPullback M hb G) q)
      atTop (𝓝 (ballVecPullback M hb G q)) := by
    intro q
    by_cases hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R
    · set k₀ := frameIdx M (ballPt M hb q.1 hξ)
      have hk₀_in : q ∈ pieceQ k₀ := by
        refine ⟨⟨⟨hξ, mem_frameChart_source M (ballPt M hb q.1 hξ)⟩, ?_⟩, trivial⟩
        simp only [Set.mem_iUnion, not_exists]
        intro j hj hmem
        rcases hmem with ⟨_, hmem'⟩
        exact Nat.find_min (atlasSeq_cover M (ballPt M hb q.1 hξ)) hj hmem'
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN => ?_
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀_in _
      · intro k _ hkne; refine Set.indicator_of_notMem (fun hk => ?_) _
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · exact Nat.find_min (atlasSeq_cover M (ballPt M hb q.1 hξ)) hlt hk.1.1.2
        · exact hk.1.2 (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨hgt, hξ, mem_frameChart_source M (ballPt M hb q.1 hξ)⟩⟩)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have h0 : ballVecPullback M hb G q = 0 := by unfold ballVecPullback; rw [dite_eq_right hξ]
      rw [h0]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun k _ => ?_
      exact Set.indicator_of_notMem (fun (hk : q ∈ pieceQ k) => hξ hk.1.1.1) _
  exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun k _ => hpiece_m k)
    (tendsto_pi_nhds.mpr hlim_all)

lemma measurable_ballVecPullback_slice {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {G : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hG : Measurable G)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    Measurable (fun ξ : EuclideanVec d => ballVecPullback M hb G (ξ, w)) :=
  (measurable_ballVecPullback M hb hG).comp (measurable_id.prodMk (measurable_const (a := w)))

include hne hν_chart in
lemma ballVecPullback_memLp_and_ae_integrable {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {G₀ : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hG₀_m : Measurable G₀) (hG₀_lp : MemLp G₀ 2 ν) :
    MemLp (ballVecPullback M hb G₀) 2 ((volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)) ∧
    (∀ᵐ w ∂(sphereProbMeasure d),
      IntegrableOn (fun ξ : EuclideanVec d => ballVecPullback M hb G₀ (ξ, w))
        (Metric.ball (0 : EuclideanVec d) R) volume) ∧
    (∀ᵐ w ∂(sphereProbMeasure d),
      IntegrableOn (fun ξ : EuclideanVec d => ‖ballVecPullback M hb G₀ (ξ, w)‖ ^ 2)
        (Metric.ball (0 : EuclideanVec d) R) volume) := by
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set μB := (volume.restrict (Metric.ball (0 : EuclideanVec d) R)).prod (sphereProbMeasure d)
  have hm := measurable_ballVecPullback M hb hG₀_m
  have hnorm_eq : ∀ q, ‖ballVecPullback M hb G₀ q‖ₑ =
      ‖if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) R then G₀ (ballTrivMk M hb q.1 hξ q.2) else 0‖ₑ := fun q => by
    rw [← ofReal_norm, ← ofReal_norm, norm_ballVecPullback]
    split_ifs <;> simp
  have hmem : MemLp (ballVecPullback M hb G₀) 2 μB := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    have h1 := lintegral_ballTriv M hne hν_chart hb (fun z => ‖G₀ z‖ₑ ^ (2 : ℝ)) (hG₀_m.eNorm.pow_const (2 : ℝ))
    have hprod_eq : ∫⁻ q, ‖ballVecPullback M hb G₀ q‖ₑ ^ (2 : ℝ) ∂μB =
        ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
          (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
            ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, ‖G₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)
          else 0) ∂volume := by
      rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℝ)).aemeasurable]
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
      rw [dite_eq_left hξ]
      refine lintegral_congr fun w => ?_
      rw [hnorm_eq (ξ, w), dite_eq_left hξ]
    rw [hprod_eq]
    have hvol_pos : (0 : ℝ≥0∞) < M.core.vol Set.univ := vol_univ_pos M
    have hvol_ne_top : M.core.vol Set.univ ≠ ⊤ := (vol_univ_lt_top M hne).ne
    have hle_tot : (M.core.vol Set.univ)⁻¹ * ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) R,
        (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
          ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, ‖G₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d)
        else 0) ∂volume ≤ ∫⁻ z, ‖G₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [← h1]; exact setLIntegral_le_lintegral _ _
    have hlt_tot : ∫⁻ z, ‖G₀ z‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      have hne_top : eLpNorm G₀ 2 ν < ⊤ := hG₀_lp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG₀_m.aestronglyMeasurable] at hne_top
      simp only [ENNReal.toReal_ofNat] at hne_top
      by_contra hge; rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.top_rpow_of_pos (by norm_num)] at hne_top; exact lt_irrefl ⊤ hne_top
    have hinv_ne0 : (M.core.vol Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvol_ne_top
    have hmul := lt_of_le_of_lt hle_tot hlt_tot
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hinv_ne0] at hmul; exact lt_irrefl ⊤ hmul
  exact ⟨hmem, (hmem.integrable one_le_two).prod_left_ae, (hmem.integrable_norm_pow (by norm_num)).prod_left_ae⟩

/-- Frame-change law for `ballVecPullback` across two overlapping global Euclidean balls:
    if `ballPt hb₁ (orthApply R η + t) = ballPt hb₂ η` on a neighborhood of `η`, then
    `ballVecPullback hb₂ G (η, w₂) = orthApplyC R⁻¹ (ballVecPullback hb₁ G (orthApply R η + t, orthSphereMap R w₂))`. -/
lemma ballVecPullback_overlap
    {x₁ x₂ : MReg M} {R₁ R₂ : ℝ} {hR₁ : 0 < R₁} {hR₂ : 0 < R₂}
    (hb₁ : HasGlobalEuclideanBall d M.core.Sigma x₁.1 R₁ hR₁)
    (hb₂ : HasGlobalEuclideanBall d M.core.Sigma x₂.1 R₂ hR₂)
    {G : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    {R : OrthGroup (EuclideanVec d)} {t : EuclideanVec d}
    {η₀ : EuclideanVec d} {r : ℝ} (hr : 0 < r)
    (hsub₂ : Metric.ball η₀ r ⊆ Metric.ball (0 : EuclideanVec d) R₂)
    (haff : ∀ η (hη : η ∈ Metric.ball η₀ r),
      ∃ (hξ : orthApply R η + t ∈ Metric.ball (0 : EuclideanVec d) R₁),
        ballPt M hb₁ (orthApply R η + t) hξ = ballPt M hb₂ η (hsub₂ hη) ∧
        ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
          ballTrivMk M hb₁ (orthApply R η + t) hξ (orthSphereMap R w) = ballTrivMk M hb₂ η (hsub₂ hη) w)
    {η : EuclideanVec d} (hη : η ∈ Metric.ball η₀ r) (w : Metric.sphere (0 : EuclideanVec d) 1) :
    ballVecPullback M hb₂ G (η, w) =
      orthApplyC R⁻¹ (ballVecPullback M hb₁ G (orthApply R η + t, orthSphereMap R w)) := by
  obtain ⟨hξ, hpt, hmk⟩ := haff η hη
  have hη₂ := hsub₂ hη
  set p := ballPt M hb₂ η hη₂
  set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
  have hsrc₁ : (ballPt M hb₁ (orthApply R η + t) hξ).1 ∈ c.source := hpt.symm ▸ hsrc
  -- Show `ballChartRot hb₂ η c = ballChartRot hb₁ (R η + t) c * R`!
  have hrot : ballChartRot M hb₂ η hη₂ c hc hsrc =
      ballChartRot M hb₁ (orthApply R η + t) hξ c hc hsrc₁ * R := by
    obtain ⟨δ₁, b₁, hδ₁, hsub_δ₁, haff₁⟩ :=
      Classical.choose_spec (ballChart_local_affine M hb₁ hξ hc hsrc₁).exists
    obtain ⟨δ₂, hδ₂, hsub_δ₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball η hη
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine (ballChart_local_affine M hb₂ hη₂ hc hsrc).unique
      (Classical.choose_spec (ballChart_local_affine M hb₂ hη₂ hc hsrc).exists) ?_
    refine ⟨δ, orthApply (ballChartRot M hb₁ (orthApply R η + t) hξ c hc hsrc₁) t + b₁, hδ,
      (Metric.ball_subset_ball (min_le_right _ _)).trans (hsub_δ₂.trans hsub₂), fun η' hη' => ?_⟩
    have hη'r : η' ∈ Metric.ball η₀ r := hsub_δ₂ (Metric.ball_subset_ball (min_le_right _ _) hη')
    obtain ⟨hξ', hpt', _⟩ := haff η' hη'r
    have hξ'δ₁ : orthApply R η' + t ∈ Metric.ball (orthApply R η + t) δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← orthApply_sub, haar_orthApply_norm]
      have hη'_lt : ‖η' - η‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hη'
      exact lt_of_lt_of_le hη'_lt (min_le_left _ _)
    refine ⟨hpt' ▸ (haff₁ _ hξ'δ₁).1, ?_⟩
    rw [← hpt', (haff₁ _ hξ'δ₁).2]
    change orthApply _ (orthApply R η' + t) + b₁ = orthApply (_ * R) η' + (orthApply _ t + b₁)
    rw [orthApply_add, add_assoc]; rfl
  have hrot_inv : (ballChartRot M hb₂ η hη₂ c hc hsrc)⁻¹ =
      R⁻¹ * (ballChartRot M hb₁ (orthApply R η + t) hξ c hc hsrc₁)⁻¹ := by
    rw [hrot, mul_inv_rev]
  have hrot_eq_p : ∀ (p₁ p₂ : MReg M) (hp : p₁ = p₂)
      (h₁ : (ballPt M hb₁ (orthApply R η + t) hξ).1 ∈ (frameChart M p₁).source)
      (h₂ : (ballPt M hb₁ (orthApply R η + t) hξ).1 ∈ (frameChart M p₂).source),
      ballChartRot M hb₁ (orthApply R η + t) hξ (frameChart M p₁) (frameChart_mem M p₁) h₁ =
        ballChartRot M hb₁ (orthApply R η + t) hξ (frameChart M p₂) (frameChart_mem M p₂) h₂ := by
    rintro p₁ _ rfl h₁ h₂; rfl
  have hp_rot := hrot_eq_p (ballPt M hb₁ (orthApply R η + t) hξ) p hpt (mem_frameChart_source M _) hsrc₁
  unfold ballVecPullback
  rw [dite_eq_left hη₂, dite_eq_left hξ]
  dsimp only
  rw [← hmk w, hrot_inv, ← hp_rot, orthApplyC_mul]

/-- Raw radial spatial mollifier on vector fields `G : UnitTangent M → ℂ^d` (in the canonical `frameChart` frame). -/
noncomputable def rawMollifyVec {ε : ℝ} (hε : 0 < ε)
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d)) (z : UnitTangent M) : EuclideanSpace ℂ (Fin d) :=
  if hx : utProj M z ∈ mollD M hne ε then
    let hb := ballAtD M hne hε hx
    let w := (ballTrivInv M hb z (Metric.mem_ball_self (by positivity))).2
    let p := utProj M z
    have h0 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
    have hpt0 : (ballPt M hb 0 h0).1 = p.1 := by
      change ((ballIso M hb).symm ⟨0, h0⟩).1 = p.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
    orthApplyC (ballChartRot M hb 0 h0 (frameChart M p) (frameChart_mem M p) (hpt0.symm ▸ mem_frameChart_source M p))
      (∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G (ξ, w))
  else 0

/-- Local Euclidean convolution formula for `rawMollifyVec` on any global ball `hb` of radius `4 * ε`. -/
lemma rawMollifyVec_ballTrivMk {ε : ℝ} (hε : 0 < ε)
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d))
    {x₀ : MReg M} (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 (4 * ε) (by positivity))
    {y : EuclideanVec d} (hy : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε))
    (hyD : ballPt M hb y (Metric.ball_subset_ball (by linarith) hy) ∈ mollD M hne ε)
    (w : Metric.sphere (0 : EuclideanVec d) 1)
    (hint : IntegrableOn (fun ξ : EuclideanVec d => ballVecPullback M hb G (ξ, w))
      (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume) :
    let hy4 : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hy
    let p := ballPt M hb y hy4
    let Q := ballChartRot M hb y hy4 (frameChart M p) (frameChart_mem M p) (mem_frameChart_source M p)
    rawMollifyVec M hne hε G (ballTrivMk M hb y hy4 w) =
      orthApplyC Q (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
        ((scaledBump d ε (y - ξ) : ℝ) : ℂ) • ballVecPullback M hb G (ξ, w)) := by
  intro hy4 p Q
  set z := ballTrivMk M hb y hy4 w
  have hzD : utProj M z ∈ mollD M hne ε := hyD
  set hb_z := ballAtD M hne hε hzD
  have h0_4 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
  have hpt0 : (ballPt M hb_z 0 h0_4).1 = p.1 := by
    change ((ballIso M hb_z).symm ⟨0, h0_4⟩).1 = p.1; rw [← ballIso_center M hb_z, Equiv.symm_apply_apply]; rfl
  have hsub₂ : ∀ η (hη : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε)),
      (ballPt M hb_z η (Metric.ball_subset_ball (by linarith) hη)).1 ∈ Metric.ball x₀.1 (4 * ε) := by
    intro η hη
    have hd1 : dist (ballPt M hb_z η (Metric.ball_subset_ball (by linarith) hη)).1 p.1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb_z ⟨η, Metric.ball_subset_ball (by linarith) hη⟩ ⟨0, h0_4⟩
      have h0_eq : ((ballIso M hb_z).symm ⟨0, h0_4⟩).1 = p.1 := hpt0
      rw [h0_eq] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hη)
    have hd2 : dist p.1 x₀.1 < 2 * ε := by
      have h1 := ballIso_symm_dist M hb ⟨y, hy4⟩ ⟨0, h0_4⟩
      have h0x : ((ballIso M hb).symm ⟨0, h0_4⟩).1 = x₀.1 := by rw [← ballIso_center M hb, Equiv.symm_apply_apply]
      have hp_eq : ((ballIso M hb).symm ⟨y, hy4⟩).1 = p.1 := rfl
      rw [h0x, hp_eq] at h1
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ p.1 x₀.1) (by linarith))
  obtain ⟨R, t, hRt⟩ := ballTrivMk_overlap_affine M hb_z hb (y₀ := 0) (r := 2 * ε) (by positivity)
    (Metric.ball_subset_ball (by linarith)) hsub₂
  have ht_eq : t = y := by
    obtain ⟨h0_mem, hpt_t, _⟩ := hRt 0 (Metric.mem_ball_self (by positivity))
    have h0_mem' : t ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := by simpa [orthApply_zero] using h0_mem
    have hpt_t' : (ballPt M hb t h0_mem').1 = (ballPt M hb y hy4).1 := by
      have h1 : (ballPt M hb (orthApply R 0 + t) h0_mem).1 = p.1 := (congrArg Subtype.val hpt_t).trans hpt0
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
          a₁ = a₂ → (ballPt M hb a₁ h₁).1 = (ballPt M hb a₂ h₂).1 := by rintro a₁ _ _ _ rfl; rfl
      exact (hcongr t (orthApply R 0 + t) h0_mem' h0_mem (by rw [orthApply_zero, zero_add])).trans h1
    have h2 := congrArg (fun u : Metric.ball x₀.1 (4 * ε) => (ballIso M hb u).1) (Subtype.ext hpt_t')
    change ((ballIso M hb) ((ballIso M hb).symm ⟨t, h0_mem'⟩)).1 = ((ballIso M hb) ((ballIso M hb).symm ⟨y, hy4⟩)).1 at h2
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2; exact h2
  subst ht_eq
  set w_z := (ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))).2
  have hw_rel : orthSphereMap R w_z = w := by
    have h0_2 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := Metric.mem_ball_self (by positivity)
    obtain ⟨h0_mem, _, hmk0⟩ := hRt 0 h0_2
    have hy0_z : (ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))).1 = 0 := by
      change (ballIso M hb_z ⟨(utProj M z).1, _⟩).1 = 0; rw [ballIso_center M hb_z]
    have hcongr_z : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
        a₁ = a₂ → ballTrivMk M hb_z a₁ h₁ w_z = ballTrivMk M hb_z a₂ h₂ w_z := by rintro a₁ _ _ _ rfl; rfl
    have h1 := (hmk0 w_z).trans ((hcongr_z 0 _ _ _ hy0_z.symm).trans (ballTrivMk_ballTrivInv M hb_z z (Metric.mem_ball_self (by positivity))))
    have h2 : ballTrivMk M hb t hy4 (orthSphereMap R w_z) = ballTrivMk M hb t hy4 w := by
      have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε)),
          a₁ = a₂ → ballTrivMk M hb a₁ h₁ (orthSphereMap R w_z) = ballTrivMk M hb a₂ h₂ (orthSphereMap R w_z) := by
        rintro a₁ _ h₁ h₂ rfl; rfl
      exact (hcongr _ _ _ _ (by rw [orthApply_zero, zero_add] : orthApply R 0 + t = t).symm).trans h1
    set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
    have h3 : (utChartEquiv M c hc ⟨ballTrivMk M hb t hy4 (orthSphereMap R w_z), hsrc⟩).2 =
        (utChartEquiv M c hc ⟨ballTrivMk M hb t hy4 w, hsrc⟩).2 :=
      congrArg (fun u : { u : UnitTangent M // (utProj M u).1 ∈ c.source } => (utChartEquiv M c hc u).2) (Subtype.ext h2)
    rw [utChartEquiv_ballTrivMk M hb hy4 hc hsrc, utChartEquiv_ballTrivMk M hb hy4 hc hsrc] at h3
    exact Subtype.ext ((orthToLinearIsometryEquiv Q).injective (congrArg Subtype.val h3))
  -- Rotation relation at `0`: `ballChartRot hb_z 0 c = Q * R`!
  set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
  have hQ_eq : ballChartRot M hb_z 0 h0_4 c hc (hpt0.symm ▸ hsrc) = Q * R := by
    obtain ⟨δ₂, b₂, hδ₂, hsub_δ₂, haff₂⟩ := Classical.choose_spec (ballChart_local_affine M hb hy4 hc hsrc).exists
    set δ := min (2 * ε) δ₂
    have hδ : 0 < δ := lt_min (by positivity) hδ₂
    refine (ballChart_local_affine M hb_z h0_4 hc (hpt0.symm ▸ hsrc)).unique
      (Classical.choose_spec (ballChart_local_affine M hb_z h0_4 hc (hpt0.symm ▸ hsrc)).exists) ?_
    refine ⟨δ, orthApply Q t + b₂, hδ, (Metric.ball_subset_ball (min_le_left _ _)).trans (Metric.ball_subset_ball (by linarith)),
      fun η hη => ?_⟩
    have hη2 := Metric.ball_subset_ball (min_le_left _ _) hη
    obtain ⟨_, hpt_η, _⟩ := hRt η hη2
    have hRη_mem : orthApply R η + t ∈ Metric.ball t δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, haar_orthApply_norm]
      have hη_lt : ‖η‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hη
      exact lt_of_lt_of_le hη_lt (min_le_right _ _)
    refine ⟨by rw [← hpt_η]; exact (haff₂ _ hRη_mem).1, ?_⟩
    rw [← hpt_η, (haff₂ _ hRη_mem).2]
    change orthApply Q (orthApply R η + t) + b₂ = orthApply (Q * R) η + (orthApply Q t + b₂)
    rw [orthApply_add, add_assoc]; rfl
  -- Pull `orthApplyC R⁻¹` out of the integral and substitute `ξ = orthApply R η + y`!
  unfold rawMollifyVec
  rw [dite_eq_left hzD]
  dsimp only
  change orthApplyC (ballChartRot M hb_z 0 h0_4 c hc (hpt0.symm ▸ hsrc)) _ = _
  rw [hQ_eq, orthApplyC_mul]
  congr 1
  have hstep1 : (∫ η : EuclideanVec d, ((scaledBump d ε η : ℝ) : ℂ) • ballVecPullback M hb_z G (η, w_z)) =
      ∫ η : EuclideanVec d, orthApplyC R⁻¹ (((scaledBump d ε (orthApply R η) : ℝ) : ℂ) •
        ballVecPullback M hb G (orthApply R η + t, w)) := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    by_cases hη : ‖η‖ < ε
    · have hη2 : η ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      rw [ballVecPullback_overlap M hb hb_z (by positivity) (Metric.ball_subset_ball (by linarith)) hRt hη2 w_z,
        hw_rel, ← map_smul, scaledBump_orth d ε R η]
    · push_neg at hη
      have h0 : scaledBump d ε η = 0 := scaledBump_eq_zero_of_ge d hε hη
      have h0' : scaledBump d ε (orthApply R η) = 0 := by
        rw [scaledBump_orth d ε R η]; exact h0
      rw [h0, h0']; simp
  have hint_sub : Integrable (fun η : EuclideanVec d =>
      ((scaledBump d ε (orthApply R η) : ℝ) : ℂ) • ballVecPullback M hb G (orthApply R η + t, w)) volume := by
    have hξ_int : Integrable (fun ξ : EuclideanVec d =>
        ((scaledBump d ε (ξ - t) : ℝ) : ℂ) • ballVecPullback M hb G (ξ, w)) volume := by
      have hrew : (fun ξ : EuclideanVec d => ((scaledBump d ε (ξ - t) : ℝ) : ℂ) • ballVecPullback M hb G (ξ, w)) =
          (Metric.ball (0 : EuclideanVec d) (3 * ε)).indicator
            (fun ξ => ((scaledBump d ε (ξ - t) : ℝ) : ℂ) • ballVecPullback M hb G (ξ, w)) := by
        ext ξ; by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
        · rw [Set.indicator_of_mem hξ3]
        · rw [Set.indicator_of_notMem hξ3]
          have hge : ε ≤ ‖ξ - t‖ := by
            have h3 : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
            have hy2 : ‖t‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hy
            have htri := norm_sub_norm_le ξ t; linarith
          rw [scaledBump_eq_zero_of_ge d hε hge]; simp
      rw [hrew, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
      refine (hint.norm.const_mul (max Bρ 0)).mono'
        (((Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable).smul
          hint.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((hBρ (ξ - t)).trans (le_max_left _ _)) (norm_nonneg _)
    have hcomp1 : Integrable (fun v : EuclideanVec d =>
        ((scaledBump d ε v : ℝ) : ℂ) • ballVecPullback M hb G (v + t, w)) volume := by
      have h1 := hξ_int.comp_add_right t
      exact h1.congr (Eventually.of_forall fun v => by simp [Function.comp_apply])
    have hmpR : MeasurePreserving (orthToLinearIsometryEquiv R) volume volume :=
      (orthToLinearIsometryEquiv R).measurePreserving
    exact (hmpR.integrable_comp_emb (orthToLinearIsometryEquiv R).toHomeomorph.measurableEmbedding).mpr hcomp1
  have hpullR : ∫ η : EuclideanVec d, orthApplyC R⁻¹ (((scaledBump d ε (orthApply R η) : ℝ) : ℂ) •
        ballVecPullback M hb G (orthApply R η + t, w)) =
      orthApplyC R⁻¹ (∫ η : EuclideanVec d, ((scaledBump d ε (orthApply R η) : ℝ) : ℂ) •
        ballVecPullback M hb G (orthApply R η + t, w)) :=
    (orthApplyC R⁻¹).toContinuousLinearMap.integral_comp_comm hint_sub
  rw [hstep1, hpullR, orthApplyC_apply_inv]
  -- Substitute `v = orthApply R η` then `ξ = v + t`!
  have hmpR : MeasurePreserving (orthToLinearIsometryEquiv R) volume volume :=
    (orthToLinearIsometryEquiv R).measurePreserving
  have hsubR := hmpR.integral_comp (orthToLinearIsometryEquiv R).toHomeomorph.measurableEmbedding
    (fun v : EuclideanVec d => ((scaledBump d ε v : ℝ) : ℂ) • ballVecPullback M hb G (v + t, w))
  change (∫ η : EuclideanVec d, ((scaledBump d ε (orthToLinearIsometryEquiv R η) : ℝ) : ℂ) •
      ballVecPullback M hb G (orthToLinearIsometryEquiv R η + t, w)) = _
  have hadd_eq : ∫ v : EuclideanVec d, ((scaledBump d ε v : ℝ) : ℂ) • ballVecPullback M hb G (v + t, w) =
      ∫ v : EuclideanVec d, ((scaledBump d ε (v - t) : ℝ) : ℂ) • ballVecPullback M hb G (v, w) := by
    have h1 := integral_add_right_eq_self (μ := (volume : Measure (EuclideanVec d)))
      (fun v : EuclideanVec d => ((scaledBump d ε (v - t) : ℝ) : ℂ) • ballVecPullback M hb G (v, w)) t
    simpa only [add_sub_cancel_right] using h1
  rw [hsubR, hadd_eq]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
  · dsimp only; rw [Set.indicator_of_mem hξ3]
    have hneg : scaledBump d ε (ξ - t) = scaledBump d ε (t - ξ) := by
      rw [← scaledBump_neg d ε (t - ξ), neg_sub]
    rw [hneg]
  · dsimp only; rw [Set.indicator_of_notMem hξ3]
    have hge : ε ≤ ‖ξ - t‖ := by
      have h3 : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
      have hy2 : ‖t‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have htri := norm_sub_norm_le ξ t; linarith
    rw [scaledBump_eq_zero_of_ge d hε hge]; simp

/-- Helper: measurability of `q ↦ ‖ballVecPullback M hb G₀ q‖ₑ^2 * K` (zero `isDefEq` unfolding). -/
lemma measurable_ballVecPullback_joint_mul {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {G₀ : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hG₀ : Measurable G₀)
    {K : EuclideanVec d → ℝ≥0∞} (hK : Measurable K) :
    Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then
        K p.2 * ‖G₀ (ballTrivMk M hb p.2 hξ p.1)‖ₑ ^ (2 : ℝ)
      else 0) := by
  have hmul : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      (K ∘ Prod.snd) p *
        ‖if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then G₀ (ballTrivMk M hb p.2 hξ p.1) else 0‖ₑ ^ (2 : ℝ)) :=
    (hK.comp measurable_snd).mul ((measurable_ballTrivPullback_swap M hb hG₀).eNorm.pow_const (2 : ℝ))
  have heq : (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then
        K p.2 * ‖G₀ (ballTrivMk M hb p.2 hξ p.1)‖ₑ ^ (2 : ℝ)
      else 0) =
      fun p => (K ∘ Prod.snd) p *
        ‖if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then G₀ (ballTrivMk M hb p.2 hξ p.1) else 0‖ₑ ^ (2 : ℝ) := by
    funext p; by_cases hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R
    · rw [dite_eq_left hξ, dite_eq_left hξ]; rfl
    · rw [dite_eq_right hξ, dite_eq_right hξ]; simp
  rw [heq]; exact hmul

lemma measurable_ballVecPullback_fiber_eNorm_sq {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {G₀ : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hG₀ : Measurable G₀)
    {ξ : EuclideanVec d} (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R) :
    Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
      ‖G₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)) := by
  have hm := ((measurable_ballTrivPullback M hb hG₀).comp (measurable_const (a := ξ) |>.prodMk measurable_id)).eNorm.pow_const (2 : ℝ)
  have heq : (fun w : Metric.sphere (0 : EuclideanVec d) 1 => ‖G₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)) =
      fun w => ‖if hξ' : ξ ∈ Metric.ball (0 : EuclideanVec d) R then G₀ (ballTrivMk M hb ξ hξ' w) else 0‖ₑ ^ (2 : ℝ) :=
    funext fun w => by rw [dite_eq_left hξ]
  rw [heq]; exact hm

/-- Helper: measurability of `z ↦ orthApplyC (ballChartRot hb y (frameChart (utProj z))) (V z)` on `ball x₀ (4ε)`. -/
lemma measurable_rot_frameChart_apply {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {V : UnitTangent M → EuclideanSpace ℂ (Fin d)} (hV : Measurable V) :
    Measurable (fun z : UnitTangent M =>
      if hz : (utProj M z).1 ∈ Metric.ball x₀.1 R then
        let y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
        have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
        have hpt : ballPt M hb y hy = utProj M z := by
          apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
          rw [Equiv.symm_apply_apply]
        orthApplyC (ballChartRot M hb y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
          (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
      else 0) := by
  let pieceZ : ℕ → Set (UnitTangent M) := fun k =>
    { z | (utProj M z).1 ∈ ((atlasSeq M k).source \ ⋃ j < k, (atlasSeq M j).source) ∩ Metric.ball x₀.1 R }
  have hpZ_meas : ∀ k, MeasurableSet (pieceZ k) := fun k =>
    (continuous_subtypeVal.comp (continuous_utProj M)).measurable
      (((atlasSeq M k).isOpen_source.measurableSet.diff
        (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (atlasSeq M j).isOpen_source.measurableSet)).inter
        Metric.isOpen_ball.measurableSet)
  have hpiece_m : ∀ k : ℕ, Measurable ((pieceZ k).indicator fun z : UnitTangent M =>
      if hz : (utProj M z).1 ∈ Metric.ball x₀.1 R then
        let y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
        have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
        have hpt : ballPt M hb y hy = utProj M z := by
          apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
          rw [Equiv.symm_apply_apply]
        orthApplyC (ballChartRot M hb y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
          (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
      else 0) := fun k => by
    set c := atlasSeq M k; have hc := atlasSeq_mem M k
    set U_k : Set (UnitTangent M) := { z | (utProj M z).1 ∈ c.source ∩ Metric.ball x₀.1 R }
    let f_k : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
      if hz : z ∈ U_k then
        let y := (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1
        have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2
        have hpt : ballPt M hb y hy = utProj M z := by
          apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz.2⟩)).1 = (utProj M z).1
          rw [Equiv.symm_apply_apply]
        orthApplyC (ballChartRot M hb y hy c hc (hpt.symm ▸ hz.1)) (V z)
      else 0
    have hfk_m : Measurable f_k := by
      have hloc_M : ∀ p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball x₀.1 R },
          ∃ W : Set M.core.Carrier, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ c.source ∩ Metric.ball x₀.1 R ∧
            ∃ Q : OrthGroup (EuclideanVec d), ∀ z : UnitTangent M, (utProj M z).1 ∈ W → f_k z = orthApplyC Q (V z) := by
        rintro ⟨p, hp⟩
        set y₀ := (ballIso M hb ⟨p, hp.2⟩).1
        have hy₀ : y₀ ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨p, hp.2⟩).2
        have hpt₀ : (ballPt M hb y₀ hy₀).1 = p := by
          change ((ballIso M hb).symm (ballIso M hb ⟨p, hp.2⟩)).1 = p; rw [Equiv.symm_apply_apply]
        have hsrc₀ : (ballPt M hb y₀ hy₀).1 ∈ c.source := hpt₀.symm ▸ hp.1
        obtain ⟨δ, b, hδ, hsub_δ, haff⟩ := Classical.choose_spec (ballChart_local_affine M hb hy₀ hc hsrc₀).exists
        set Q₀ := ballChartRot M hb y₀ hy₀ c hc hsrc₀
        let W : Set M.core.Carrier := Subtype.val '' ((ballIso M hb) ⁻¹' (Subtype.val ⁻¹' Metric.ball y₀ δ))
        have hW_open : IsOpen W :=
          Metric.isOpen_ball.isOpenMap_subtypeVal _
            ((Metric.isOpen_ball.preimage continuous_subtypeVal).preimage
              (Isometry.continuous (fun a b => by rw [edist_dist, edist_dist]; exact congrArg ENNReal.ofReal (ballIso_dist M hb a b).symm)))
        have hW_mem : p ∈ W := ⟨⟨p, hp.2⟩, Metric.mem_ball_self hδ, rfl⟩
        have hW_sub : W ⊆ c.source ∩ Metric.ball x₀.1 R := by
          rintro _ ⟨⟨q, hqB⟩, hqδ, rfl⟩
          have hpt_q : (ballPt M hb (ballIso M hb ⟨q, hqB⟩).1 (hsub_δ hqδ)).1 = q := by
            change ((ballIso M hb).symm (ballIso M hb ⟨q, hqB⟩)).1 = q; rw [Equiv.symm_apply_apply]
          have hmem_c : (ballPt M hb (ballIso M hb ⟨q, hqB⟩).1 (hsub_δ hqδ)).1 ∈ c.source := (haff _ hqδ).1
          rw [hpt_q] at hmem_c
          exact ⟨hmem_c, hqB⟩
        refine ⟨W, hW_open, hW_mem, hW_sub, Q₀, fun z hzW => ?_⟩
        have hzU : z ∈ U_k := hW_sub hzW
        dsimp only [f_k]; rw [dite_eq_left hzU]
        rcases hzW with ⟨⟨q, hqB⟩, hqδ, hqz⟩
        have hq_eq : (⟨q, hqB⟩ : Metric.ball x₀.1 R) = ⟨(utProj M z).1, hzU.2⟩ := Subtype.ext hqz
        have hy_δ : (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).1 ∈ Metric.ball y₀ δ := hq_eq ▸ hqδ
        have hsrc_z' : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).2).1 ∈ c.source := by
          have hpt : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).2).1 = (utProj M z).1 := by
            change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hzU.2⟩)).1 = (utProj M z).1; rw [Equiv.symm_apply_apply]
          rw [hpt]; exact hzU.1
        have hrot : ballChartRot M hb (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).2
            c hc hsrc_z' = Q₀ := by
          refine (ballChart_local_affine M hb (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).2 hc hsrc_z').unique
            (Classical.choose_spec (ballChart_local_affine M hb (ballIso M hb ⟨(utProj M z).1, hzU.2⟩).2 hc hsrc_z').exists) ?_
          obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hy_δ
          exact ⟨δ', b, hδ', hsub'.trans hsub_δ, fun z' hz' => haff z' (hsub' hz')⟩
        rw [hrot]
      obtain ⟨Sw, hSw_count, hSw_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball x₀.1 R } => Classical.choose (hloc_M p))
        (fun p => (Classical.choose_spec (hloc_M p)).1)
      by_cases hSw_empty : Sw = ∅
      · have hfk0 : f_k = fun _ => 0 := funext fun z => by
          have hnot : z ∉ U_k := fun hm => by
            have h1 : (utProj M z).1 ∈ ⋃ p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball x₀.1 R },
                Classical.choose (hloc_M p) :=
              Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hm⟩, (Classical.choose_spec (hloc_M ⟨(utProj M z).1, hm⟩)).2.1⟩
            rw [← hSw_cov, hSw_empty, Set.biUnion_empty] at h1; exact h1
          dsimp only [f_k]; rw [dite_eq_right hnot]
        rw [hfk0]; exact measurable_const
      · obtain ⟨pseq, hpseq⟩ := hSw_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hSw_empty)
        let W_n : ℕ → Set M.core.Carrier := fun j => Classical.choose (hloc_M (pseq j))
        let F_n : ℕ → Set (UnitTangent M) := fun j => { z | (utProj M z).1 ∈ W_n j \ ⋃ i < j, W_n i }
        have hFn_meas : ∀ j, MeasurableSet (F_n j) := fun j =>
          (continuous_subtypeVal.comp (continuous_utProj M)).measurable
            ((Classical.choose_spec (hloc_M (pseq j))).1.measurableSet.diff
              (MeasurableSet.biUnion (Set.to_countable _) fun i _ => (Classical.choose_spec (hloc_M (pseq i))).1.measurableSet))
        have hpiece_fk : ∀ j, Measurable ((F_n j).indicator f_k) := fun j => by
          obtain ⟨Q_j, hQj⟩ := (Classical.choose_spec (hloc_M (pseq j))).2.2.2
          have heq : (F_n j).indicator f_k = (F_n j).indicator (fun z => orthApplyC Q_j (V z)) := by
            ext z a; by_cases hz : z ∈ F_n j
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hQj z hz.1]
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
          rw [heq]
          exact ((orthApplyC Q_j).continuous.measurable.comp hV).indicator (hFn_meas j)
        have hlim_fk : ∀ z, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (F_n j).indicator f_k z) atTop (𝓝 (f_k z)) := by
          intro z
          by_cases hzU : z ∈ U_k
          · have hmemW : (utProj M z).1 ∈ ⋃ j : ℕ, W_n j := by
              have h1 : (utProj M z).1 ∈ ⋃ p : { p : M.core.Carrier // p ∈ c.source ∩ Metric.ball x₀.1 R },
                  Classical.choose (hloc_M p) :=
                Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hzU⟩, (Classical.choose_spec (hloc_M ⟨(utProj M z).1, hzU⟩)).2.1⟩
              rw [← hSw_cov, hpseq, Set.biUnion_range] at h1; exact h1
            rw [Set.mem_iUnion] at hmemW
            let j₀ := Nat.find hmemW
            have hj₀_in : z ∈ F_n j₀ :=
              ⟨Nat.find_spec hmemW, by simp only [Set.mem_iUnion, not_exists]; exact fun i hi => Nat.find_min hmemW hi⟩
            refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
            rw [Finset.sum_eq_single j₀]
            · exact Set.indicator_of_mem hj₀_in f_k
            · intro j _ hjne; refine Set.indicator_of_notMem (fun hj => ?_) f_k
              rcases lt_or_gt_of_ne hjne with hlt | hgt
              · exact Nat.find_min hmemW hlt hj.1
              · exact hj.2 (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hgt, Nat.find_spec hmemW⟩⟩)
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · have h0 : f_k z = 0 := by dsimp only [f_k]; rw [dite_eq_right hzU]
            rw [h0]
            refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun j _ => ?_
            refine Set.indicator_of_notMem (fun hj => hzU ?_) f_k
            exact (Classical.choose_spec (hloc_M (pseq j))).2.2.1 hj.1
        exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun j _ => hpiece_fk j)
          (tendsto_pi_nhds.mpr hlim_fk)
    have heq_ind : (pieceZ k).indicator (fun z : UnitTangent M =>
          if hz : (utProj M z).1 ∈ Metric.ball x₀.1 R then
            let y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
            have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
            have hpt : ballPt M hb y hy = utProj M z := by
              apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
              rw [Equiv.symm_apply_apply]
            orthApplyC (ballChartRot M hb y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
              (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
          else 0) = (pieceZ k).indicator f_k := by
      ext z a; by_cases hz : z ∈ pieceZ k
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        have hzU : z ∈ U_k := ⟨hz.1.1, hz.2⟩
        have hidx : frameIdx M (utProj M z) = k := by
          unfold frameIdx; rw [Nat.find_eq_iff]
          exact ⟨hz.1.1, fun j hj hmem => hz.1.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hmem⟩⟩)⟩
        dsimp only [f_k]; rw [dite_eq_left hz.2, dite_eq_left hzU]
        have hcongr_rot : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (h₁ : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2).1 ∈ (atlasSeq M k₁).source)
            (h₂ : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2).1 ∈ (atlasSeq M k₂).source),
            ballChartRot M hb _ _ (atlasSeq M k₁) (atlasSeq_mem M k₁) h₁ =
              ballChartRot M hb _ _ (atlasSeq M k₂) (atlasSeq_mem M k₂) h₂ := by
          rintro k₁ _ rfl h₁ h₂; rfl
        have hsrc_z1 : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2).1 ∈
            (atlasSeq M (frameIdx M (utProj M z))).source := by
          have hpt : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2).1 = (utProj M z).1 := by
            change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz.2⟩)).1 = (utProj M z).1; rw [Equiv.symm_apply_apply]
          rw [hpt]; exact mem_frameChart_source M (utProj M z)
        have hsrc_z2 : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2).1 ∈
            (atlasSeq M k).source := by
          have hpt : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz.2⟩).1 (ballIso M hb ⟨(utProj M z).1, hz.2⟩).2).1 = (utProj M z).1 := by
            change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz.2⟩)).1 = (utProj M z).1; rw [Equiv.symm_apply_apply]
          rw [hpt]; exact hz.1.1
        have hrot_eq := hcongr_rot (frameIdx M (utProj M z)) k hidx hsrc_z1 hsrc_z2
        exact congrArg (fun Q : OrthGroup (EuclideanVec d) => (orthApplyC Q (V z)).ofLp a) hrot_eq
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    rw [heq_ind]; exact hfk_m.indicator (hpZ_meas k)
  have hlim_all : ∀ z, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (pieceZ k).indicator (fun z : UnitTangent M =>
        if hz : (utProj M z).1 ∈ Metric.ball x₀.1 R then
          let y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
          have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
          have hpt : ballPt M hb y hy = utProj M z := by
            apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
            rw [Equiv.symm_apply_apply]
          orthApplyC (ballChartRot M hb y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
            (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
        else 0) z) atTop (𝓝 (if hz : (utProj M z).1 ∈ Metric.ball x₀.1 R then
          let y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
          have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
          have hpt : ballPt M hb y hy = utProj M z := by
            apply Subtype.ext; change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
            rw [Equiv.symm_apply_apply]
          orthApplyC (ballChartRot M hb y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
            (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V z)
        else 0)) := by
    intro z
    by_cases hzB : (utProj M z).1 ∈ Metric.ball x₀.1 R
    · set k₀ := frameIdx M (utProj M z)
      have hk₀_in : z ∈ pieceZ k₀ :=
        ⟨⟨mem_frameChart_source M (utProj M z), by
          simp only [Set.mem_iUnion, not_exists]; exact fun j hj => Nat.find_min (atlasSeq_cover M (utProj M z)) hj⟩, hzB⟩
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN => ?_
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀_in _
      · intro k _ hkne; refine Set.indicator_of_notMem (fun hk => ?_) _
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · exact Nat.find_min (atlasSeq_cover M (utProj M z)) hlt hk.1.1
        · exact hk.1.2 (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨hgt, mem_frameChart_source M (utProj M z)⟩⟩)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [dite_eq_right hzB]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun k _ => ?_
      exact Set.indicator_of_notMem (fun (hk : z ∈ pieceZ k) => hzB hk.2) _
  exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun k _ => hpiece_m k)
    (tendsto_pi_nhds.mpr hlim_all)

set_option maxHeartbeats 800000 in
include hne hν_chart in
/-- Sharp `L²` contraction for `rawMollifyVec`:
    `MemLp (rawMollifyVec ε G₀) 2 ν` and `eLpNorm (rawMollifyVec ε G₀) 2 ν ≤ eLpNorm G₀ 2 ν`! -/
theorem memLp_rawMollifyVec {ε : ℝ} (hε : 0 < ε) {G₀ : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (hG₀_m : Measurable G₀) (hG₀_lp : MemLp G₀ 2 ν) :
    MemLp (rawMollifyVec M hne hε G₀) 2 ν ∧
    eLpNorm (rawMollifyVec M hne hε G₀) 2 ν ≤ eLpNorm G₀ 2 ν := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  let D_M : Set M.core.Carrier := { x | ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε }
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : D_M => Metric.ball x.1 ε) (fun _ => Metric.isOpen_ball)
  by_cases hS_empty : S = ∅
  · have hzero : rawMollifyVec M hne hε G₀ = fun _ => 0 := funext fun z => by
      have hnot : utProj M z ∉ mollD M hne ε := fun hm => by
        have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hm⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hS_empty, Set.biUnion_empty] at h1; exact h1
      unfold rawMollifyVec; rw [dite_eq_right hnot]
    rw [hzero]; exact ⟨memLp_const 0, by simp⟩
  · obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hS_empty)
    let B_M : ℕ → Set M.core.Carrier := fun n => Metric.ball (seq n).1 ε
    let E_M : ℕ → Set M.core.Carrier := fun n => (B_M n \ ⋃ k < n, B_M k) ∩ D_M
    let E_Z : ℕ → Set (UnitTangent M) := fun n => { z | (utProj M z).1 ∈ E_M n }
    have hD_meas : MeasurableSet D_M := by
      have heq : D_M = { x : M.core.Carrier | ((mollK M hne : ℝ) - 2) * ε < regularScale x M.core.Sigma } := by
        ext x; simp only [D_M, mollD, distToSigma, Set.mem_setOf_eq]
        refine ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ?_⟩
        have hK10 : (10 : ℝ) ≤ (mollK M hne : ℝ) := Nat.ofNat_le_cast.mpr (mollK_ge_ten M hne)
        have hpos : 0 < regularScale x M.core.Sigma := by nlinarith
        exact ⟨fun hm => by rw [regularScale_zero_of_mem hm] at hpos; linarith, hlt⟩
      rw [heq]; exact (isOpen_lt continuous_const (continuous_regularScale_pt M.core.Sigma)).measurableSet
    have hEZ_meas : ∀ n, MeasurableSet (E_Z n) := fun n =>
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable
        ((Metric.isOpen_ball.measurableSet.diff
          (MeasurableSet.biUnion (Set.to_countable _) fun k _ => Metric.isOpen_ball.measurableSet)).inter hD_meas)
    let h_n : ℕ → UnitTangent M → EuclideanSpace ℂ (Fin d) := fun n z =>
      let hbₙ := ballAtD M hne hε (seq n).2.2
      let V_n : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z' =>
        if hz : (utProj M z').1 ∈ Metric.ball (seq n).1 (4 * ε) then
          let q := ballTrivInv M hbₙ z' hz
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
            ((scaledBump d ε (q.1 - ξ) : ℝ) : ℂ) • ballVecPullback M hbₙ G₀ (ξ, q.2)
        else 0
      if hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) then
        let y := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).1
        have hy : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ ⟨(utProj M z).1, hz⟩).2
        have hpt : ballPt M hbₙ y hy = utProj M z := by
          apply Subtype.ext; change ((ballIso M hbₙ).symm (ballIso M hbₙ ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
          rw [Equiv.symm_apply_apply]
        orthApplyC (ballChartRot M hbₙ y hy (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
          (hpt.symm ▸ mem_frameChart_source M (utProj M z))) (V_n z)
      else 0
    have h_n_m : ∀ n, Measurable (h_n n) := fun n => by
      set hbₙ := ballAtD M hne hε (seq n).2.2
      have hFn_m : Measurable (ballVecPullback M hbₙ G₀) := measurable_ballVecPullback M hbₙ hG₀_m
      let G_n : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanSpace ℂ (Fin d) := fun q =>
        ∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
          ((scaledBump d ε (q.1 - ξ) : ℝ) : ℂ) • ballVecPullback M hbₙ G₀ (ξ, q.2)
      have hGn_m : Measurable G_n := by
        have hprod : Measurable (Function.uncurry fun (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) (ξ : EuclideanVec d) =>
            ((scaledBump d ε (q.1 - ξ) : ℝ) : ℂ) • ballVecPullback M hbₙ G₀ (ξ, q.2)) :=
          ((Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp
            ((continuous_fst.comp continuous_fst).sub continuous_snd))).measurable).smul
            (hFn_m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        exact hprod.stronglyMeasurable.integral_prod_right.measurable
      let V_n : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z' =>
        if hz : (utProj M z').1 ∈ Metric.ball (seq n).1 (4 * ε) then G_n (ballTrivInv M hbₙ z' hz) else 0
      have hVn_m : Measurable V_n := by
        intro s hs
        have hopenB : IsOpen { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) } :=
          Metric.isOpen_ball.preimage (continuous_subtypeVal.comp (continuous_utProj M))
        have hpre : V_n ⁻¹' s =
            (Subtype.val '' ((fun z : { z : UnitTangent M // (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) } =>
              G_n (ballTrivInv M hbₙ z.1 z.2)) ⁻¹' s)) ∪
            (if (0 : EuclideanSpace ℂ (Fin d)) ∈ s then { z : UnitTangent M | (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) }ᶜ else ∅) := by
          ext z; by_cases hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε)
          · simp only [Set.mem_preimage, V_n, hz, ↓reduceDIte, Set.mem_union, Set.mem_image, Subtype.exists]
            constructor
            · intro h1; left; exact ⟨z, hz, h1, rfl⟩
            · rintro (⟨_, _, h1, rfl⟩ | h2)
              · exact h1
              · split_ifs at h2 with h0; exact absurd hz h2; exact False.elim h2
          · simp only [Set.mem_preimage, V_n, hz, ↓reduceDIte, Set.mem_union, Set.mem_image, Subtype.exists]
            constructor
            · intro h0; right; rw [if_pos h0]; exact hz
            · rintro (⟨_, hz', _, rfl⟩ | h2)
              · exact absurd hz' hz
              · split_ifs at h2 with h0; exact h0; exact False.elim h2
        rw [hpre]
        refine ((MeasurableEmbedding.subtypeVal hopenB.measurableSet).measurableSet_image.mpr
          ((hGn_m.comp (continuous_ballTrivInv M hbₙ).measurable) hs)).union ?_
        split_ifs
        · exact hopenB.measurableSet.compl
        · exact MeasurableSet.empty
      exact measurable_rot_frameChart_apply M hbₙ hVn_m
    have hEZ_cov : ∀ z : UnitTangent M, utProj M z ∈ mollD M hne ε → ∃! n : ℕ, z ∈ E_Z n := by
      intro z hzD
      have hmem : (utProj M z).1 ∈ ⋃ n : ℕ, B_M n := by
        have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hzD⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
      rw [Set.mem_iUnion] at hmem
      refine ⟨Nat.find hmem, ⟨⟨Nat.find_spec hmem, by
        simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min hmem hk⟩, (utProj M z).2, hzD⟩, ?_⟩
      intro n hn; by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Nat.find_min hmem hlt hn.1.1
      · exact hn.1.2 (Set.mem_iUnion.mpr ⟨Nat.find hmem, Set.mem_iUnion.mpr ⟨hgt, Nat.find_spec hmem⟩⟩)
    let g_vec : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
      if hzD : utProj M z ∈ mollD M hne ε then h_n (Classical.choose (hEZ_cov z hzD).exists) z else 0
    have hg_m : Measurable g_vec := by
      have hlim : ∀ z, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (E_Z n).indicator (h_n n) z) atTop (𝓝 (g_vec z)) := by
        intro z; by_cases hzD : utProj M z ∈ mollD M hne ε
        · set n₀ := Classical.choose (hEZ_cov z hzD).exists
          have hn₀ : z ∈ E_Z n₀ := Classical.choose_spec (hEZ_cov z hzD).exists
          refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
          rw [Finset.sum_eq_single n₀]
          · rw [Set.indicator_of_mem hn₀]; dsimp only [g_vec]; rw [dite_eq_left hzD]
          · intro n _ hne'; exact Set.indicator_of_notMem (fun hn => hne' ((hEZ_cov z hzD).unique hn hn₀)) _
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · have h0 : g_vec z = 0 := by dsimp only [g_vec]; rw [dite_eq_right hzD]
          rw [h0]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun n _ => ?_
          exact Set.indicator_of_notMem (fun (hn : z ∈ E_Z n) => hzD hn.2.2) _
      exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun n _ => (h_n_m n).indicator (hEZ_meas n))
        (tendsto_pi_nhds.mpr hlim)
    have hbad_n : ∀ n : ℕ, ∃ N_n : Set (Metric.sphere (0 : EuclideanVec d) 1),
        MeasurableSet N_n ∧ sphereProbMeasure d N_n = 0 ∧
        ∀ w ∉ N_n, IntegrableOn (fun ξ : EuclideanVec d => ballVecPullback M (ballAtD M hne hε (seq n).2.2) G₀ (ξ, w))
          (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume := fun n => by
      have hae := (ballVecPullback_memLp_and_ae_integrable M hne hν_chart (ballAtD M hne hε (seq n).2.2) hG₀_m hG₀_lp).2.1
      obtain ⟨N_n, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
      refine ⟨N_n, hNm, hN0, fun w hw => ?_⟩
      have h4 : IntegrableOn (fun ξ => ballVecPullback M (ballAtD M hne hε (seq n).2.2) G₀ (ξ, w))
          (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume := by by_contra hnot; exact hw (hsub hnot)
      exact h4.mono_set (Metric.ball_subset_ball (by linarith))
    choose N_n hNn_m hNn_0 hNn_int using hbad_n
    have hgood_eq : ∀ n (z : UnitTangent M) (hz : z ∈ E_Z n),
        (ballTrivInv M (ballAtD M hne hε (seq n).2.2) z (Metric.ball_subset_ball (by linarith) hz.1.1)).2 ∉ N_n n →
        rawMollifyVec M hne hε G₀ z = g_vec z := by
      intro n z hz hw_ok
      set hbₙ := ballAtD M hne hε (seq n).2.2
      have hzB4 : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) := Metric.ball_subset_ball (by linarith) hz.1.1
      have hzD : utProj M z ∈ mollD M hne ε := hz.2.2
      set y := (ballTrivInv M hbₙ z hzB4).1; set w := (ballTrivInv M hbₙ z hzB4).2
      have hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        have h1 := ballIso_dist M hbₙ ⟨(utProj M z).1, hzB4⟩ ⟨(seq n).1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hbₙ] at h1
        rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).1 0 < 2 * ε
        rw [← h1]; exact lt_trans (Metric.mem_ball.mp hz.1.1) (by linarith)
      have hy4 : y ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hy2
      have hmk := ballTrivMk_ballTrivInv M hbₙ z hzB4
      have hpt : ballPt M hbₙ y hy4 = utProj M z := by rw [← utProj_ballTrivMk M hbₙ y hy4 w, hmk]
      have hconv := rawMollifyVec_ballTrivMk M hne hε G₀ hbₙ hy2 (hpt.symm ▸ hzD) w (hNn_int n w hw_ok)
      dsimp only at hconv
      have hn_eq : Classical.choose (hEZ_cov z hzD).exists = n :=
        (hEZ_cov z hzD).unique (Classical.choose_spec (hEZ_cov z hzD).exists) hz
      dsimp only [g_vec]; rw [dite_eq_left hzD, hn_eq]
      dsimp only [h_n]; rw [dite_eq_left hzB4]
      have hmk' : ballTrivMk M hbₙ y (Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2) w = z := hmk
      rw [hmk'] at hconv; rw [hconv]
      have hrot_eq : ∀ (p₁ p₂ : MReg M) (hp : p₁ = p₂)
          (h₁ : (ballPt M hbₙ y hy4).1 ∈ (frameChart M p₁).source)
          (h₂ : (ballPt M hbₙ y hy4).1 ∈ (frameChart M p₂).source),
          ballChartRot M hbₙ y hy4 (frameChart M p₁) (frameChart_mem M p₁) h₁ =
            ballChartRot M hbₙ y hy4 (frameChart M p₂) (frameChart_mem M p₂) h₂ := by
        rintro p₁ _ rfl h₁ h₂; rfl
      have hreq := hrot_eq (ballPt M hbₙ y hy4) (utProj M z) hpt (mem_frameChart_source M (ballPt M hbₙ y hy4))
        (by rw [hpt]; exact mem_frameChart_source M (utProj M z))
      rw [hreq, dite_eq_left hzB4]; rfl
    have hae_vec : rawMollifyVec M hne hε G₀ =ᵐ[ν] g_vec := by
      let badZ : Set (UnitTangent M) := ⋃ n : ℕ,
        { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε)),
            ballTrivInv M (ballAtD M hne hε (seq n).2.2) z hz ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) ×ˢ N_n n }
      have hbadZ_0 : ν badZ = 0 := by
        refine measure_mono_null Set.Subset.rfl (measure_iUnion_null fun n => ?_)
        rw [nu_ballTriv M hν_chart (ballAtD M hne hε (seq n).2.2) _
          (Metric.isOpen_ball.measurableSet.prod (hNn_m n)) (Set.prod_mono Subset.rfl (Set.subset_univ _)),
          Measure.prod_prod, hNn_0 n, mul_zero, mul_zero]
      filter_upwards [show ∀ᵐ z ∂ν, z ∉ badZ by rw [ae_iff]; simpa using hbadZ_0] with z hz
      by_cases hzD : utProj M z ∈ mollD M hne ε
      · set n₀ := Classical.choose (hEZ_cov z hzD).exists
        have hn₀ : z ∈ E_Z n₀ := Classical.choose_spec (hEZ_cov z hzD).exists
        refine hgood_eq n₀ z hn₀ fun hmem => hz (Set.mem_iUnion.mpr ⟨n₀, Metric.ball_subset_ball (by linarith) hn₀.1.1, ?_⟩)
        exact ⟨(ballIso M (ballAtD M hne hε (seq n₀).2.2) ⟨(utProj M z).1, Metric.ball_subset_ball (by linarith) hn₀.1.1⟩).2, hmem⟩
      · unfold rawMollifyVec; dsimp only [g_vec]; rw [dite_eq_right hzD, dite_eq_right hzD]
    have hL_eq : eLpNorm (rawMollifyVec M hne hε G₀) 2 ν = (∫⁻ z, ‖g_vec z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
      rw [eLpNorm_congr_ae hae_vec,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg_m.aestronglyMeasurable]
      simp
    have hR_eq : eLpNorm G₀ 2 ν = (∫⁻ z, ‖G₀ z‖ₑ ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG₀_m.aestronglyMeasurable]
      simp
    have hlint_le : ∫⁻ z, ‖g_vec z‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ z, ‖G₀ z‖ₑ ^ (2 : ℝ) ∂ν := by
      rw [lintegral_nu_eq_vol_fiber M hne hν_chart _ (hg_m.eNorm.pow_const (2 : ℝ)),
        lintegral_nu_eq_vol_fiber M hne hν_chart _ (hG₀_m.eNorm.pow_const (2 : ℝ))]
      refine mul_le_mul' le_rfl ?_
      set U : M.core.Carrier → ℝ≥0∞ := fiberLinteg M (fun z => ‖G₀ z‖ₑ ^ (2 : ℝ))
      have hU_m : Measurable U := measurable_fiberLinteg M _ (hG₀_m.eNorm.pow_const (2 : ℝ))
      have hpt_x : ∀ x : M.core.Carrier,
          fiberLinteg M (fun z => ‖g_vec z‖ₑ ^ (2 : ℝ)) x ≤
            if hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε then
              ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  ENNReal.ofReal (scaledBump d ε ξ) * U (ballPt M (ballAtD M hne hε hx.2) ξ hξ).1
                else 0) ∂volume
            else 0 := by
        intro x
        by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
        · rw [dite_eq_left hx]
          set p : MReg M := ⟨x, hx.1⟩; set hb := ballAtD M hne hε hx.2
          have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
          have hpt0_val : (ballPt M hb 0 h0_mem).1 = x := by
            change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          have hpt0 : ballPt M hb 0 h0_mem = p := Subtype.ext hpt0_val
          conv_lhs => rw [← hpt0_val]
          rw [fiberLinteg_eq_ball M _ hb h0_mem]
          -- On `S_p M°`, for `σ`-a.e. `w`, `g_vec (ballTrivMk hb 0 w) = rawMollifyVec G₀ (ballTrivMk hb 0 w)`!
          have hmem_cov : x ∈ ⋃ n : ℕ, B_M n := by
            have h1 : x ∈ ⋃ q : D_M, Metric.ball q.1 ε := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩
            rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
          rw [Set.mem_iUnion] at hmem_cov
          let n₀ := Nat.find hmem_cov
          have hp_En0 : x ∈ E_M n₀ :=
            ⟨⟨Nat.find_spec hmem_cov, by simp only [Set.mem_iUnion, not_exists]; exact fun k hk => Nat.find_min hmem_cov hk⟩, hx⟩
          set hbₙ₀ := ballAtD M hne hε (seq n₀).2.2
          have hp_B4 : x ∈ Metric.ball (seq n₀).1 (4 * ε) := Metric.ball_subset_ball (by linarith) hp_En0.1.1
          set c₀ := frameChart M p; have hc₀ := frameChart_mem M p; have hsrc₀ := mem_frameChart_source M p
          set y₀' := (ballIso M hbₙ₀ ⟨x, hp_B4⟩).1
          have hy₀' : y₀' ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := (ballIso M hbₙ₀ ⟨x, hp_B4⟩).2
          have hpt₀'_val : (ballPt M hbₙ₀ y₀' hy₀').1 = x := by
            change ((ballIso M hbₙ₀).symm (ballIso M hbₙ₀ ⟨x, hp_B4⟩)).1 = x; rw [Equiv.symm_apply_apply]
          set R₀ : OrthGroup (EuclideanVec d) :=
            (ballChartRot M hbₙ₀ y₀' hy₀' c₀ hc₀ (hpt₀'_val.symm ▸ hsrc₀))⁻¹ *
            ballChartRot M hb 0 h0_mem c₀ hc₀ (hpt0_val.symm ▸ hsrc₀)
          have hvel_tr : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
              (ballTrivInv M hbₙ₀ (ballTrivMk M hb 0 h0_mem w) (by change (ballPt M hb 0 h0_mem).1 ∈ _; rw [hpt0_val]; exact hp_B4)).2 =
                orthSphereMap R₀ w := fun w => by
            set z := ballTrivMk M hb 0 h0_mem w
            have hz_B4 : (utProj M z).1 ∈ Metric.ball (seq n₀).1 (4 * ε) := by
              change (ballPt M hb 0 h0_mem).1 ∈ _; rw [hpt0_val]; exact hp_B4
            have hmk1 := ballTrivMk_ballTrivInv M hbₙ₀ z hz_B4
            have hv1 := utChartEquiv_ballTrivMk M hb h0_mem hc₀ (hpt0_val.symm ▸ hsrc₀) w
            have hv2 := utChartEquiv_ballTrivMk M hbₙ₀ hy₀' hc₀ (hpt₀'_val.symm ▸ hsrc₀) (ballTrivInv M hbₙ₀ z hz_B4).2
            have hy_eq : (ballTrivInv M hbₙ₀ z hz_B4).1 = y₀' := by
              change (ballIso M hbₙ₀ ⟨(utProj M z).1, hz_B4⟩).1 = (ballIso M hbₙ₀ ⟨x, hp_B4⟩).1
              congr 2; exact Subtype.ext hpt0_val
            have hcongr_mk : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε))
                (v : Metric.sphere (0 : EuclideanVec d) 1), a₁ = a₂ → ballTrivMk M hbₙ₀ a₁ h₁ v = ballTrivMk M hbₙ₀ a₂ h₂ v := by
              rintro a₁ _ h₁ h₂ v rfl; rfl
            have hsrc_z : (utProj M z).1 ∈ c₀.source := by change (ballPt M hb 0 h0_mem).1 ∈ c₀.source; rw [hpt0]; exact hsrc₀
            have hmk_eq : (⟨ballTrivMk M hbₙ₀ y₀' hy₀' (ballTrivInv M hbₙ₀ z hz_B4).2, hpt₀'_val.symm ▸ hsrc₀⟩ :
                { u : UnitTangent M // (utProj M u).1 ∈ c₀.source }) = ⟨z, hsrc_z⟩ :=
              Subtype.ext ((hcongr_mk _ _ _ _ _ hy_eq.symm).trans hmk1)
            rw [hmk_eq, hv1] at hv2
            apply Subtype.ext
            have h3 := congrArg (fun v : Metric.sphere (0 : EuclideanVec d) 1 =>
              orthApply (ballChartRot M hbₙ₀ y₀' hy₀' c₀ hc₀ (hpt₀'_val.symm ▸ hsrc₀))⁻¹ v.1) hv2
            change orthApply _ (orthApply _ w.1) = orthApply _ (orthApply _ _) at h3
            have hcan : ∀ (A : OrthGroup (EuclideanVec d)) (v : EuclideanVec d), orthApply A⁻¹ (orthApply A v) = v := fun A v => by
              change (A⁻¹.1 * A.1).val v = v; simp
            rw [hcan] at h3; exact h3.symm
          have hae_eq_w : ∀ᵐ w ∂(sphereProbMeasure d),
              g_vec (ballTrivMk M hb 0 h0_mem w) = rawMollifyVec M hne hε G₀ (ballTrivMk M hb 0 h0_mem w) := by
            have h0_pre : sphereProbMeasure d (orthSphereMap R₀ ⁻¹' N_n n₀) = 0 := by
              rw [(haar_measurePreserving_orthSphereMap R₀).measure_preimage (hNn_m n₀).nullMeasurableSet, hNn_0 n₀]
            filter_upwards [show ∀ᵐ w ∂(sphereProbMeasure d), orthSphereMap R₀ w ∉ N_n n₀ by
              rw [ae_iff]; simpa [Set.preimage] using h0_pre] with w hw
            have hzE : ballTrivMk M hb 0 h0_mem w ∈ E_Z n₀ := by
              change (ballPt M hb 0 h0_mem).1 ∈ E_M n₀; rw [hpt0_val]; exact hp_En0
            exact (hgood_eq n₀ (ballTrivMk M hb 0 h0_mem w) hzE (by rw [hvel_tr w]; exact hw)).symm
          have hae_int_w := (ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb hG₀_m hG₀_lp).2.1
          have hae_sq_w := (ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb hG₀_m hG₀_lp).2.2
          have hbound_w : ∀ᵐ w ∂(sphereProbMeasure d),
              ‖g_vec (ballTrivMk M hb 0 h0_mem w)‖ₑ ^ (2 : ℝ) ≤
                ∫⁻ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
                  (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                    ENNReal.ofReal (scaledBump d ε ξ) * ‖G₀ (ballTrivMk M hb ξ hξ w)‖ₑ ^ (2 : ℝ)
                  else 0) ∂volume := by
            filter_upwards [hae_eq_w, hae_int_w, hae_sq_w] with w heq_w hw_int hw_sq
            rw [heq_w]
            set z := ballTrivMk M hb 0 h0_mem w
            have hconv0 := rawMollifyVec_ballTrivMk M hne hε G₀ hb (Metric.mem_ball_self (by positivity))
              (by simpa [hpt0] using hx.2) w (hw_int.mono_set (Metric.ball_subset_ball (by linarith)))
            let g : EuclideanVec d → ℝ := fun ξ => ‖ballVecPullback M hb G₀ (ξ, w)‖
            have hg_sq : ∀ ξ, g ξ ^ 2 = if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ‖G₀ (ballTrivMk M hb ξ hξ w)‖ ^ 2 else 0 := fun ξ => by
              dsimp only [g]; rw [norm_ballVecPullback]; split_ifs <;> simp
            have hraw_le : ‖rawMollifyVec M hne hε G₀ z‖ ≤ ∫ ξ : EuclideanVec d, scaledBump d ε ξ * g ξ := by
              dsimp only at hconv0; rw [hconv0, (orthApplyC _).norm_map]
              rw [← integral_indicator Metric.isOpen_ball.measurableSet]
              calc ‖∫ ξ : EuclideanVec d, (Metric.ball (0 : EuclideanVec d) (3 * ε)).indicator
                      (fun ξ => ((scaledBump d ε (0 - ξ) : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w)) ξ‖
                  ≤ ∫ ξ : EuclideanVec d, ‖(Metric.ball (0 : EuclideanVec d) (3 * ε)).indicator
                      (fun ξ => ((scaledBump d ε (0 - ξ) : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w)) ξ‖ :=
                    norm_integral_le_integral_norm _
                _ = ∫ ξ : EuclideanVec d, scaledBump d ε ξ * g ξ := by
                    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                    by_cases hξ3 : ξ ∈ Metric.ball (0 : EuclideanVec d) (3 * ε)
                    · dsimp only; rw [Set.indicator_of_mem hξ3, zero_sub, scaledBump_neg, norm_smul, Complex.norm_real,
                        Real.norm_of_nonneg (scaledBump_nonneg d hε ξ)]
                    · dsimp only; rw [Set.indicator_of_notMem hξ3, norm_zero]
                      have hge : ε ≤ ‖ξ‖ := by
                        have : 3 * ε ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ3
                        linarith
                      rw [scaledBump_eq_zero_of_ge d hε hge, zero_mul]
            have hρ_int : Integrable (scaledBump d ε) volume :=
              (contDiff_scaledBump d ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d hε)
            obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
            have hρ_g2_int : Integrable (fun ξ => scaledBump d ε ξ * g ξ ^ 2) volume := by
              have hrew : (fun ξ => scaledBump d ε ξ * g ξ ^ 2) =
                  (Metric.ball (0 : EuclideanVec d) (4 * ε)).indicator (fun ξ => scaledBump d ε ξ * g ξ ^ 2) := by
                ext ξ; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                · rw [Set.indicator_of_mem hξ]
                · rw [Set.indicator_of_notMem hξ, hg_sq, dite_eq_right hξ, mul_zero]
              rw [hrew, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
              refine (hw_sq.norm.const_mul (max Bρ 0)).mono'
                ((contDiff_scaledBump d ε).continuous.aestronglyMeasurable.mul hw_sq.aestronglyMeasurable)
                (Eventually.of_forall fun ξ => ?_)
              rw [norm_mul, Real.norm_of_nonneg (scaledBump_nonneg d hε ξ)]
              have h1 : scaledBump d ε ξ ≤ max Bρ 0 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hBρ ξ).trans (le_max_left _ _))
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            have hρ_g_int : Integrable (fun ξ => scaledBump d ε ξ * g ξ) volume := by
              refine (hρ_int.add hρ_g2_int).mono'
                ((contDiff_scaledBump d ε).continuous.aestronglyMeasurable.mul
                  (measurable_ballVecPullback_slice M hb hG₀_m w).norm.aestronglyMeasurable)
                (Eventually.of_forall fun ξ => ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (scaledBump_nonneg d hε ξ) (norm_nonneg _))]
              have h1 : g ξ ≤ 1 + g ξ ^ 2 := by nlinarith [sq_nonneg (g ξ - 1)]
              have h2 := mul_le_mul_of_nonneg_left h1 (scaledBump_nonneg d hε ξ)
              rw [Pi.add_apply]; linarith
            have hcs := cauchy_schwarz_weight_sq (scaledBump_nonneg d hε) hρ_int hρ_g_int hρ_g2_int
            rw [integral_scaledBump d hε, one_mul] at hcs
            have hle_R : ‖rawMollifyVec M hne hε G₀ z‖ ^ 2 ≤
                ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), scaledBump d ε ξ * g ξ ^ 2 := by
              have hball_eq : (∫ ξ : EuclideanVec d, scaledBump d ε ξ * g ξ ^ 2) =
                  ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), scaledBump d ε ξ * g ξ ^ 2 := by
                rw [← integral_indicator Metric.isOpen_ball.measurableSet]
                refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
                · dsimp only; rw [Set.indicator_of_mem hξ]
                · dsimp only; rw [Set.indicator_of_notMem hξ, hg_sq, dite_eq_right hξ, mul_zero]
              rw [← hball_eq]
              exact (pow_le_pow_left₀ (norm_nonneg _) hraw_le 2).trans hcs
            have hL_enorm : ‖rawMollifyVec M hne hε G₀ z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖rawMollifyVec M hne hε G₀ z‖ ^ 2) := by
              rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            rw [hL_enorm]
            refine (ENNReal.ofReal_le_ofReal hle_R).trans ?_
            rw [ofReal_integral_eq_lintegral_ofReal hρ_g2_int.integrableOn
              (Eventually.of_forall fun ξ => mul_nonneg (scaledBump_nonneg d hε ξ) (sq_nonneg _))]
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ξ hξ
            rw [dite_eq_left hξ, hg_sq, dite_eq_left hξ, ENNReal.ofReal_mul (scaledBump_nonneg d hε ξ),
              ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
          refine (lintegral_mono_ae hbound_w).trans ?_
          have hjoint := measurable_ballVecPullback_joint_mul M hb hG₀_m
            (ENNReal.continuous_ofReal.comp (contDiff_scaledBump d ε).continuous).measurable
          rw [lintegral_lintegral_swap hjoint.aemeasurable]
          refine le_of_eq (setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_)
          rw [dite_eq_left hξ]
          have hmeas_w := measurable_ballVecPullback_fiber_eNorm_sq M hb hG₀_m hξ
          simp_rw [dite_eq_left hξ]
          rw [lintegral_const_mul _ hmeas_w]; congr 1
          exact (fiberLinteg_eq_ball M (fun z => ‖G₀ z‖ₑ ^ (2 : ℝ)) hb hξ).symm
        · rw [dite_eq_right hx]
          unfold fiberLinteg
          by_cases hreg : x ∉ M.core.Sigma
          · rw [dite_eq_left hreg]
            have hnotD : (⟨x, hreg⟩ : MReg M) ∉ mollD M hne ε := fun hm => hx ⟨hreg, hm⟩
            have h0 : ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
                ‖g_vec (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                  (mem_frameChart_source M ⟨x, hreg⟩) w)‖ₑ ^ (2 : ℝ) = 0 := fun w => by
              dsimp only [g_vec]
              have hnotD' : utProj M (utMk M (frameChart M ⟨x, hreg⟩) (frameChart_mem M ⟨x, hreg⟩) ⟨x, hreg⟩
                  (mem_frameChart_source M ⟨x, hreg⟩) w) ∉ mollD M hne ε := hnotD
              rw [dite_eq_right hnotD']; simp
            simp only [h0, lintegral_zero, le_rfl]
          · rw [dite_eq_right hreg]
      refine (lintegral_mono hpt_x).trans ?_
      have hschur := tonelli_schur_vol M hne hν_chart hε (C_K := 1)
        (fun r => ε ^ (-(d : ℤ)) * stdRadialBumpRad d (r / ε))
        (continuous_const.mul ((continuous_stdRadialBumpRad d).comp (continuous_id.div_const ε)))
        (fun r => mul_nonneg (zpow_nonneg hε.le _) (stdRadialBumpRad_nonneg d _))
        (fun r hr => by
          rw [stdRadialBumpRad_eq_zero_of_ge d (by
            rw [abs_of_nonneg (div_nonneg (le_trans hε.le hr) hε.le), one_le_div hε]; exact hr), mul_zero])
        (by
          have heq : (fun ξ : EuclideanVec d => ε ^ (-(d : ℤ)) * stdRadialBumpRad d (‖ξ‖ / ε)) = scaledBump d ε :=
            funext fun ξ => (scaledBump_eq_rad d hε ξ).symm
          rw [heq]; exact integral_scaledBump d hε)
        U hU_m
      rw [ENNReal.ofReal_one, one_mul] at hschur
      refine le_trans (le_of_eq ?_) hschur
      refine lintegral_congr fun x => ?_
      by_cases hx : ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε
      · rw [dite_eq_left hx, dite_eq_left hx]
        refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
        rw [dite_eq_left hξ, dite_eq_left hξ, scaledBump_eq_rad d hε ξ]
      · rw [dite_eq_right hx, dite_eq_right hx]
    have hlt_top : eLpNorm (rawMollifyVec M hne hε G₀) 2 ν ≤ eLpNorm G₀ 2 ν := by
      rw [hL_eq, hR_eq]; exact ENNReal.rpow_le_rpow hlint_le (by norm_num)
    refine ⟨?_, hlt_top⟩
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    exact lt_of_le_of_lt hlt_top hG₀_lp.eLpNorm_lt_top

/-- Canonical measurable representative `G₀` of `G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν`. -/
noncomputable def lpMeasRepVec (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) : UnitTangent M → EuclideanSpace ℂ (Fin d) :=
  (Lp.aestronglyMeasurable G).mk G

omit [IsProbabilityMeasure ν] in
lemma measurable_lpMeasRepVec (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) : Measurable (lpMeasRepVec M G) :=
  (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable

omit [IsProbabilityMeasure ν] in
lemma lpMeasRepVec_ae_eq (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν] lpMeasRepVec M G :=
  (Lp.aestronglyMeasurable G).ae_eq_mk

omit [IsProbabilityMeasure ν] in
lemma memLp_lpMeasRepVec (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) : MemLp (lpMeasRepVec M G) 2 ν :=
  (Lp.memLp G).ae_eq (lpMeasRepVec_ae_eq M G)

include hne hν_chart in
lemma rawMollifyVec_add_ae {ε : ℝ} (hε : 0 < ε)
    {G₁ G₂ : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (hG₁_m : Measurable G₁) (hG₂_m : Measurable G₂)
    (hG₁_lp : MemLp G₁ 2 ν) (hG₂_lp : MemLp G₂ 2 ν) :
    rawMollifyVec M hne hε (G₁ + G₂) =ᵐ[ν] rawMollifyVec M hne hε G₁ + rawMollifyVec M hne hε G₂ := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  let D_M : Set M.core.Carrier := { x | ∃ hreg : x ∉ M.core.Sigma, (⟨x, hreg⟩ : MReg M) ∈ mollD M hne ε }
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : D_M => Metric.ball x.1 ε) (fun _ => Metric.isOpen_ball)
  by_cases hS_empty : S = ∅
  · filter_upwards with z
    have hnot : utProj M z ∉ mollD M hne ε := fun hm => by
      have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
        Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hm⟩, Metric.mem_ball_self hε⟩
      rw [← hS_cov, hS_empty, Set.biUnion_empty] at h1; exact h1
    simp [rawMollifyVec, hnot]
  · obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hS_empty)
    have hbad_n : ∀ n : ℕ, ∃ N_n : Set (Metric.sphere (0 : EuclideanVec d) 1),
        MeasurableSet N_n ∧ sphereProbMeasure d N_n = 0 ∧
        ∀ w ∉ N_n,
          IntegrableOn (fun ξ => ballVecPullback M (ballAtD M hne hε (seq n).2.2) G₁ (ξ, w))
            (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume ∧
          IntegrableOn (fun ξ => ballVecPullback M (ballAtD M hne hε (seq n).2.2) G₂ (ξ, w))
            (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume := fun n => by
      have hi1 := (ballVecPullback_memLp_and_ae_integrable M hne hν_chart (ballAtD M hne hε (seq n).2.2) hG₁_m hG₁_lp).2.1
      have hi2 := (ballVecPullback_memLp_and_ae_integrable M hne hν_chart (ballAtD M hne hε (seq n).2.2) hG₂_m hG₂_lp).2.1
      obtain ⟨N_n, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hi1.and hi2))
      refine ⟨N_n, hNm, hN0, fun w hw => ?_⟩
      have h12 : IntegrableOn (fun ξ => ballVecPullback M (ballAtD M hne hε (seq n).2.2) G₁ (ξ, w))
            (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume ∧
          IntegrableOn (fun ξ => ballVecPullback M (ballAtD M hne hε (seq n).2.2) G₂ (ξ, w))
            (Metric.ball (0 : EuclideanVec d) (4 * ε)) volume := by by_contra hnot; exact hw (hsub hnot)
      exact ⟨h12.1.mono_set (Metric.ball_subset_ball (by linarith)), h12.2.mono_set (Metric.ball_subset_ball (by linarith))⟩
    choose N_n hNn_m hNn_0 hNn_int using hbad_n
    let badZ : Set (UnitTangent M) := ⋃ n : ℕ,
      { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε)),
          ballTrivInv M (ballAtD M hne hε (seq n).2.2) z hz ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) ×ˢ N_n n }
    have hbadZ_0 : ν badZ = 0 := by
      refine measure_mono_null Set.Subset.rfl (measure_iUnion_null fun n => ?_)
      rw [nu_ballTriv M hν_chart (ballAtD M hne hε (seq n).2.2) _
        (Metric.isOpen_ball.measurableSet.prod (hNn_m n)) (Set.prod_mono Subset.rfl (Set.subset_univ _)),
        Measure.prod_prod, hNn_0 n, mul_zero, mul_zero]
    obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
    filter_upwards [show ∀ᵐ z ∂ν, z ∉ badZ by rw [ae_iff]; simpa using hbadZ_0] with z hz
    by_cases hzD : utProj M z ∈ mollD M hne ε
    · have hmem_cov : (utProj M z).1 ∈ ⋃ n : ℕ, Metric.ball (seq n).1 ε := by
        have h1 : (utProj M z).1 ∈ ⋃ x : D_M, Metric.ball x.1 ε :=
          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, (utProj M z).2, hzD⟩, Metric.mem_ball_self hε⟩
        rw [← hS_cov, hseq, Set.biUnion_range] at h1; exact h1
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem_cov
      set hbₙ := ballAtD M hne hε (seq n).2.2
      have hzB4 : (utProj M z).1 ∈ Metric.ball (seq n).1 (4 * ε) := Metric.ball_subset_ball (by linarith) hn
      set y := (ballTrivInv M hbₙ z hzB4).1; set w := (ballTrivInv M hbₙ z hzB4).2
      have hw_ok : w ∉ N_n n := fun hm => hz (Set.mem_iUnion.mpr ⟨n, hzB4, (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).2, hm⟩)
      obtain ⟨hw1, hw2⟩ := hNn_int n w hw_ok
      have hpb_add : ∀ ξ, ballVecPullback M hbₙ (G₁ + G₂) (ξ, w) =
          ballVecPullback M hbₙ G₁ (ξ, w) + ballVecPullback M hbₙ G₂ (ξ, w) := fun ξ => by
        unfold ballVecPullback; split_ifs <;> [exact map_add _ _ _; exact (add_zero 0).symm]
      have hw12 : IntegrableOn (fun ξ => ballVecPullback M hbₙ (G₁ + G₂) (ξ, w))
          (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume :=
        (hw1.add hw2).congr (Eventually.of_forall fun ξ => (hpb_add ξ).symm)
      have hy2 : y ∈ Metric.ball (0 : EuclideanVec d) (2 * ε) := by
        have h1 := ballIso_dist M hbₙ ⟨(utProj M z).1, hzB4⟩ ⟨(seq n).1, Metric.mem_ball_self (by positivity)⟩
        rw [ballIso_center M hbₙ] at h1
        rw [Metric.mem_ball]; change dist (ballIso M hbₙ ⟨(utProj M z).1, hzB4⟩).1 0 < 2 * ε
        rw [← h1]; exact lt_trans (Metric.mem_ball.mp hn) (by linarith)
      have hy4 := Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2
      have hmk := ballTrivMk_ballTrivInv M hbₙ z hzB4
      have hpt : ballPt M hbₙ y hy4 = utProj M z := by rw [← utProj_ballTrivMk M hbₙ y hy4 w, hmk]
      have hc1 := rawMollifyVec_ballTrivMk M hne hε G₁ hbₙ hy2 (hpt.symm ▸ hzD) w hw1
      have hc2 := rawMollifyVec_ballTrivMk M hne hε G₂ hbₙ hy2 (hpt.symm ▸ hzD) w hw2
      have hc12 := rawMollifyVec_ballTrivMk M hne hε (G₁ + G₂) hbₙ hy2 (hpt.symm ▸ hzD) w hw12
      dsimp only at hc1 hc2 hc12
      have hmk' : ballTrivMk M hbₙ y (Metric.ball_subset_ball (by linarith : 2 * ε ≤ 4 * ε) hy2) w = z := hmk
      rw [hmk'] at hc1 hc2 hc12
      rw [Pi.add_apply, hc12, hc1, hc2, ← map_add]
      congr 1
      have hint_u : ∀ (G' : UnitTangent M → EuclideanSpace ℂ (Fin d)),
          IntegrableOn (fun ξ => ballVecPullback M hbₙ G' (ξ, w)) (Metric.ball (0 : EuclideanVec d) (3 * ε)) volume →
          Integrable (fun ξ => ((scaledBump d ε (y - ξ) : ℝ) : ℂ) • ballVecPullback M hbₙ G' (ξ, w))
            (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) := fun G' hG' =>
        (hG'.norm.const_mul (max Bρ 0)).mono'
          (((Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable).smul hG'.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by
            rw [norm_smul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right ((hBρ (y - ξ)).trans (le_max_left _ _)) (norm_nonneg _))
      rw [← integral_add (hint_u G₁ hw1) (hint_u G₂ hw2)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [hpb_add ξ, smul_add])
    · simp [rawMollifyVec, hzD]

lemma rawMollifyVec_smul (ε : ℝ) (hε : 0 < ε) (α : ℂ)
    (G : UnitTangent M → EuclideanSpace ℂ (Fin d)) (z : UnitTangent M) :
    rawMollifyVec M hne hε (α • G) z = α • rawMollifyVec M hne hε G z := by
  unfold rawMollifyVec
  by_cases hx : utProj M z ∈ mollD M hne ε
  · rw [dite_eq_left hx, dite_eq_left hx]; dsimp only
    set w := (ballTrivInv M (ballAtD M hne hε hx) z (Metric.mem_ball_self (by positivity))).2
    rw [← map_smul]; congr 1
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hpb : ballVecPullback M (ballAtD M hne hε hx) (α • G) (ξ, w) =
        α • ballVecPullback M (ballAtD M hne hε hx) G (ξ, w) := by
      unfold ballVecPullback; split_ifs with hξ
      · exact (orthApplyC _).map_smul α (G (ballTrivMk M (ballAtD M hne hε hx) ξ hξ w))
      · exact (smul_zero α).symm
    dsimp only; rw [hpb, smul_comm]
  · rw [dite_eq_right hx, dite_eq_right hx, smul_zero]

include hne hν_chart in
lemma rawMollifyVec_ae_congr {ε : ℝ} (hε : 0 < ε)
    {G₁ G₂ : UnitTangent M → EuclideanSpace ℂ (Fin d)}
    (hG₁_m : Measurable G₁) (hG₂_m : Measurable G₂)
    (hG₁_lp : MemLp G₁ 2 ν) (hG₂_lp : MemLp G₂ 2 ν) (hae : G₁ =ᵐ[ν] G₂) :
    rawMollifyVec M hne hε G₁ =ᵐ[ν] rawMollifyVec M hne hε G₂ := by
  have hdiff_0 : eLpNorm (G₁ + (-1 : ℂ) • G₂) 2 ν = 0 := by
    rw [eLpNorm_congr_ae (show G₁ + (-1 : ℂ) • G₂ =ᵐ[ν] 0 by filter_upwards [hae] with z hz; simp [hz]), eLpNorm_zero]
  have hmem_d := (memLp_rawMollifyVec M hne hν_chart hε (hG₁_m.add (hG₂_m.const_smul (-1 : ℂ)))
    (hG₁_lp.add (hG₂_lp.const_smul (-1 : ℂ)))).2
  rw [hdiff_0, nonpos_iff_eq_zero] at hmem_d
  have h0_ae : rawMollifyVec M hne hε (G₁ + (-1 : ℂ) • G₂) =ᵐ[ν] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hmem_d
  have hadd := rawMollifyVec_add_ae M hne hν_chart hε hG₁_m (hG₂_m.const_smul (-1 : ℂ)) hG₁_lp (hG₂_lp.const_smul (-1 : ℂ))
  filter_upwards [h0_ae, hadd] with z h0 ha
  rw [Pi.zero_apply] at h0
  rw [ha, Pi.add_apply, rawMollifyVec_smul M hne ε hε (-1 : ℂ) G₂ z, neg_one_smul] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

include hne hν_chart in
/-- **Radial spatial mollifier on vector fields `S_ε : L²(SM°, ν; ℂ^d) →L[ℂ] L²(SM°, ν; ℂ^d)`:**
    bounded linear contraction `‖mollifyVecOp ε G‖ ≤ ‖G‖`. -/
noncomputable def mollifyVecOp (ε : ℝ) (hε : 0 < ε) :
    Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun G =>
        (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).1.toLp
          (rawMollifyVec M hne hε (lpMeasRepVec M G))
      map_add' := fun G₁ G₂ => by
        apply Lp.ext
        have hsum_ae : lpMeasRepVec M (G₁ + G₂) =ᵐ[ν] lpMeasRepVec M G₁ + lpMeasRepVec M G₂ := by
          filter_upwards [lpMeasRepVec_ae_eq M (G₁ + G₂), Lp.coeFn_add G₁ G₂,
            lpMeasRepVec_ae_eq M G₁, lpMeasRepVec_ae_eq M G₂] with z h1 h2 h3 h4
          rw [← h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
        have hc := rawMollifyVec_ae_congr M hne hν_chart hε (measurable_lpMeasRepVec M (G₁ + G₂))
          ((measurable_lpMeasRepVec M G₁).add (measurable_lpMeasRepVec M G₂))
          (memLp_lpMeasRepVec M (G₁ + G₂)) ((memLp_lpMeasRepVec M G₁).add (memLp_lpMeasRepVec M G₂)) hsum_ae
        have ha := rawMollifyVec_add_ae M hne hν_chart hε (measurable_lpMeasRepVec M G₁) (measurable_lpMeasRepVec M G₂)
          (memLp_lpMeasRepVec M G₁) (memLp_lpMeasRepVec M G₂)
        have hm12 := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M (G₁ + G₂)) (memLp_lpMeasRepVec M (G₁ + G₂))).1
        have hm1 := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G₁) (memLp_lpMeasRepVec M G₁)).1
        have hm2 := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G₂) (memLp_lpMeasRepVec M G₂)).1
        filter_upwards [MemLp.coeFn_toLp hm12, MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2,
          Lp.coeFn_add (hm1.toLp _) (hm2.toLp _), hc, ha] with z h1 h2 h3 h4 h5 h6
        rw [h1, h4, Pi.add_apply, h2, h3, h5, h6, Pi.add_apply]
      map_smul' := fun α G => by
        apply Lp.ext
        have hsm_ae : lpMeasRepVec M (α • G) =ᵐ[ν] α • lpMeasRepVec M G := by
          filter_upwards [lpMeasRepVec_ae_eq M (α • G), Lp.coeFn_smul α G, lpMeasRepVec_ae_eq M G] with z h1 h2 h3
          rw [← h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
        have hc := rawMollifyVec_ae_congr M hne hν_chart hε (measurable_lpMeasRepVec M (α • G))
          ((measurable_lpMeasRepVec M G).const_smul α)
          (memLp_lpMeasRepVec M (α • G)) ((memLp_lpMeasRepVec M G).const_smul α) hsm_ae
        have hm_au := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M (α • G)) (memLp_lpMeasRepVec M (α • G))).1
        have hm_u := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).1
        filter_upwards [MemLp.coeFn_toLp hm_au, MemLp.coeFn_toLp hm_u, Lp.coeFn_smul α (hm_u.toLp _), hc] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2, h4, rawMollifyVec_smul] }
    1
    (fun G => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hm_G := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).1
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hm_G)]
      have hle := (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).2
      rw [← eLpNorm_congr_ae (lpMeasRepVec_ae_eq M G)] at hle
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) hle)

include hne hν_chart in
lemma mollifyVecOp_coeFn {ε : ℝ} (hε : 0 < ε) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    (mollifyVecOp M hne hν_chart ε hε G : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
      rawMollifyVec M hne hε (lpMeasRepVec M G) :=
  MemLp.coeFn_toLp (memLp_rawMollifyVec M hne hν_chart hε (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).1

include hne hν_chart in
lemma mollifyVecOp_norm_le {ε : ℝ} (hε : 0 < ε) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    ‖mollifyVecOp M hne hν_chart ε hε G‖ ≤ ‖G‖ := by
  have h1 : ‖mollifyVecOp M hne hν_chart ε hε‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖mollifyVecOp M hne hν_chart ε hε G‖ ≤ ‖mollifyVecOp M hne hν_chart ε hε‖ * ‖G‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖G‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg G)
    _ = ‖G‖ := one_mul _

include hne hν_chart in
/-- Fiberwise a.e. equality criterion: if two `AEStronglyMeasurable` functions agree `σ`-a.e. on
    every fiber `S_x M°` (checked via `ballAtD` on `mollD ε` and `frameChart` off `mollD ε`),
    then they agree `ν`-a.e. on `UnitTangent M`! -/
lemma ae_eq_of_fiber_ae_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ε : ℝ} (hε : 0 < ε) {u v : UnitTangent M → E}
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hD : ∀ (x : MReg M) (hx : x ∈ mollD M hne ε),
      ∀ᵐ w ∂(sphereProbMeasure d),
        u (ballTrivMk M (ballAtD M hne hε hx) 0 (Metric.mem_ball_self (by positivity)) w) =
        v (ballTrivMk M (ballAtD M hne hε hx) 0 (Metric.mem_ball_self (by positivity)) w))
    (hnotD : ∀ (x : MReg M), x ∉ mollD M hne ε →
      ∀ᵐ w ∂(sphereProbMeasure d),
        u (utMk M (frameChart M x) (frameChart_mem M x) x (mem_frameChart_source M x) w) =
        v (utMk M (frameChart M x) (frameChart_mem M x) x (mem_frameChart_source M x) w)) :
    u =ᵐ[ν] v := by
  set u₀ := hu.mk u; set v₀ := hv.mk v
  have hu₀_m : Measurable u₀ := hu.stronglyMeasurable_mk.measurable
  have hv₀_m : Measurable v₀ := hv.stronglyMeasurable_mk.measurable
  obtain ⟨E₀, hE₀_sub, hE₀_m, hE₀_0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hu.ae_eq_mk.and hv.ae_eq_mk))
  have hE₀_fib : ∀ᵐ x ∂M.core.vol, fiberLinteg M (E₀.indicator (fun _ => (1 : ℝ≥0∞))) x = 0 := by
    have h0 : ∫⁻ z, E₀.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν = 0 := by
      rw [lintegral_indicator_const hE₀_m, hE₀_0, mul_zero]
    rw [lintegral_nu_eq_vol_fiber M hne hν_chart _ (measurable_const.indicator hE₀_m)] at h0
    have hinv_ne0 : (M.core.vol Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (vol_univ_lt_top M hne).ne
    have hvol0 : ∫⁻ x, fiberLinteg M (E₀.indicator (fun _ => (1 : ℝ≥0∞))) x ∂M.core.vol = 0 :=
      (mul_eq_zero.mp h0).resolve_left hinv_ne0
    exact (lintegral_eq_zero_iff (measurable_fiberLinteg M _ (measurable_const.indicator hE₀_m))).mp hvol0
  set bad : Set (UnitTangent M) := { z | u₀ z ≠ v₀ z }
  have hbad_m : MeasurableSet bad := (measurableSet_eq_fun hu₀_m hv₀_m).compl
  have hbad_0 : ∫⁻ z, bad.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν = 0 := by
    rw [lintegral_nu_eq_vol_fiber M hne hν_chart _ (measurable_const.indicator hbad_m)]
    have hfib0 : (fun x => fiberLinteg M (bad.indicator (fun _ => (1 : ℝ≥0∞))) x) =ᵐ[M.core.vol] fun _ => 0 := by
      filter_upwards [hE₀_fib] with x hxE
      by_cases hreg : x ∉ M.core.Sigma
      · set p : MReg M := ⟨x, hreg⟩
        by_cases hxD : p ∈ mollD M hne ε
        · set hb := ballAtD M hne hε hxD
          have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
          have hpt0 : (ballPt M hb 0 h0_mem).1 = x := by
            change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          rw [← hpt0] at hxE ⊢
          rw [fiberLinteg_eq_ball M _ hb h0_mem] at hxE ⊢
          have hE_m_w : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              E₀.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb 0 h0_mem w)) := by
            have hm' := ((measurable_ballTrivPullback (E := ℝ≥0∞) M hb (measurable_const (a := (1 : ℝ≥0∞)) |>.indicator hE₀_m)).comp
              (measurable_const (a := (0 : EuclideanVec d)) |>.prodMk measurable_id))
            have heq : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
                E₀.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb 0 h0_mem w)) =
                fun w => if hξ : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                  E₀.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb 0 hξ w) else (0 : ℝ≥0∞) :=
              funext fun w => by rw [dite_eq_left h0_mem]
            rw [heq]; exact hm'
          have hE_ae_w : ∀ᵐ w ∂(sphereProbMeasure d), ballTrivMk M hb 0 h0_mem w ∉ E₀ := by
            filter_upwards [(lintegral_eq_zero_iff hE_m_w).mp hxE] with w hw
            intro hm; rw [Set.indicator_of_mem hm] at hw; exact one_ne_zero hw
          have hae0 : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              bad.indicator (fun _ => (1 : ℝ≥0∞)) (ballTrivMk M hb 0 h0_mem w)) =ᵐ[sphereProbMeasure d] fun _ => 0 := by
            filter_upwards [hE_ae_w, hD p hxD] with w hwE hwuv
            refine Set.indicator_of_notMem (fun (hne' : ballTrivMk M hb 0 h0_mem w ∈ bad) => hne' ?_) _
            have hok : u (ballTrivMk M hb 0 h0_mem w) = u₀ (ballTrivMk M hb 0 h0_mem w) ∧
                v (ballTrivMk M hb 0 h0_mem w) = v₀ (ballTrivMk M hb 0 h0_mem w) := by
              by_contra hn; exact hwE (hE₀_sub hn)
            rw [← hok.1, ← hok.2, hwuv]
          rw [lintegral_congr_ae hae0, lintegral_zero]
        · unfold fiberLinteg at hxE ⊢
          rw [dite_eq_left hreg] at hxE ⊢
          have hE_m_w : Measurable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              E₀.indicator (fun _ => (1 : ℝ≥0∞))
                (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w)) := by
            have hcont : Continuous (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
                utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w) :=
              (continuous_utMk_chart M (frameChart M p) (frameChart_mem M p)).comp
                (continuous_const (y := (⟨p, mem_frameChart_source M p⟩ : { x : MReg M // x.1 ∈ (frameChart M p).source })) |>.prodMk continuous_id)
            exact (measurable_const.indicator hE₀_m).comp hcont.measurable
          have hE_ae_w : ∀ᵐ w ∂(sphereProbMeasure d),
              utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w ∉ E₀ := by
            filter_upwards [(lintegral_eq_zero_iff hE_m_w).mp hxE] with w hw
            intro hm; rw [Set.indicator_of_mem hm] at hw; exact one_ne_zero hw
          have hae0 : (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
              bad.indicator (fun _ => (1 : ℝ≥0∞))
                (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w)) =ᵐ[sphereProbMeasure d]
              fun _ => 0 := by
            filter_upwards [hE_ae_w, hnotD p hxD] with w hwE hwuv
            refine Set.indicator_of_notMem (fun (hne' : utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w ∈ bad) => hne' ?_) _
            have hok : u (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w) =
                u₀ (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w) ∧
                v (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w) =
                v₀ (utMk M (frameChart M p) (frameChart_mem M p) p (mem_frameChart_source M p) w) := by
              by_contra hn; exact hwE (hE₀_sub hn)
            rw [← hok.1, ← hok.2, hwuv]
          rw [lintegral_congr_ae hae0, lintegral_zero]
      · unfold fiberLinteg; rw [dite_eq_right hreg]
    rw [lintegral_congr_ae hfib0, lintegral_zero, mul_zero]
  have hbad_ae : u₀ =ᵐ[ν] v₀ := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_const.indicator hbad_m)).mp hbad_0] with z hz
    by_contra hne'; rw [Set.indicator_of_mem hne'] at hz; exact one_ne_zero hz
  exact (hu.ae_eq_mk.trans hbad_ae).trans hv.ae_eq_mk.symm

include hne hν_chart in
/-- `vecGeodesicX` commutes with radial spatial mollification:
    `vecGeodesicX M (mollifyVecOp ε G) = mollifyOp ε (vecGeodesicX M G)`! -/
theorem vecGeodesicX_mollifyVecOp {ε : ℝ} (hε : 0 < ε) (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    vecGeodesicX M (mollifyVecOp M hne hν_chart ε hε G) =
      mollifyOp M hne hν_chart ε hε (vecGeodesicX M G) := by
  apply Lp.ext
  set G₀ := lpMeasRepVec M G
  let X_G₀ : UnitTangent M → ℂ := fun z => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (G₀ z).ofLp a
  have hXG₀_m : Measurable X_G₀ :=
    Finset.measurable_sum _ fun a _ =>
      (Complex.continuous_ofReal.measurable.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp
          (continuous_subtypeVal.measurable.comp (measurable_frameVel M)))).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.measurable.comp (measurable_lpMeasRepVec M G))
  have hXG₀_ae : lpMeasRep M (vecGeodesicX M G) =ᵐ[ν] X_G₀ := by
    filter_upwards [lpMeasRep_ae_eq M (vecGeodesicX M G), vecGeodesicX_coeFn M G, lpMeasRepVec_ae_eq M G] with z h1 h2 h3
    rw [← h1, h2]; exact Finset.sum_congr rfl fun a _ => by rw [h3]
  have hXG₀_lp : MemLp X_G₀ 2 ν := (memLp_lpMeasRep M (vecGeodesicX M G)).ae_eq hXG₀_ae
  have hcongr_moll := rawMollify_ae_congr M hne hν_chart hε (measurable_lpMeasRep M (vecGeodesicX M G))
    hXG₀_m (memLp_lpMeasRep M (vecGeodesicX M G)) hXG₀_lp hXG₀_ae
  have hL_ae : (vecGeodesicX M (mollifyVecOp M hne hν_chart ε hε G) : UnitTangent M → ℂ) =ᵐ[ν]
      fun z => ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (rawMollifyVec M hne hε G₀ z).ofLp a := by
    filter_upwards [vecGeodesicX_coeFn M (mollifyVecOp M hne hν_chart ε hε G), mollifyVecOp_coeFn M hne hν_chart hε G] with z h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun a _ => by rw [h2]
  have hR_ae : (mollifyOp M hne hν_chart ε hε (vecGeodesicX M G) : UnitTangent M → ℂ) =ᵐ[ν]
      rawMollify M hne hε X_G₀ := (mollifyOp_coeFn M hne hν_chart hε (vecGeodesicX M G)).trans hcongr_moll
  refine (hL_ae.trans ?_).trans hR_ae.symm
  refine ae_eq_of_fiber_ae_eq M hne hν_chart hε
    ((Lp.aestronglyMeasurable _).congr hL_ae) ((Lp.aestronglyMeasurable _).congr hR_ae) ?_ ?_
  · intro x hx
    set hb := ballAtD M hne hε hx
    have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
    have hpt0_val : (ballPt M hb 0 h0_mem).1 = x.1 := by
      change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
    have hpt0 : ballPt M hb 0 h0_mem = x := Subtype.ext hpt0_val
    obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
    filter_upwards [(ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).2.1] with w hw
    set z := ballTrivMk M hb 0 h0_mem w
    have hz_x : utProj M z = x := hpt0
    have hconv_v := rawMollifyVec_ballTrivMk M hne hε G₀ hb (Metric.mem_ball_self (by positivity))
      (by simpa [hpt0] using hx) w (hw.mono_set (Metric.ball_subset_ball (by linarith)))
    have hconv_s := rawMollify_ballTrivMk M hne hε X_G₀ hb (Metric.mem_ball_self (by positivity))
      (by simpa [hpt0] using hx) w
    dsimp only at hconv_v hconv_s
    rw [hconv_v, hconv_s]
    set Q₀ := ballChartRot M hb 0 h0_mem (frameChart M (ballPt M hb 0 h0_mem)) (frameChart_mem M _) (mem_frameChart_source M _)
    have hfv0 : (frameVel M z).1 = orthApply Q₀ w.1 := by
      have h1 := utChartEquiv_ballTrivMk M hb h0_mem (frameChart_mem M (ballPt M hb 0 h0_mem)) (mem_frameChart_source M _) w
      exact congrArg Subtype.val h1
    let wC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun a : Fin d => (w.1 a : ℂ)
    have hfvC : (WithLp.toLp 2 fun a : Fin d => ((frameVel M z).1 a : ℂ)) = orthApplyC Q₀ wC := by
      rw [hfv0, orthApplyC_realVec]
    have hinner_lhs : ∀ V : EuclideanSpace ℂ (Fin d),
        ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (orthApplyC Q₀ V).ofLp a = ⟪wC, V⟫_ℂ := fun V => by
      have h1 : ∑ a : Fin d, ((frameVel M z).1 a : ℂ) * (orthApplyC Q₀ V).ofLp a =
          ⟪orthApplyC Q₀ wC, orthApplyC Q₀ V⟫_ℂ := by
        rw [← hfvC, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]; simp [mul_comm]
      rw [h1, (orthApplyC Q₀).inner_map_map]
    rw [hinner_lhs]
    have hint_B3 : Integrable (fun ξ : EuclideanVec d =>
        ((scaledBump d ε (0 - ξ) : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w))
        (volume.restrict (Metric.ball (0 : EuclideanVec d) (3 * ε))) :=
      ((hw.mono_set (Metric.ball_subset_ball (by linarith))).norm.const_mul (max Bρ 0)).mono'
        (((Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).smul
          (hw.mono_set (Metric.ball_subset_ball (by linarith))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_smul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right ((hBρ (0 - ξ)).trans (le_max_left _ _)) (norm_nonneg _))
    change (innerSL ℂ wC) (∫ ξ in Metric.ball (0 : EuclideanVec d) (3 * ε),
        ((scaledBump d ε (0 - ξ) : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w)) = _
    rw [← (innerSL ℂ wC).integral_comp_comm hint_B3]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ3 => ?_
    have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.ball_subset_ball (by linarith) hξ3
    rw [dite_eq_left hξ4, innerSL_apply_apply, inner_smul_right]
    congr 1
    set zξ := ballTrivMk M hb ξ hξ4 w
    set Qξ := ballChartRot M hb ξ hξ4 (frameChart M (ballPt M hb ξ hξ4)) (frameChart_mem M _) (mem_frameChart_source M _)
    have hfvξ : (frameVel M zξ).1 = orthApply Qξ w.1 := by
      have h1 := utChartEquiv_ballTrivMk M hb hξ4 (frameChart_mem M (ballPt M hb ξ hξ4)) (mem_frameChart_source M _) w
      exact congrArg Subtype.val h1
    unfold ballVecPullback; rw [dite_eq_left hξ4]
    calc ⟪wC, orthApplyC Qξ⁻¹ (G₀ zξ)⟫_ℂ
        = ⟪orthApplyC Qξ wC, orthApplyC Qξ (orthApplyC Qξ⁻¹ (G₀ zξ))⟫_ℂ := ((orthApplyC Qξ).inner_map_map _ _).symm
      _ = ⟪WithLp.toLp 2 fun a : Fin d => ((frameVel M zξ).1 a : ℂ), G₀ zξ⟫_ℂ := by
          rw [orthApplyC_apply_inv, orthApplyC_realVec, ← hfvξ]
      _ = X_G₀ zξ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun a _ => by rw [RCLike.inner_apply]; simp [mul_comm]
  · intro x hx
    filter_upwards with w
    have hnotD : utProj M (utMk M (frameChart M x) (frameChart_mem M x) x (mem_frameChart_source M x) w) ∉ mollD M hne ε := hx
    unfold rawMollifyVec rawMollify; rw [dite_eq_right hnotD, dite_eq_right hnotD]; simp

/-! ### Part 2: `mollifyGradOp ε u = mollifyVecOp ε G` whenever `HasWeakGrad M u G` -/

/-- Finite Euclidean smooth partition of unity on `closedBall (0 : EuclideanVec d) ε` inside a
    global Euclidean ball `hb` of radius `4 * ε`, subordinate to affine chart overlaps! -/
private lemma exists_ball_chart_pou {x₀ : MReg M} {ε : ℝ} (hε : 0 < ε)
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 (4 * ε) (by positivity)) :
    ∃ (N : ℕ) (c : Fin N → FlatChart M.core.Carrier M.core.Sigma d)
      (hc : ∀ i, c i ∈ M.charts)
      (Q : Fin N → OrthGroup (EuclideanVec d)) (b : Fin N → EuclideanVec d)
      (φ : Fin N → EuclideanVec d → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i)) ∧
      (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ Metric.ball (0 : EuclideanVec d) (4 * ε)) ∧
      (∀ i ξ, ξ ∈ tsupport (φ i) →
        ∃ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε))
          (hsrc : (ballPt M hb ξ hξ).1 ∈ (c i).source),
          (c i).toFun (ballPt M hb ξ hξ).1 = orthApply (Q i) ξ + b i ∧
          ballChartRot M hb ξ hξ (c i) (hc i) hsrc = Q i) ∧
      (∀ i, (fun y => orthApply (Q i) y + b i) '' tsupport (φ i) ⊆ (c i).target) ∧
      (∀ ξ, ∑ i : Fin N, φ i ξ = scaledBump d ε ξ) := by
  -- For every `η ∈ closedBall 0 ε`, pick a chart `c`, rotation `Q`, translation `b`, and `δ > 0`
  -- so `ball η (2 * δ) ⊆ ball 0 (4 * ε)` and `c ∘ ballPt hb` is affine on `ball η (2 * δ)`!
  have hpt : ∀ η ∈ Metric.closedBall (0 : EuclideanVec d) ε,
      ∃ (δ : ℝ) (c : FlatChart M.core.Carrier M.core.Sigma d) (_ : c ∈ M.charts)
        (Q : OrthGroup (EuclideanVec d)) (b : EuclideanVec d),
        0 < δ ∧ Metric.ball η (2 * δ) ⊆ Metric.ball (0 : EuclideanVec d) (4 * ε) ∧
        ∀ ξ (hξ : ξ ∈ Metric.ball η (2 * δ)),
          ∃ (hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε))
            (hsrc : (ballPt M hb ξ hξ4).1 ∈ c.source),
            c.toFun (ballPt M hb ξ hξ4).1 = orthApply Q ξ + b ∧
            ballChartRot M hb ξ hξ4 c ‹_› hsrc = Q := by
    intro η hη
    have hη4 : η ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) :=
      Metric.closedBall_subset_ball (by linarith) hη
    set p := ballPt M hb η hη4
    set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
    obtain ⟨δ₀, b, hδ₀, hsub_δ₀, haff⟩ := Classical.choose_spec (ballChart_local_affine M hb hη4 hc hsrc).exists
    set Q := ballChartRot M hb η hη4 c hc hsrc
    refine ⟨δ₀ / 2, c, hc, Q, b, half_pos hδ₀, by simpa [mul_div_cancel₀] using hsub_δ₀, fun ξ hξ => ?_⟩
    have hξ' : ξ ∈ Metric.ball η δ₀ := by simpa [mul_div_cancel₀] using hξ
    refine ⟨hsub_δ₀ hξ', (haff ξ hξ').1, (haff ξ hξ').2, ?_⟩
    refine (ballChart_local_affine M hb (hsub_δ₀ hξ') hc (haff ξ hξ').1).unique
      (Classical.choose_spec (ballChart_local_affine M hb (hsub_δ₀ hξ') hc (haff ξ hξ').1).exists) ?_
    obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ξ hξ'
    exact ⟨δ', b, hδ', hsub'.trans hsub_δ₀, fun z' hz' => haff z' (hsub' hz')⟩
  -- Extract a finite subcover of compact `closedBall 0 ε`!
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanVec d) ε) := isCompact_closedBall 0 ε
  choose r_of c_of hc_of Q_of b_of hr_of hsub_of haff_of using fun (η : Metric.closedBall (0 : EuclideanVec d) ε) => hpt η.1 η.2
  have hcov : Metric.closedBall (0 : EuclideanVec d) ε ⊆
      ⋃ η : Metric.closedBall (0 : EuclideanVec d) ε, Metric.ball η.1 (r_of η) := fun η hη =>
    Set.mem_iUnion.mpr ⟨⟨η, hη⟩, Metric.mem_ball_self (hr_of ⟨η, hη⟩)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun η : Metric.closedBall (0 : EuclideanVec d) ε => Metric.ball η.1 (r_of η))
    (fun _ => Metric.isOpen_ball) hcov
  let N := t.card
  let e : Fin N ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let η : Fin N → EuclideanVec d := fun i => (e i).1.1
  let δ : Fin N → ℝ := fun i => r_of (e i).1
  let c : Fin N → FlatChart M.core.Carrier M.core.Sigma d := fun i => c_of (e i).1
  let hc : ∀ i, c i ∈ M.charts := fun i => hc_of (e i).1
  let Q : Fin N → OrthGroup (EuclideanVec d) := fun i => Q_of (e i).1
  let b : Fin N → EuclideanVec d := fun i => b_of (e i).1
  have hspec : ∀ i, 0 < δ i ∧ Metric.ball (η i) (2 * δ i) ⊆ Metric.ball (0 : EuclideanVec d) (4 * ε) ∧
      ∀ ξ (hξ : ξ ∈ Metric.ball (η i) (2 * δ i)),
        ∃ (hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε))
          (hsrc : (ballPt M hb ξ hξ4).1 ∈ (c i).source),
          (c i).toFun (ballPt M hb ξ hξ4).1 = orthApply (Q i) ξ + b i ∧
          ballChartRot M hb ξ hξ4 (c i) (hc i) hsrc = Q i := fun i =>
    ⟨hr_of (e i).1, hsub_of (e i).1, haff_of (e i).1⟩
  -- Build smooth bumps `ψ i` with `rIn = δ i`, `rOut = 3/2 * δ i`, and normalize on `closedBall 0 ε`!
  let ψ : ∀ i : Fin N, ContDiffBump (η i) := fun i =>
    { rIn := δ i
      rOut := (3 / 2 : ℝ) * δ i
      rIn_pos := (hspec i).1
      rIn_lt_rOut := by linarith [(hspec i).1] }
  let S : EuclideanVec d → ℝ := fun ξ => ∑ i : Fin N, ψ i ξ
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
    ContDiff.sum fun i _ => (ψ i).contDiff
  have hS_ge_one : ∀ ξ ∈ Metric.closedBall (0 : EuclideanVec d) ε, 1 ≤ S ξ := by
    intro ξ hξ
    obtain ⟨η', hη't, hξ_b⟩ := Set.mem_iUnion₂.mp (ht hξ)
    let i := e.symm ⟨η', hη't⟩
    have hi_eq : (e i).1 = η' := by simp [i]
    have hξ_bi : ξ ∈ Metric.ball (η i) (δ i) := by simpa [η, δ, hi_eq] using hξ_b
    have hψi : ψ i ξ = 1 := (ψ i).one_of_mem_closedBall (Metric.ball_subset_closedBall hξ_bi)
    calc (1 : ℝ) = ψ i ξ := hψi.symm
      _ ≤ ∑ j : Fin N, ψ j ξ :=
          Finset.single_le_sum (fun j _ => (ψ j).nonneg) (Finset.mem_univ i)
  let φ : Fin N → EuclideanVec d → ℝ := fun i ξ =>
    if 0 < S ξ then (ψ i ξ / S ξ) * scaledBump d ε ξ else 0
  have hφ_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) := fun i => by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hSpos : 0 < S ξ
    · have hopen : IsOpen { z : EuclideanVec d | 0 < S z } := isOpen_lt continuous_const hS_cd.continuous
      have hcd_loc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (ψ i z / S z) * scaledBump d ε z) ξ :=
        (((ψ i).contDiff.contDiffAt).div hS_cd.contDiffAt hSpos.ne').mul (contDiff_scaledBump d ε).contDiffAt
      exact hcd_loc.congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds hSpos] with z hz; dsimp only [φ]; rw [if_pos hz])
    · have hnot_cb : ξ ∉ Metric.closedBall (0 : EuclideanVec d) ε := fun hm =>
        hSpos (lt_of_lt_of_le one_pos (hS_ge_one ξ hm))
      exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot_cb] with z hz
        have hge : ε ≤ ‖z‖ := by
          have : ε < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          exact this.le
        dsimp only [φ]; rw [scaledBump_eq_zero_of_ge d hε hge, mul_zero]; split_ifs <;> rfl)
  have hφ_tsupp_sub : ∀ i, tsupport (φ i) ⊆ Metric.closedBall (η i) ((3 / 2 : ℝ) * δ i) := fun i =>
    closure_minimal (fun ξ hξ => by
      rw [Function.mem_support] at hξ
      by_contra hnot
      have h0 : ψ i ξ = 0 := (ψ i).zero_of_le_dist (by
        have : (3 / 2 : ℝ) * δ i < dist ξ (η i) := by simpa [Metric.mem_closedBall] using hnot
        exact this.le)
      exact hξ (by
        dsimp only [φ]; rw [h0, zero_div, zero_mul]; split_ifs <;> rfl)) Metric.isClosed_closedBall
  have hφ_supp : ∀ i, HasCompactSupport (φ i) := fun i =>
    (isCompact_closedBall (η i) ((3 / 2 : ℝ) * δ i)).of_isClosed_subset isClosed_closure (hφ_tsupp_sub i)
  have hφ_in_2δ : ∀ i, tsupport (φ i) ⊆ Metric.ball (η i) (2 * δ i) := fun i =>
    (hφ_tsupp_sub i).trans (Metric.closedBall_subset_ball (by linarith [(hspec i).1]))
  have hφ_sum : ∀ ξ, ∑ i : Fin N, φ i ξ = scaledBump d ε ξ := fun ξ => by
    by_cases hSpos : 0 < S ξ
    · have hterm : ∀ i, φ i ξ = (ψ i ξ / S ξ) * scaledBump d ε ξ := fun i => if_pos hSpos
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, show ∑ i : Fin N, ψ i ξ = S ξ from rfl,
        div_self hSpos.ne', one_mul]
    · have hnot_cb : ξ ∉ Metric.closedBall (0 : EuclideanVec d) ε := fun hm =>
        hSpos (lt_of_lt_of_le one_pos (hS_ge_one ξ hm))
      have hge : ε ≤ ‖ξ‖ := by
        have : ε < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot_cb
        exact this.le
      rw [scaledBump_eq_zero_of_ge d hε hge]
      refine Finset.sum_eq_zero fun i _ => by dsimp only [φ]; rw [if_neg hSpos]
  refine ⟨N, c, hc, Q, b, φ, hφ_cd, hφ_supp, fun i => (hφ_in_2δ i).trans (hspec i).2.1,
    fun i ξ hξ => (hspec i).2.2 ξ (hφ_in_2δ i hξ), ?_, hφ_sum⟩
  intro i
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨hξ4, hsrc, heq, _⟩ := (hspec i).2.2 ξ (hφ_in_2δ i hξ)
  dsimp only; rw [← heq]; exact (c i).mapsTo hsrc

/-- Helper: measurability of `p ↦ (K p.2) * (if p.2 ∈ ball 0 R then u₀ (ballTrivMk hb p.2 p.1) else 0)`
    (with opaque `hb` to prevent `isDefEq` unfolding). -/
lemma measurable_ballTrivPullback_mul_swap {x₀ : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR)
    {u₀ : UnitTangent M → ℂ} (hu₀ : Measurable u₀)
    {K : EuclideanVec d → ℂ} (hK : Measurable K) :
    Measurable (Function.uncurry fun (w : Metric.sphere (0 : EuclideanVec d) 1) (ξ : EuclideanVec d) =>
      if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
        K ξ * u₀ (ballTrivMk M hb ξ hξ w)
      else 0) := by
  have hmul : Measurable (fun p : Metric.sphere (0 : EuclideanVec d) 1 × EuclideanVec d =>
      (K ∘ Prod.snd) p *
        (if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb p.2 hξ p.1) else 0)) :=
    (hK.comp measurable_snd).mul (measurable_ballTrivPullback_swap M hb hu₀)
  have heq : (Function.uncurry fun (w : Metric.sphere (0 : EuclideanVec d) 1) (ξ : EuclideanVec d) =>
      if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R then
        K ξ * u₀ (ballTrivMk M hb ξ hξ w)
      else 0) =
      fun p => (K ∘ Prod.snd) p *
        (if hξ : p.2 ∈ Metric.ball (0 : EuclideanVec d) R then u₀ (ballTrivMk M hb p.2 hξ p.1) else 0) := by
    funext ⟨w, ξ⟩; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) R
    · simp only [Function.uncurry, dite_eq_left hξ]; rfl
    · simp only [Function.uncurry, dite_eq_right hξ, mul_zero]
  rw [heq]; exact hmul

include hne hν_chart in
/-- Fiberwise coordinate identity on any global Euclidean ball `hb` of radius `4 * ε` (with opaque `hb`!):
    if `HasWeakGrad M u G`, then for every coordinate `a : Fin d` and `σ`-a.e. `w`,
    `- ∫ ξ, (∂_a ρ_ε)(ξ) * u₀ (ballTrivMk hb ξ w) = ∫ ξ, ρ_ε(ξ) * (ballVecPullback hb G₀ (ξ, w)).ofLp a`. -/
private lemma hasWeakGrad_ball_coord_ae_eq {ε : ℝ} (hε : 0 < ε)
    {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G)
    {x : MReg M} (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 (4 * ε) (by positivity))
    (a : Fin d) :
    (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
      - ∫ ξ : EuclideanVec d,
          if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * lpMeasRep M u (ballTrivMk M hb ξ hξ w)
          else 0) =ᵐ[sphereProbMeasure d]
    (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
      ∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) * (ballVecPullback M hb (lpMeasRepVec M G) (ξ, w)).ofLp a) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  set u₀ := lpMeasRep M u; set G₀ := lpMeasRepVec M G
  obtain ⟨N, c, hc, Q, b, φ, hφ_cd, hφ_supp, hφ_sub4, hφ_aff, hφ_targ, hφ_sum⟩ :=
    exists_ball_chart_pou M hε hb
  let L_fn : Fin d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun a w =>
    - ∫ ξ : EuclideanVec d,
        if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
          ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w)
        else 0
  let R_fn : Fin d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun a w =>
    ∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) * (ballVecPullback M hb G₀ (ξ, w)).ofLp a
  have hpiece_ibp : ∀ (i : Fin N) (a : Fin d) (g : Metric.sphere (0 : EuclideanVec d) 1 → ℂ),
        MemLp g 2 (sphereProbMeasure d) →
        - ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) *
              ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) * conj (g q.2)
            ∂((volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)) =
      ∫ q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1,
          (ballVecPullback M hb G₀ q).ofLp a * ((φ i q.1 : ℝ) : ℂ) * conj (g q.2)
          ∂((volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)) := by
    intro i a g hg
    set μB := (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)
    set μc := (volume.restrict (c i).target).prod (sphereProbMeasure d)
    let Φ : EuclideanVec d → ℂ := fun y => ((φ i (orthApply (Q i)⁻¹ (y - b i)) : ℝ) : ℂ)
    have haff_inv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanVec d => orthApply (Q i)⁻¹ (y - b i)) :=
      (orthToLinearIsometryEquiv (Q i)⁻¹).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      Complex.ofRealCLM.contDiff.comp ((hφ_cd i).comp haff_inv_cd)
    have hΦ_supp_sub : tsupport Φ ⊆ (fun ξ => orthApply (Q i) ξ + b i) '' tsupport (φ i) := by
      have hcomp_closed : IsClosed ((fun ξ => orthApply (Q i) ξ + b i) '' tsupport (φ i)) :=
        (((hφ_supp i).isCompact.image ((orthToLinearIsometryEquiv (Q i)).continuous.add continuous_const)).isClosed)
      refine closure_minimal (fun y hy => ?_) hcomp_closed
      rw [Function.mem_support] at hy
      refine ⟨orthApply (Q i)⁻¹ (y - b i), subset_closure ?_, ?_⟩
      · rw [Function.mem_support]; intro h0; apply hy; dsimp only [Φ]; rw [h0, Complex.ofReal_zero]
      · change orthApply (Q i) (orthApply (Q i)⁻¹ (y - b i)) + b i = y
        have hcan : orthApply (Q i) (orthApply (Q i)⁻¹ (y - b i)) = y - b i := by
          change ((Q i).1 * (Q i)⁻¹.1).val (y - b i) = y - b i; simp
        rw [hcan, sub_add_cancel]
    have hΦ_supp : HasCompactSupport Φ :=
      (((hφ_supp i).isCompact.image ((orthToLinearIsometryEquiv (Q i)).continuous.add continuous_const)).of_isClosed_subset
        isClosed_closure hΦ_supp_sub)
    have hΦ_targ : tsupport Φ ⊆ (c i).target := hΦ_supp_sub.trans (hφ_targ i)
    let g_c : Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun v => g (orthSphereMap (Q i)⁻¹ v)
    have hmpQ : MeasurePreserving (orthSphereMap (Q i)) (sphereProbMeasure d) (sphereProbMeasure d) :=
      haar_measurePreserving_orthSphereMap (Q i)
    have hmpQi : MeasurePreserving (orthSphereMap (Q i)⁻¹) (sphereProbMeasure d) (sphereProbMeasure d) :=
      haar_measurePreserving_orthSphereMap (Q i)⁻¹
    have hgc_mem : MemLp g_c 2 (sphereProbMeasure d) :=
      hg.comp_measurePreserving hmpQi
    -- Sum `HasWeakGrad M u G` over `k : Fin d` weighted by `orthApply (Q i) (eVec d a) k`!
    have hwk_k : ∀ k : Fin d,
        - (((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            ∫ q, chartPullbackFn M (c i) (hc i) u q * fderiv ℝ Φ q.1 (eVec d k) * conj (g_c q.2) ∂μc) =
          ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            ∫ q, (vecChartPullback M (c i) (hc i) G q).ofLp k * Φ q.1 * conj (g_c q.2) ∂μc := fun k => by
      have hk := h (c i) (hc i) Φ hΦ_cd hΦ_supp hΦ_targ g_c hgc_mem k
      rw [← mul_neg, hk]
    have hsum_wk := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl fun k _ => hwk_k k
    rw [Finset.sum_neg_distrib] at hsum_wk
    -- Push the finite sums inside the integrals on `μc`!
    have hint_L_k : ∀ k : Fin d,
        Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            (chartPullbackFn M (c i) (hc i) u q * fderiv ℝ Φ q.1 (eVec d k) * conj (g_c q.2))) μc := fun k =>
      (integrable_mul_compact_mul_conj M (chartPullbackFn_memLp M hne hν_chart (c i) (hc i) u)
        ((ContinuousLinearMap.apply ℝ ℂ (eVec d k)).continuous.comp
          ((hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero))
        ((hΦ_supp.fderiv ℝ).comp_left (g := fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d k)) rfl)
        hgc_mem).const_mul _
    have hint_R_k : ∀ k : Fin d,
        Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            ((vecChartPullback M (c i) (hc i) G q).ofLp k * Φ q.1 * conj (g_c q.2))) μc := fun k =>
      (integrable_mul_compact_mul_conj M
        ((vecChartPullback_memLp M hne hν_chart (c i) (hc i) G).of_le
          ((EuclideanSpace.proj (𝕜 := ℂ) k).continuous.comp_aestronglyMeasurable
            (vecChartPullback_memLp M hne hν_chart (c i) (hc i) G).aestronglyMeasurable)
          (Eventually.of_forall fun q => PiLp.norm_apply_le _ k))
        hΦ_cd.continuous hΦ_supp hgc_mem).const_mul _
    simp_rw [← integral_const_mul] at hsum_wk
    rw [← integral_sum_finset _ _ (fun k _ => hint_L_k k), ← integral_sum_finset _ _ (fun k _ => hint_R_k k)] at hsum_wk
    -- Change variables on `μc` to `μB` via the `SO(d)`-affine measure-preserving map `T(ξ, w) = (Q i ξ + b i, Q i w)`!
    let T : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
      fun q => (orthApply (Q i) q.1 + b i, orthSphereMap (Q i) q.2)
    let T_inv : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
      fun q => (orthApply (Q i)⁻¹ (q.1 - b i), orthSphereMap (Q i)⁻¹ q.2)
    let eT : (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) ≃ₜ (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) :=
      { toFun := T
        invFun := T_inv
        left_inv := fun ⟨ξ, w⟩ => Prod.ext (by
          change orthApply (Q i)⁻¹ (orthApply (Q i) ξ + b i - b i) = ξ
          rw [add_sub_cancel_right]; change ((Q i)⁻¹.1 * (Q i).1).val ξ = ξ; simp)
          (Subtype.ext (by change ((Q i)⁻¹.1 * (Q i).1).val w.1 = w.1; simp))
        right_inv := fun ⟨y, v⟩ => Prod.ext (by
          change orthApply (Q i) (orthApply (Q i)⁻¹ (y - b i)) + b i = y
          have h1 : orthApply (Q i) (orthApply (Q i)⁻¹ (y - b i)) = y - b i := by
            change ((Q i).1 * (Q i)⁻¹.1).val (y - b i) = y - b i; simp
          rw [h1, sub_add_cancel])
          (Subtype.ext (by change ((Q i).1 * (Q i)⁻¹.1).val v.1 = v.1; simp))
        continuous_toFun := (((orthToLinearIsometryEquiv (Q i)).continuous.comp continuous_fst).add continuous_const).prodMk
          ((haar_continuous_orthSphereMap (Q i)).comp continuous_snd)
        continuous_invFun := (((orthToLinearIsometryEquiv (Q i)⁻¹).continuous.comp (continuous_fst.sub continuous_const))).prodMk
          ((haar_continuous_orthSphereMap (Q i)⁻¹).comp continuous_snd) }
    have hmpT : MeasurePreserving eT (volume.prod (sphereProbMeasure d)) (volume.prod (sphereProbMeasure d)) := by
      have hmp1 : MeasurePreserving (fun ξ : EuclideanVec d => orthApply (Q i) ξ + b i) volume volume :=
        (measurePreserving_add_right volume (b i)).comp (orthToLinearIsometryEquiv (Q i)).measurePreserving
      exact hmp1.prod hmpQ
    -- Lift both integrals from `μc` to `volume × σ` (since `tsupport Φ ⊆ c.target`), pull back by `eT`,
    -- and restrict to `μB` (since `tsupport (φ i) ⊆ ball 0 (4 * ε)`)!
    have hL_change : ∫ q, ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
          (chartPullbackFn M (c i) (hc i) u q * fderiv ℝ Φ q.1 (eVec d k) * conj (g_c q.2)) ∂μc =
        ∫ q, (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) *
          ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) * conj (g q.2) ∂μB := by
      have hu_pb_ae := chartPullbackFn_ae_eq M hne hν_chart (c i) (hc i) (lpMeasRep_ae_eq M u)
      have hstep_ae : ∫ q, ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            (chartPullbackFn M (c i) (hc i) u q * fderiv ℝ Φ q.1 (eVec d k) * conj (g_c q.2)) ∂μc =
          ∫ q, ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            (chartPullbackFn M (c i) (hc i) u₀ q * fderiv ℝ Φ q.1 (eVec d k) * conj (g_c q.2)) ∂μc :=
        integral_congr_ae (by
          filter_upwards [hu_pb_ae] with q hq
          exact Finset.sum_congr rfl fun k _ => by rw [hq])
      rw [hstep_ae]
      have hrestrict_c : μc =
          (volume.prod (sphereProbMeasure d)).restrict ((c i).target ×ˢ Set.univ) := by
        dsimp only [μc]; rw [Measure.restrict_prod_eq_prod_univ]
      have hrestrict_B : μB =
          (volume.prod (sphereProbMeasure d)).restrict (Metric.ball (0 : EuclideanVec d) (4 * ε) ×ˢ Set.univ) := by
        dsimp only [μB]; rw [Measure.restrict_prod_eq_prod_univ]
      rw [hrestrict_c, ← integral_indicator ((c i).isOpen_target.measurableSet.prod MeasurableSet.univ),
        ← hmpT.integral_comp eT.measurableEmbedding,
        hrestrict_B, ← integral_indicator (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      by_cases hq_ts : q.1 ∈ tsupport (φ i)
      · have hq4 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := hφ_sub4 i hq_ts
        obtain ⟨_, hsrc, heq_c, hrot_c⟩ := hφ_aff i q.1 hq_ts
        have hT_targ : (eT q).1 ∈ (c i).target := by
          change orthApply (Q i) q.1 + b i ∈ (c i).target; rw [← heq_c]; exact (c i).mapsTo hsrc
        rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hT_targ, Set.mem_univ _⟩),
          Set.indicator_of_mem (Set.mem_prod.mpr ⟨hq4, Set.mem_univ _⟩), dite_eq_left hq4]
        -- Compute `∑ k, (Q i e_a)_k * fderiv Φ (Q i ξ + b i) e_k = fderiv (φ i) ξ e_a`!
        have hfd_chain : ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
              fderiv ℝ Φ (eT q).1 (eVec d k) = ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) := by
          have hlin : ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) * fderiv ℝ Φ (eT q).1 (eVec d k) =
              fderiv ℝ Φ (eT q).1 (orthApply (Q i) (eVec d a)) := by
            conv_rhs => rw [← sum_coord_smul_eVec (orthApply (Q i) (eVec d a))]
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Complex.real_smul]
          rw [hlin]
          have hcomp_eq : (fun ξ => Φ (orthApply (Q i) ξ + b i)) = fun ξ => ((φ i ξ : ℝ) : ℂ) := funext fun ξ => by
            simp only [Φ, add_sub_cancel_right]
            have hcan : orthApply (Q i)⁻¹ (orthApply (Q i) ξ) = ξ := by
              change ((Q i)⁻¹.1 * (Q i).1).val ξ = ξ; simp
            rw [hcan]
          have hd1 : HasFDerivAt (fun ξ => orthApply (Q i) ξ + b i) (Q i).1.val q.1 :=
            ((Q i).1.val.hasFDerivAt).add_const (b i)
          have hd2 : HasFDerivAt Φ (fderiv ℝ Φ (eT q).1) (orthApply (Q i) q.1 + b i) :=
            (hΦ_cd.differentiable (by simp) _).hasFDerivAt
          have hd3 : HasFDerivAt (fun ξ => ((φ i ξ : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (φ i) q.1)) q.1 :=
            Complex.ofRealCLM.hasFDerivAt.comp q.1 (((hφ_cd i).differentiable (by simp) _).hasFDerivAt)
          have hfd_eq := (hd2.comp q.1 hd1).unique (hcomp_eq ▸ hd3)
          exact congrArg (fun L : EuclideanVec d →L[ℝ] ℂ => L (eVec d a)) hfd_eq
        -- Match `chartPullbackFn (c i) u₀ (eT q) = u₀ (ballTrivMk hb q.1 q.2)` and `g_c (Q i w) = g w`!
        have hut_eq : utChartInv M (c i) (hc i) (eT q).1 hT_targ (eT q).2 = ballTrivMk M hb q.1 hq4 q.2 := by
          rw [ballTrivMk_eq_utMk M hb hq4 (hc i) hsrc, hrot_c]
          unfold utChartInv
          apply Quotient.sound
          refine ⟨Subtype.ext ?_, by rw [chartRot_self M (hc i) ((c i).invMapsTo hT_targ)]; exact Subtype.ext rfl⟩
          change (c i).invFun (orthApply (Q i) q.1 + b i) = (ballPt M hb q.1 hq4).1
          rw [← heq_c, (c i).left_inv _ hsrc]
        have hgc_eq : g_c (eT q).2 = g q.2 := by
          dsimp only [g_c, eT, T]; congr 1; apply Subtype.ext
          change ((Q i)⁻¹.1 * (Q i).1).val q.2.1 = q.2.1; simp
        have hpb_u : chartPullbackFn M (c i) (hc i) u₀ (eT q) = u₀ (ballTrivMk M hb q.1 hq4 q.2) := by
          simp only [chartPullbackFn, hT_targ, ↓reduceDIte, hut_eq]
        rw [hpb_u, hgc_eq]
        calc ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
              (u₀ (ballTrivMk M hb q.1 hq4 q.2) * fderiv ℝ Φ (eT q).1 (eVec d k) * conj (g q.2))
            = u₀ (ballTrivMk M hb q.1 hq4 q.2) *
              (∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) * fderiv ℝ Φ (eT q).1 (eVec d k)) *
              conj (g q.2) := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [hfd_chain]
      · -- `q.1 ∉ tsupport (φ i)`: both `fderiv Φ (eT q).1` and `fderiv (φ i) q.1` vanish!
        have hfd_φ0 : fderiv ℝ (φ i) q.1 = 0 := by
          have hev0 : φ i =ᶠ[𝓝 q.1] fun _ => 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq_ts] with z hz
            by_contra hne0; exact hz (subset_closure hne0)
          rw [hev0.fderiv_eq]; simp
        have hfd_Φ0 : fderiv ℝ Φ (eT q).1 = 0 := by
          have hnot_tsΦ : (eT q).1 ∉ tsupport Φ := fun hm => by
            obtain ⟨ξ', hξ', heq⟩ := hΦ_supp_sub hm
            have : ξ' = q.1 := by
              have hTq1 : (eT q).1 = orthApply (Q i) q.1 + b i := rfl
              rw [hTq1] at heq
              have h1 := add_right_cancel heq
              exact (orthToLinearIsometryEquiv (Q i)).injective h1
            exact hq_ts (this ▸ hξ')
          have hev0 : Φ =ᶠ[𝓝 (eT q).1] fun _ => 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot_tsΦ] with z hz
            by_contra hne0; exact hz (subset_closure hne0)
          rw [hev0.fderiv_eq]; simp
        simp only [Set.indicator]; split_ifs <;> simp [hfd_φ0, hfd_Φ0]
    have hR_change : ∫ q, ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
          ((vecChartPullback M (c i) (hc i) G q).ofLp k * Φ q.1 * conj (g_c q.2)) ∂μc =
        ∫ q, (ballVecPullback M hb G₀ q).ofLp a * ((φ i q.1 : ℝ) : ℂ) * conj (g q.2) ∂μB := by
      have hG_pb_ae := vecChartPullback_ae_eq M hne hν_chart (c i) (hc i) (lpMeasRepVec_ae_eq M G)
      have hstep_ae : ∫ q, ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            ((vecChartPullback M (c i) (hc i) G q).ofLp k * Φ q.1 * conj (g_c q.2)) ∂μc =
          ∫ q, ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
            ((vecChartPullback M (c i) (hc i) G₀ q).ofLp k * Φ q.1 * conj (g_c q.2)) ∂μc :=
        integral_congr_ae (by
          filter_upwards [hG_pb_ae] with q hq
          exact Finset.sum_congr rfl fun k _ => by rw [hq])
      rw [hstep_ae]
      have hrestrict_c : μc =
          (volume.prod (sphereProbMeasure d)).restrict ((c i).target ×ˢ Set.univ) := by
        dsimp only [μc]; rw [Measure.restrict_prod_eq_prod_univ]
      have hrestrict_B : μB =
          (volume.prod (sphereProbMeasure d)).restrict (Metric.ball (0 : EuclideanVec d) (4 * ε) ×ˢ Set.univ) := by
        dsimp only [μB]; rw [Measure.restrict_prod_eq_prod_univ]
      rw [hrestrict_c, ← integral_indicator ((c i).isOpen_target.measurableSet.prod MeasurableSet.univ),
        ← hmpT.integral_comp eT.measurableEmbedding,
        hrestrict_B, ← integral_indicator (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      by_cases hq_ts : q.1 ∈ tsupport (φ i)
      · have hq4 : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := hφ_sub4 i hq_ts
        obtain ⟨_, hsrc, heq_c, hrot_c⟩ := hφ_aff i q.1 hq_ts
        have hT_targ : (eT q).1 ∈ (c i).target := by
          change orthApply (Q i) q.1 + b i ∈ (c i).target; rw [← heq_c]; exact (c i).mapsTo hsrc
        rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hT_targ, Set.mem_univ _⟩),
          Set.indicator_of_mem (Set.mem_prod.mpr ⟨hq4, Set.mem_univ _⟩)]
        have hut_eq : utChartInv M (c i) (hc i) (eT q).1 hT_targ (eT q).2 = ballTrivMk M hb q.1 hq4 q.2 := by
          rw [ballTrivMk_eq_utMk M hb hq4 (hc i) hsrc, hrot_c]
          unfold utChartInv; apply Quotient.sound
          refine ⟨Subtype.ext ?_, by rw [chartRot_self M (hc i) ((c i).invMapsTo hT_targ)]; exact Subtype.ext rfl⟩
          change (c i).invFun (orthApply (Q i) q.1 + b i) = (ballPt M hb q.1 hq4).1
          rw [← heq_c, (c i).left_inv _ hsrc]
        have hΦ_eq : Φ (eT q).1 = ((φ i q.1 : ℝ) : ℂ) := by
          have hTq1 : (eT q).1 = orthApply (Q i) q.1 + b i := rfl
          rw [hTq1]; dsimp only [Φ]; rw [add_sub_cancel_right]
          have hcan : orthApply (Q i)⁻¹ (orthApply (Q i) q.1) = q.1 := by
            change ((Q i)⁻¹.1 * (Q i).1).val q.1 = q.1; simp
          rw [hcan]
        have hgc_eq : g_c (eT q).2 = g q.2 := by
          dsimp only [g_c, eT, T]; congr 1; apply Subtype.ext
          change ((Q i)⁻¹.1 * (Q i).1).val q.2.1 = q.2.1; simp
        -- Match `∑ k, (Q i e_a)_k * (vecChartPullback (c i) G₀ (eT q))_k = (ballVecPullback hb G₀ q)_a`!
        have hcoord_eq : ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
              (vecChartPullback M (c i) (hc i) G₀ (eT q)).ofLp k =
            (ballVecPullback M hb G₀ q).ofLp a := by
          set z := ballTrivMk M hb q.1 hq4 q.2
          set p := ballPt M hb q.1 hq4
          have hrot_tr : frameToChartRot M (c i) z = Q i * (ballChartRot M hb q.1 hq4 (frameChart M p) (frameChart_mem M p) (mem_frameChart_source M p))⁻¹ := by
            have h1 := ballChartRot_transition M hb hq4 (frameChart_mem M p) (hc i) (mem_frameChart_source M p) hsrc
            rw [hrot_c] at h1
            have h2 : frameToChartRot M (c i) z = chartRot M (frameChart M p) (c i) p.1 := rfl
            rw [h2, h1, mul_assoc, mul_inv_cancel, mul_one]
          have hvec_eq : vecChartPullback M (c i) (hc i) G₀ (eT q) = orthApplyC (Q i) (ballVecPullback M hb G₀ q) := by
            unfold vecChartPullback ballVecPullback; dsimp only
            rw [dite_eq_left hT_targ, dite_eq_left hq4, hut_eq, hrot_tr, orthApplyC_mul]
          rw [hvec_eq]
          have h1 : ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) * (orthApplyC (Q i) (ballVecPullback M hb G₀ q)).ofLp k =
              ⟪orthApplyC (Q i) (WithLp.toLp 2 fun b => ((eVec d a b : ℝ) : ℂ)), orthApplyC (Q i) (ballVecPullback M hb G₀ q)⟫_ℂ := by
            rw [orthApplyC_realVec, PiLp.inner_apply]
            refine Finset.sum_congr rfl fun k _ => by rw [RCLike.inner_apply]; simp [mul_comm]
          rw [h1, (orthApplyC (Q i)).inner_map_map, PiLp.inner_apply]
          rw [Finset.sum_eq_single a]
          · rw [RCLike.inner_apply]; simp [eVec]
          · intro b _ hba; rw [RCLike.inner_apply]; simp [eVec, hba]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [hΦ_eq, hgc_eq]
        calc ∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
              ((vecChartPullback M (c i) (hc i) G₀ (eT q)).ofLp k * ((φ i q.1 : ℝ) : ℂ) * conj (g q.2))
            = (∑ k : Fin d, ((orthApply (Q i) (eVec d a) k : ℝ) : ℂ) *
                (vecChartPullback M (c i) (hc i) G₀ (eT q)).ofLp k) *
              ((φ i q.1 : ℝ) : ℂ) * conj (g q.2) := by
              rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [hcoord_eq]
      · have hφ0 : φ i q.1 = 0 := by by_contra hne0; exact hq_ts (subset_closure hne0)
        have hΦ0 : Φ (eT q).1 = 0 := by
          have hTq1 : (eT q).1 = orthApply (Q i) q.1 + b i := rfl
          rw [hTq1]; dsimp only [Φ]; rw [add_sub_cancel_right]
          have hcan : orthApply (Q i)⁻¹ (orthApply (Q i) q.1) = q.1 := by
            change ((Q i)⁻¹.1 * (Q i).1).val q.1 = q.1; simp
          rw [hcan, hφ0, Complex.ofReal_zero]
        simp only [Set.indicator]; split_ifs <;> simp [hφ0, hΦ0]
    rw [← hL_change, ← hR_change]; exact hsum_wk
  -- Sum `hpiece_ibp` over `i : Fin N` and use `∑ i, φ i = scaledBump d ε` to deduce `L_fn a =ᵐ[σ] R_fn a`!
  set μB := (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))).prod (sphereProbMeasure d)
  have huB_mem := (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).1
  have hGB_mem := (ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).1
  have hae_coord : ∀ a : Fin d, L_fn a =ᵐ[sphereProbMeasure d] R_fn a := fun a => by
    -- Show `∫ w, (L_fn a w - R_fn a w) * conj (g w) ∂σ = 0` for all `g ∈ L²(σ)`!
    have hfd_cont : Continuous (fderiv ℝ (scaledBump d ε)) :=
      ((contDiff_scaledBump d ε).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _).continuous_fderiv (by norm_num)
    have hL_mem : MemLp (L_fn a) 2 (sphereProbMeasure d) := by
      obtain ⟨Bfd, hBfd⟩ := ((hasCompactSupport_scaledBump d hε).fderiv ℝ).exists_bound_of_continuous hfd_cont
      have hprod_m : Measurable (Function.uncurry fun (w : Metric.sphere (0 : EuclideanVec d) 1) (ξ : EuclideanVec d) =>
          if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w)
          else 0) :=
        measurable_ballTrivPullback_mul_swap M hb (measurable_lpMeasRep M u)
          (Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp hfd_cont)).measurable
      have hLm : Measurable (L_fn a) := hprod_m.stronglyMeasurable.integral_prod_right.measurable.neg
      -- `‖L_fn a w‖² ≤ C' * ∫_{ball 0 (4ε)} ‖u₀ (ballTrivMk hb ξ w)‖² dξ` (integrable over `σ` since `u₀ ∈ L²(μB)`)!
      have hV4_lt : volume (Metric.ball (0 : EuclideanVec d) (4 * ε)) < ⊤ := measure_ball_lt_top
      set V4 := (volume (Metric.ball (0 : EuclideanVec d) (4 * ε))).toReal
      have hsq_int : Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
            ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖ ^ 2)
          (sphereProbMeasure d) := (huB_mem.integrable_norm_pow (by norm_num)).integral_prod_right
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hLm.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      have hpt_le : ∀ᵐ w ∂(sphereProbMeasure d), ‖L_fn a w‖ ^ 2 ≤
          (max Bfd 0) ^ 2 * V4 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
            ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖ ^ 2 := by
        filter_upwards [(huB_mem.integrable_norm_pow (by norm_num)).prod_left_ae,
          (ballTrivPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRep M u) (memLp_lpMeasRep M u)).2] with w hw2 hw1
        have hle1 : ‖L_fn a w‖ ≤ max Bfd 0 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
            ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖ := by
          dsimp only [L_fn]; rw [norm_neg, ← integral_const_mul]
          have hrew : (∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w) else 0) =
              ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
                ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w) else 0 := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            exact integral_congr_ae (Eventually.of_forall fun ξ => by
              dsimp only; by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε)
              · rw [Set.indicator_of_mem hξ]
              · rw [Set.indicator_of_notMem hξ, dite_eq_right hξ])
          rw [hrew]
          refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ (hw1.norm.const_mul _) (Eventually.of_forall fun ξ => ?_))
          · refine (hw1.norm.const_mul (max Bfd 0)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
            · have hm : AEStronglyMeasurable
                  (fun ξ : EuclideanVec d => ‖((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) *
                    (if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0)‖)
                  (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
                ((Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp hfd_cont)).aestronglyMeasurable.mul
                  (measurable_ballTrivPullback_slice M hb (measurable_lpMeasRep M u) w).aestronglyMeasurable).norm
              exact hm.congr (Eventually.of_forall fun ξ => by
                dsimp only
                by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε)
                · rw [dite_eq_left hξ, dite_eq_left hξ]
                · rw [dite_eq_right hξ, dite_eq_right hξ, mul_zero])
            · by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
              · rw [Real.norm_of_nonneg (norm_nonneg _), dite_eq_left hξ, dite_eq_left hξ, norm_mul, Complex.norm_real]
                have h1 : ‖fderiv ℝ (scaledBump d ε) ξ (eVec d a)‖ ≤ max Bfd 0 := by
                  have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (scaledBump d ε) ξ) (eVec d a)
                  have h3 : ‖eVec d a‖ = 1 := by simp [eVec]
                  rw [h3, mul_one] at h2; exact h2.trans ((hBfd ξ).trans (le_max_left _ _))
                exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              · rw [Real.norm_of_nonneg (norm_nonneg _), dite_eq_right hξ, dite_eq_right hξ, norm_zero, mul_zero]
          · dsimp only
            by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
            · rw [dite_eq_left hξ, dite_eq_left hξ, norm_mul, Complex.norm_real]
              have h1 : ‖fderiv ℝ (scaledBump d ε) ξ (eVec d a)‖ ≤ max Bfd 0 := by
                have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (scaledBump d ε) ξ) (eVec d a)
                have h3 : ‖eVec d a‖ = 1 := by simp [eVec]
                rw [h3, mul_one] at h2; exact h2.trans ((hBfd ξ).trans (le_max_left _ _))
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            · rw [dite_eq_right hξ, dite_eq_right hξ, norm_zero, mul_zero]
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        have hw1_n : Integrable (fun ξ => (1 : ℝ) * ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖)
            (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
          simp_rw [one_mul]; exact hw1.norm
        have hw2_n : Integrable (fun ξ => (1 : ℝ) * ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖ ^ 2)
            (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
          simp_rw [one_mul]; exact hw2
        have hcs := cauchy_schwarz_weight_sq (μ := volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε)))
          (fun _ => zero_le_one) (integrable_const (1 : ℝ)) hw1_n hw2_n
        simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hcs
        calc ‖L_fn a w‖ ^ 2 ≤ (max Bfd 0 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle1 2
          _ = (max Bfd 0) ^ 2 * (∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖) ^ 2 := by ring
          _ ≤ (max Bfd 0) ^ 2 * (V4 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε),
              ‖if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb ξ hξ w) else 0‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = _ := by ring
      have hint_L2 : Integrable (fun w => ‖L_fn a w‖ ^ 2) (sphereProbMeasure d) :=
        (hsq_int.const_mul ((max Bfd 0) ^ 2 * V4)).mono' (hLm.norm.pow_const 2).aestronglyMeasurable
          (by filter_upwards [hpt_le] with w hw; rwa [Real.norm_of_nonneg (sq_nonneg _)])
      have heq_int : ∫⁻ w, ‖L_fn a w‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) =
          ENNReal.ofReal (∫ w, ‖L_fn a w‖ ^ 2 ∂(sphereProbMeasure d)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_L2 (Eventually.of_forall fun _ => sq_nonneg _)]
        exact lintegral_congr fun w => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [heq_int]; exact ENNReal.ofReal_lt_top
    have hR_mem : MemLp (R_fn a) 2 (sphereProbMeasure d) := by
      obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
      have hprod_m : Measurable (Function.uncurry fun (w : Metric.sphere (0 : EuclideanVec d) 1) (ξ : EuclideanVec d) =>
          ((scaledBump d ε ξ : ℝ) : ℂ) * (ballVecPullback M hb G₀ (ξ, w)).ofLp a) :=
        (Complex.continuous_ofReal.comp ((contDiff_scaledBump d ε).continuous.comp continuous_snd)).measurable.mul
          ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.measurable.comp
            ((measurable_ballVecPullback M hb (measurable_lpMeasRepVec M G)).comp (measurable_snd.prodMk measurable_fst)))
      have hRm : Measurable (R_fn a) := hprod_m.stronglyMeasurable.integral_prod_right.measurable
      have hsq_int : Integrable (fun w : Metric.sphere (0 : EuclideanVec d) 1 =>
          ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ‖ballVecPullback M hb G₀ (ξ, w)‖ ^ 2) (sphereProbMeasure d) :=
        (hGB_mem.integrable_norm_pow (by norm_num)).integral_prod_right
      set V4 := (volume (Metric.ball (0 : EuclideanVec d) (4 * ε))).toReal
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hRm.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
      have hpt_le : ∀ᵐ w ∂(sphereProbMeasure d), ‖R_fn a w‖ ^ 2 ≤
          (max Bρ 0) ^ 2 * V4 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ‖ballVecPullback M hb G₀ (ξ, w)‖ ^ 2 := by
        filter_upwards [(ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).2.1,
          (ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).2.2] with w hw1 hw2
        have hle1 : ‖R_fn a w‖ ≤ max Bρ 0 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ‖ballVecPullback M hb G₀ (ξ, w)‖ := by
          dsimp only [R_fn]; rw [← integral_const_mul]
          have hrew : (∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) * (ballVecPullback M hb G₀ (ξ, w)).ofLp a) =
              ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ((scaledBump d ε ξ : ℝ) : ℂ) * (ballVecPullback M hb G₀ (ξ, w)).ofLp a := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            exact integral_congr_ae (Eventually.of_forall fun ξ => by
              dsimp only; by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε)
              · rw [Set.indicator_of_mem hξ]
              · rw [Set.indicator_of_notMem hξ]; unfold ballVecPullback; dsimp only; rw [dite_eq_right hξ]; simp)
          rw [hrew]
          refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ (hw1.norm.const_mul _) (Eventually.of_forall fun ξ => ?_))
          · refine (hw1.norm.const_mul (max Bρ 0)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
            · exact ((Complex.continuous_ofReal.comp (contDiff_scaledBump d ε).continuous).aestronglyMeasurable.mul
                ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable hw1.aestronglyMeasurable)).norm
            · dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real]
              exact mul_le_mul ((hBρ ξ).trans (le_max_left _ _)) (PiLp.norm_apply_le _ a) (norm_nonneg _) (le_max_right _ _)
          · dsimp only; rw [norm_mul, Complex.norm_real]
            exact mul_le_mul ((hBρ ξ).trans (le_max_left _ _)) (PiLp.norm_apply_le _ a) (norm_nonneg _) (le_max_right _ _)
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        have hw1_n : Integrable (fun ξ => (1 : ℝ) * ‖ballVecPullback M hb G₀ (ξ, w)‖)
            (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
          simp_rw [one_mul]; exact hw1.norm
        have hw2_n : Integrable (fun ξ => (1 : ℝ) * ‖ballVecPullback M hb G₀ (ξ, w)‖ ^ 2)
            (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) := by
          simp_rw [one_mul]; exact hw2
        have hcs := cauchy_schwarz_weight_sq (μ := volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε)))
          (fun _ => zero_le_one) (integrable_const (1 : ℝ)) hw1_n hw2_n
        simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hcs
        calc ‖R_fn a w‖ ^ 2 ≤ (max Bρ 0 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ‖ballVecPullback M hb G₀ (ξ, w)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle1 2
          _ = (max Bρ 0) ^ 2 * (∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ‖ballVecPullback M hb G₀ (ξ, w)‖) ^ 2 := by ring
          _ ≤ (max Bρ 0) ^ 2 * (V4 * ∫ ξ in Metric.ball (0 : EuclideanVec d) (4 * ε), ‖ballVecPullback M hb G₀ (ξ, w)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = _ := by ring
      have hint_R2 : Integrable (fun w => ‖R_fn a w‖ ^ 2) (sphereProbMeasure d) :=
        (hsq_int.const_mul ((max Bρ 0) ^ 2 * V4)).mono' (hRm.norm.pow_const 2).aestronglyMeasurable
          (by filter_upwards [hpt_le] with w hw; rwa [Real.norm_of_nonneg (sq_nonneg _)])
      have heq_int : ∫⁻ w, ‖R_fn a w‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) =
          ENNReal.ofReal (∫ w, ‖R_fn a w‖ ^ 2 ∂(sphereProbMeasure d)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_R2 (Eventually.of_forall fun _ => sq_nonneg _)]
        exact lintegral_congr fun w => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [heq_int]; exact ENNReal.ofReal_lt_top
    -- Show `∫ L_fn * conj g = ∫ R_fn * conj g` for any opaque `g ∈ L²(S^{d-1})` (avoids `whnf` on `toLp`).
    have h_test : ∀ (g_lp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ),
        MemLp g_lp 2 (sphereProbMeasure d) →
        ∫ w : Metric.sphere (0 : EuclideanVec d) 1, L_fn a w * conj (g_lp w) ∂(sphereProbMeasure d) =
        ∫ w : Metric.sphere (0 : EuclideanVec d) 1, R_fn a w * conj (g_lp w) ∂(sphereProbMeasure d) := fun g_lp hg_mem => by
      have hsum_ibp := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun i _ => hpiece_ibp i a g_lp hg_mem
      rw [Finset.sum_neg_distrib] at hsum_ibp
      have hconj_g_mem : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => conj (g_lp q.2)) 2 μB := by
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanVec d) (4 * ε))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        have h1 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 => g_lp q.2) 2 μB := by
          have hq : MemLp (g_lp ∘ Prod.snd) 2 μB := by
            rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
                (hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)]
            simp only [ENNReal.toReal_ofNat]
            refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
            rw [lintegral_prod _ ((hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).eNorm.pow_const (2 : ℝ))]
            simp only [Function.comp_apply, lintegral_const, Measure.restrict_apply_univ]
            have hg2 : ∫⁻ w : Metric.sphere (0 : EuclideanVec d) 1, ‖g_lp w‖ₑ ^ (2 : ℝ) ∂(sphereProbMeasure d) < ⊤ := by
              have hlt := hg_mem.eLpNorm_lt_top
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg_mem.aestronglyMeasurable] at hlt
              simp only [ENNReal.toReal_ofNat] at hlt
              by_contra hge; rw [not_lt, top_le_iff] at hge
              rw [hge, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
            exact ENNReal.mul_lt_top hg2 measure_ball_lt_top
          exact hq
        exact h1.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable h1.aestronglyMeasurable)
          (Eventually.of_forall fun _ => by simp)
      have hint_Li : ∀ i : Fin N, Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) *
            ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) * conj (g_lp q.2)) μB := fun i => by
        have hcont_d : Continuous (fun y : EuclideanVec d => ((fderiv ℝ (φ i) y (eVec d a) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp
            (((hφ_cd i).of_le (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv one_ne_zero))
        obtain ⟨Bd, hBd⟩ := (((hφ_supp i).fderiv ℝ).comp_left
          (g := fun L : EuclideanVec d →L[ℝ] ℝ => ((L (eVec d a) : ℝ) : ℂ)) (by simp)).exists_bound_of_continuous hcont_d
        have hmem1 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) *
              ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ)) 2 μB :=
          (huB_mem.const_smul (max Bd 0)).of_le
            (huB_mem.aestronglyMeasurable.mul (hcont_d.comp continuous_fst).aestronglyMeasurable)
            (Eventually.of_forall fun q => by
              rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _), mul_comm]
              exact mul_le_mul_of_nonneg_right ((hBd q.1).trans (le_max_left _ _)) (norm_nonneg _))
        exact hmem1.integrable_mul hconj_g_mem
      have hint_Ri : ∀ i : Fin N, Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
          (ballVecPullback M hb G₀ q).ofLp a * ((φ i q.1 : ℝ) : ℂ) * conj (g_lp q.2)) μB := fun i => by
        have hcont_φ : Continuous (fun y : EuclideanVec d => ((φ i y : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (hφ_cd i).continuous
        obtain ⟨Bφ, hBφ⟩ := ((hφ_supp i).comp_left (g := Complex.ofReal) Complex.ofReal_zero).exists_bound_of_continuous hcont_φ
        have hGa_mem : MemLp (fun q => (ballVecPullback M hb G₀ q).ofLp a) 2 μB :=
          hGB_mem.of_le ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable hGB_mem.aestronglyMeasurable)
            (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
        have hmem1 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            (ballVecPullback M hb G₀ q).ofLp a * ((φ i q.1 : ℝ) : ℂ)) 2 μB :=
          (hGa_mem.const_smul (max Bφ 0)).of_le
            (hGa_mem.aestronglyMeasurable.mul (hcont_φ.comp continuous_fst).aestronglyMeasurable)
            (Eventually.of_forall fun q => by
              rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _), mul_comm]
              exact mul_le_mul_of_nonneg_right ((hBφ q.1).trans (le_max_left _ _)) (norm_nonneg _))
        exact hmem1.integrable_mul hconj_g_mem
      rw [← integral_sum_finset _ _ (fun i _ => hint_Li i), ← integral_sum_finset _ _ (fun i _ => hint_Ri i)] at hsum_ibp
      have hfd_sum : ∀ ξ : EuclideanVec d, ∑ i : Fin N, fderiv ℝ (φ i) ξ (eVec d a) = fderiv ℝ (scaledBump d ε) ξ (eVec d a) := fun ξ => by
        have h1 := fderiv_fun_sum (u := (Finset.univ : Finset (Fin N))) (fun i _ => ((hφ_cd i).differentiable (by simp) ξ))
        have h2 : (fun z => ∑ i : Fin N, φ i z) = scaledBump d ε := funext hφ_sum
        rw [h2] at h1
        have h3 := congrArg (fun L : EuclideanVec d →L[ℝ] ℝ => L (eVec d a)) h1
        have h4 := map_sum (ContinuousLinearMap.apply ℝ ℝ (eVec d a)) (fun i : Fin N => fderiv ℝ (φ i) ξ) Finset.univ
        exact h4.symm.trans h3.symm
      have hL_tot : - ∫ q, ∑ i : Fin N,
            (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) *
              ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) * conj (g_lp q.2) ∂μB =
          ∫ w : Metric.sphere (0 : EuclideanVec d) 1, L_fn a w * conj (g_lp w) ∂(sphereProbMeasure d) := by
        let uB : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun q =>
          if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0
        have heq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            ∑ i : Fin N, (if hξ : q.1 ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then u₀ (ballTrivMk M hb q.1 hξ q.2) else 0) *
              ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) * conj (g_lp q.2)) =
            fun (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) =>
              (((fderiv ℝ (scaledBump d ε) q.1 (eVec d a) : ℝ) : ℂ) * uB q) * conj (g_lp q.2) := by
          funext q
          change (∑ i : Fin N, uB q * ((fderiv ℝ (φ i) q.1 (eVec d a) : ℝ) : ℂ) * conj (g_lp q.2)) = _
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, hfd_sum]; ring
        have hint_sumL : Integrable (fun (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) =>
            (((fderiv ℝ (scaledBump d ε) q.1 (eVec d a) : ℝ) : ℂ) * uB q) * conj (g_lp q.2)) μB := by
          have hcont_d : Continuous (fun y : EuclideanVec d => ((fderiv ℝ (scaledBump d ε) y (eVec d a) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (eVec d a)).continuous.comp hfd_cont)
          obtain ⟨Bd, hBd⟩ := (((hasCompactSupport_scaledBump d hε).fderiv ℝ).comp_left
            (g := fun L : EuclideanVec d →L[ℝ] ℝ => ((L (eVec d a) : ℝ) : ℂ)) (by simp)).exists_bound_of_continuous hcont_d
          have hmem1 : MemLp (fun (q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1) =>
              ((fderiv ℝ (scaledBump d ε) q.1 (eVec d a) : ℝ) : ℂ) * uB q) 2 μB :=
            (huB_mem.const_smul (max Bd 0)).of_le
              ((hcont_d.comp continuous_fst).aestronglyMeasurable.mul huB_mem.aestronglyMeasurable)
              (Eventually.of_forall fun q => by
                rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
                exact mul_le_mul_of_nonneg_right ((hBd q.1).trans (le_max_left _ _)) (norm_nonneg _))
          exact hmem1.integrable_mul hconj_g_mem
        rw [heq, integral_prod_symm _ hint_sumL, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only; rw [integral_mul_const, ← neg_mul]; congr 1
        dsimp only [L_fn]; rw [neg_inj, ← integral_indicator Metric.isOpen_ball.measurableSet]
        exact integral_congr_ae (Eventually.of_forall fun ξ => by
          dsimp only [uB]; by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε)
          · rw [Set.indicator_of_mem hξ, dite_eq_left hξ, dite_eq_left hξ]
          · rw [Set.indicator_of_notMem hξ, dite_eq_right hξ])
      have hR_tot : ∫ q, ∑ i : Fin N, (ballVecPullback M hb G₀ q).ofLp a * ((φ i q.1 : ℝ) : ℂ) * conj (g_lp q.2) ∂μB =
          ∫ w : Metric.sphere (0 : EuclideanVec d) 1, R_fn a w * conj (g_lp w) ∂(sphereProbMeasure d) := by
        have heq : (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            ∑ i : Fin N, (ballVecPullback M hb G₀ q).ofLp a * ((φ i q.1 : ℝ) : ℂ) * conj (g_lp q.2)) =
            fun q => (((scaledBump d ε q.1 : ℝ) : ℂ) * (ballVecPullback M hb G₀ q).ofLp a) * conj (g_lp q.2) := by
          funext q; rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, hφ_sum]; ring
        have hint_sumR : Integrable (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
            (((scaledBump d ε q.1 : ℝ) : ℂ) * (ballVecPullback M hb G₀ q).ofLp a) * conj (g_lp q.2)) μB := by
          have hcont_ρ : Continuous (fun y : EuclideanVec d => ((scaledBump d ε y : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (contDiff_scaledBump d ε).continuous
          obtain ⟨Bρ, hBρ⟩ := ((hasCompactSupport_scaledBump d hε).comp_left (g := Complex.ofReal) Complex.ofReal_zero).exists_bound_of_continuous hcont_ρ
          have hGa_mem : MemLp (fun q => (ballVecPullback M hb G₀ q).ofLp a) 2 μB :=
            hGB_mem.of_le ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp_aestronglyMeasurable hGB_mem.aestronglyMeasurable)
              (Eventually.of_forall fun q => PiLp.norm_apply_le _ a)
          have hmem1 : MemLp (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
              ((scaledBump d ε q.1 : ℝ) : ℂ) * (ballVecPullback M hb G₀ q).ofLp a) 2 μB :=
            (hGa_mem.const_smul (max Bρ 0)).of_le
              ((hcont_ρ.comp continuous_fst).aestronglyMeasurable.mul hGa_mem.aestronglyMeasurable)
              (Eventually.of_forall fun q => by
                rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
                exact mul_le_mul_of_nonneg_right ((hBρ q.1).trans (le_max_left _ _)) (norm_nonneg _))
          exact hmem1.integrable_mul hconj_g_mem
        rw [heq, integral_prod_symm _ hint_sumR]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only; rw [integral_mul_const]; congr 1
        dsimp only [R_fn]; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        exact integral_congr_ae (Eventually.of_forall fun ξ => by
          dsimp only; by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε)
          · rw [Set.indicator_of_mem hξ]
          · rw [Set.indicator_of_notMem hξ]; unfold ballVecPullback; dsimp only; rw [dite_eq_right hξ]; simp)
      rw [hL_tot, hR_tot] at hsum_ibp
      exact hsum_ibp
    -- Show `hL_mem.toLp (L_fn a) = hR_mem.toLp (R_fn a)` by testing `⟪g, L - R⟫ = 0` at `g = L - R`!
    have heq_lp : hL_mem.toLp (L_fn a) = hR_mem.toLp (R_fn a) := by
      refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_)
      set g_lp := hL_mem.toLp (L_fn a) - hR_mem.toLp (R_fn a)
      have hg_mem : MemLp (g_lp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) 2 (sphereProbMeasure d) := Lp.memLp g_lp
      have htest := h_test g_lp hg_mem
      rw [L2.inner_def]
      have hrew : (fun w => ⟪(g_lp : Metric.sphere (0 : EuclideanVec d) 1 → ℂ) w, g_lp w⟫_ℂ) =ᵐ[sphereProbMeasure d]
          fun w => L_fn a w * conj (g_lp w) - R_fn a w * conj (g_lp w) := by
        filter_upwards [Lp.coeFn_sub (hL_mem.toLp (L_fn a)) (hR_mem.toLp (R_fn a)),
          MemLp.coeFn_toLp hL_mem, MemLp.coeFn_toLp hR_mem] with w h1 h2 h3
        rw [RCLike.inner_apply, show g_lp w = L_fn a w - R_fn a w by rw [h1, Pi.sub_apply, h2, h3]]; ring
      have hconj_g : MemLp (fun w => conj (g_lp w)) 2 (sphereProbMeasure d) :=
        hg_mem.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg_mem.aestronglyMeasurable)
          (Eventually.of_forall fun _ => by simp)
      have hLi : Integrable (fun w => L_fn a w * conj (g_lp w)) (sphereProbMeasure d) :=
        hL_mem.integrable_mul hconj_g
      have hRi : Integrable (fun w => R_fn a w * conj (g_lp w)) (sphereProbMeasure d) :=
        hR_mem.integrable_mul hconj_g
      rw [integral_congr_ae hrew, integral_sub hLi hRi, htest, sub_self]
    have h1 := MemLp.coeFn_toLp hL_mem
    have h2 := MemLp.coeFn_toLp hR_mem
    rw [heq_lp] at h1
    exact h1.symm.trans h2
  exact hae_coord a

include hne hν_chart in
/-- **Key Gradient Commutation Theorem:**
    Whenever `HasWeakGrad M u G`, the spatial gradient of the radial mollifier equals the
    radial mollifier of the weak gradient: `mollifyGradOp ε u = mollifyVecOp ε G`! -/
theorem mollifyGradOp_eq_mollifyVecOp_of_hasWeakGrad {ε : ℝ} (hε : 0 < ε)
    {u : Lp ℂ 2 ν} {G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν}
    (h : HasWeakGrad M u G) :
    mollifyGradOp M hne hν_chart ε hε u = mollifyVecOp M hne hν_chart ε hε G := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  apply Lp.ext
  set u₀ := lpMeasRep M u; set G₀ := lpMeasRepVec M G
  have hL_ae := mollifyGradOp_coeFn M hne hν_chart hε u
  have hR_ae := mollifyVecOp_coeFn M hne hν_chart hε G
  refine (hL_ae.trans ?_).trans hR_ae.symm
  refine ae_eq_of_fiber_ae_eq M hne hν_chart hε
    ((Lp.aestronglyMeasurable _).congr hL_ae) ((Lp.aestronglyMeasurable _).congr hR_ae) ?_ ?_
  · intro x hx
    set hb := ballAtD M hne hε hx
    have h0_mem : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) := Metric.mem_ball_self (by positivity)
    have hpt0_val : (ballPt M hb 0 h0_mem).1 = x.1 := by
      change ((ballIso M hb).symm ⟨0, h0_mem⟩).1 = x.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
    have hpt0 : ballPt M hb 0 h0_mem = x := Subtype.ext hpt0_val
    let L_fn : Fin d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun a w =>
      - ∫ ξ : EuclideanVec d,
          if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u₀ (ballTrivMk M hb ξ hξ w)
          else 0
    let R_fn : Fin d → Metric.sphere (0 : EuclideanVec d) 1 → ℂ := fun a w =>
      ∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) * (ballVecPullback M hb G₀ (ξ, w)).ofLp a
    have hae_coord : ∀ a : Fin d, L_fn a =ᵐ[sphereProbMeasure d] R_fn a := fun a =>
      hasWeakGrad_ball_coord_ae_eq M hne hν_chart hε h hb a
    -- Combine all `a : Fin d` and apply `orthApplyC Q₀`!
    filter_upwards [ae_all_iff.mpr hae_coord,
      (ballVecPullback_memLp_and_ae_integrable M hne hν_chart hb (measurable_lpMeasRepVec M G) (memLp_lpMeasRepVec M G)).2.1] with w hw hw_int
    set z := ballTrivMk M hb 0 h0_mem w
    have hz_pt : utProj M z = x := hpt0
    have hzD : utProj M z ∈ mollD M hne ε := hz_pt.symm ▸ hx
    have hz_inB : (utProj M z).1 ∈ Metric.ball x.1 (4 * ε) := by
      rw [hz_pt]; exact Metric.mem_ball_self (by positivity)
    have hw_z : (ballTrivInv M (ballAtD M hne hε hzD) z (Metric.mem_ball_self (by positivity))).2 = w := by
      have h1 : ballTrivInv M hb z hz_inB = (0, w) := by
        unfold ballTrivInv; refine Prod.ext ?_ ?_
        · change (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).1 = 0
          have : (⟨(utProj M z).1, hz_inB⟩ : Metric.ball x.1 (4 * ε)) = (ballIso M hb).symm ⟨0, h0_mem⟩ :=
            Subtype.ext rfl
          rw [this, Equiv.apply_symm_apply]
        · have hc := frameChart_mem M x; have hsrc := mem_frameChart_source M x
          have hv := utChartEquiv_ballTrivMk M hb h0_mem hc (hpt0_val.symm ▸ hsrc) w
          have hinv := ballTrivMk_ballTrivInv M hb z hz_inB
          set c₀ := frameChart M x
          have hsrc_inv : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).1 (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).2).1 ∈ c₀.source := by
            have : (ballPt M hb (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).1 (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).2).1 = x.1 := by
              change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz_inB⟩)).1 = x.1; rw [Equiv.symm_apply_apply]; exact hpt0_val
            exact this.symm ▸ hsrc
          have hv2 := utChartEquiv_ballTrivMk M hb (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).2 hc hsrc_inv
            (ballTrivInv M hb z hz_inB).2
          have hsub_eq : (⟨ballTrivMk M hb (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).1 (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).2 (ballTrivInv M hb z hz_inB).2, hsrc_inv⟩ :
              { u : UnitTangent M // (utProj M u).1 ∈ c₀.source }) = ⟨z, hpt0_val.symm ▸ hsrc⟩ := Subtype.ext hinv
          rw [hsub_eq, hv] at hv2
          have hy0 : (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).1 = 0 := by
            have : (⟨(utProj M z).1, hz_inB⟩ : Metric.ball x.1 (4 * ε)) = (ballIso M hb).symm ⟨0, h0_mem⟩ :=
              Subtype.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hrot_same : ballChartRot M hb (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).1 (ballIso M hb ⟨(utProj M z).1, hz_inB⟩).2 c₀ hc hsrc_inv =
              ballChartRot M hb 0 h0_mem c₀ hc (hpt0_val.symm ▸ hsrc) := by
            have hcongr_r : ∀ (y₁ y₂ : EuclideanVec d) (hy₁ : y₁ ∈ Metric.ball 0 (4 * ε)) (hy₂ : y₂ ∈ Metric.ball 0 (4 * ε))
                (hs₁ : (ballPt M hb y₁ hy₁).1 ∈ c₀.source) (hs₂ : (ballPt M hb y₂ hy₂).1 ∈ c₀.source),
                y₁ = y₂ → ballChartRot M hb y₁ hy₁ c₀ hc hs₁ = ballChartRot M hb y₂ hy₂ c₀ hc hs₂ := by
              rintro y₁ _ hy₁ hy₂ hs₁ hs₂ rfl; rfl
            exact hcongr_r _ 0 _ h0_mem _ _ hy0
          rw [hrot_same] at hv2
          exact Subtype.ext ((orthToLinearIsometryEquiv
            (ballChartRot M hb 0 h0_mem c₀ hc (hpt0_val.symm ▸ hsrc))).injective (congrArg Subtype.val hv2).symm)
      have hcongr_inv : ∀ (p₁ : MReg M) (hp : p₁ = x)
          (h₁ : p₁ ∈ mollD M hne ε)
          (hz₁ : (utProj M z).1 ∈ Metric.ball p₁.1 (4 * ε)),
          (ballTrivInv M (ballAtD M hne hε h₁) z hz₁).2 = (ballTrivInv M hb z hz_inB).2 := by
        rintro _ rfl _ _; rfl
      rw [hcongr_inv (utProj M z) hz_pt hzD _]
      exact congrArg Prod.snd h1
    -- Both `rawMollifyGrad ε u₀ z` and `rawMollifyVec ε G₀ z` have the SAME outer `orthApplyC Q₀`,
    -- and their inner vectors agree at every coordinate `a : Fin d` by `hw a`!
    unfold rawMollifyGrad rawMollifyVec
    rw [dite_eq_left hzD, dite_eq_left hzD]
    dsimp only
    congr 1; ext a
    obtain ⟨Bρ, hBρ⟩ := (hasCompactSupport_scaledBump d hε).exists_bound_of_continuous (contDiff_scaledBump d ε).continuous
    have hint_vec : Integrable (fun ξ : EuclideanVec d =>
        ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w)) volume := by
      have hrew : (fun ξ : EuclideanVec d => ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w)) =
          (Metric.ball (0 : EuclideanVec d) (4 * ε)).indicator
            (fun ξ => ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w)) := by
        ext ξ; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε)
        · rw [Set.indicator_of_mem hξ]
        · rw [Set.indicator_of_notMem hξ]; unfold ballVecPullback; dsimp only; rw [dite_eq_right hξ]; simp
      rw [hrew, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      refine (hw_int.norm.const_mul (max Bρ 0)).mono'
        (((Complex.continuous_ofReal.comp (contDiff_scaledBump d ε).continuous).aestronglyMeasurable).smul
          hw_int.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_smul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right ((hBρ ξ).trans (le_max_left _ _)) (norm_nonneg _))
    have hcongr_lr : ∀ (p₁ : MReg M) (hp : p₁ = x) (h₁ : p₁ ∈ mollD M hne ε),
        (- ∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε) then
            ((fderiv ℝ (scaledBump d ε) ξ (eVec d a) : ℝ) : ℂ) * u₀ (ballTrivMk M (ballAtD M hne hε h₁) ξ hξ w) else 0) =
        ((∫ ξ : EuclideanVec d, ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M (ballAtD M hne hε h₁) G₀ (ξ, w))).ofLp a := by
      rintro _ rfl _
      have hproj := (EuclideanSpace.proj (𝕜 := ℂ) a).integral_comp_comm hint_vec
      change L_fn a w = (EuclideanSpace.proj (𝕜 := ℂ) a) (∫ ξ, ((scaledBump d ε ξ : ℝ) : ℂ) • ballVecPullback M hb G₀ (ξ, w))
      rw [← hproj, hw a]
      exact integral_congr_ae (Eventually.of_forall fun ξ => rfl)
    rw [hw_z]
    exact hcongr_lr (utProj M z) hz_pt hzD
  · intro x hx
    filter_upwards with w
    have hnotD : utProj M (utMk M (frameChart M x) (frameChart_mem M x) x (mem_frameChart_source M x) w) ∉ mollD M hne ε := hx
    unfold rawMollifyGrad rawMollifyVec; rw [dite_eq_right hnotD, dite_eq_right hnotD]

/-! ### Part 3: Strong `L²` Limits (`mollifyOp → id`, `mollifyVecOp → id`, `ε ‖mollifyGradOp‖ → 0`) -/

/-- If a global Euclidean subball `B_M(x₀, r)` (`0 < r ≤ R`) lies inside a single flat chart `c`,
    then `c ∘ ballPt hb` is globally affine on `ball 0 r` with constant rotation `Q₀`! -/
lemma ballChart_global_affine_on_subball {x₀ : MReg M} {R r : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x₀.1 R hR) (hr : 0 < r) (hrR : r ≤ R)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    (hball_in_c : ∀ ξ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) r),
      (ballPt M hb ξ (Metric.ball_subset_ball hrR hξ)).1 ∈ c.source) :
    ∃ Q₀ : OrthGroup (EuclideanVec d),
      ∀ ξ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) r),
        c.toFun (ballPt M hb ξ (Metric.ball_subset_ball hrR hξ)).1 = orthApply Q₀ ξ + c.toFun x₀.1 ∧
        ballChartRot M hb ξ (Metric.ball_subset_ball hrR hξ) c hc (hball_in_c ξ hξ) = Q₀ := by
  have h0_r : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) r := Metric.mem_ball_self hr
  have h0_R : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) R := Metric.ball_subset_ball hrR h0_r
  have hpt0_val : (ballPt M hb 0 h0_R).1 = x₀.1 := by
    change ((ballIso M hb).symm ⟨0, h0_R⟩).1 = x₀.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
  set Q₀ := ballChartRot M hb 0 h0_R c hc (hball_in_c 0 h0_r)
  let S : Set (Metric.ball (0 : EuclideanVec d) r) :=
    { ξ | c.toFun (ballPt M hb ξ.1 (Metric.ball_subset_ball hrR ξ.2)).1 = orthApply Q₀ ξ.1 + c.toFun x₀.1 ∧
      ballChartRot M hb ξ.1 (Metric.ball_subset_ball hrR ξ.2) c hc (hball_in_c ξ.1 ξ.2) = Q₀ }
  have h0_in : (⟨0, h0_r⟩ : Metric.ball (0 : EuclideanVec d) r) ∈ S :=
    ⟨by rw [orthApply_zero, zero_add, hpt0_val], rfl⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨ξ₀, hξ₀⟩ ⟨heq₀, hrot₀⟩
    have hξ₀R := Metric.ball_subset_ball hrR hξ₀
    obtain ⟨δ', b', hδ', hsub', haff'⟩ := Classical.choose_spec (ballChart_local_affine M hb hξ₀R hc (hball_in_c ξ₀ hξ₀)).exists
    have hrot₀' : Classical.choose (ballChart_local_affine M hb hξ₀R hc (hball_in_c ξ₀ hξ₀)).exists = Q₀ := hrot₀
    have hb'_eq : b' = c.toFun x₀.1 := by
      have h1 := (haff' ξ₀ (Metric.mem_ball_self hδ')).2
      rw [hrot₀', heq₀] at h1; exact (add_left_cancel h1).symm
    filter_upwards [(Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds (Metric.mem_ball_self hδ')] with ξ hξ'
    have hξ'_b : ξ.1 ∈ Metric.ball ξ₀ δ' := hξ'
    refine ⟨by rw [(haff' ξ.1 hξ'_b).2, hrot₀', hb'_eq], ?_⟩
    refine (ballChart_local_affine M hb (Metric.ball_subset_ball hrR ξ.2) hc (hball_in_c ξ.1 ξ.2)).unique
      (Classical.choose_spec (ballChart_local_affine M hb (Metric.ball_subset_ball hrR ξ.2) hc (hball_in_c ξ.1 ξ.2)).exists) ?_
    obtain ⟨δ'', hδ'', hsub''⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ξ.1 hξ'_b
    exact ⟨δ'', b', hδ'', hsub''.trans hsub', fun z' hz' => by
      have h1 := haff' z' (hsub'' hz'); rw [hrot₀'] at h1; exact h1⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨ξ₀, hξ₀⟩ hnot
    have hξ₀R := Metric.ball_subset_ball hrR hξ₀
    obtain ⟨δ', b', hδ', hsub', haff'⟩ := Classical.choose_spec (ballChart_local_affine M hb hξ₀R hc (hball_in_c ξ₀ hξ₀)).exists
    set Q₁ := ballChartRot M hb ξ₀ hξ₀R c hc (hball_in_c ξ₀ hξ₀)
    have hQ₁_def : Classical.choose (ballChart_local_affine M hb hξ₀R hc (hball_in_c ξ₀ hξ₀)).exists = Q₁ := rfl
    filter_upwards [(Metric.isOpen_ball.preimage continuous_subtypeVal).mem_nhds (Metric.mem_ball_self hδ')] with ξ hξ'
    intro ⟨heq_ξ, hrot_ξ⟩
    have hξ'_b : ξ.1 ∈ Metric.ball ξ₀ δ' := hξ'
    have hrot_eq : Q₁ = Q₀ := by
      have h1 : ballChartRot M hb ξ.1 (Metric.ball_subset_ball hrR ξ.2) c hc (hball_in_c ξ.1 ξ.2) = Q₁ := by
        refine (ballChart_local_affine M hb (Metric.ball_subset_ball hrR ξ.2) hc (hball_in_c ξ.1 ξ.2)).unique
          (Classical.choose_spec (ballChart_local_affine M hb (Metric.ball_subset_ball hrR ξ.2) hc (hball_in_c ξ.1 ξ.2)).exists) ?_
        obtain ⟨δ'', hδ'', hsub''⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ξ.1 hξ'_b
        exact ⟨δ'', b', hδ'', hsub''.trans hsub', fun z' hz' => haff' z' (hsub'' hz')⟩
      exact h1.symm.trans hrot_ξ
    have hb'_eq : b' = c.toFun x₀.1 := by
      have h1 := (haff' ξ.1 hξ'_b).2
      rw [hQ₁_def, hrot_eq, heq_ξ] at h1; exact (add_left_cancel h1).symm
    exact hnot ⟨by rw [(haff' ξ₀ (Metric.mem_ball_self hδ')).2, hQ₁_def, hrot_eq, hb'_eq], hrot_eq⟩
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := by
    haveI : ConnectedSpace (Metric.ball (0 : EuclideanVec d) r) :=
      Subtype.connectedSpace ⟨⟨0, h0_r⟩, (convex_ball (0 : EuclideanVec d) r).isPreconnected⟩
    exact hclopen.eq_univ ⟨⟨0, h0_r⟩, h0_in⟩
  refine ⟨Q₀, fun ξ hξ => ?_⟩
  have hmem : (⟨ξ, hξ⟩ : Metric.ball (0 : EuclideanVec d) r) ∈ S := by rw [hS_univ]; trivial
  exact hmem

/-- Every `IsSmoothCompactScalar M f` is globally bounded on `UnitTangent M`! -/
lemma exists_bound_of_isSmoothCompactScalar (hne : FlatBounds M)
    {f : UnitTangent M → ℂ} (hf : IsSmoothCompactScalar M f) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : UnitTangent M, ‖f z‖ ≤ B := by
  obtain ⟨δ, hδ, hsupp⟩ := hf.1
  set K : Set M.core.Carrier := { x : M.core.Carrier | δ / 2 ≤ regularScale x M.core.Sigma }
  have hK_comp : IsCompact K := isCompact_infDist_ge M (δ / 2)
  have hK_reg : K ⊆ M.core.Sigmaᶜ := fun x hx hmem => by
    have hx' : δ / 2 ≤ regularScale x M.core.Sigma := hx
    rw [regularScale_zero_of_mem hmem] at hx'; linarith
  obtain ⟨N, c, hc, y, r, hr, hball, χ, _, _, hχ_supp, hχ_sum⟩ :=
    exists_finite_smooth_partition_of_unity M hne K hK_comp hK_reg
  have hbi : ∀ i : Fin N, ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ q ∈ Metric.closedBall (y i) (r i) ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1)),
        ‖chartExtScalar M (c i) (hc i) f q.1 q.2.1‖ ≤ B_i := fun i => by
    have hcomp_i : IsCompact (Metric.closedBall (y i) (r i) ×ˢ (Set.univ : Set (Metric.sphere (0 : EuclideanVec d) 1))) :=
      (isCompact_closedBall (y i) (r i)).prod isCompact_univ
    have hcont_i : ContinuousOn (fun q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 =>
        chartExtScalar M (c i) (hc i) f q.1 q.2.1)
        (Metric.closedBall (y i) (r i) ×ˢ Set.univ) :=
      (hf.2 (c i) (hc i)).continuousOn.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn fun q hq =>
        ⟨hball i hq.1, fun h0 => by
          have h0' : q.2.1 = 0 := h0
          have := mem_sphere_zero_iff_norm.mp q.2.2; rw [h0', norm_zero] at this; norm_num at this⟩
    obtain ⟨B_i, hBi⟩ := hcomp_i.exists_bound_of_continuousOn hcont_i
    exact ⟨max B_i 0, le_max_right _ _, fun q hq => (hBi q hq).trans (le_max_left _ _)⟩
  choose B_i hBi_nn hBi using hbi
  refine ⟨(∑ i : Fin N, B_i i) + 1, by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hBi_nn i], fun z => ?_⟩
  by_cases hz : distToSigma M (utProj M z) < δ
  · rw [hsupp z hz, norm_zero]; linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hBi_nn i]
  · have hmemK : (utProj M z).1 ∈ K := by
      show δ / 2 ≤ regularScale (utProj M z).1 M.core.Sigma; unfold distToSigma at hz; linarith
    have hsum1 := hχ_sum (utProj M z) hmemK
    have hex : ∃ i : Fin N, χ i (utProj M z) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : ∑ i : Fin N, χ i (utProj M z) = 0 := Finset.sum_eq_zero fun i _ => hall i
      linarith
    obtain ⟨i, hi⟩ := hex
    have hmem_im : (utProj M z).1 ∈ (c i).invFun '' Metric.ball (y i) (r i) := by
      by_contra hnot; exact hi (hχ_supp i (utProj M z) hnot)
    obtain ⟨y', hy', heq⟩ := hmem_im
    have hy't : y' ∈ (c i).target := hball i (Metric.ball_subset_closedBall hy')
    have hsrc : (utProj M z).1 ∈ (c i).source := heq ▸ (c i).invMapsTo hy't
    have hto : (c i).toFun (utProj M z).1 = y' := by rw [← heq, (c i).right_inv y' hy't]
    set v := (utChartEquiv M (c i) (hc i) ⟨z, hsrc⟩).2
    have hfz : f z = chartExtScalar M (c i) (hc i) f y' v.1 := by
      have hcongr_inv : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ (c i).target) (h₂ : a₂ ∈ (c i).target),
          a₁ = a₂ → utChartInv M (c i) (hc i) a₁ h₁ v = utChartInv M (c i) (hc i) a₂ h₂ v := by
        rintro a₁ _ _ _ rfl; rfl
      rw [chartExtScalar_unit M (c i) (hc i) f hy't v,
        hcongr_inv y' ((c i).toFun (utProj M z).1) hy't ((c i).mapsTo hsrc) hto.symm]
      exact congrArg f (utChartInv_utChartFwd M (c i) (hc i) z hsrc).symm
    rw [hfz]
    calc ‖chartExtScalar M (c i) (hc i) f y' v.1‖
        ≤ B_i i := hBi i (y', v) ⟨Metric.ball_subset_closedBall hy', trivial⟩
      _ ≤ ∑ j : Fin N, B_i j := Finset.single_le_sum (fun j _ => hBi_nn j) (Finset.mem_univ i)
      _ ≤ (∑ j : Fin N, B_i j) + 1 := by linarith

include hne hν_chart in
/-- **Lemma 2.5(d), Strong `L²` convergence of `mollifyOp`:**
    For any `ε : ℕ → ℝ` with `ε ℓ > 0` and `ε ℓ → 0`, `mollifyOp (ε ℓ) w → w` in `Lp ℂ 2 ν`! -/
theorem mollifyOp_tendsto_L2 {ε : ℕ → ℝ} (hε_pos : ∀ ℓ, 0 < ε ℓ) (hε_zero : Tendsto ε atTop (𝓝 0))
    (w : Lp ℂ 2 ν) :
    Tendsto (fun ℓ => mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) w) atTop (𝓝 w) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let T : ℕ → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := fun ℓ =>
    mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) - ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)
  have hT_norm : ∀ ℓ, ‖T ℓ‖ ≤ 2 := fun ℓ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    change ‖mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u - u‖ ≤ 2 * ‖u‖
    calc ‖mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u - u‖
        ≤ ‖mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (mollifyOp_norm_le M hne hν_chart (hε_pos ℓ) u) le_rfl
      _ = 2 * ‖u‖ := by ring
  have hD_dense : Dense (SmoothScalarSubmodule M ν : Set (Lp ℂ 2 ν)) := by
    rw [dense_iff_closure_eq]
    have hcl := smoothScalarSubmodule_topologicalClosure_eq_top M hne hν_chart
    ext u; simp only [Set.mem_univ, iff_true]
    change u ∈ (SmoothScalarSubmodule M ν).topologicalClosure
    rw [hcl]; trivial
  refine uniform_bounded_dense_tendsto_zero T 2 (by norm_num) hT_norm
    (SmoothScalarSubmodule M ν : Set (Lp ℂ 2 ν)) hD_dense ?_ w
  intro φ_lp hφ_mem
  let φ : SmoothScalarSubmodule M ν := ⟨φ_lp, hφ_mem⟩
  set f := smRep M φ
  have hf_sm := smRep_smooth M φ
  obtain ⟨B, hB_pos, hB⟩ := exists_bound_of_isSmoothCompactScalar M hne hf_sm
  have hf_m : Measurable f := (continuous_of_isSmoothCompactScalar M hf_sm).measurable
  have hf_ae : lpMeasRep M φ.1 =ᵐ[ν] f := (lpMeasRep_ae_eq M φ.1).symm.trans (smRep_ae_eq M φ)
  have hf_lp : MemLp f 2 ν := (Lp.memLp φ.1).ae_eq (smRep_ae_eq M φ)
  -- Pointwise convergence `rawMollify (ε ℓ) f z → f z` at EVERY `z : UnitTangent M`!
  have hpt_tend : ∀ z : UnitTangent M,
      Tendsto (fun ℓ => rawMollify M hne (hε_pos ℓ) f z) atTop (𝓝 (f z)) := by
    intro z
    set p := utProj M z
    have hdist_pos : 0 < distToSigma M p := by
      exact regularScale_pos M.core.isClosed_Sigma p.2
    have hev_D : ∀ᶠ ℓ in atTop, p ∈ mollD M hne (ε ℓ) := by
      have h1 : Tendsto (fun ℓ => ((mollK M hne : ℝ) - 2) * ε ℓ) atTop (𝓝 0) := by
        simpa using hε_zero.const_mul ((mollK M hne : ℝ) - 2)
      exact (tendsto_order.mp h1).2 (distToSigma M p) hdist_pos
    set c := frameChart M p; have hc := frameChart_mem M p; have hsrc := mem_frameChart_source M p
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcont_at : ContinuousOn (fun y : EuclideanVec d => chartExtScalar M c hc f y (frameVel M z).1) c.target :=
      (hf_sm.2 c hc).continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun y hy =>
        ⟨hy, fun h0 => by
          have h0' : (frameVel M z).1 = 0 := h0
          have := mem_sphere_zero_iff_norm.mp (frameVel M z).2; rw [h0', norm_zero] at this; norm_num at this⟩
    have hcont_c : ContinuousAt (fun y : EuclideanVec d => chartExtScalar M c hc f y (frameVel M z).1) (c.toFun p.1) :=
      hcont_at.continuousAt (c.isOpen_target.mem_nhds (c.mapsTo hsrc))
    obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont_c (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, hsub_c⟩ := Metric.isOpen_iff.mp c.isOpen_source p.1 hsrc
    set δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_zero δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_D
    refine ⟨max N₁ N₂, fun ℓ hℓ => ?_⟩
    have hε4 : 0 < 4 * ε ℓ := mul_pos (by norm_num) (hε_pos ℓ)
    have hε_lt : ε ℓ < δ := by
      have h1 := hN₁ ℓ (le_trans (le_max_left _ _) hℓ)
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos ℓ)] at h1
    have hpD : p ∈ mollD M hne (ε ℓ) := hN₂ ℓ (le_trans (le_max_right _ _) hℓ)
    set hb := ballAtD M hne (hε_pos ℓ) hpD
    have h0_4 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := Metric.mem_ball_self hε4
    have hpt0_val : (ballPt M hb 0 h0_4).1 = p.1 := by
      change ((ballIso M hb).symm ⟨0, h0_4⟩).1 = p.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
    set w₀ := (ballTrivInv M hb z (Metric.mem_ball_self hε4)).2
    have hball_in_c : ∀ ξ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (ε ℓ)),
        (ballPt M hb ξ (Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ)).1 ∈ c.source := by
      intro ξ hξ
      have hd1 : dist (ballPt M hb ξ (Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ)).1 p.1 < ε ℓ := by
        have h1 := ballIso_symm_dist M hb ⟨ξ, Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ⟩ ⟨0, h0_4⟩
        have h0_eq : ((ballIso M hb).symm ⟨0, h0_4⟩).1 = p.1 := hpt0_val
        rw [h0_eq] at h1
        exact h1.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hξ)
      exact hsub_c (Metric.mem_ball.mpr (lt_trans hd1 (lt_of_lt_of_le hε_lt (min_le_right _ _))))
    obtain ⟨Q₀, hQ₀⟩ := ballChart_global_affine_on_subball M hb (hε_pos ℓ) (by linarith [hε_pos ℓ]) hc hball_in_c
    have hQ₀w : orthSphereMap Q₀ w₀ = frameVel M z := by
      have h1 := utChartEquiv_ballTrivMk M hb h0_4 hc (hball_in_c 0 (Metric.mem_ball_self (hε_pos ℓ))) w₀
      have hmk := ballTrivMk_ballTrivInv M hb z (Metric.mem_ball_self hε4)
      have hrot0 := (hQ₀ 0 (Metric.mem_ball_self (hε_pos ℓ))).2
      rw [hrot0] at h1
      have hsub_z : (⟨ballTrivMk M hb 0 h0_4 w₀, hball_in_c 0 (Metric.mem_ball_self (hε_pos ℓ))⟩ :
          { u : UnitTangent M // (utProj M u).1 ∈ c.source }) = ⟨z, hsrc⟩ := by
        apply Subtype.ext
        have hy0 : (ballTrivInv M hb z (Metric.mem_ball_self hε4)).1 = 0 := by
          change (ballIso M hb ⟨p.1, _⟩).1 = 0; rw [ballIso_center M hb]
        have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε ℓ)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε ℓ)),
            a₁ = a₂ → ballTrivMk M hb a₁ h₁ w₀ = ballTrivMk M hb a₂ h₂ w₀ := by rintro a₁ _ _ _ rfl; rfl
        exact (hcongr 0 _ _ _ hy0.symm).trans hmk
      rw [hsub_z] at h1; exact h1.symm
    have hfz_eq : f z = chartExtScalar M c hc f (c.toFun p.1) (frameVel M z).1 := by
      rw [chartExtScalar_unit M c hc f (c.mapsTo hsrc) (frameVel M z)]
      exact congrArg f (utChartInv_utChartFwd M c hc z hsrc).symm
    have hclose_ξ : ∀ ξ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (ε ℓ)),
        ‖f (ballTrivMk M hb ξ (Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ) w₀) - f z‖ < η / 2 := by
      intro ξ hξ
      have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ
      obtain ⟨heq_c, hrot_c⟩ := hQ₀ ξ hξ
      have hmk_eq : ballTrivMk M hb ξ hξ4 w₀ =
          utChartInv M c hc (orthApply Q₀ ξ + c.toFun p.1) (by rw [← heq_c]; exact c.mapsTo (hball_in_c ξ hξ)) (frameVel M z) := by
        rw [ballTrivMk_eq_utMk M hb hξ4 hc (hball_in_c ξ hξ), hrot_c, hQ₀w]
        unfold utChartInv; apply Quotient.sound
        refine ⟨Subtype.ext ?_, by rw [chartRot_self M hc (hball_in_c ξ hξ)]; exact Subtype.ext rfl⟩
        change (ballPt M hb ξ hξ4).1 = c.invFun (orthApply Q₀ ξ + c.toFun p.1)
        rw [← heq_c, c.left_inv _ (hball_in_c ξ hξ)]
      rw [hmk_eq, ← chartExtScalar_unit M c hc f (by rw [← heq_c]; exact c.mapsTo (hball_in_c ξ hξ)) (frameVel M z), hfz_eq]
      rw [← dist_eq_norm]
      refine hclose ?_
      rw [dist_eq_norm, add_sub_cancel_right, haar_orthApply_norm]
      exact lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hξ) (lt_of_lt_of_le hε_lt (min_le_left _ _))
    -- Estimate `‖rawMollify (ε ℓ) f z - f z‖ ≤ η / 2 < η`!
    unfold rawMollify; rw [dite_eq_left hpD]; dsimp only
    have hfz_int : f z = ∫ ξ : EuclideanVec d, ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) * f z := by
      rw [integral_mul_const,
        show (fun ξ : EuclideanVec d => ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ)) =
          fun ξ => Complex.ofRealCLM (scaledBump d (ε ℓ) ξ) from rfl,
        Complex.ofRealCLM.integral_comp_comm
          ((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d (hε_pos ℓ))),
        integral_scaledBump d (hε_pos ℓ)]
      simp
    have hsub_int : (∫ ξ : EuclideanVec d, if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then
          ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) * f (ballTrivMk M hb ξ hξ w₀) else 0) - f z =
        ∫ ξ : EuclideanVec d, ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) *
          ((if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then f (ballTrivMk M hb ξ hξ w₀) else 0) - f z) := by
      have hρ_int : Integrable (fun ξ : EuclideanVec d => ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) * f z) volume :=
        ((Complex.continuous_ofReal.comp (contDiff_scaledBump d (ε ℓ)).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_scaledBump d (hε_pos ℓ)).comp_left (by simp))).mul_const _
      have h1_int : Integrable (fun ξ : EuclideanVec d => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then
            ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) * f (ballTrivMk M hb ξ hξ w₀) else 0) volume := by
        have hm1 : AEStronglyMeasurable (fun ξ : EuclideanVec d => if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then
            ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) * f (ballTrivMk M hb ξ hξ w₀) else 0) volume := by
          have hm := (Complex.continuous_ofReal.comp (contDiff_scaledBump d (ε ℓ)).continuous).measurable.mul
            (measurable_ballTrivPullback_slice M hb hf_m w₀)
          exact hm.aestronglyMeasurable.congr (Eventually.of_forall fun ξ => by
            rw [Pi.mul_apply]; dsimp only [Function.comp_apply]
            by_cases hξ : ξ ∈ Metric.ball 0 (4 * ε ℓ)
            · rw [dite_eq_left hξ, dite_eq_left hξ]
            · rw [dite_eq_right hξ, dite_eq_right hξ, mul_zero])
        refine (((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_scaledBump d (hε_pos ℓ))).const_mul B).mono' hm1 (Eventually.of_forall fun ξ => ?_)
        split_ifs with hξ
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d (hε_pos ℓ) ξ), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB _) (scaledBump_nonneg d (hε_pos ℓ) ξ)
        · rw [norm_zero]; exact mul_nonneg hB_pos.le (scaledBump_nonneg d (hε_pos ℓ) ξ)
      conv_lhs => rhs; rw [hfz_int]
      rw [← integral_sub h1_int hρ_int]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; split_ifs <;> ring)
    rw [dist_eq_norm, hsub_int]
    have hdom_int : Integrable (fun ξ : EuclideanVec d => (η / 2) * scaledBump d (ε ℓ) ξ) volume :=
      ((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d (hε_pos ℓ))).const_mul _
    have hle_pt : ∀ ξ : EuclideanVec d,
        ‖((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) *
          ((if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then f (ballTrivMk M hb ξ hξ w₀) else 0) - f z)‖ ≤
        (η / 2) * scaledBump d (ε ℓ) ξ := fun ξ => by
      by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (ε ℓ)
      · have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ
        rw [dite_eq_left hξ4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d (hε_pos ℓ) ξ), mul_comm]
        exact mul_le_mul_of_nonneg_right (hclose_ξ ξ hξ).le (scaledBump_nonneg d (hε_pos ℓ) ξ)
      · have hge : ε ℓ ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        rw [scaledBump_eq_zero_of_ge d (hε_pos ℓ) hge]; simp
    have hnorm_le : ‖∫ ξ : EuclideanVec d, ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) *
          ((if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then f (ballTrivMk M hb ξ hξ w₀) else 0) - f z)‖ ≤
        η / 2 := by
      have hint_sub : Integrable (fun ξ : EuclideanVec d => ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) *
            ((if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then f (ballTrivMk M hb ξ hξ w₀) else 0) - f z)) volume :=
        hdom_int.mono'
          ((Complex.continuous_ofReal.comp (contDiff_scaledBump d (ε ℓ)).continuous).aestronglyMeasurable.mul
            ((measurable_ballTrivPullback_slice M hb hf_m w₀).aestronglyMeasurable.sub aestronglyMeasurable_const))
          (Eventually.of_forall hle_pt)
      calc _ ≤ ∫ ξ : EuclideanVec d, ‖((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) *
              ((if hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) then f (ballTrivMk M hb ξ hξ w₀) else 0) - f z)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : EuclideanVec d, (η / 2) * scaledBump d (ε ℓ) ξ :=
            integral_mono hint_sub.norm hdom_int hle_pt
        _ = η / 2 := by rw [integral_const_mul, integral_scaledBump d (hε_pos ℓ), mul_one]
    linarith
  -- Dominated convergence in `L²(ν)`!
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tend : Tendsto (fun ℓ => ‖T ℓ φ.1‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_sq : ∀ ℓ, ‖T ℓ φ.1‖ ^ 2 = ∫ z : UnitTangent M, ‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ^ 2 ∂ν := fun ℓ => by
      have hae : (T ℓ φ.1 : UnitTangent M → ℂ) =ᵐ[ν] fun z => rawMollify M hne (hε_pos ℓ) f z - f z := by
        have hc := rawMollify_ae_congr M hne hν_chart (hε_pos ℓ) (measurable_lpMeasRep M φ.1) hf_m
          (memLp_lpMeasRep M φ.1) hf_lp hf_ae
        filter_upwards [Lp.coeFn_sub (mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) φ.1) φ.1,
          mollifyOp_coeFn M hne hν_chart (hε_pos ℓ) φ.1, hc, smRep_ae_eq M φ] with z h1 h2 h3 h4
        change (mollifyOp M hne hν_chart (ε ℓ) (hε_pos ℓ) φ.1 - φ.1 : Lp ℂ 2 ν) z = _
        rw [h1, Pi.sub_apply, h2, h3, h4]
      rw [← Complex.ofReal_inj]
      have hi := L2.inner_def (𝕜 := ℂ) (T ℓ φ.1) (T ℓ φ.1)
      have hs : ⟪T ℓ φ.1, T ℓ φ.1⟫_ℂ = ((‖T ℓ φ.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [← hs, hi]
      have h3 : (fun z => ⟪(T ℓ φ.1 : UnitTangent M → ℂ) z, (T ℓ φ.1 : UnitTangent M → ℂ) z⟫_ℂ) =ᵐ[ν]
          fun z => ((‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hae] with z hz
        rw [hz, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [integral_congr_ae h3]
      have hint_sq : Integrable (fun z => ‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ^ 2) ν :=
        ((Lp.memLp (T ℓ φ.1)).integrable_norm_pow (by norm_num)).congr (by
          filter_upwards [hae] with z hz; exact congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)
      exact Complex.ofRealCLM.integral_comp_comm hint_sq
    simp_rw [hnorm_sq]
    have hdom : ∀ ℓ, ∀ᵐ z ∂ν, ‖‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ^ 2‖ ≤ (2 * B) ^ 2 := fun ℓ => by
      have hbound_moll : ∀ᵐ z ∂ν, ‖rawMollify M hne (hε_pos ℓ) f z‖ ≤ B := by
        have hc := rawMollify_ae_congr M hne hν_chart (hε_pos ℓ) (measurable_lpMeasRep M φ.1) hf_m
          (memLp_lpMeasRep M φ.1) hf_lp hf_ae
        have hm := mollifyOp_ae_norm_le M hne hν_chart (hε_pos ℓ) hB_pos.le
          (show ∀ᵐ z ∂ν, ‖φ.1 z‖ ≤ B by filter_upwards [smRep_ae_eq M φ] with z hz; rw [hz]; exact hB z)
        filter_upwards [mollifyOp_coeFn M hne hν_chart (hε_pos ℓ) φ.1, hc, hm] with z h1 h2 h3
        rwa [h1, h2] at h3
      filter_upwards [hbound_moll] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [hB z])
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hlim_0 := tendsto_integral_of_dominated_convergence (f := fun _ : UnitTangent M => (0 : ℝ))
      (fun _ : UnitTangent M => (2 * B) ^ 2)
      (fun ℓ => (show Measurable (fun z => ‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ^ 2) from
        ((measurable_rawMollify M hne (hε_pos ℓ) hf_m).sub hf_m).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _) hdom
      (Eventually.of_forall fun z => by
        have h1 : Tendsto (fun ℓ => ‖rawMollify M hne (hε_pos ℓ) f z - f z‖ ^ 2) atTop (𝓝 (‖f z - f z‖ ^ 2)) :=
          ((hpt_tend z).sub tendsto_const_nhds).norm.pow 2
        simpa using h1)
    rw [integral_zero] at hlim_0; exact hlim_0
  have hrt : Tendsto (fun ℓ => Real.sqrt (‖T ℓ φ.1‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Real.sqrt_sq (norm_nonneg _)] using hrt

include hne hν_chart in
/-- **Lemma 2.5(d), Strong `L²` convergence of `mollifyVecOp`:**
    For any `ε : ℕ → ℝ` with `ε ℓ > 0` and `ε ℓ → 0`, `mollifyVecOp (ε ℓ) G → G` in `Lp ℂ^d 2 ν`! -/
theorem mollifyVecOp_tendsto_L2 {ε : ℕ → ℝ} (hε_pos : ∀ ℓ, 0 < ε ℓ) (hε_zero : Tendsto ε atTop (𝓝 0))
    (G : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :
    Tendsto (fun ℓ => mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) G) atTop (𝓝 G) := by
  haveI : NeZero d := neZero_of_two_le hd
  rw [← tendsto_sub_nhds_zero_iff]
  let T : ℕ → Lp (EuclideanSpace ℂ (Fin d)) 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν := fun ℓ =>
    mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) - ContinuousLinearMap.id ℂ _
  have hT_norm : ∀ ℓ, ‖T ℓ‖ ≤ 2 := fun ℓ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    change ‖mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u - u‖ ≤ 2 * ‖u‖
    calc ‖mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u - u‖
        ≤ ‖mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (mollifyVecOp_norm_le M hne hν_chart (hε_pos ℓ) u) le_rfl
      _ = 2 * ‖u‖ := by ring
  -- Dense submodule `D_vec`: span of smooth compactly supported chart vector fields!
  -- Specifically, `G_gen c hc φ p a z := (chartTensorFn c φ p z) • orthApplyC (frameToChartRot c z)⁻¹ (e_a)`!
  let genFn : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (_ : c ∈ M.charts),
      (EuclideanVec d → ℂ) → MvPolynomial (Fin d) ℂ → Fin d → UnitTangent M → EuclideanSpace ℂ (Fin d) :=
    fun c hc φ p a z =>
      if _ : (utProj M z).1 ∈ c.source then
        chartTensorFn M c hc φ p z • orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))
      else 0
  have hgen_m : ∀ c hc φ (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
      (hφ_sub : tsupport φ ⊆ c.target) p a, Measurable (genFn c hc φ p a) := by
    intro c hc φ hφ_cd hφ_supp hφ_sub p a
    have hct_m : Measurable (chartTensorFn M c hc φ p) :=
      (continuous_of_isSmoothCompactScalar M (isSmoothCompactScalar_chartTensorFn M hne c hc hφ_cd hφ_supp hφ_sub p)).measurable
    -- Partition by `frameIdx M (utProj z) = k`, where `frameToChartRot c z = chartRot (atlasSeq k) c (utProj z)` is locally constant!
    let pieceZ : ℕ → Set (UnitTangent M) := fun k =>
      { z | (utProj M z).1 ∈ ((atlasSeq M k).source \ ⋃ j < k, (atlasSeq M j).source) ∩ c.source }
    have hpZ_m : ∀ k, MeasurableSet (pieceZ k) := fun k =>
      (continuous_subtypeVal.comp (continuous_utProj M)).measurable
        (((atlasSeq M k).isOpen_source.measurableSet.diff
          (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (atlasSeq M j).isOpen_source.measurableSet)).inter
          c.isOpen_source.measurableSet)
    have hpiece_m : ∀ k, Measurable ((pieceZ k).indicator (genFn c hc φ p a)) := fun k => by
      set ck := atlasSeq M k; have hck := atlasSeq_mem M k
      let f_k : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
        if _ : (utProj M z).1 ∈ ck.source ∩ c.source then
          chartTensorFn M c hc φ p z • orthApplyC (chartRot M ck c (utProj M z).1)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))
        else 0
      have hfk_m : Measurable f_k := by
        have hloc : ∀ q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source },
            ∃ δ > 0, Metric.ball q.1 δ ⊆ ck.source ∩ c.source ∧
              ∀ z : UnitTangent M, (utProj M z).1 ∈ Metric.ball q.1 δ →
                f_k z = chartTensorFn M c hc φ p z • orthApplyC (chartRot M ck c q.1)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) := by
          rintro ⟨q, hq⟩
          obtain ⟨δ, hδ, hsub, hconst⟩ := chartRot_locally_const M hck hc hq
          refine ⟨δ, hδ, hsub, fun z hz => ?_⟩
          dsimp only [f_k]; rw [dite_eq_left (hsub hz), hconst _ hz]
        obtain ⟨Sw, hSw_count, hSw_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
          (fun q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source } => Metric.ball q.1 (Classical.choose (hloc q)))
          (fun _ => Metric.isOpen_ball)
        by_cases hSw_empty : Sw = ∅
        · have h0 : f_k = fun _ => 0 := funext fun z => by
            have hnot : (utProj M z).1 ∉ ck.source ∩ c.source := fun hm => by
              have h1 : (utProj M z).1 ∈ ⋃ q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source },
                  Metric.ball q.1 (Classical.choose (hloc q)) :=
                Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hm⟩, Metric.mem_ball_self (Classical.choose_spec (hloc ⟨(utProj M z).1, hm⟩)).1⟩
              rw [← hSw_cov, hSw_empty, Set.biUnion_empty] at h1; exact h1
            dsimp only [f_k]; rw [dite_eq_right hnot]
          rw [h0]; exact measurable_const
        · obtain ⟨qseq, hqseq⟩ := hSw_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hSw_empty)
          let W_n : ℕ → Set M.core.Carrier := fun j => Metric.ball (qseq j).1 (Classical.choose (hloc (qseq j)))
          let F_n : ℕ → Set (UnitTangent M) := fun j => { z | (utProj M z).1 ∈ W_n j \ ⋃ i < j, W_n i }
          have hFn_m : ∀ j, MeasurableSet (F_n j) := fun j =>
            (continuous_subtypeVal.comp (continuous_utProj M)).measurable
              (Metric.isOpen_ball.measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => Metric.isOpen_ball.measurableSet))
          have hpfk : ∀ j, Measurable ((F_n j).indicator f_k) := fun j => by
            have heq : (F_n j).indicator f_k = (F_n j).indicator (fun z =>
                chartTensorFn M c hc φ p z • orthApplyC (chartRot M ck c (qseq j).1)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))) := by
              ext z b; by_cases hz : z ∈ F_n j
              · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, (Classical.choose_spec (hloc (qseq j))).2.2 z hz.1]
              · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
            rw [heq]; exact (hct_m.smul measurable_const).indicator (hFn_m j)
          have hlim : ∀ z, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (F_n j).indicator f_k z) atTop (𝓝 (f_k z)) := by
            intro z; by_cases hz : (utProj M z).1 ∈ ck.source ∩ c.source
            · have hmemW : (utProj M z).1 ∈ ⋃ j : ℕ, W_n j := by
                have h1 : (utProj M z).1 ∈ ⋃ q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source },
                    Metric.ball q.1 (Classical.choose (hloc q)) :=
                  Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hz⟩, Metric.mem_ball_self (Classical.choose_spec (hloc ⟨(utProj M z).1, hz⟩)).1⟩
                rw [← hSw_cov, hqseq, Set.biUnion_range] at h1; exact h1
              rw [Set.mem_iUnion] at hmemW; let j₀ := Nat.find hmemW
              have hj₀ : z ∈ F_n j₀ := ⟨Nat.find_spec hmemW, by simp only [Set.mem_iUnion, not_exists]; exact fun i hi => Nat.find_min hmemW hi⟩
              refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
              rw [Finset.sum_eq_single j₀]
              · exact Set.indicator_of_mem hj₀ _
              · intro j _ hne'; refine Set.indicator_of_notMem (fun hj => ?_) _
                rcases lt_or_gt_of_ne hne' with hlt | hgt
                · exact Nat.find_min hmemW hlt hj.1
                · exact hj.2 (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hgt, Nat.find_spec hmemW⟩⟩)
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
            · have h0 : f_k z = 0 := by dsimp only [f_k]; rw [dite_eq_right hz]
              rw [h0]
              refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun j _ => ?_
              exact Set.indicator_of_notMem (fun (hj : z ∈ F_n j) => hz ((Classical.choose_spec (hloc (qseq j))).2.1 hj.1)) _
          exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun j _ => hpfk j) (tendsto_pi_nhds.mpr hlim)
      have heq_ind : (pieceZ k).indicator (genFn c hc φ p a) = (pieceZ k).indicator f_k := by
        ext z b; by_cases hz : z ∈ pieceZ k
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          have hidx : frameIdx M (utProj M z) = k := by
            unfold frameIdx; rw [Nat.find_eq_iff]
            exact ⟨hz.1.1, fun j hj hmem => hz.1.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hmem⟩⟩)⟩
          have hfc : frameChart M (utProj M z) = ck := by unfold frameChart; rw [hidx]
          dsimp only [genFn, f_k]; rw [dite_eq_left hz.2, dite_eq_left ⟨hz.1.1, hz.2⟩]
          unfold frameToChartRot; rw [hfc]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      rw [heq_ind]; exact hfk_m.indicator (hpZ_m k)
    have hlim_all : ∀ z, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (pieceZ k).indicator (genFn c hc φ p a) z)
        atTop (𝓝 (genFn c hc φ p a z)) := by
      intro z; by_cases hzc : (utProj M z).1 ∈ c.source
      · set k₀ := frameIdx M (utProj M z)
        have hk₀ : z ∈ pieceZ k₀ :=
          ⟨⟨mem_frameChart_source M (utProj M z), by
            simp only [Set.mem_iUnion, not_exists]; exact fun j hj => Nat.find_min (atlasSeq_cover M (utProj M z)) hj⟩, hzc⟩
        refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN => ?_
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hk₀ _
        · intro k _ hne'; refine Set.indicator_of_notMem (fun hk => ?_) _
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact Nat.find_min (atlasSeq_cover M (utProj M z)) hlt hk.1.1
          · exact hk.1.2 (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨hgt, mem_frameChart_source M (utProj M z)⟩⟩)
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have h0 : genFn c hc φ p a z = 0 := by dsimp only [genFn]; rw [dite_eq_right hzc]
        rw [h0]; refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun k _ => ?_
        exact Set.indicator_of_notMem (fun (hk : z ∈ pieceZ k) => hzc hk.2) _
    exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun k _ => hpiece_m k) (tendsto_pi_nhds.mpr hlim_all)
  have hgen_mem : ∀ c hc φ (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
      (hφ_sub : tsupport φ ⊆ c.target) p a, MemLp (genFn c hc φ p a) 2 ν := by
    intro c hc φ hφ_cd hφ_supp hφ_sub p a
    obtain ⟨B, _, hB⟩ := exists_bound_of_isSmoothCompactScalar M hne (isSmoothCompactScalar_chartTensorFn M hne c hc hφ_cd hφ_supp hφ_sub p)
    refine (memLp_const B).of_le (hgen_m c hc φ hφ_cd hφ_supp hφ_sub p a).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    dsimp only [genFn]; split_ifs
    · rw [norm_smul, (orthApplyC _).norm_map]
      have he1 : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Pi.single_eq_of_ne hba]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))]
      rw [he1, mul_one]; exact (hB z).trans (le_abs_self B)
    · rw [norm_zero]; exact norm_nonneg B
  let genSet : Set (Lp (EuclideanSpace ℂ (Fin d)) 2 ν) :=
    { u | ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
        (φ : EuclideanVec d → ℂ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target)
        (p : MvPolynomial (Fin d) ℂ) (a : Fin d),
        u = (hgen_mem c hc φ hφ_cd hφ_supp hφ_sub p a).toLp (genFn c hc φ p a) }
  let D_vec : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin d)) 2 ν) := Submodule.span ℂ genSet
  have hD_dense : Dense (D_vec : Set (Lp (EuclideanSpace ℂ (Fin d)) 2 ν)) := by
    rw [dense_iff_closure_eq]
    -- Show `D_vec.topologicalClosure = ⊤` by showing any `F ⊥ D_vec` equals `0`!
    have hcl_top : D_vec.topologicalClosure = ⊤ := by
      haveI : CompleteSpace D_vec.topologicalClosure := D_vec.isClosed_topologicalClosure.completeSpace_coe
      rw [eq_top_iff]; intro F _
      have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := D_vec.topologicalClosure) F
      set F_orth := (D_vec.topologicalClosureᗮ).starProjection F
      suffices h0 : F_orth = 0 by
        have h1 : (D_vec.topologicalClosure).starProjection F = F := by
          have := hdecomp; rw [h0, add_zero] at this; exact this
        rw [← h1]; exact Submodule.starProjection_apply_mem _ F
      have horth_gen : ∀ u ∈ genSet, ⟪u, F_orth⟫_ℂ = 0 := fun u hu =>
        (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ F) u
          (D_vec.le_topologicalClosure (Submodule.subset_span hu))
      -- Show `vecChartPullback M c hc F_orth = 0` a.e. for EVERY chart `c ∈ M.charts`!
      have hchart0 : ∀ c hc, ∀ᵐ q ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
          vecChartPullback M c hc F_orth q = 0 := fun c hc => by
        -- For every `a : Fin d`, `q ↦ (vecChartPullback c F_orth q).ofLp a` is orthogonal to `chartHarmSpan c`!
        have hcoord0 : ∀ a : Fin d, ∀ᵐ q ∂((volume.restrict c.target).prod (sphereProbMeasure d)),
            (vecChartPullback M c hc F_orth q).ofLp a = 0 := fun a => by
          -- Form the scalar function `F_a ∈ Lp ℂ 2 ν` equal to `(vecChartPullback c F_orth).ofLp a` on `c.source` and `0` off `c.source`!
          let F_a_fn : UnitTangent M → ℂ := fun z =>
            if _ : (utProj M z).1 ∈ c.source then (orthApplyC (frameToChartRot M c z) (F_orth z)).ofLp a else 0
          have hFa_mem : MemLp F_a_fn 2 ν := by
            -- Pull back from `F_orth` using `vecChartPullback` or `hgen_m`? Actually `F_a_fn` is `aestronglyMeasurable` by chart measurability!
            -- Even simpler: prove `⟪u, F_a⟫ = 0` directly on `L²(μc)` via `chartHarmSpan`?
            -- Wait: on `(volume.restrict c.target).prod (sphereProbMeasure d)`, we ALREADY know `F_c_a ∈ L²(μc)`!
            -- And `⟪φ ⊗ p, F_c_a⟫_{L²(μc)} = (Vol M) * ⟪gen c φ p a, F_orth⟫_ℂ = 0`!
            -- So `F_c_a = 0` a.e. on `μc` by pushing `F_c_a` to `L²(SM°, ν)` and using `dense_chartHarmTensorSpan`?
            -- Wait: pushing `F_c_a` to `L²(SM°, ν)` IS `F_a_fn`, whose measurability is identical to `hgen_m`!
            -- Actually, let's check: `F_a_fn z = ⟪orthApplyC (frameToChartRot c z)⁻¹ (e_a), F_orth z⟫_ℂ` on `c.source`,
            -- so `F_a_fn` is measurable because `z ↦ if z ∈ c.source then orthApplyC (frameToChartRot c z)⁻¹ (e_a) else 0` is measurable!
            have he_m : Measurable (fun z : UnitTangent M =>
                if _ : (utProj M z).1 ∈ c.source then
                  orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0) := by
              -- Use the exact same `atlasSeq` decomposition as `hgen_m`!
              let pieceZ : ℕ → Set (UnitTangent M) := fun k =>
                { z | (utProj M z).1 ∈ ((atlasSeq M k).source \ ⋃ j < k, (atlasSeq M j).source) ∩ c.source }
              have hpZ_m : ∀ k, MeasurableSet (pieceZ k) := fun k =>
                (continuous_subtypeVal.comp (continuous_utProj M)).measurable
                  (((atlasSeq M k).isOpen_source.measurableSet.diff
                    (MeasurableSet.biUnion (Set.to_countable _) fun j _ => (atlasSeq M j).isOpen_source.measurableSet)).inter
                    c.isOpen_source.measurableSet)
              have hpiece_m : ∀ k, Measurable ((pieceZ k).indicator fun z : UnitTangent M =>
                  if _ : (utProj M z).1 ∈ c.source then
                    orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0) := fun k => by
                set ck := atlasSeq M k; have hck := atlasSeq_mem M k
                let f_k : UnitTangent M → EuclideanSpace ℂ (Fin d) := fun z =>
                  if _ : (utProj M z).1 ∈ ck.source ∩ c.source then
                    orthApplyC (chartRot M ck c (utProj M z).1)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0
                have hfk_m : Measurable f_k := by
                  have hloc : ∀ q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source },
                      ∃ δ > 0, Metric.ball q.1 δ ⊆ ck.source ∩ c.source ∧
                        ∀ z : UnitTangent M, (utProj M z).1 ∈ Metric.ball q.1 δ →
                          f_k z = orthApplyC (chartRot M ck c q.1)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) := by
                    rintro ⟨q, hq⟩; obtain ⟨δ, hδ, hsub, hconst⟩ := chartRot_locally_const M hck hc hq
                    exact ⟨δ, hδ, hsub, fun z hz => by dsimp only [f_k]; rw [dite_eq_left (hsub hz), hconst _ hz]⟩
                  obtain ⟨Sw, hSw_count, hSw_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
                    (fun q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source } => Metric.ball q.1 (Classical.choose (hloc q)))
                    (fun _ => Metric.isOpen_ball)
                  by_cases hSw_empty : Sw = ∅
                  · have h0 : f_k = fun _ => 0 := funext fun z => by
                      have hnot : (utProj M z).1 ∉ ck.source ∩ c.source := fun hm => by
                        have h1 : (utProj M z).1 ∈ ⋃ q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source },
                            Metric.ball q.1 (Classical.choose (hloc q)) :=
                          Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hm⟩, Metric.mem_ball_self (Classical.choose_spec (hloc ⟨(utProj M z).1, hm⟩)).1⟩
                        rw [← hSw_cov, hSw_empty, Set.biUnion_empty] at h1; exact h1
                      dsimp only [f_k]; rw [dite_eq_right hnot]
                    rw [h0]; exact measurable_const
                  · obtain ⟨qseq, hqseq⟩ := hSw_count.exists_eq_range (Set.ne_empty_iff_nonempty.mp hSw_empty)
                    let W_n : ℕ → Set M.core.Carrier := fun j => Metric.ball (qseq j).1 (Classical.choose (hloc (qseq j)))
                    let F_n : ℕ → Set (UnitTangent M) := fun j => { z | (utProj M z).1 ∈ W_n j \ ⋃ i < j, W_n i }
                    have hFn_m : ∀ j, MeasurableSet (F_n j) := fun j =>
                      (continuous_subtypeVal.comp (continuous_utProj M)).measurable
                        (Metric.isOpen_ball.measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => Metric.isOpen_ball.measurableSet))
                    have hpfk : ∀ j, Measurable ((F_n j).indicator f_k) := fun j => by
                      have heq : (F_n j).indicator f_k = (F_n j).indicator (fun _ =>
                          orthApplyC (chartRot M ck c (qseq j).1)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))) := by
                        ext z b; by_cases hz : z ∈ F_n j
                        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, (Classical.choose_spec (hloc (qseq j))).2.2 z hz.1]
                        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
                      rw [heq]; exact measurable_const.indicator (hFn_m j)
                    have hlim : ∀ z, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (F_n j).indicator f_k z) atTop (𝓝 (f_k z)) := by
                      intro z; by_cases hz : (utProj M z).1 ∈ ck.source ∩ c.source
                      · have hmemW : (utProj M z).1 ∈ ⋃ j : ℕ, W_n j := by
                          have h1 : (utProj M z).1 ∈ ⋃ q : { q : M.core.Carrier // q ∈ ck.source ∩ c.source },
                              Metric.ball q.1 (Classical.choose (hloc q)) :=
                            Set.mem_iUnion.mpr ⟨⟨(utProj M z).1, hz⟩, Metric.mem_ball_self (Classical.choose_spec (hloc ⟨(utProj M z).1, hz⟩)).1⟩
                          rw [← hSw_cov, hqseq, Set.biUnion_range] at h1; exact h1
                        rw [Set.mem_iUnion] at hmemW; let j₀ := Nat.find hmemW
                        have hj₀ : z ∈ F_n j₀ := ⟨Nat.find_spec hmemW, by simp only [Set.mem_iUnion, not_exists]; exact fun i hi => Nat.find_min hmemW hi⟩
                        refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
                        rw [Finset.sum_eq_single j₀]
                        · exact Set.indicator_of_mem hj₀ _
                        · intro j _ hne'; refine Set.indicator_of_notMem (fun hj => ?_) _
                          rcases lt_or_gt_of_ne hne' with hlt | hgt
                          · exact Nat.find_min hmemW hlt hj.1
                          · exact hj.2 (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hgt, Nat.find_spec hmemW⟩⟩)
                        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                      · have h0 : f_k z = 0 := by dsimp only [f_k]; rw [dite_eq_right hz]
                        rw [h0]; refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun j _ => ?_
                        exact Set.indicator_of_notMem (fun (hj : z ∈ F_n j) => hz ((Classical.choose_spec (hloc (qseq j))).2.1 hj.1)) _
                    exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun j _ => hpfk j) (tendsto_pi_nhds.mpr hlim)
                have heq_ind : (pieceZ k).indicator (fun z : UnitTangent M =>
                    if _ : (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0) =
                    (pieceZ k).indicator f_k := by
                  ext z b; by_cases hz : z ∈ pieceZ k
                  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
                    have hidx : frameIdx M (utProj M z) = k := by
                      unfold frameIdx; rw [Nat.find_eq_iff]
                      exact ⟨hz.1.1, fun j hj hmem => hz.1.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hmem⟩⟩)⟩
                    have hfc : frameChart M (utProj M z) = ck := by unfold frameChart; rw [hidx]
                    dsimp only [f_k]; rw [dite_eq_left hz.2, dite_eq_left ⟨hz.1.1, hz.2⟩]
                    unfold frameToChartRot; rw [hfc]
                  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
                rw [heq_ind]; exact hfk_m.indicator (hpZ_m k)
              have hlim_all : ∀ z, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (pieceZ k).indicator (fun z : UnitTangent M =>
                    if _ : (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0) z)
                  atTop (𝓝 (if _ : (utProj M z).1 ∈ c.source then orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0)) := by
                intro z; by_cases hzc : (utProj M z).1 ∈ c.source
                · set k₀ := frameIdx M (utProj M z)
                  have hk₀ : z ∈ pieceZ k₀ :=
                    ⟨⟨mem_frameChart_source M (utProj M z), by
                      simp only [Set.mem_iUnion, not_exists]; exact fun j hj => Nat.find_min (atlasSeq_cover M (utProj M z)) hj⟩, hzc⟩
                  refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN => ?_
                  rw [Finset.sum_eq_single k₀]
                  · exact Set.indicator_of_mem hk₀ _
                  · intro k _ hne'; refine Set.indicator_of_notMem (fun hk => ?_) _
                    rcases lt_or_gt_of_ne hne' with hlt | hgt
                    · exact Nat.find_min (atlasSeq_cover M (utProj M z)) hlt hk.1.1
                    · exact hk.1.2 (Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨hgt, mem_frameChart_source M (utProj M z)⟩⟩)
                  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                · rw [dite_eq_right hzc]
                  refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => Finset.sum_eq_zero fun k _ => ?_
                  exact Set.indicator_of_notMem (fun (hk : z ∈ pieceZ k) => hzc hk.2) _
              exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun k _ => hpiece_m k) (tendsto_pi_nhds.mpr hlim_all)
            have hFa_eq : F_a_fn = fun z => ⟪(if _ : (utProj M z).1 ∈ c.source then
                orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0), F_orth z⟫_ℂ := funext fun z => by
              dsimp only [F_a_fn]; split_ifs
              · calc (orthApplyC (frameToChartRot M c z) (F_orth z)).ofLp a
                    = ⟪WithLp.toLp 2 (Pi.single a (1 : ℂ)), orthApplyC (frameToChartRot M c z) (F_orth z)⟫_ℂ := by
                      rw [PiLp.inner_apply, Finset.sum_eq_single a]
                      · simp [RCLike.inner_apply]
                      · intro b _ hba; simp [RCLike.inner_apply, Pi.single_eq_of_ne hba]
                      · intro ha; exact absurd (Finset.mem_univ a) ha
                  _ = ⟪orthApplyC (frameToChartRot M c z) (orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))),
                        orthApplyC (frameToChartRot M c z) (F_orth z)⟫_ℂ := by rw [orthApplyC_apply_inv]
                  _ = _ := (orthApplyC (frameToChartRot M c z)).inner_map_map _ _
              · simp
            rw [hFa_eq]
            refine (Lp.memLp F_orth).of_le
              (he_m.aestronglyMeasurable.inner (Lp.aestronglyMeasurable F_orth)) (Eventually.of_forall fun z => ?_)
            have hcs := norm_inner_le_norm (𝕜 := ℂ) (if _ : (utProj M z).1 ∈ c.source then
                orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0) (F_orth z)
            have hle1 : ‖(if _ : (utProj M z).1 ∈ c.source then
                orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) else 0 : EuclideanSpace ℂ (Fin d))‖ ≤ 1 := by
              split_ifs
              · rw [(orthApplyC _).norm_map]
                have hsq : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 1 := by
                  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
                  · simp
                  · intro b _ hba; simp [Pi.single_eq_of_ne hba]
                  · intro ha; exact absurd (Finset.mem_univ a) ha
                nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))]
              · simp
            exact hcs.trans (by nlinarith [norm_nonneg (F_orth z)])
          set F_a_lp := hFa_mem.toLp F_a_fn
          -- Show `F_a_lp = 0` by checking `⟪ψ, F_a_lp⟫ = 0` for every `ψ : SmoothScalarSubmodule M ν` supported in `c`?
          -- Wait: `F_a_lp` vanishes off `c.source`! For ANY `ψ ∈ SmoothScalarSubmodule M ν`, we can multiply by a partition of unity,
          -- OR EVEN EASIER: check `⟪u, F_a_lp⟫ = 0` for every `u ∈ chartHarmSpan M j` for EVERY chart `c'`!!
          -- Wait: if `c' ≠ c`, `chartTensorLp c' φ p` might overlap `c.source`!
          -- Instead, for ANY `φ ∈ C_c^∞(c.target)` and `p ∈ homogHarmonicPoly`:
          -- `⟪chartTensorLp c φ p, F_a_lp⟫_ℂ = ⟪gen c φ p a, F_orth⟫_ℂ = 0`!
          -- By `L2.inner_def`, that means `chartPullbackFn c F_a_lp` is orthogonal in `L²(c.target × S^{d-1})` to ALL `φ(y) * p(v)`!
          -- Let's use `eq_of_inner_smoothScalarSubmodule` on `F_a_lp` multiplied by a cutoff `χ` supported in `c.source`:
          -- For EVERY `x₀ ∈ c.source` and `r₀ > 0` with `closedBall (c x₀) r₀ ⊆ c.target`, pick a bump `χ` with `χ = 1` on `ball (c x₀) (r₀/2)` and `supp χ ⊆ ball (c x₀) r₀ ⊂ c.target`.
          -- Then for ANY `ψ ∈ SmoothScalarSubmodule M ν`, `χ • ψ` is supported in `c.source`, so `⟪ψ, χ • F_a_lp⟫ = ⟪χ • ψ, F_a_lp⟫ = 0` (since `χ • ψ` is a limit of `chartTensorLp c φ p` by `projHarmonic_parseval`!!)!
          -- WAIT A SECOND!! We ALREADY have `dense_chartHarmTensorSpan` — on `c`, ANY `ψ : SmoothScalarSubmodule M ν` supported in `c.invFun '' ball y₀ r₀` is a limit of `∑_{j < J} smProjHarmonic j ψ`, and EACH `smProjHarmonic j ψ` IS A FINITE SUM `∑ α, chartTensorLp c (c_α) (harmBasisPoly d j α)` (we literally proved that in `WeakGradHarmonic.lean`!!)!
          -- Even simpler: let `g_test(z) := if z ∈ c.source then χ(c z) * F_a_lp z else 0`!
          -- Better yet: `F_a_fn` is `0` off `c.source`! For ANY `φ_c ∈ C_c^∞(c.target)` and ANY `p : MvPolynomial (Fin d) ℂ`:
          have hpair0 : ∀ (φ : EuclideanVec d → ℂ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
              (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ c.target) (p : MvPolynomial (Fin d) ℂ),
              ⟪chartTensorLp (ν := ν) M c hc hφ_cd.continuous hφ_supp hφ_sub p, F_a_lp⟫_ℂ = 0 := by
            intro φ hφ_cd hφ_supp hφ_sub p
            have hgen0 := horth_gen ((hgen_mem c hc φ hφ_cd hφ_supp hφ_sub p a).toLp (genFn c hc φ p a))
              ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, a, rfl⟩
            rw [← hgen0, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (chartTensorFn_memLp (ν := ν) M c hc hφ_cd.continuous hφ_supp hφ_sub p),
              MemLp.coeFn_toLp hFa_mem, MemLp.coeFn_toLp (hgen_mem c hc φ hφ_cd hφ_supp hφ_sub p a)] with z h1 h2 h3
            change ⟪(chartTensorFn_memLp (ν := ν) M c hc hφ_cd.continuous hφ_supp hφ_sub p).toLp _ z, F_a_lp z⟫_ℂ =
              ⟪(hgen_mem c hc φ hφ_cd hφ_supp hφ_sub p a).toLp _ z, F_orth z⟫_ℂ
            rw [h1, h2, h3]
            dsimp only [F_a_fn, genFn]
            by_cases hzc : (utProj M z).1 ∈ c.source
            · rw [dite_eq_left hzc, dite_eq_left hzc, inner_smul_left, RCLike.inner_apply, mul_comm]
              congr 1
              calc (orthApplyC (frameToChartRot M c z) (F_orth z)).ofLp a
                  = ⟪WithLp.toLp 2 (Pi.single a (1 : ℂ)), orthApplyC (frameToChartRot M c z) (F_orth z)⟫_ℂ := by
                    rw [PiLp.inner_apply, Finset.sum_eq_single a]
                    · simp [RCLike.inner_apply]
                    · intro b _ hba; simp [RCLike.inner_apply, Pi.single_eq_of_ne hba]
                    · intro ha; exact absurd (Finset.mem_univ a) ha
                _ = ⟪orthApplyC (frameToChartRot M c z) (orthApplyC (frameToChartRot M c z)⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))),
                      orthApplyC (frameToChartRot M c z) (F_orth z)⟫_ℂ := by rw [orthApplyC_apply_inv]
                _ = _ := (orthApplyC (frameToChartRot M c z)).inner_map_map _ _
            · rw [dite_eq_right hzc, dite_eq_right hzc]; simp [chartTensorFn, hzc]
          have hloc0 : ∀ y₀ ∈ c.target, ∃ r₀ > 0, Metric.closedBall y₀ r₀ ⊆ c.target ∧
              ∀ᵐ q ∂((volume.restrict (Metric.ball y₀ r₀)).prod (sphereProbMeasure d)),
                (vecChartPullback M c hc F_orth q).ofLp a = 0 := by
            intro y₀ hy₀
            obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp c.isOpen_target y₀ hy₀
            set r₀ := r₁ / 4
            have hr₀ : 0 < r₀ := by positivity
            have hcb : Metric.closedBall y₀ (2 * r₀) ⊆ c.target :=
              (Metric.closedBall_subset_ball (by change 2 * (r₁ / 4) < r₁; linarith)).trans hsub₁
            let b_cut : ContDiffBump y₀ := ⟨r₀, 2 * r₀, hr₀, by linarith⟩
            let χ_fn : UnitTangent M → ℂ := fun z =>
              if _ : (utProj M z).1 ∈ c.source then ((b_cut (c.toFun (utProj M z).1) : ℝ) : ℂ) else 0
            have hχ_sm : IsSmoothCompactScalar M χ_fn := by
              have h1 := isSmoothCompactScalar_chartTensorFn M hne c hc
                (Complex.ofRealCLM.contDiff.comp b_cut.contDiff)
                (b_cut.hasCompactSupport.comp_left (by simp))
                ((tsupport_comp_subset (by simp) _).trans ((b_cut.tsupport_eq ▸ hcb))) (1 : MvPolynomial (Fin d) ℂ)
              have heq : χ_fn = chartTensorFn M c hc (fun y => ((b_cut y : ℝ) : ℂ)) 1 := by
                ext z; dsimp only [χ_fn, chartTensorFn]; split_ifs with hzc
                · simp [homogZeroExt, evalPolyVec]
                · rfl
              rwa [heq]
            have hχF_mem : MemLp (fun z => χ_fn z * F_a_lp z) 2 ν :=
              (Lp.memLp F_a_lp).of_le
                ((continuous_of_isSmoothCompactScalar M hχ_sm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F_a_lp))
                (Eventually.of_forall fun z => by
                  rw [norm_mul]; dsimp only [χ_fn]; split_ifs
                  · rw [Complex.norm_real, Real.norm_of_nonneg b_cut.nonneg]
                    exact mul_le_of_le_one_left (norm_nonneg _) b_cut.le_one
                  · simp)
            set χF_lp := hχF_mem.toLp (fun z => χ_fn z * F_a_lp z)
            have hχF_zero : χF_lp = 0 := by
              refine eq_of_inner_smoothScalarSubmodule M hne hν_chart fun ψ => ?_
              rw [inner_zero_right]
              have hχψ_sm : IsSmoothCompactScalar M (fun z => χ_fn z * smRep M ψ z) := by
                refine ⟨?_, fun c' hc' => ?_⟩
                · obtain ⟨δ', hδ', hsupp'⟩ := hχ_sm.1
                  exact ⟨δ', hδ', fun z hz => by dsimp only; rw [hsupp' z hz, zero_mul]⟩
                · have heq_ext : Function.uncurry (chartExtScalar M c' hc' (fun z => χ_fn z * smRep M ψ z)) =
                      fun q => Function.uncurry (chartExtScalar M c' hc' χ_fn) q *
                        Function.uncurry (chartExtScalar M c' hc' (smRep M ψ)) q := by
                    ext ⟨y', w'⟩; by_cases h : y' ∈ c'.target ∧ w' ≠ 0
                    · simp [Function.uncurry, chartExtScalar, h.1, h.2]
                    · simp [Function.uncurry, chartExtScalar, h]
                  rw [heq_ext]; exact (hχ_sm.2 c' hc').mul ((smRep_smooth M ψ).2 c' hc')
              set χψ : SmoothScalarSubmodule M ν := mkSmoothScalar M _ hχψ_sm
              have hχψ_rep : smRep M χψ = fun z => χ_fn z * smRep M ψ z :=
                smRep_mkSmoothScalar M hne hν_chart _ hχψ_sm
              have hinner_eq : ⟪ψ.1, χF_lp⟫_ℂ = ⟪χψ.1, F_a_lp⟫_ℂ := by
                rw [L2.inner_def, L2.inner_def]
                refine integral_congr_ae ?_
                filter_upwards [MemLp.coeFn_toLp hχF_mem, smRep_ae_eq M ψ,
                  smRep_ae_eq M χψ] with z h1 h2 h3
                rw [h1, h2, h3, hχψ_rep, RCLike.inner_apply, RCLike.inner_apply]
                have hconj_χ : conj (χ_fn z) = χ_fn z := by dsimp only [χ_fn]; split_ifs <;> simp
                rw [map_mul, hconj_χ]; ring
              rw [hinner_eq]
              have hsum := (projHarmonic_parseval M hne hν_chart χψ.1).2.2
              have hterm0 : ∀ j : ℕ, ⟪projHarmonic M j χψ.1, F_a_lp⟫_ℂ = 0 := fun j => by
                set χψ_j := smProjHarmonic M hne hν_chart j χψ
                change ⟪χψ_j.1, F_a_lp⟫_ℂ = 0
                let c_α : Fin (harmDim d j) → EuclideanVec d → ℂ := fun α y' =>
                  if hy' : y' ∈ c.target then
                    ∫ v : Metric.sphere (0 : EuclideanVec d) 1,
                      conj (evalPolyVec (harmBasisPoly d j α) v.1) * chartExtScalar M c hc (smRep M χψ) y' v.1 ∂(sphereProbMeasure d)
                  else 0
                have hcα_supp_cb : ∀ α y', y' ∉ Metric.closedBall y₀ (2 * r₀) → c_α α y' = 0 := fun α y' hy' => by
                  by_cases hyt : y' ∈ c.target
                  · simp only [c_α, hyt, ↓reduceDIte]
                    refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
                    dsimp only [Pi.zero_apply]
                    rw [chartExtScalar_unit M c hc _ hyt v, hχψ_rep]
                    have hχ0 : χ_fn (utChartInv M c hc y' hyt v) = 0 := by
                      have hsrc' : (utProj M (utChartInv M c hc y' hyt v)).1 ∈ c.source := c.invMapsTo hyt
                      dsimp only [χ_fn]; rw [dite_eq_left hsrc']
                      have hto : c.toFun (utProj M (utChartInv M c hc y' hyt v)).1 = y' := c.right_inv y' hyt
                      rw [hto, b_cut.zero_of_le_dist (by
                        have : 2 * r₀ < dist y' y₀ := by simpa [Metric.mem_closedBall] using hy'
                        exact this.le)]; simp
                    simp [hχ0]
                  · simp [c_α, hyt]
                have hcα_cd : ∀ α, ContDiff ℝ (⊤ : ℕ∞) (c_α α) := fun α => by
                  rw [contDiff_iff_contDiffAt]; intro y'
                  by_cases hyt : y' ∈ c.target
                  · have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                        (Function.uncurry fun y1 w1 => conj (evalPolyVec (harmBasisPoly d j α) w1) * chartExtScalar M c hc (smRep M χψ) y1 w1)
                        (c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d))) :=
                      (Complex.conjCLE.contDiff.contDiffOn.comp
                        ((contDiff_evalPolyVec _).contDiffOn.comp (contDiffOn_snd (s := c.target ×ˢ ({0}ᶜ : Set (EuclideanVec d)))) (Set.mapsTo_univ _ _))
                        (Set.mapsTo_univ _ _)).mul ((smRep_smooth M χψ).2 c hc)
                    exact ((contDiffOn_integral_sphere c.isOpen_target hF_cd).contDiffAt (c.isOpen_target.mem_nhds hyt)).congr_of_eventuallyEq
                      (by filter_upwards [c.isOpen_target.mem_nhds hyt] with z hz; simp [c_α, hz])
                  · have hnot : y' ∉ Metric.closedBall y₀ (2 * r₀) := fun hm => hyt (hcb hm)
                    exact contDiffAt_const.congr_of_eventuallyEq
                      (by filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz; exact hcα_supp_cb α z hz)
                have hcα_supp : ∀ α, HasCompactSupport (c_α α) := fun α =>
                  (isCompact_closedBall y₀ (2 * r₀)).of_isClosed_subset isClosed_closure
                    (closure_minimal (fun y' hy' => by by_contra hn; exact hy' (hcα_supp_cb α y' hn)) Metric.isClosed_closedBall)
                have hcα_sub : ∀ α, tsupport (c_α α) ⊆ c.target := fun α =>
                  (closure_minimal (fun y' hy' => by by_contra hn; exact hy' (hcα_supp_cb α y' hn)) Metric.isClosed_closedBall).trans hcb
                have hχψj_eq : χψ_j.1 = ∑ α : Fin (harmDim d j),
                    chartTensorLp (ν := ν) M c hc (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) := by
                  apply Lp.ext
                  have hsum_ae := lp_coeFn_sum (Finset.univ : Finset (Fin (harmDim d j)))
                    (fun α => chartTensorLp (ν := ν) M c hc (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α))
                  have hall := ae_all_iff.mpr fun α : Fin (harmDim d j) =>
                    MemLp.coeFn_toLp (chartTensorFn_memLp (ν := ν) M c hc (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α))
                  filter_upwards [smRep_ae_eq M χψ_j, hsum_ae, hall] with z hz1 hz2 hz3
                  rw [hz1, hz2, smRep_smProjHarmonic M hne hν_chart j χψ]
                  by_cases hzs : (utProj M z).1 ∈ c.source
                  · have hyt := c.mapsTo hzs; set v := (utChartEquiv M c hc ⟨z, hzs⟩).2
                    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
                    have hv0 : v.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv1; norm_num at hv1
                    have h1 := chartExtScalar_rawProjHarmonic M (j := j) (smRep_smooth M χψ) hc hyt hv0
                    have hinv_z : utChartInv M c hc (c.toFun (utProj M z).1) hyt v = z :=
                      utChartInv_utChartFwd M c hc z hzs
                    rw [chartExtScalar_unit M c hc _ hyt v, hinv_z] at h1
                    rw [h1]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [show (chartTensorLp (ν := ν) M c hc (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) : UnitTangent M → ℂ) z =
                        chartTensorFn M c hc (c_α α) (harmBasisPoly d j α) z from hz3 α]
                    simp only [chartTensorFn, hzs, ↓reduceDIte, c_α, hyt, homogZeroExt, hv1, one_pow, inv_one, one_smul]; rfl
                  · have h0_l : rawProjHarmonic M j (smRep M χψ) z = 0 := by
                      unfold rawProjHarmonic; refine Finset.sum_eq_zero fun α _ => ?_
                      have hi0 : ∫ w : Metric.sphere (0 : EuclideanVec d) 1,
                          conj (evalPolyVec (harmBasisPoly d j α) w.1) *
                            chartExtScalar M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z)) (smRep M χψ)
                              ((frameChart M (utProj M z)).toFun (utProj M z).1) w.1 ∂(sphereProbMeasure d) = 0 := by
                        refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
                        dsimp only [Pi.zero_apply]
                        have hx := mem_frameChart_source M (utProj M z)
                        rw [chartExtScalar_unit M _ _ _ ((frameChart M (utProj M z)).mapsTo hx) w, hχψ_rep]
                        have hpt_eq : (utProj M (utChartInv M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                            ((frameChart M (utProj M z)).toFun (utProj M z).1) ((frameChart M (utProj M z)).mapsTo hx) w)).1 =
                            (utProj M z).1 := (frameChart M (utProj M z)).left_inv _ hx
                        have hχ0 : χ_fn (utChartInv M (frameChart M (utProj M z)) (frameChart_mem M (utProj M z))
                            ((frameChart M (utProj M z)).toFun (utProj M z).1) ((frameChart M (utProj M z)).mapsTo hx) w) = 0 := by
                          dsimp only [χ_fn]; rw [hpt_eq, dite_eq_right hzs]
                        dsimp only; rw [hχ0, zero_mul, mul_zero]
                      rw [hi0, zero_mul]
                    rw [h0_l]
                    exact (Finset.sum_eq_zero fun α _ => by
                      rw [show (chartTensorLp (ν := ν) M c hc (hcα_cd α).continuous (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α) : UnitTangent M → ℂ) z =
                          chartTensorFn M c hc (c_α α) (harmBasisPoly d j α) z from hz3 α]
                      simp [chartTensorFn, hzs]).symm
                rw [hχψj_eq, sum_inner]
                exact Finset.sum_eq_zero fun α _ => hpair0 (c_α α) (hcα_cd α) (hcα_supp α) (hcα_sub α) (harmBasisPoly d j α)
              have hcont_ip : Continuous (fun u : Lp ℂ 2 ν => ⟪u, F_a_lp⟫_ℂ) :=
                Continuous.inner continuous_id continuous_const
              have htend : Tendsto (fun N : ℕ => ⟪∑ j ∈ Finset.range N, projHarmonic M j χψ.1, F_a_lp⟫_ℂ) atTop (𝓝 ⟪χψ.1, F_a_lp⟫_ℂ) :=
                (hcont_ip.tendsto χψ.1).comp hsum.tendsto_sum_nat
              have htend0 : Tendsto (fun N : ℕ => ⟪∑ j ∈ Finset.range N, projHarmonic M j χψ.1, F_a_lp⟫_ℂ) atTop (𝓝 0) := by
                have hzero_seq : (fun N : ℕ => ⟪∑ j ∈ Finset.range N, projHarmonic M j χψ.1, F_a_lp⟫_ℂ) = fun _ => 0 :=
                  funext fun N => by rw [sum_inner]; exact Finset.sum_eq_zero fun j _ => hterm0 j
                rw [hzero_seq]; exact tendsto_const_nhds
              exact tendsto_nhds_unique htend htend0
            -- From `χF_lp = 0`, conclude `(vecChartPullback c F_orth q).ofLp a = 0` a.e. on `ball y₀ r₀ × S^{d-1}`!
            have hae_0 : (fun z => χ_fn z * F_a_fn z) =ᵐ[ν] fun _ => 0 := by
              have h1 : (χF_lp : UnitTangent M → ℂ) =ᵐ[ν] fun z => χ_fn z * F_a_lp z := MemLp.coeFn_toLp hχF_mem
              rw [hχF_zero] at h1
              filter_upwards [h1, Lp.coeFn_zero ℂ 2 ν, MemLp.coeFn_toLp hFa_mem] with z hz1 hz2 hfa
              rw [hz2, Pi.zero_apply] at hz1; rw [← hfa, ← hz1]
            have hpb0 := chartPullbackFn_ae_eq M hne hν_chart c hc hae_0
            refine ⟨r₀, hr₀, (Metric.closedBall_subset_closedBall (by linarith)).trans hcb, ?_⟩
            have hle_meas : ((volume.restrict (Metric.ball y₀ r₀)).prod (sphereProbMeasure d)) ≤
                ((volume.restrict c.target).prod (sphereProbMeasure d)) :=
              Measure.prod_mono (Measure.restrict_mono (Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb)) le_rfl) le_rfl
            filter_upwards [ae_mono hle_meas hpb0,
              (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Metric.ball y₀ r₀)) (ν := sphereProbMeasure d)).ae
                (ae_restrict_mem Metric.isOpen_ball.measurableSet)] with q hq hqb
            have hqt : q.1 ∈ c.target := hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hqb))
            simp only [chartPullbackFn, hqt, ↓reduceDIte] at hq
            have hχ1 : χ_fn (utChartInv M c hc q.1 hqt q.2) = 1 := by
              have hsrc' : (utProj M (utChartInv M c hc q.1 hqt q.2)).1 ∈ c.source := c.invMapsTo hqt
              dsimp only [χ_fn]; rw [dite_eq_left hsrc']
              have hto : c.toFun (utProj M (utChartInv M c hc q.1 hqt q.2)).1 = q.1 := c.right_inv q.1 hqt
              rw [hto, b_cut.one_of_mem_closedBall (Metric.ball_subset_closedBall hqb)]; simp
            rw [hχ1, one_mul] at hq
            have hsrc' : (utProj M (utChartInv M c hc q.1 hqt q.2)).1 ∈ c.source := c.invMapsTo hqt
            dsimp only [F_a_fn] at hq; rw [dite_eq_left hsrc'] at hq
            simp only [vecChartPullback, hqt, ↓reduceDIte]; exact hq
          -- Cover `c.target` by countably many of these balls `ball y₀ r₀`!
          obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
            (fun y : c.target => Metric.ball y.1 (Classical.choose (hloc0 y.1 y.2))) (fun _ => Metric.isOpen_ball)
          have hsub_cov : c.target ⊆ ⋃ y ∈ S, Metric.ball y.1 (Classical.choose (hloc0 y.1 y.2)) := by
            rw [hS_cov]; intro y hy
            exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (Classical.choose_spec (hloc0 y hy)).1⟩
          rw [ae_iff]
          set bad := { q : EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 | ¬ (vecChartPullback M c hc F_orth q).ofLp a = 0 }
          have hsub_bad : bad ∩ (c.target ×ˢ Set.univ) ⊆
              ⋃ y ∈ S, bad ∩ (Metric.ball y.1 (Classical.choose (hloc0 y.1 y.2)) ×ˢ Set.univ) := by
            rintro ⟨y, v⟩ ⟨hb, hyt, _⟩
            obtain ⟨y₀, hy₀S, hyb⟩ := Set.mem_iUnion₂.mp (hsub_cov hyt)
            exact Set.mem_iUnion₂.mpr ⟨y₀, hy₀S, hb, hyb, trivial⟩
          have hres : ((volume.restrict c.target).prod (sphereProbMeasure d)) bad =
              (volume.prod (sphereProbMeasure d)) (bad ∩ (c.target ×ˢ Set.univ)) := by
            rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply' (c.isOpen_target.measurableSet.prod MeasurableSet.univ)]
          rw [hres]
          refine measure_mono_null hsub_bad ((measure_biUnion_null_iff hS_count).mpr fun y₀ _ => ?_)
          have h1 := (Classical.choose_spec (hloc0 y₀.1 y₀.2)).2.2
          rw [ae_iff, Measure.restrict_prod_eq_prod_univ,
            Measure.restrict_apply' (Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ)] at h1
          exact h1
        filter_upwards [ae_all_iff.mpr hcoord0] with q hq
        ext a; exact hq a
      -- From `vecChartPullback c F_orth = 0` a.e. on every chart `c ∈ M.charts`, conclude `F_orth = 0`!
      apply Lp.ext
      have h0_chart : ∀ k : ℕ, ν { z : UnitTangent M | (utProj M z).1 ∈ (atlasSeq M k).source ∧ F_orth z ≠ 0 } = 0 := fun k => by
        set ck := atlasSeq M k; have hck := atlasSeq_mem M k
        have hbad := hchart0 ck hck
        rw [ae_iff] at hbad
        obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null hbad
        have hsub_Z : { z : UnitTangent M | (utProj M z).1 ∈ ck.source ∧ F_orth z ≠ 0 } ⊆
            { z | ∃ (hz : (utProj M z).1 ∈ ck.source),
                (ck.toFun (utProj M z).1, (utChartEquiv M ck hck ⟨z, hz⟩).2) ∈ N ∩ (ck.target ×ˢ Set.univ) } := by
          rintro z ⟨hz, hne0⟩
          refine ⟨hz, hN_sub ?_, ck.mapsTo hz, trivial⟩
          intro h0; apply hne0
          have hinv_z : utChartInv M ck hck (ck.toFun (utProj M z).1) (ck.mapsTo hz) ((utChartEquiv M ck hck ⟨z, hz⟩).2) = z :=
            utChartInv_utChartFwd M ck hck z hz
          simp only [vecChartPullback, ck.mapsTo hz, ↓reduceDIte, hinv_z] at h0
          have h1 := congrArg (orthApplyC (frameToChartRot M ck z)⁻¹) h0
          rwa [orthApplyC_inv_apply, map_zero] at h1
        refine measure_mono_null hsub_Z ?_
        rw [hν_chart ck hck _ (hN_m.inter (ck.isOpen_target.measurableSet.prod MeasurableSet.univ)) Set.inter_subset_right]
        have h0' : (volume.prod (sphereProbMeasure d)) (N ∩ (ck.target ×ˢ Set.univ)) = 0 := by
          rw [← Measure.restrict_apply' (ck.isOpen_target.measurableSet.prod MeasurableSet.univ),
            ← Measure.restrict_prod_eq_prod_univ]; exact hN_0
        rw [h0', mul_zero]
      have htot0 : ν { z : UnitTangent M | F_orth z ≠ 0 } = 0 := by
        have hsub : { z : UnitTangent M | F_orth z ≠ 0 } ⊆
            ⋃ k : ℕ, { z : UnitTangent M | (utProj M z).1 ∈ (atlasSeq M k).source ∧ F_orth z ≠ 0 } := fun z hz => by
          obtain ⟨k, hk⟩ := atlasSeq_cover M (utProj M z)
          exact Set.mem_iUnion.mpr ⟨k, hk, hz⟩
        exact measure_mono_null hsub (measure_iUnion_null h0_chart)
      filter_upwards [show ∀ᵐ z ∂ν, F_orth z = 0 by rw [ae_iff]; exact htot0,
        Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 ν] with z hz1 hz2
      rw [hz1, hz2, Pi.zero_apply]
    ext u; simp only [Set.mem_univ, iff_true]
    change u ∈ D_vec.topologicalClosure; rw [hcl_top]; trivial
  refine uniform_bounded_dense_tendsto_zero T 2 (by norm_num) hT_norm
    (D_vec : Set (Lp (EuclideanSpace ℂ (Fin d)) 2 ν)) hD_dense ?_ G
  -- Since `T ℓ` is linear and continuous, it suffices to check `T ℓ u → 0` on generators `u ∈ genSet`!
  intro u hu
  refine Submodule.span_induction (p := fun u _ => Tendsto (fun ℓ => T ℓ u) atTop (𝓝 0)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨c, hc, φ, hφ_cd, hφ_supp, hφ_sub, p, a, rfl⟩
    set G_gen := genFn c hc φ p a
    have hGm := hgen_m c hc φ hφ_cd hφ_supp hφ_sub p a
    have hGlp := hgen_mem c hc φ hφ_cd hφ_supp hφ_sub p a
    obtain ⟨B, hB_pos, hB⟩ := exists_bound_of_isSmoothCompactScalar M hne
      (isSmoothCompactScalar_chartTensorFn M hne c hc hφ_cd hφ_supp hφ_sub p)
    have hG_bd : ∀ z, ‖G_gen z‖ ≤ B := fun z => by
      dsimp only [G_gen, genFn]; split_ifs
      · rw [norm_smul, (orthApplyC _).norm_map]
        have he1 : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Pi.single_eq_of_ne hba]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))]
        rw [he1, mul_one]; exact hB z
      · rw [norm_zero]; exact hB_pos.le
    -- Pointwise convergence `rawMollifyVec (ε ℓ) G_gen z → G_gen z` at EVERY `z : UnitTangent M`!
    have hpt_tend : ∀ z : UnitTangent M,
        Tendsto (fun ℓ => rawMollifyVec M hne (hε_pos ℓ) G_gen z) atTop (𝓝 (G_gen z)) := by
      intro z
      set p₀ := utProj M z
      have hdist_pos : 0 < distToSigma M p₀ := by
        exact regularScale_pos M.core.isClosed_Sigma p₀.2
      have hev_D : ∀ᶠ ℓ in atTop, p₀ ∈ mollD M hne (ε ℓ) := by
        have h1 : Tendsto (fun ℓ => ((mollK M hne : ℝ) - 2) * ε ℓ) atTop (𝓝 0) := by
          simpa using hε_zero.const_mul ((mollK M hne : ℝ) - 2)
        exact (tendsto_order.mp h1).2 (distToSigma M p₀) hdist_pos
      -- Case split: `p₀.1 ∈ c.invFun '' tsupport φ` vs `p₀.1 ∉ c.invFun '' tsupport φ`!
      set K_φ : Set M.core.Carrier := c.invFun '' tsupport φ
      have hKφ_comp : IsCompact K_φ := hφ_supp.isCompact.image_of_continuousOn (c.continuousOn_invFun.mono hφ_sub)
      by_cases hpK : p₀.1 ∈ K_φ
      · have hp_src : p₀.1 ∈ c.source := by
          rcases hpK with ⟨y, hy, hy_eq⟩; rw [← hy_eq]; exact c.invMapsTo (hφ_sub hy)
        have hcont_c : ContinuousAt φ (c.toFun p₀.1) := hφ_cd.continuous.continuousAt
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨Cp₀, hCp₀_nn, hCp₀⟩ := exists_bound_evalPolyVec_sphere d p
        set Cp := Cp₀ + 1
        have hCp_pos : 0 < Cp := by linarith
        have hCp : ∀ v : Metric.sphere (0 : EuclideanVec d) 1, ‖evalPolyVec p v.1‖ ≤ Cp := fun v => (hCp₀ v).trans (by linarith)
        obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont_c (η / (2 * Cp)) (by positivity)
        obtain ⟨δ₂, hδ₂, hsub_c⟩ := Metric.isOpen_iff.mp c.isOpen_source p₀.1 hp_src
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_zero (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_D
        refine ⟨max N₁ N₂, fun ℓ hℓ => ?_⟩
        have hε4 : 0 < 4 * ε ℓ := mul_pos (by norm_num) (hε_pos ℓ)
        have hε_lt : ε ℓ < min δ₁ δ₂ := by
          have h1 := hN₁ ℓ (le_trans (le_max_left _ _) hℓ)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos ℓ)] at h1
        have hpD : p₀ ∈ mollD M hne (ε ℓ) := hN₂ ℓ (le_trans (le_max_right _ _) hℓ)
        set hb := ballAtD M hne (hε_pos ℓ) hpD
        have h0_4 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := Metric.mem_ball_self hε4
        have hpt0_val : (ballPt M hb 0 h0_4).1 = p₀.1 := by
          change ((ballIso M hb).symm ⟨0, h0_4⟩).1 = p₀.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
        set w₀ := (ballTrivInv M hb z (Metric.mem_ball_self hε4)).2
        have hball_in_c : ∀ ξ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (ε ℓ)),
            (ballPt M hb ξ (Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ)).1 ∈ c.source := fun ξ hξ => by
          have hd1 : dist (ballPt M hb ξ (Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ)).1 p₀.1 < ε ℓ := by
            have h1 := ballIso_symm_dist M hb ⟨ξ, Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ⟩ ⟨0, h0_4⟩
            have h0_eq : ((ballIso M hb).symm ⟨0, h0_4⟩).1 = p₀.1 := hpt0_val
            rw [h0_eq] at h1
            exact h1.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hξ)
          exact hsub_c (Metric.mem_ball.mpr (lt_trans hd1 (lt_of_lt_of_le hε_lt (min_le_right _ _))))
        obtain ⟨Q₀, hQ₀⟩ := ballChart_global_affine_on_subball M hb (hε_pos ℓ) (by linarith [hε_pos ℓ]) hc hball_in_c
        have hpb_eq : ∀ ξ (hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (ε ℓ)),
            ballVecPullback M hb G_gen (ξ, w₀) =
              (φ (orthApply Q₀ ξ + c.toFun p₀.1) * evalPolyVec p (orthSphereMap Q₀ w₀).1) •
                orthApplyC Q₀⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ))) := fun ξ hξ => by
          have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := Metric.ball_subset_ball (by linarith [hε_pos ℓ]) hξ
          obtain ⟨heq_c, hrot_c⟩ := hQ₀ ξ hξ
          set zξ := ballTrivMk M hb ξ hξ4 w₀
          set pξ := ballPt M hb ξ hξ4
          have hsrc_ξ : (utProj M zξ).1 ∈ c.source := hball_in_c ξ hξ
          have hv_ξ : (utChartEquiv M c hc ⟨zξ, hsrc_ξ⟩).2 = orthSphereMap Q₀ w₀ := by
            rw [utChartEquiv_ballTrivMk M hb hξ4 hc hsrc_ξ w₀, hrot_c]
          have hrot_tr : (ballChartRot M hb ξ hξ4 (frameChart M pξ) (frameChart_mem M pξ) (mem_frameChart_source M pξ))⁻¹ *
              (frameToChartRot M c zξ)⁻¹ = Q₀⁻¹ := by
            have h1 := ballChartRot_transition M hb hξ4 (frameChart_mem M pξ) hc (mem_frameChart_source M pξ) hsrc_ξ
            rw [hrot_c] at h1
            have h2 : frameToChartRot M c zξ = chartRot M (frameChart M pξ) c pξ.1 := rfl
            rw [h2, ← mul_inv_rev, ← h1]
          unfold ballVecPullback; dsimp only; rw [dite_eq_left hξ4]
          dsimp only [G_gen, genFn]; rw [dite_eq_left hsrc_ξ, map_smul, ← orthApplyC_mul, hrot_tr]
          congr 1
          dsimp only [chartTensorFn]; rw [dite_eq_left hsrc_ξ, hv_ξ]
          rw [show (utProj M (ballTrivMk M hb ξ hξ4 w₀)).1 = pξ.1 from rfl, heq_c]
        have h0_eq : G_gen z = orthApplyC (ballChartRot M hb 0 h0_4 (frameChart M p₀) (frameChart_mem M p₀) (hpt0_val.symm ▸ mem_frameChart_source M p₀))
            ((φ (c.toFun p₀.1) * evalPolyVec p (orthSphereMap Q₀ w₀).1) •
              orthApplyC Q₀⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))) := by
          have h1 := hpb_eq 0 (Metric.mem_ball_self (hε_pos ℓ))
          rw [orthApply_zero, zero_add] at h1
          have hmk := ballTrivMk_ballTrivInv M hb z (Metric.mem_ball_self hε4)
          have hy0 : (ballTrivInv M hb z (Metric.mem_ball_self hε4)).1 = 0 := by
            change (ballIso M hb ⟨p₀.1, _⟩).1 = 0; rw [ballIso_center M hb]
          have hcongr : ∀ (a₁ a₂ : EuclideanVec d) (h₁ : a₁ ∈ Metric.ball 0 (4 * ε ℓ)) (h₂ : a₂ ∈ Metric.ball 0 (4 * ε ℓ)),
              a₁ = a₂ → ballTrivMk M hb a₁ h₁ w₀ = ballTrivMk M hb a₂ h₂ w₀ := by rintro a₁ _ _ _ rfl; rfl
          have hz_eq : ballTrivMk M hb 0 h0_4 w₀ = z := (hcongr 0 _ _ _ hy0.symm).trans hmk
          have hpt0 : ballPt M hb 0 h0_4 = p₀ := Subtype.ext hpt0_val
          have hrot_p : ∀ (p₁ p₂ : MReg M) (hp : p₁ = p₂)
              (h₁ : (ballPt M hb 0 h0_4).1 ∈ (frameChart M p₁).source)
              (h₂ : (ballPt M hb 0 h0_4).1 ∈ (frameChart M p₂).source),
              ballChartRot M hb 0 h0_4 (frameChart M p₁) (frameChart_mem M p₁) h₁ =
                ballChartRot M hb 0 h0_4 (frameChart M p₂) (frameChart_mem M p₂) h₂ := by
            rintro p₁ _ rfl _ _; rfl
          unfold ballVecPullback at h1; dsimp only at h1; rw [dite_eq_left h0_4, hz_eq] at h1
          rw [hrot_p (ballPt M hb 0 h0_4) p₀ hpt0 (mem_frameChart_source M _) (hpt0_val.symm ▸ mem_frameChart_source M p₀)] at h1
          rw [← h1, orthApplyC_apply_inv]
        set V₀ : EuclideanSpace ℂ (Fin d) :=
          (φ (c.toFun p₀.1) * evalPolyVec p (orthSphereMap Q₀ w₀).1) • orthApplyC Q₀⁻¹ (WithLp.toLp 2 (Pi.single a (1 : ℂ)))
        unfold rawMollifyVec; rw [dite_eq_left hpD]; dsimp only
        rw [dist_eq_norm, h0_eq, ← map_sub, (orthApplyC _).norm_map]
        have hV₀_int : V₀ = ∫ ξ : EuclideanVec d, ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • V₀ := by
          rw [integral_smul_const,
            show (fun ξ : EuclideanVec d => ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ)) =
              fun ξ => Complex.ofRealCLM (scaledBump d (ε ℓ) ξ) from rfl,
            Complex.ofRealCLM.integral_comp_comm
              ((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d (hε_pos ℓ))),
            integral_scaledBump d (hε_pos ℓ)]
          simp
        have hρ_int : Integrable (fun ξ : EuclideanVec d => ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • V₀) volume :=
          ((Complex.continuous_ofReal.comp (contDiff_scaledBump d (ε ℓ)).continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_scaledBump d (hε_pos ℓ)).comp_left (by simp))).smul_const V₀
        have h1_int : Integrable (fun ξ : EuclideanVec d => ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • ballVecPullback M hb G_gen (ξ, w₀)) volume :=
          (((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_scaledBump d (hε_pos ℓ))).const_mul B).mono'
            ((Complex.continuous_ofReal.comp (contDiff_scaledBump d (ε ℓ)).continuous).aestronglyMeasurable.smul
              (measurable_ballVecPullback_slice M hb hGm w₀).aestronglyMeasurable)
            (Eventually.of_forall fun ξ => by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d (hε_pos ℓ) ξ),
                norm_ballVecPullback, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (scaledBump_nonneg d (hε_pos ℓ) ξ)
              split_ifs <;> [exact hG_bd _; exact hB_pos.le])
        conv_lhs => arg 1; rhs; rw [hV₀_int]
        rw [← integral_sub h1_int hρ_int]
        have hdom : Integrable (fun ξ : EuclideanVec d => (η / 2) * scaledBump d (ε ℓ) ξ) volume :=
          ((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d (hε_pos ℓ))).const_mul _
        have hle_pt : ∀ ξ : EuclideanVec d,
            ‖((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • ballVecPullback M hb G_gen (ξ, w₀) -
              ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • V₀‖ ≤ (η / 2) * scaledBump d (ε ℓ) ξ := fun ξ => by
          by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanVec d) (ε ℓ)
          · rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d (hε_pos ℓ) ξ),
              hpb_eq ξ hξ, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (scaledBump_nonneg d (hε_pos ℓ) ξ)
            dsimp only [V₀]; rw [← sub_smul, norm_smul, (orthApplyC _).norm_map]
            have he1 : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ = 1 := by
              have hsq : ‖(WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))‖ ^ 2 = 1 := by
                rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
                · simp
                · intro b _ hba; simp [Pi.single_eq_of_ne hba]
                · intro ha; exact absurd (Finset.mem_univ a) ha
              nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single a (1 : ℂ)) : EuclideanSpace ℂ (Fin d))]
            rw [he1, mul_one, ← sub_mul, norm_mul]
            have hφ_lt : ‖φ (orthApply Q₀ ξ + c.toFun p₀.1) - φ (c.toFun p₀.1)‖ < η / (2 * Cp) := by
              rw [← dist_eq_norm]; refine hclose ?_
              rw [dist_eq_norm, add_sub_cancel_right, haar_orthApply_norm]
              exact lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hξ) (lt_of_lt_of_le hε_lt (min_le_left _ _))
            calc ‖φ (orthApply Q₀ ξ + c.toFun p₀.1) - φ (c.toFun p₀.1)‖ * ‖evalPolyVec p (orthSphereMap Q₀ w₀).1‖
                ≤ (η / (2 * Cp)) * Cp := mul_le_mul hφ_lt.le (hCp (orthSphereMap Q₀ w₀)) (norm_nonneg _) (by positivity)
              _ = η / 2 := by field_simp [hCp_pos.ne']
          · have hge : ε ℓ ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
            rw [scaledBump_eq_zero_of_ge d (hε_pos ℓ) hge]; simp
        have hnorm_le : ‖∫ ξ : EuclideanVec d, ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • ballVecPullback M hb G_gen (ξ, w₀) -
              ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • V₀‖ ≤ η / 2 := by
          calc _ ≤ ∫ ξ : EuclideanVec d, ‖((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • ballVecPullback M hb G_gen (ξ, w₀) -
                  ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • V₀‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ ξ : EuclideanVec d, (η / 2) * scaledBump d (ε ℓ) ξ :=
                integral_mono (h1_int.sub hρ_int).norm hdom hle_pt
            _ = η / 2 := by rw [integral_const_mul, integral_scaledBump d (hε_pos ℓ), mul_one]
        linarith
      · have hGz0 : G_gen z = 0 := by
          dsimp only [G_gen, genFn]; split_ifs with hsrc
          · have hφ0 : φ (c.toFun (utProj M z).1) = 0 := by
              by_contra hne0; exact hpK ⟨c.toFun p₀.1, subset_closure hne0, c.left_inv p₀.1 hsrc⟩
            simp [chartTensorFn, hsrc, hφ0]
          · rfl
        rw [hGz0]
        obtain ⟨δ, hδ, hdisj⟩ := Metric.isOpen_iff.mp hKφ_comp.isClosed.isOpen_compl p₀.1 hpK
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_zero δ hδ
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun ℓ hℓ => ?_
        have hε4 : 0 < 4 * ε ℓ := mul_pos (by norm_num) (hε_pos ℓ)
        have hε_lt : ε ℓ < δ := by
          have h1 := hN ℓ hℓ; rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos ℓ)] at h1
        unfold rawMollifyVec; split_ifs with hpD
        · set hb := ballAtD M hne (hε_pos ℓ) hpD
          have h0_4 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := Metric.mem_ball_self hε4
          have hpt0_val : (ballPt M hb 0 h0_4).1 = p₀.1 := by
            change ((ballIso M hb).symm ⟨0, h0_4⟩).1 = p₀.1; rw [← ballIso_center M hb, Equiv.symm_apply_apply]
          have hint0 : (∫ ξ : EuclideanVec d, ((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) •
              ballVecPullback M hb G_gen (ξ, (ballTrivInv M hb z (Metric.mem_ball_self hε4)).2)) = 0 := by
            refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
            by_cases hξ : ‖ξ‖ < ε ℓ
            · have hξ4 : ξ ∈ Metric.ball (0 : EuclideanVec d) (4 * ε ℓ) := by
                rw [Metric.mem_ball, dist_zero_right]; linarith [hε_pos ℓ]
              have hd : dist (ballPt M hb ξ hξ4).1 p₀.1 < δ := by
                have h1 := ballIso_symm_dist M hb ⟨ξ, hξ4⟩ ⟨0, h0_4⟩
                have h0_eq : ((ballIso M hb).symm ⟨0, h0_4⟩).1 = p₀.1 := hpt0_val
                rw [h0_eq] at h1
                have hξ_d : dist ξ 0 < ε ℓ := by simpa [dist_zero_right] using hξ
                exact h1.trans_lt (hξ_d.trans hε_lt)
              have hnotK : (ballPt M hb ξ hξ4).1 ∉ K_φ := hdisj (Metric.mem_ball.mpr hd)
              have hG0 : G_gen (ballTrivMk M hb ξ hξ4 (ballTrivInv M hb z (Metric.mem_ball_self hε4)).2) = 0 := by
                dsimp only [G_gen, genFn]; split_ifs with hsrc
                · have hφ0 : φ (c.toFun (utProj M (ballTrivMk M hb ξ hξ4 (ballTrivInv M hb z (Metric.mem_ball_self hε4)).2)).1) = 0 := by
                    by_contra hne0; exact hnotK ⟨c.toFun (ballPt M hb ξ hξ4).1, subset_closure hne0, c.left_inv _ hsrc⟩
                  simp [chartTensorFn, hsrc, hφ0]
                · rfl
              dsimp only [Pi.zero_apply]; unfold ballVecPullback; dsimp only; rw [dite_eq_left hξ4, hG0, map_zero, smul_zero]
            · push_neg at hξ; dsimp only [Pi.zero_apply]; rw [scaledBump_eq_zero_of_ge d (hε_pos ℓ) hξ]; simp
          dsimp only; rw [hint0, map_zero]
        · rfl
    -- Dominated convergence in `L²(ν)`!
    set u_lp := hGlp.toLp G_gen
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Tendsto (fun ℓ => ‖T ℓ u_lp‖ ^ 2) atTop (𝓝 0) := by
      have hae_sub : ∀ ℓ, (T ℓ u_lp : UnitTangent M → EuclideanSpace ℂ (Fin d)) =ᵐ[ν]
          fun z => rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z := fun ℓ => by
        have hrep_ae : lpMeasRepVec M u_lp =ᵐ[ν] G_gen := (lpMeasRepVec_ae_eq M u_lp).symm.trans (MemLp.coeFn_toLp hGlp)
        have hc := rawMollifyVec_ae_congr M hne hν_chart (hε_pos ℓ) (measurable_lpMeasRepVec M u_lp) hGm
          (memLp_lpMeasRepVec M u_lp) hGlp hrep_ae
        filter_upwards [Lp.coeFn_sub (mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u_lp) u_lp,
          mollifyVecOp_coeFn M hne hν_chart (hε_pos ℓ) u_lp, hc, MemLp.coeFn_toLp hGlp] with z h1 h2 h3 h4
        change (mollifyVecOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u_lp - u_lp : Lp (EuclideanSpace ℂ (Fin d)) 2 ν) z = _
        rw [h1, Pi.sub_apply, h2, h3, h4]
      have hnorm_sq : ∀ ℓ, ‖T ℓ u_lp‖ ^ 2 = ∫ z : UnitTangent M, ‖rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z‖ ^ 2 ∂ν := fun ℓ => by
        rw [← Complex.ofReal_inj]
        have hi := L2.inner_def (𝕜 := ℂ) (T ℓ u_lp) (T ℓ u_lp)
        have hs : ⟪T ℓ u_lp, T ℓ u_lp⟫_ℂ = ((‖T ℓ u_lp‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        rw [← hs, hi]
        have h3 : (fun z => ⟪(T ℓ u_lp : UnitTangent M → EuclideanSpace ℂ (Fin d)) z, (T ℓ u_lp : UnitTangent M → EuclideanSpace ℂ (Fin d)) z⟫_ℂ) =ᵐ[ν]
            fun z => ((‖rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [hae_sub ℓ] with z hz
          rw [hz, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
        rw [integral_congr_ae h3]
        have hint_sq : Integrable (fun z => ‖rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z‖ ^ 2) ν :=
          ((Lp.memLp (T ℓ u_lp)).integrable_norm_pow (by norm_num)).congr (by
            filter_upwards [hae_sub ℓ] with z hz; exact congrArg (fun w : EuclideanSpace ℂ (Fin d) => ‖w‖ ^ 2) hz)
        exact Complex.ofRealCLM.integral_comp_comm hint_sq
      simp_rw [hnorm_sq]
      have hdom : ∀ ℓ, ∀ᵐ z ∂ν, ‖‖rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z‖ ^ 2‖ ≤ (2 * B) ^ 2 := fun ℓ =>
        Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hmv_le : ‖rawMollifyVec M hne (hε_pos ℓ) G_gen z‖ ≤ B := by
            have hε4 : 0 < 4 * ε ℓ := mul_pos (by norm_num) (hε_pos ℓ)
            unfold rawMollifyVec; split_ifs with hpD
            · set hb := ballAtD M hne (hε_pos ℓ) hpD
              set w := (ballTrivInv M hb z (Metric.mem_ball_self hε4)).2
              rw [(orthApplyC _).norm_map]
              have hdomB : Integrable (fun ξ : EuclideanVec d => B * scaledBump d (ε ℓ) ξ) volume :=
                ((contDiff_scaledBump d (ε ℓ)).continuous.integrable_of_hasCompactSupport (hasCompactSupport_scaledBump d (hε_pos ℓ))).const_mul B
              have hle_ξ : ∀ ξ : EuclideanVec d, ‖((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • ballVecPullback M hb G_gen (ξ, w)‖ ≤ B * scaledBump d (ε ℓ) ξ := fun ξ => by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (scaledBump_nonneg d (hε_pos ℓ) ξ),
                  norm_ballVecPullback, mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (scaledBump_nonneg d (hε_pos ℓ) ξ)
                split_ifs <;> [exact hG_bd _; exact hB_pos.le]
              have hi := hdomB.mono'
                ((Complex.continuous_ofReal.comp (contDiff_scaledBump d (ε ℓ)).continuous).aestronglyMeasurable.smul
                  (measurable_ballVecPullback_slice M hb hGm w).aestronglyMeasurable)
                (Eventually.of_forall hle_ξ)
              calc _ ≤ ∫ ξ : EuclideanVec d, ‖((scaledBump d (ε ℓ) ξ : ℝ) : ℂ) • ballVecPullback M hb G_gen (ξ, w)‖ :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ ξ : EuclideanVec d, B * scaledBump d (ε ℓ) ξ := integral_mono hi.norm hdomB hle_ξ
                _ = B := by rw [integral_const_mul, integral_scaledBump d (hε_pos ℓ), mul_one]
            · rw [norm_zero]; exact hB_pos.le
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hG_bd z])) 2
      have hlim_0 := tendsto_integral_of_dominated_convergence (f := fun _ : UnitTangent M => (0 : ℝ))
        (fun _ : UnitTangent M => (2 * B) ^ 2)
        (fun ℓ => (show AEStronglyMeasurable (fun z => ‖rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z‖ ^ 2) ν from
          ((Lp.aestronglyMeasurable (T ℓ u_lp)).congr (hae_sub ℓ)).norm.pow 2))
        (integrable_const _) hdom
        (Eventually.of_forall fun z => by
          have h1 : Tendsto (fun ℓ => ‖rawMollifyVec M hne (hε_pos ℓ) G_gen z - G_gen z‖ ^ 2) atTop (𝓝 (‖G_gen z - G_gen z‖ ^ 2)) :=
            ((hpt_tend z).sub tendsto_const_nhds).norm.pow 2
          simpa using h1)
      rw [integral_zero] at hlim_0; exact hlim_0
    have hrt : Tendsto (fun ℓ => Real.sqrt (‖T ℓ u_lp‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Real.sqrt_sq (norm_nonneg _)] using hrt
  · simp
  · intro x y _ _ hx hy; simpa [map_add] using hx.add hy
  · intro c x _ hx; simpa [map_smul] using hx.const_smul c

include hne hν_chart in
/-- **Lemma 2.5(c), Vanishing scaled gradient limit:**
    For any `ε : ℕ → ℝ` with `ε ℓ > 0` and `ε ℓ → 0`, and ANY `w : Lp ℂ 2 ν`:
    `ε ℓ * ‖mollifyGradOp (ε ℓ) w‖ → 0` as `ℓ → ∞`! -/
theorem tendsto_mul_mollifyGradOp {ε : ℕ → ℝ} (hε_pos : ∀ ℓ, 0 < ε ℓ) (hε_zero : Tendsto ε atTop (𝓝 0))
    (w : Lp ℂ 2 ν) :
    Tendsto (fun ℓ => ε ℓ * ‖mollifyGradOp M hne hν_chart (ε ℓ) (hε_pos ℓ) w‖) atTop (𝓝 0) := by
  let T : ℕ → Lp ℂ 2 ν →L[ℂ] Lp (EuclideanSpace ℂ (Fin d)) 2 ν := fun ℓ =>
    ((ε ℓ : ℝ) : ℂ) • mollifyGradOp M hne hν_chart (ε ℓ) (hε_pos ℓ)
  have hT_norm : ∀ ℓ, ‖T ℓ‖ ≤ mollCrho d := fun ℓ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mollCrho_nonneg d) fun u => ?_
    change ‖((ε ℓ : ℝ) : ℂ) • mollifyGradOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u‖ ≤ mollCrho d * ‖u‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hε_pos ℓ).le]
    calc ε ℓ * ‖mollifyGradOp M hne hν_chart (ε ℓ) (hε_pos ℓ) u‖
        ≤ ε ℓ * (mollCrho d * (ε ℓ)⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (mollifyGradOp_norm_le M hne hν_chart (hε_pos ℓ) u) (hε_pos ℓ).le
      _ = mollCrho d * ‖u‖ := by field_simp [(hε_pos ℓ).ne']
  have hD_dense : Dense (SmoothScalarSubmodule M ν : Set (Lp ℂ 2 ν)) := by
    rw [dense_iff_closure_eq]
    have hcl := smoothScalarSubmodule_topologicalClosure_eq_top M hne hν_chart
    ext u; simp only [Set.mem_univ, iff_true]
    change u ∈ (SmoothScalarSubmodule M ν).topologicalClosure; rw [hcl]; trivial
  have hT_tend := uniform_bounded_dense_tendsto_zero T (mollCrho d) (mollCrho_nonneg d) hT_norm
    (SmoothScalarSubmodule M ν : Set (Lp ℂ 2 ν)) hD_dense (fun φ_lp hφ_mem => by
      let φ : SmoothScalarSubmodule M ν := ⟨φ_lp, hφ_mem⟩
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun ℓ => ?_)
        (by simpa using hε_zero.mul_const ‖smGradX M φ‖)
      change ‖((ε ℓ : ℝ) : ℂ) • mollifyGradOp M hne hν_chart (ε ℓ) (hε_pos ℓ) φ.1‖ ≤ ε ℓ * ‖smGradX M φ‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hε_pos ℓ).le,
        mollifyGradOp_eq_mollifyVecOp_of_hasWeakGrad M hne hν_chart (hε_pos ℓ) (hasWeakGrad_smoothScalar M hne hν_chart φ)]
      exact mul_le_mul_of_nonneg_left (mollifyVecOp_norm_le M hne hν_chart (hε_pos ℓ) (smGradX M φ)) (hε_pos ℓ).le) w
  have hnorm_tend := tendsto_zero_iff_norm_tendsto_zero.mp hT_tend
  refine hnorm_tend.congr fun ℓ => ?_
  change ‖((ε ℓ : ℝ) : ℂ) • mollifyGradOp M hne hν_chart (ε ℓ) (hε_pos ℓ) w‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hε_pos ℓ).le]

end RadialMollifierPart1

end PolyhedralBilliards

end


