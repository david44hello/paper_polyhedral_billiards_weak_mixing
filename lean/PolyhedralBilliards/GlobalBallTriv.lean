-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyhedralBilliards.SmoothPestovD2
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Global Euclidean Ball Trivialization & Standard Radial Bump (§2.3)

Provides the two geometric foundations for the radial spatial mollifier `S_ε` (Lemma 2.5):
1. **Standard radial bump** `stdRadialBump d : EuclideanVec d → ℝ`: `C^∞`, nonnegative,
   `O(d)`-invariant, supported in `B(0, 1)`, with `∫ stdRadialBump d = 1`.
2. **Local rigidity of Euclidean isometries on open balls** (`isometry_on_ball_affine`):
   every distance-preserving map `f : ball z₀ r → ℝ^d` (`r > 0`) is uniquely affine
   `f y = orthApply R y + b` with `R ∈ O(d)`.
3. **Global Euclidean ball bundle trivialization** (`ballTrivMk`, `ballTrivInv`):
   for every `HasGlobalEuclideanBall d M.core.Sigma x.1 R hR`, constructs the canonical
   chart-compatible, measure-preserving, geodesic-straightening trivialization
   `ball (0 : ℝ^d) R × S^{d-1} ≃ { z : UnitTangent M // (utProj M z).1 ∈ ball x.1 R }`.
-/

@[expose] public section

namespace PolyhedralBilliards

open scoped BigOperators InnerProductSpace ENNReal Topology ComplexConjugate Classical
open MeasureTheory Set Metric Filter

section StandardRadialBump

variable (d : ℕ)

/-- Unnormalized smooth nonnegative radial bump `x ↦ b₁(‖x‖²)`, supported in `B(0, 1)` and `≡ 1` on `B(0, 1/2)`. -/
noncomputable def rawRadialBump (x : EuclideanVec d) : ℝ :=
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  b₁ (‖x‖ ^ 2)

lemma contDiff_norm_sq_vec : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanVec d => ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanVec d => ‖x‖ ^ 2) = fun x => ∑ a : Fin d, (x a) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ => by simp
  rw [heq]
  exact ContDiff.sum fun a _ => ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff).pow 2

lemma contDiff_rawRadialBump : ContDiff ℝ (⊤ : ℕ∞) (rawRadialBump d) := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  exact b₁.contDiff.comp (contDiff_norm_sq_vec d)

lemma rawRadialBump_nonneg (x : EuclideanVec d) : 0 ≤ rawRadialBump d x := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  exact b₁.nonneg

lemma rawRadialBump_orth (R : OrthGroup (EuclideanVec d)) (x : EuclideanVec d) :
    rawRadialBump d (orthApply R x) = rawRadialBump d x := by
  simp [rawRadialBump, haar_orthApply_norm]

lemma rawRadialBump_support : Function.support (rawRadialBump d) ⊆ Metric.ball (0 : EuclideanVec d) 1 := by
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hge
  push_neg at hge
  apply hx
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  have hd : (3 / 4 : ℝ) ≤ dist (‖x‖ ^ 2) (0 : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  exact b₁.zero_of_le_dist hd

lemma rawRadialBump_eq_one_on_half {x : EuclideanVec d} (hx : x ∈ Metric.ball (0 : EuclideanVec d) (1 / 2)) :
    rawRadialBump d x = 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  have hmem : ‖x‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) (1 / 4) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  exact b₁.one_of_mem_closedBall hmem

lemma hasCompactSupport_rawRadialBump : HasCompactSupport (rawRadialBump d) :=
  (isCompact_closedBall (0 : EuclideanVec d) 1).of_isClosed_subset isClosed_closure
    (closure_minimal ((rawRadialBump_support d).trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)

lemma integral_rawRadialBump_pos : 0 < ∫ x : EuclideanVec d, rawRadialBump d x := by
  have hint : Integrable (rawRadialBump d) volume :=
    (contDiff_rawRadialBump d).continuous.integrable_of_hasCompactSupport (hasCompactSupport_rawRadialBump d)
  have hle : ∫ x in Metric.ball (0 : EuclideanVec d) (1 / 2), rawRadialBump d x ≤
      ∫ x : EuclideanVec d, rawRadialBump d x :=
    setIntegral_le_integral hint (Eventually.of_forall (rawRadialBump_nonneg d))
  have heq : ∫ x in Metric.ball (0 : EuclideanVec d) (1 / 2), rawRadialBump d x =
      (volume (Metric.ball (0 : EuclideanVec d) (1 / 2))).toReal := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun x hx => rawRadialBump_eq_one_on_half d hx),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hpos : 0 < (volume (Metric.ball (0 : EuclideanVec d) (1 / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : EuclideanVec d) (by norm_num)).ne'
      (measure_ball_lt_top).ne
  linarith

/-- Normalized smooth, nonnegative, `O(d)`-invariant radial bump supported in `B(0, 1)` with `∫ = 1`. -/
noncomputable def stdRadialBump (x : EuclideanVec d) : ℝ :=
  (∫ y : EuclideanVec d, rawRadialBump d y)⁻¹ * rawRadialBump d x

lemma contDiff_stdRadialBump : ContDiff ℝ (⊤ : ℕ∞) (stdRadialBump d) :=
  contDiff_const.mul (contDiff_rawRadialBump d)

lemma stdRadialBump_nonneg (x : EuclideanVec d) : 0 ≤ stdRadialBump d x :=
  mul_nonneg (inv_nonneg.mpr (integral_rawRadialBump_pos d).le) (rawRadialBump_nonneg d x)

lemma stdRadialBump_orth (R : OrthGroup (EuclideanVec d)) (x : EuclideanVec d) :
    stdRadialBump d (orthApply R x) = stdRadialBump d x := by
  simp [stdRadialBump, rawRadialBump_orth]

lemma stdRadialBump_neg (x : EuclideanVec d) : stdRadialBump d (-x) = stdRadialBump d x := by
  simp [stdRadialBump, rawRadialBump, norm_neg]

lemma stdRadialBump_support : Function.support (stdRadialBump d) ⊆ Metric.ball (0 : EuclideanVec d) 1 := by
  intro x hx
  rw [Function.mem_support] at hx
  refine rawRadialBump_support d ?_
  rw [Function.mem_support]
  intro h0; exact hx (by simp [stdRadialBump, h0])

lemma integral_stdRadialBump : ∫ x : EuclideanVec d, stdRadialBump d x = 1 := by
  unfold stdRadialBump
  rw [integral_const_mul, inv_mul_cancel₀ (integral_rawRadialBump_pos d).ne']

end StandardRadialBump

/-! ### Part 2: Rigidity of Local Euclidean Isometries on Open Balls (`ℝ^d`) -/

section BallIsometryRigidity

variable {d : ℕ}

/-- **Local Euclidean rigidity on open balls:** every distance-preserving map `f` on `ball z₀ r`
    (`r > 0`) in `ℝ^d` is uniquely affine `f y = orthApply R y + b` with `R ∈ OrthGroup (EuclideanVec d)`! -/
theorem isometry_on_ball_affine {z₀ : EuclideanVec d} {r : ℝ} (hr : 0 < r)
    {f : EuclideanVec d → EuclideanVec d}
    (hf : ∀ a ∈ Metric.ball z₀ r, ∀ b ∈ Metric.ball z₀ r, dist (f a) (f b) = dist a b) :
    ∃! R : OrthGroup (EuclideanVec d), ∃ b : EuclideanVec d,
      ∀ y ∈ Metric.ball z₀ r, f y = orthApply R y + b := by
  -- Translate to `g u := f (z₀ + u) - f z₀` on `ball 0 r` with `g 0 = 0`!
  let g : EuclideanVec d → EuclideanVec d := fun u => f (z₀ + u) - f z₀
  have hg_dist : ∀ u ∈ Metric.ball (0 : EuclideanVec d) r, ∀ v ∈ Metric.ball (0 : EuclideanVec d) r,
      dist (g u) (g v) = dist u v := by
    intro u hu v hv
    have hu' : z₀ + u ∈ Metric.ball z₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hv' : z₀ + v ∈ Metric.ball z₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have h1 := hf (z₀ + u) hu' (z₀ + v) hv'
    simpa [g, dist_eq_norm, sub_sub_sub_cancel_right] using h1
  have hg0 : g 0 = 0 := by simp [g]
  have hg_norm : ∀ u ∈ Metric.ball (0 : EuclideanVec d) r, ‖g u‖ = ‖u‖ := fun u hu => by
    have h1 := hg_dist u hu 0 (Metric.mem_ball_self hr)
    simpa [hg0, dist_zero_right] using h1
  have hg_inner : ∀ u ∈ Metric.ball (0 : EuclideanVec d) r, ∀ v ∈ Metric.ball (0 : EuclideanVec d) r,
      ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ := by
    intro u hu v hv
    have hsub := hg_dist u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at hsub
    have hsq : ‖g u - g v‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [hsub]
    rw [norm_sub_sq_real (g u) (g v), norm_sub_sq_real u v, hg_norm u hu, hg_norm v hv] at hsq
    linarith
  -- Construct orthogonal linear map `L` from `s⁻¹ • g (s • eVec d a)` where `s = r / 2`!
  set s : ℝ := r / 2
  have hs_pos : 0 < s := half_pos hr
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hse_mem : ∀ a : Fin d, s • eVec d a ∈ Metric.ball (0 : EuclideanVec d) r := fun a => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
    have he1 : ‖eVec d a‖ = 1 := by simp [eVec]
    rw [he1, mul_one]; exact half_lt_self hr
  let col : Fin d → EuclideanVec d := fun a => s⁻¹ • g (s • eVec d a)
  have hcol_orth : ∀ a b : Fin d, ⟪col a, col b⟫_ℝ = if a = b then 1 else 0 := by
    intro a b
    simp only [col, real_inner_smul_left, real_inner_smul_right,
      hg_inner _ (hse_mem a) _ (hse_mem b), inner_eVec_right, eVec_apply]
    by_cases hab : a = b
    · subst hab; simp [hs_ne]
    · simp [hab, Ne.symm hab]
  let L : EuclideanVec d →ₗ[ℝ] EuclideanVec d :=
    { toFun := fun u => ∑ a : Fin d, (u a) • col a
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by simp [PiLp.add_apply, add_smul]
      map_smul' := fun c u => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp [PiLp.smul_apply, smul_smul] }
  have hL_eVec : ∀ a : Fin d, L (eVec d a) = col a := fun a => by
    change ∑ b : Fin d, (eVec d a b) • col b = col a
    rw [Finset.sum_eq_single a]
    · simp [eVec_apply]
    · intro b _ hba; simp [eVec_apply, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hL_inner : ∀ u v : EuclideanVec d, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ := by
    intro u v
    change ⟪∑ a : Fin d, (u a) • col a, ∑ b : Fin d, (v b) • col b⟫_ℝ = ⟪u, v⟫_ℝ
    rw [sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hcol_orth]
    have hsum : ∀ a : Fin d, ∑ b : Fin d, u a * (v b * if a = b then 1 else 0) = u a * v a := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hsum]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have hL_norm : ∀ u : EuclideanVec d, ‖L u‖ = ‖u‖ := fun u => by
    have hsq : ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL_inner]
    nlinarith [norm_nonneg (L u), norm_nonneg u]
  -- Build `R : OrthGroup (EuclideanVec d)` from `L` (injective endomorphism of finite-dim space is bijective!)
  have hL_inj : Function.Injective L := fun u v huv => by
    have h0 : ‖u - v‖ = 0 := by rw [← hL_norm, map_sub, huv, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let Leq : EuclideanVec d ≃ₗ[ℝ] EuclideanVec d := LinearEquiv.ofInjectiveEndo L hL_inj
  let R : OrthGroup (EuclideanVec d) :=
    ⟨{ val := L.toContinuousLinearMap
       inv := Leq.symm.toLinearMap.toContinuousLinearMap
       val_inv := ContinuousLinearMap.ext fun u => Leq.apply_symm_apply u
       inv_val := ContinuousLinearMap.ext fun u => Leq.symm_apply_apply u },
     hL_norm⟩
  -- Prove `g u = L u` for EVERY `u ∈ ball 0 r` by checking `⟪g u - L u, L v⟫ = 0` for all `v`!
  have hg_eq_L : ∀ u ∈ Metric.ball (0 : EuclideanVec d) r, g u = L u := by
    intro u hu
    have hinner_col : ∀ a : Fin d, ⟪g u - L u, col a⟫_ℝ = 0 := fun a => by
      have h1 : ⟪g u, col a⟫_ℝ = ⟪u, eVec d a⟫_ℝ := by
        simp only [col, real_inner_smul_right, hg_inner u hu _ (hse_mem a), real_inner_smul_right]
        field_simp [hs_ne]
      have h2 : ⟪L u, col a⟫_ℝ = ⟪u, eVec d a⟫_ℝ := by
        rw [← hL_eVec a, hL_inner]
      rw [inner_sub_left, h1, h2, sub_self]
    have hinner_all : ∀ w : EuclideanVec d, ⟪g u - L u, L w⟫_ℝ = 0 := fun w => by
      change ⟪g u - L u, ∑ a : Fin d, (w a) • col a⟫_ℝ = 0
      rw [inner_sum]
      exact Finset.sum_eq_zero fun a _ => by rw [real_inner_smul_right, hinner_col a, mul_zero]
    have h0 := hinner_all (Leq.symm (g u - L u))
    have hLeq : L (Leq.symm (g u - L u)) = g u - L u := Leq.apply_symm_apply (g u - L u)
    rw [hLeq, real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  -- Existence + Uniqueness of `R`!
  refine ⟨R, ⟨f z₀ - orthApply R z₀, fun y hy => ?_⟩, ?_⟩
  · have hu : y - z₀ ∈ Metric.ball (0 : EuclideanVec d) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h1 := hg_eq_L (y - z₀) hu
    have h2 : z₀ + (y - z₀) = y := add_sub_cancel z₀ y
    simp only [g, h2] at h1
    change f y - f z₀ = orthApply R (y - z₀) at h1
    rw [orthApply_sub] at h1
    calc f y = (f y - f z₀) + f z₀ := by abel
      _ = (orthApply R y - orthApply R z₀) + f z₀ := by rw [h1]
      _ = orthApply R y + (f z₀ - orthApply R z₀) := by abel
  · rintro R' ⟨b', hR'⟩
    apply Subtype.ext; apply Units.ext; apply ContinuousLinearMap.ext; intro v
    -- Pick `t > 0` small enough that `z₀ + t • v ∈ ball z₀ r`!
    by_cases hv : v = 0
    · subst hv; simp
    · set t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv))
      have hm1 : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
      have hm2 : z₀ + t • v ∈ Metric.ball z₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        have : t * ‖v‖ = r / 2 := by simp only [t]; field_simp [hnv]
        rw [this]; exact half_lt_self hr
      have eq1 : f (z₀ + t • v) - f z₀ = orthApply R' (t • v) := by
        rw [hR' _ hm2, hR' _ hm1, add_sub_add_right_eq_sub, ← orthApply_sub, add_sub_cancel_left]
      have eq2 : f (z₀ + t • v) - f z₀ = orthApply R (t • v) := by
        have h1 := hg_eq_L (t • v) (by simpa [Metric.mem_ball, dist_eq_norm] using hm2)
        exact h1
      have hsm : t • orthApply R' v = t • orthApply R v := by
        rw [← orthApply_smul, ← orthApply_smul, ← eq1, eq2]
      exact congrArg (fun w : EuclideanVec d => w) (smul_right_injective (EuclideanVec d) ht_pos.ne' hsm)

end BallIsometryRigidity

/-! ### Part 3: Global Euclidean Ball Trivialization of `UnitTangent M` -/

section GlobalBallTriv

variable {d : ℕ} {hd : 2 ≤ d} (M : FlatConeMfd d hd)

/-- Chosen global isometry `φ : B_M(x, R) ≃ B_{ℝ^d}(0, R)` from `HasGlobalEuclideanBall`. -/
noncomputable def ballIso {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR) :
    Metric.ball x.1 R ≃ Metric.ball (0 : EuclideanVec d) R :=
  Classical.choose hb.2

lemma ballIso_center {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR) :
    ballIso M hb ⟨x.1, Metric.mem_ball_self hR⟩ = ⟨0, Metric.mem_ball_self hR⟩ :=
  (Classical.choose_spec hb.2).1

lemma ballIso_dist {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (a b : Metric.ball x.1 R) :
    dist a.1 b.1 = dist (ballIso M hb a).1 (ballIso M hb b).1 :=
  (Classical.choose_spec hb.2).2 a b

lemma ballIso_symm_dist {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (a b : Metric.ball (0 : EuclideanVec d) R) :
    dist ((ballIso M hb).symm a).1 ((ballIso M hb).symm b).1 = dist a.1 b.1 := by
  rw [ballIso_dist M hb, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Regular manifold point `φ⁻¹(y) ∈ M°` for `y ∈ B(0, R)`. -/
noncomputable def ballPt {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (y : EuclideanVec d) (hy : y ∈ Metric.ball (0 : EuclideanVec d) R) : MReg M :=
  ⟨((ballIso M hb).symm ⟨y, hy⟩).1, hb.1 ((ballIso M hb).symm ⟨y, hy⟩).2⟩

/-- On any flat chart `c ∈ M.charts` containing `ballPt M hb y hy`, `c ∘ φ⁻¹` is uniquely
    affine `z ↦ orthApply Q z + b` on a small Euclidean ball around `y`! -/
lemma ballChart_local_affine {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    {y : EuclideanVec d} (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (_hc : c ∈ M.charts)
    (hsrc : (ballPt M hb y hy).1 ∈ c.source) :
    ∃! Q : OrthGroup (EuclideanVec d),
      ∃ (δ : ℝ) (b : EuclideanVec d) (_hδ : 0 < δ)
        (hsub : Metric.ball y δ ⊆ Metric.ball (0 : EuclideanVec d) R),
        ∀ z (hz : z ∈ Metric.ball y δ),
          (ballPt M hb z (hsub hz)).1 ∈ c.source ∧
          c.toFun (ballPt M hb z (hsub hz)).1 = orthApply Q z + b := by
  obtain ⟨r₁, hr₁, hsub₁, hisom₁⟩ := c.localIsom (ballPt M hb y hy).1 hsrc
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
  set δ : ℝ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  have hδ_ball : Metric.ball y δ ⊆ Metric.ball (0 : EuclideanVec d) R :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂
  have hδ_src : ∀ z (hz : z ∈ Metric.ball y δ), (ballPt M hb z (hδ_ball hz)).1 ∈ Metric.ball (ballPt M hb y hy).1 r₁ := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    change dist ((ballIso M hb).symm ⟨z, hδ_ball hz⟩).1 ((ballIso M hb).symm ⟨y, hy⟩).1 < r₁
    rw [ballIso_symm_dist M hb]
    exact lt_of_lt_of_le hz (min_le_left _ _)
  let f : EuclideanVec d → EuclideanVec d := fun z =>
    if hz : z ∈ Metric.ball (0 : EuclideanVec d) R then c.toFun (ballPt M hb z hz).1 else 0
  have hf_isom : ∀ a ∈ Metric.ball y δ, ∀ b ∈ Metric.ball y δ, dist (f a) (f b) = dist a b := by
    intro a ha b hb'
    simp only [f, hδ_ball ha, hδ_ball hb', ↓reduceDIte]
    rw [hisom₁ _ (hδ_src a ha) _ (hδ_src b hb')]
    exact ballIso_symm_dist M hb ⟨a, hδ_ball ha⟩ ⟨b, hδ_ball hb'⟩
  obtain ⟨Q, ⟨b, hQb⟩, hQ_uniq⟩ := isometry_on_ball_affine hδ hf_isom
  refine ⟨Q, ⟨δ, b, hδ, hδ_ball, fun z hz => ?_⟩, ?_⟩
  · refine ⟨hsub₁ (hδ_src z hz), ?_⟩
    have h1 := hQb z hz
    simpa only [f, hδ_ball hz, ↓reduceDIte] using h1
  · rintro Q' ⟨δ', b', hδ', hsub', hQ'⟩
    set δ₀ : ℝ := min δ δ'
    have hδ₀ : 0 < δ₀ := lt_min hδ hδ'
    have hsub₀ : Metric.ball y δ₀ ⊆ Metric.ball y δ := Metric.ball_subset_ball (min_le_left _ _)
    have hsub₀' : Metric.ball y δ₀ ⊆ Metric.ball y δ' := Metric.ball_subset_ball (min_le_right _ _)
    have hf_isom₀ : ∀ a ∈ Metric.ball y δ₀, ∀ b ∈ Metric.ball y δ₀, dist (f a) (f b) = dist a b :=
      fun a ha b hb' => hf_isom a (hsub₀ ha) b (hsub₀ hb')
    obtain ⟨Q₀, _, hQ₀_uniq⟩ := isometry_on_ball_affine hδ₀ hf_isom₀
    have h1 : Q = Q₀ := hQ₀_uniq Q ⟨b, fun z hz => hQb z (hsub₀ hz)⟩
    have h2 : Q' = Q₀ := hQ₀_uniq Q' ⟨b', fun z hz => by
      simp only [f, hδ_ball (hsub₀ hz), ↓reduceDIte]
      exact (hQ' z (hsub₀' hz)).2⟩
    exact h2.trans h1.symm

/-- Canonical orthogonal rotation `Q_{c, φ}(y) ∈ O(d)` relating the Euclidean ball coordinates `φ`
    to any chart `c ∈ M.charts` at `y ∈ B(0, R)`. -/
noncomputable def ballChartRot {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (y : EuclideanVec d) (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
    (hsrc : (ballPt M hb y hy).1 ∈ c.source) : OrthGroup (EuclideanVec d) :=
  Classical.choose (ballChart_local_affine M hb hy hc hsrc).exists

/-- Compatibility of `ballChartRot` with `chartRot` across overlapping charts `c₁, c₂ ∈ M.charts`! -/
lemma ballChartRot_transition {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    {y : EuclideanVec d} (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    {c₁ c₂ : FlatChart M.core.Carrier M.core.Sigma d} (hc₁ : c₁ ∈ M.charts) (hc₂ : c₂ ∈ M.charts)
    (hsrc₁ : (ballPt M hb y hy).1 ∈ c₁.source) (hsrc₂ : (ballPt M hb y hy).1 ∈ c₂.source) :
    ballChartRot M hb y hy c₂ hc₂ hsrc₂ =
      chartRot M c₁ c₂ (ballPt M hb y hy).1 * ballChartRot M hb y hy c₁ hc₁ hsrc₁ := by
  have hspec₁ := Classical.choose_spec (ballChart_local_affine M hb hy hc₁ hsrc₁).exists
  obtain ⟨δ₁, b₁, hδ₁, hsub₁, haff₁⟩ := hspec₁
  have htr_ex := (flatChart_transition_unique M hc₁ hc₂ ⟨hsrc₁, hsrc₂⟩).exists
  have htr_spec := Classical.choose_spec htr_ex
  have hrot_eq : chartRot M c₁ c₂ (ballPt M hb y hy).1 = Classical.choose htr_ex := by
    unfold chartRot; rw [dif_pos ⟨hc₁, hc₂, hsrc₁, hsrc₂⟩]
  obtain ⟨_, r_tr, t_tr, hr_tr, hsub_tr, haff_tr⟩ := htr_spec
  set δ := min δ₁ r_tr
  have hδ : 0 < δ := lt_min hδ₁ hr_tr
  have hsub : Metric.ball y δ ⊆ Metric.ball (0 : EuclideanVec d) R :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
  have hQ_uniq := ballChart_local_affine M hb hy hc₂ hsrc₂
  refine hQ_uniq.unique (Classical.choose_spec hQ_uniq.exists) ?_
  refine ⟨δ, orthApply (chartRot M c₁ c₂ (ballPt M hb y hy).1) b₁ + t_tr, hδ, hsub, fun z hz => ?_⟩
  have hz₁ : z ∈ Metric.ball y δ₁ := Metric.ball_subset_ball (min_le_left _ _) hz
  have hdist_pt : (ballPt M hb z (hsub hz)).1 ∈ Metric.ball (ballPt M hb y hy).1 r_tr := by
    rw [Metric.mem_ball] at hz ⊢
    change dist ((ballIso M hb).symm ⟨z, hsub hz⟩).1 ((ballIso M hb).symm ⟨y, hy⟩).1 < r_tr
    rw [ballIso_symm_dist M hb]
    exact lt_of_lt_of_le hz (min_le_right _ _)
  refine ⟨(hsub_tr hdist_pt).2, ?_⟩
  rw [haff_tr _ hdist_pt, ← hrot_eq, (haff₁ z hz₁).2, orthApply_add, add_assoc]; rfl

/-- Canonical unit tangent bundle trivialization `ballTrivMk` over a global Euclidean ball `B_M(x, R)`:
    sends `(y, w) ∈ B(0, R) × S^{d-1}` to `UnitTangent M`, completely chart-independently! -/
noncomputable def ballTrivMk {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (y : EuclideanVec d) (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    (w : Metric.sphere (0 : EuclideanVec d) 1) : UnitTangent M :=
  let p := ballPt M hb y hy
  let c := frameChart M p
  let hc := frameChart_mem M p
  let hsrc := mem_frameChart_source M p
  utMk M c hc p hsrc (orthSphereMap (ballChartRot M hb y hy c hc hsrc) w)

lemma utProj_ballTrivMk {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (y : EuclideanVec d) (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    utProj M (ballTrivMk M hb y hy w) = ballPt M hb y hy := rfl

/-- Chart-independence of `ballTrivMk`: in ANY flat chart `c ∈ M.charts` containing `ballPt y`,
    `ballTrivMk` equals `utMk c (ballPt y) (orthSphereMap (ballChartRot y c) w)`! -/
lemma ballTrivMk_eq_utMk {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    {y : EuclideanVec d} (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    (hsrc : (ballPt M hb y hy).1 ∈ c.source)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    ballTrivMk M hb y hy w =
      utMk M c hc (ballPt M hb y hy) hsrc (orthSphereMap (ballChartRot M hb y hy c hc hsrc) w) := by
  unfold ballTrivMk
  apply Quotient.sound
  change unitTangentRel M _ _
  refine ⟨rfl, ?_⟩
  have htr := ballChartRot_transition M hb hy (frameChart_mem M (ballPt M hb y hy)) hc
    (mem_frameChart_source M (ballPt M hb y hy)) hsrc
  apply Subtype.ext
  change orthApply (ballChartRot M hb y hy c hc hsrc) w.1 =
    orthApply (chartRot M (frameChart M (ballPt M hb y hy)) c (ballPt M hb y hy).1)
      (orthApply (ballChartRot M hb y hy (frameChart M (ballPt M hb y hy))
        (frameChart_mem M (ballPt M hb y hy)) (mem_frameChart_source M (ballPt M hb y hy))) w.1)
  rw [htr]; rfl

/-- In any chart `c ∈ M.charts`, `utChartEquiv M c hc (ballTrivMk M hb y hy w)` equals
    `(c (ballPt y), orthSphereMap (ballChartRot y c) w)`! -/
lemma utChartEquiv_ballTrivMk {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    {y : EuclideanVec d} (hy : y ∈ Metric.ball (0 : EuclideanVec d) R)
    {c : FlatChart M.core.Carrier M.core.Sigma d} (hc : c ∈ M.charts)
    (hsrc : (ballPt M hb y hy).1 ∈ c.source)
    (w : Metric.sphere (0 : EuclideanVec d) 1) :
    (utChartEquiv M c hc ⟨ballTrivMk M hb y hy w, hsrc⟩).2 =
      orthSphereMap (ballChartRot M hb y hy c hc hsrc) w := by
  have h1 : (⟨ballTrivMk M hb y hy w, hsrc⟩ : { z : UnitTangent M // (utProj M z).1 ∈ c.source }) =
      ⟨utMk M c hc (ballPt M hb y hy) hsrc (orthSphereMap (ballChartRot M hb y hy c hc hsrc) w), hsrc⟩ :=
    Subtype.ext (ballTrivMk_eq_utMk M hb hy hc hsrc w)
  rw [h1]
  exact congrArg Prod.snd ((utChartEquiv M c hc).apply_symm_apply
    (⟨ballPt M hb y hy, hsrc⟩, orthSphereMap (ballChartRot M hb y hy c hc hsrc) w))

/-- Inverse trivialization `ballTrivInv` on `{ z : UnitTangent M | (utProj M z).1 ∈ B_M(x, R) }`:
    maps `z` to `(φ(utProj z), Q_{frame}⁻¹ (frameVel z)) ∈ B(0, R) × S^{d-1}`! -/
noncomputable def ballTrivInv {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (z : UnitTangent M) (hz : (utProj M z).1 ∈ Metric.ball x.1 R) :
    EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 :=
  let y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
  have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
  have hpt : ballPt M hb y hy = utProj M z := by
    apply Subtype.ext
    change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
    rw [Equiv.symm_apply_apply]
  let c := frameChart M (utProj M z)
  let hc := frameChart_mem M (utProj M z)
  let hsrc : (ballPt M hb y hy).1 ∈ c.source := hpt.symm ▸ mem_frameChart_source M (utProj M z)
  (y, orthSphereMap (ballChartRot M hb y hy c hc hsrc)⁻¹ (frameVel M z))

lemma ballTrivMk_ballTrivInv {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (z : UnitTangent M) (hz : (utProj M z).1 ∈ Metric.ball x.1 R) :
    ballTrivMk M hb (ballTrivInv M hb z hz).1 ((ballIso M hb ⟨(utProj M z).1, hz⟩).2) (ballTrivInv M hb z hz).2 = z := by
  dsimp only [ballTrivInv]
  set y := (ballIso M hb ⟨(utProj M z).1, hz⟩).1
  have hy : y ∈ Metric.ball (0 : EuclideanVec d) R := (ballIso M hb ⟨(utProj M z).1, hz⟩).2
  have hpt : ballPt M hb y hy = utProj M z := by
    apply Subtype.ext
    change ((ballIso M hb).symm (ballIso M hb ⟨(utProj M z).1, hz⟩)).1 = (utProj M z).1
    rw [Equiv.symm_apply_apply]
  set c := frameChart M (utProj M z)
  have hc := frameChart_mem M (utProj M z)
  have hsrc : (ballPt M hb y hy).1 ∈ c.source := hpt.symm ▸ mem_frameChart_source M (utProj M z)
  rw [ballTrivMk_eq_utMk M hb hy hc hsrc]
  have hvel : orthSphereMap (ballChartRot M hb y hy c hc hsrc)
      (orthSphereMap (ballChartRot M hb y hy c hc hsrc)⁻¹ (frameVel M z)) = frameVel M z := by
    apply Subtype.ext
    change (ballChartRot M hb y hy c hc hsrc * (ballChartRot M hb y hy c hc hsrc)⁻¹).1.val (frameVel M z).1 = (frameVel M z).1
    rw [mul_inv_cancel]; rfl
  change utMk M c hc (ballPt M hb y hy) hsrc
      (orthSphereMap (ballChartRot M hb y hy c hc hsrc)
        (orthSphereMap (ballChartRot M hb y hy c hc hsrc)⁻¹ (frameVel M z))) = z
  rw [hvel]
  have hcongr : ∀ (p₁ p₂ : MReg M) (hp₁ : p₁.1 ∈ c.source) (hp₂ : p₂.1 ∈ c.source), p₁ = p₂ →
      utMk M c hc p₁ hp₁ (frameVel M z) = utMk M c hc p₂ hp₂ (frameVel M z) := by
    rintro p₁ _ hp₁ hp₂ rfl; rfl
  rw [hcongr _ (utProj M z) hsrc (mem_frameChart_source M (utProj M z)) hpt]
  exact (utChartEquiv M c hc).symm_apply_apply ⟨z, mem_frameChart_source M (utProj M z)⟩ |> congrArg Subtype.val

/-- Overlap transition between TWO global Euclidean balls `hb₁` (around `x₁`, radius `R₁`)
    and `hb₂` (around `x₂`, radius `R₂`) on any common open ball `B(y₀, r) ⊆ B(0, R₁)` whose image
    lies inside `B_M(x₂, R₂)`: affine in `y` with CONSTANT orthogonal rotation `G ∈ O(d)`,
    and `ballTrivMk hb₂ (orthApply G y + t) (orthSphereMap G w) = ballTrivMk hb₁ y w`! -/
lemma ballTrivMk_overlap_affine
    {x₁ x₂ : MReg M} {R₁ R₂ : ℝ} {hR₁ : 0 < R₁} {hR₂ : 0 < R₂}
    (hb₁ : HasGlobalEuclideanBall d M.core.Sigma x₁.1 R₁ hR₁)
    (hb₂ : HasGlobalEuclideanBall d M.core.Sigma x₂.1 R₂ hR₂)
    {y₀ : EuclideanVec d} {r : ℝ} (hr : 0 < r)
    (hsub₁ : Metric.ball y₀ r ⊆ Metric.ball (0 : EuclideanVec d) R₁)
    (hsub₂ : ∀ y (hy : y ∈ Metric.ball y₀ r), (ballPt M hb₁ y (hsub₁ hy)).1 ∈ Metric.ball x₂.1 R₂) :
    ∃ (G : OrthGroup (EuclideanVec d)) (t : EuclideanVec d),
      ∀ y (hy : y ∈ Metric.ball y₀ r),
        ∃ hy₂ : orthApply G y + t ∈ Metric.ball (0 : EuclideanVec d) R₂,
          ballPt M hb₂ (orthApply G y + t) hy₂ = ballPt M hb₁ y (hsub₁ hy) ∧
          ∀ w : Metric.sphere (0 : EuclideanVec d) 1,
            ballTrivMk M hb₂ (orthApply G y + t) hy₂ (orthSphereMap G w) =
              ballTrivMk M hb₁ y (hsub₁ hy) w := by
  let f : EuclideanVec d → EuclideanVec d := fun y =>
    if hy : y ∈ Metric.ball y₀ r then (ballIso M hb₂ ⟨(ballPt M hb₁ y (hsub₁ hy)).1, hsub₂ y hy⟩).1 else 0
  have hf_isom : ∀ a ∈ Metric.ball y₀ r, ∀ b ∈ Metric.ball y₀ r, dist (f a) (f b) = dist a b := by
    intro a ha b hb'
    simp only [f, ha, hb', ↓reduceDIte]
    rw [← ballIso_dist M hb₂]
    exact ballIso_symm_dist M hb₁ ⟨a, hsub₁ ha⟩ ⟨b, hsub₁ hb'⟩
  obtain ⟨G, ⟨t, hGt⟩, _⟩ := isometry_on_ball_affine hr hf_isom
  refine ⟨G, t, fun y hy => ?_⟩
  have hfy : orthApply G y + t = (ballIso M hb₂ ⟨(ballPt M hb₁ y (hsub₁ hy)).1, hsub₂ y hy⟩).1 := by
    have h1 := (hGt y hy).symm
    simpa only [f, hy, ↓reduceDIte] using h1
  have hy₂ : orthApply G y + t ∈ Metric.ball (0 : EuclideanVec d) R₂ := by
    rw [hfy]; exact (ballIso M hb₂ ⟨(ballPt M hb₁ y (hsub₁ hy)).1, hsub₂ y hy⟩).2
  have hpt : ballPt M hb₂ (orthApply G y + t) hy₂ = ballPt M hb₁ y (hsub₁ hy) := by
    apply Subtype.ext
    have hsub_eq : (⟨orthApply G y + t, hy₂⟩ : Metric.ball (0 : EuclideanVec d) R₂) =
        ballIso M hb₂ ⟨(ballPt M hb₁ y (hsub₁ hy)).1, hsub₂ y hy⟩ := Subtype.ext hfy
    change ((ballIso M hb₂).symm ⟨orthApply G y + t, hy₂⟩).1 = (ballPt M hb₁ y (hsub₁ hy)).1
    rw [hsub_eq, Equiv.symm_apply_apply]
  refine ⟨hy₂, hpt, fun w => ?_⟩
  -- Pick `c := frameChart M (ballPt M hb₁ y)` and match `ballChartRot` by uniqueness!
  set p := ballPt M hb₁ y (hsub₁ hy)
  set c := frameChart M p
  have hc := frameChart_mem M p
  have hsrc₁ : (ballPt M hb₁ y (hsub₁ hy)).1 ∈ c.source := mem_frameChart_source M p
  have hsrc₂ : (ballPt M hb₂ (orthApply G y + t) hy₂).1 ∈ c.source := hpt.symm ▸ hsrc₁
  have hrot_rel : ballChartRot M hb₁ y (hsub₁ hy) c hc hsrc₁ =
      ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂ * G := by
    obtain ⟨δ₂, b₂, hδ₂, hsub_δ₂, haff₂⟩ :=
      Classical.choose_spec (ballChart_local_affine M hb₂ hy₂ hc hsrc₂).exists
    obtain ⟨δ₁, hδ₁, hsub_δ₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hδ_r : Metric.ball y δ ⊆ Metric.ball y₀ r := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub_δ₁
    have hδ_R₁ : Metric.ball y δ ⊆ Metric.ball (0 : EuclideanVec d) R₁ := hδ_r.trans hsub₁
    refine (ballChart_local_affine M hb₁ (hsub₁ hy) hc hsrc₁).unique
      (Classical.choose_spec (ballChart_local_affine M hb₁ (hsub₁ hy) hc hsrc₁).exists) ?_
    refine ⟨δ, orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) t + b₂, hδ, hδ_R₁, fun z hz => ?_⟩
    have hzr : z ∈ Metric.ball y₀ r := hδ_r hz
    have hGz_mem : orthApply G z + t ∈ Metric.ball (orthApply G y + t) δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
      have hsub_orth : orthApply G z - orthApply G y = orthApply G (z - y) := by
        change G.1.val z - G.1.val y = G.1.val (z - y); rw [map_sub]
      rw [hsub_orth, haar_orthApply_norm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
    have hfz : orthApply G z + t = (ballIso M hb₂ ⟨(ballPt M hb₁ z (hsub₁ hzr)).1, hsub₂ z hzr⟩).1 := by
      have h1 := (hGt z hzr).symm; simpa only [f, hzr, ↓reduceDIte] using h1
    have hpt_z : ballPt M hb₂ (orthApply G z + t) (hsub_δ₂ hGz_mem) = ballPt M hb₁ z (hδ_R₁ hz) := by
      apply Subtype.ext
      have hsub_eq : (⟨orthApply G z + t, hsub_δ₂ hGz_mem⟩ : Metric.ball (0 : EuclideanVec d) R₂) =
          ballIso M hb₂ ⟨(ballPt M hb₁ z (hsub₁ hzr)).1, hsub₂ z hzr⟩ := Subtype.ext hfz
      change ((ballIso M hb₂).symm ⟨orthApply G z + t, hsub_δ₂ hGz_mem⟩).1 = (ballPt M hb₁ z (hδ_R₁ hz)).1
      rw [hsub_eq, Equiv.symm_apply_apply]
    refine ⟨hpt_z ▸ (haff₂ _ hGz_mem).1, ?_⟩
    rw [← hpt_z, (haff₂ _ hGz_mem).2]
    change orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) (orthApply G z + t) + b₂ =
      orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂ * G) z +
        (orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) t + b₂)
    have hadd : orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) (orthApply G z + t) =
        orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) (orthApply G z) +
        orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) t :=
      (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂).1.val.map_add _ _
    have hmul : orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂ * G) z =
        orthApply (ballChartRot M hb₂ (orthApply G y + t) hy₂ c hc hsrc₂) (orthApply G z) := rfl
    rw [hadd, hmul, add_assoc]
  rw [ballTrivMk_eq_utMk M hb₂ hy₂ hc hsrc₂, ballTrivMk_eq_utMk M hb₁ (hsub₁ hy) hc hsrc₁, hrot_rel]
  have hcongr : ∀ (p₁ p₂ : MReg M) (hp₁ : p₁.1 ∈ c.source) (hp₂ : p₂.1 ∈ c.source)
      (v₁ v₂ : Metric.sphere (0 : EuclideanVec d) 1), p₁ = p₂ → v₁ = v₂ →
      utMk M c hc p₁ hp₁ v₁ = utMk M c hc p₂ hp₂ v₂ := by
    rintro p₁ _ hp₁ hp₂ v₁ _ rfl rfl; rfl
  exact hcongr _ _ hsrc₂ hsrc₁ _ _ hpt (Subtype.ext rfl)

/-- **Measure preservation on global Euclidean balls:** for any measurable `A ⊆ B(0, R) × S^{d-1}`,
    `ν { z | ∃ hz : (utProj z).1 ∈ B_M(x, R), ballTrivInv z hz ∈ A } = Vol(M)⁻¹ * (vol × σ)(A)`. -/
theorem nu_ballTriv {ν : Measure (UnitTangent M)} [IsProbabilityMeasure ν]
    (hν_chart : ∀ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
      (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1)),
      MeasurableSet A → A ⊆ c.target ×ˢ Set.univ →
      ν { z | ∃ (hz : (utProj M z).1 ∈ c.source),
            (c.toFun (utProj M z).1, (utChartEquiv M c hc ⟨z, hz⟩).2) ∈ A } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A))
    {x : MReg M} {R : ℝ} {hR : 0 < R}
    (hb : HasGlobalEuclideanBall d M.core.Sigma x.1 R hR)
    (A : Set (EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1))
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Metric.ball (0 : EuclideanVec d) R ×ˢ Set.univ) :
    ν { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ A } =
      (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) A) := by
  haveI : NeZero d := neZero_of_two_le hd
  haveI : IsFiniteMeasure (sphereProbMeasure d) := isFiniteMeasure_sphereProbMeasure d
  -- Lindelöf countable cover of `B(0, R)` by small balls where `c_n ∘ φ⁻¹ = orthApply Q_n + b_n`!
  have hloc : ∀ y ∈ Metric.ball (0 : EuclideanVec d) R,
      ∃ (δ : ℝ), 0 < δ ∧ ∃ (hsub : Metric.ball y δ ⊆ Metric.ball (0 : EuclideanVec d) R),
        ∃ (c : FlatChart M.core.Carrier M.core.Sigma d) (hc : c ∈ M.charts)
          (Q : OrthGroup (EuclideanVec d)) (b : EuclideanVec d),
          ∀ z (hz : z ∈ Metric.ball y δ),
            ∃ (hsrc : (ballPt M hb z (hsub hz)).1 ∈ c.source),
              c.toFun (ballPt M hb z (hsub hz)).1 = orthApply Q z + b ∧
              ballChartRot M hb z (hsub hz) c hc hsrc = Q := by
    intro y hy
    set c := frameChart M (ballPt M hb y hy)
    have hc := frameChart_mem M (ballPt M hb y hy)
    have hsrc := mem_frameChart_source M (ballPt M hb y hy)
    obtain ⟨δ, b, hδ, hsub, haff⟩ := Classical.choose_spec (ballChart_local_affine M hb hy hc hsrc).exists
    set Q := ballChartRot M hb y hy c hc hsrc
    refine ⟨δ, hδ, hsub, c, hc, Q, b, fun z hz => ⟨(haff z hz).1, (haff z hz).2, ?_⟩⟩
    refine (ballChart_local_affine M hb (hsub hz) hc (haff z hz).1).unique
      (Classical.choose_spec (ballChart_local_affine M hb (hsub hz) hc (haff z hz).1).exists) ?_
    obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    exact ⟨δ', b, hδ', hsub'.trans hsub, fun z' hz' => haff z' (hsub' hz')⟩
  -- Use `TopologicalSpace.isOpen_iUnion_countable` on the family of open balls `Metric.ball y δ`!
  let idx : Type := { y : EuclideanVec d // y ∈ Metric.ball (0 : EuclideanVec d) R }
  let U : idx → Set (EuclideanVec d) := fun y => Metric.ball y.1 (Classical.choose (hloc y.1 y.2))
  have hU_open : ∀ i : idx, IsOpen (U i) := fun _ => Metric.isOpen_ball
  have hU_cov : ⋃ i : idx, U i = Metric.ball (0 : EuclideanVec d) R := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun i => (Classical.choose_spec (hloc i.1 i.2)).2.choose
    · intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  rw [hU_cov] at hS_cov
  have hS_ne : S.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.biUnion_empty] at hS_cov
    have h0 : (0 : EuclideanVec d) ∈ Metric.ball (0 : EuclideanVec d) R := Metric.mem_ball_self hR
    rw [← hS_cov] at h0; exact h0
  obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range hS_ne
  let B : ℕ → Set (EuclideanVec d) := fun n => U (seq n)
  let E : ℕ → Set (EuclideanVec d) := fun n => B n \ ⋃ k < n, B k
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    (hU_open (seq n)).measurableSet.diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => (hU_open (seq k)).measurableSet)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro y hym hyn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hyn.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hym.1⟩)
    · exact hym.2 (Set.mem_iUnion₂.mpr ⟨n, hgt, hyn.1⟩)
  have hE_cov : ⋃ n : ℕ, E n = Metric.ball (0 : EuclideanVec d) R := by
    have hB_cov : ⋃ n : ℕ, B n = Metric.ball (0 : EuclideanVec d) R := by
      rw [← hS_cov, hseq, Set.biUnion_range]
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => (Set.diff_subset).trans (Set.subset_iUnion B n |>.trans hB_cov.subset)
    · intro y hy
      rw [← hB_cov, Set.mem_iUnion] at hy
      let n := Nat.find hy
      have hn : y ∈ B n := Nat.find_spec hy
      have hmin : ∀ k < n, y ∉ B k := fun k hk => Nat.find_min hy hk
      exact Set.mem_iUnion.mpr ⟨n, hn, by simp only [Set.mem_iUnion, not_exists]; exact hmin⟩
  -- For each `n`, prove BOTH measurability AND the measure identity on `A ∩ (E n ×ˢ univ)` using `hν_chart` on `c_n`!
  have hpiece_both : ∀ n : ℕ,
      MeasurableSet { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ A ∩ (E n ×ˢ Set.univ) } ∧
      ν { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ A ∩ (E n ×ˢ Set.univ) } =
        (M.core.vol Set.univ)⁻¹ * ((volume.prod (sphereProbMeasure d)) (A ∩ (E n ×ˢ Set.univ))) := by
    intro n
    set i := seq n
    set δₙ := Classical.choose (hloc i.1 i.2)
    obtain ⟨hsub_i, cₙ, hcₙ, Qₙ, bₙ, haff_i⟩ := (Classical.choose_spec (hloc i.1 i.2)).2
    -- Define the affine-orthogonal measurable equivalence `Φₙ(y, w) = (Qₙ y + bₙ, Qₙ w)`!
    let Φ_x : EuclideanVec d ≃ᵐ EuclideanVec d :=
      { toFun := fun y => orthApply Qₙ y + bₙ
        invFun := fun y' => orthApply Qₙ⁻¹ (y' - bₙ)
        left_inv := fun y => by
          dsimp only; rw [add_sub_cancel_right]; change (Qₙ⁻¹.1 * Qₙ.1).val y = y; simp
        right_inv := fun y' => by
          dsimp only; change (Qₙ.1 * Qₙ⁻¹.1).val (y' - bₙ) + bₙ = y'; simp
        measurable_toFun := (Qₙ.1.val.continuous.add continuous_const).measurable
        measurable_invFun := (Qₙ⁻¹.1.val.continuous.comp (continuous_id.sub continuous_const)).measurable }
    let Φ_v : Metric.sphere (0 : EuclideanVec d) 1 ≃ᵐ Metric.sphere (0 : EuclideanVec d) 1 :=
      { toFun := orthSphereMap Qₙ
        invFun := orthSphereMap Qₙ⁻¹
        left_inv := fun v => Subtype.ext (by change (Qₙ⁻¹.1 * Qₙ.1).val v.1 = v.1; simp)
        right_inv := fun v => Subtype.ext (by change (Qₙ.1 * Qₙ⁻¹.1).val v.1 = v.1; simp)
        measurable_toFun := ((Qₙ.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable
        measurable_invFun := ((Qₙ⁻¹.1.val.continuous.comp continuous_subtypeVal).subtype_mk _).measurable }
    let Φₙ := Φ_x.prodCongr Φ_v
    have hmp_x : MeasurePreserving Φ_x volume volume := by
      have h1 : MeasurePreserving (fun y : EuclideanVec d => orthApply Qₙ y) volume volume :=
        (orthToLinearIsometryEquiv Qₙ).measurePreserving
      have h2 : MeasurePreserving (fun y : EuclideanVec d => y + bₙ) volume volume :=
        measurePreserving_add_right volume bₙ
      exact h2.comp h1
    have hmp_v : MeasurePreserving Φ_v (sphereProbMeasure d) (sphereProbMeasure d) :=
      haar_measurePreserving_orthSphereMap Qₙ
    have hmp_prod : MeasurePreserving Φₙ (volume.prod (sphereProbMeasure d)) (volume.prod (sphereProbMeasure d)) :=
      hmp_x.prod hmp_v
    set Aₙ := A ∩ (E n ×ˢ Set.univ)
    have hAₙ_meas : MeasurableSet Aₙ := hA_meas.inter ((hE_meas n).prod MeasurableSet.univ)
    set Aₙ' := Φₙ '' Aₙ
    have hAₙ'_meas : MeasurableSet Aₙ' := Φₙ.measurableSet_image.mpr hAₙ_meas
    have hAₙ'_sub : Aₙ' ⊆ cₙ.target ×ˢ Set.univ := by
      rintro _ ⟨⟨y, w⟩, ⟨_, hyE, _⟩, rfl⟩
      have hyB : y ∈ Metric.ball i.1 δₙ := hyE.1
      obtain ⟨hsrc, haff, _⟩ := haff_i y hyB
      refine ⟨?_, Set.mem_univ _⟩
      change orthApply Qₙ y + bₙ ∈ cₙ.target
      rw [← haff]; exact cₙ.mapsTo hsrc
    -- Set equality: `{z | ∃ hz, ballTrivInv z hz ∈ Aₙ} = {z | ∃ hsrc, (cₙ z, v_{cₙ}) ∈ Aₙ'}`!
    have hset_eq : { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ Aₙ } =
        { z | ∃ (hz : (utProj M z).1 ∈ cₙ.source), (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) ∈ Aₙ' } := by
      ext z; constructor
      · rintro ⟨hz, hmem⟩
        set y := (ballTrivInv M hb z hz).1
        set w := (ballTrivInv M hb z hz).2
        have hyB : y ∈ Metric.ball i.1 δₙ := hmem.2.1.1
        obtain ⟨hsrc, haff, hrot⟩ := haff_i y hyB
        have hmk := ballTrivMk_ballTrivInv M hb z hz
        have hpt_z : ballPt M hb y (hsub_i hyB) = utProj M z := by
          rw [← utProj_ballTrivMk M hb y (hsub_i hyB) w, hmk]
        have hz_src : (utProj M z).1 ∈ cₙ.source := hpt_z ▸ hsrc
        refine ⟨hz_src, (y, w), hmem, ?_⟩
        ext1
        · change orthApply Qₙ y + bₙ = cₙ.toFun (utProj M z).1
          rw [← haff, hpt_z]
        · change orthSphereMap Qₙ w = (utChartEquiv M cₙ hcₙ ⟨z, hz_src⟩).2
          have h1 := utChartEquiv_ballTrivMk M hb (hsub_i hyB) hcₙ hsrc w
          rw [hrot] at h1
          have hsub_eq : (⟨ballTrivMk M hb y (hsub_i hyB) w, hsrc⟩ : { u : UnitTangent M // (utProj M u).1 ∈ cₙ.source }) =
              ⟨z, hz_src⟩ := Subtype.ext hmk
          rw [hsub_eq] at h1
          exact h1.symm
      · rintro ⟨hz_src, ⟨y, w⟩, hmem, heq⟩
        have hyB : y ∈ Metric.ball i.1 δₙ := hmem.2.1.1
        obtain ⟨hsrc_y, haff, hrot⟩ := haff_i y hyB
        have hto : cₙ.toFun (utProj M z).1 = cₙ.toFun (ballPt M hb y (hsub_i hyB)).1 := by
          rw [haff]; exact (congrArg Prod.fst heq).symm
        have hpt_eq : utProj M z = ballPt M hb y (hsub_i hyB) := by
          apply Subtype.ext
          rw [← cₙ.left_inv _ hz_src, ← cₙ.left_inv _ hsrc_y, hto]
        have hz_ball : (utProj M z).1 ∈ Metric.ball x.1 R := by
          rw [hpt_eq]; exact ((ballIso M hb).symm ⟨y, hsub_i hyB⟩).2
        have hz_eq_mk : z = ballTrivMk M hb y (hsub_i hyB) w := by
          have hpair : utChartEquiv M cₙ hcₙ ⟨z, hz_src⟩ =
              utChartEquiv M cₙ hcₙ ⟨ballTrivMk M hb y (hsub_i hyB) w, hsrc_y⟩ := by
            ext1
            · exact Subtype.ext hpt_eq
            · have h1 := utChartEquiv_ballTrivMk M hb (hsub_i hyB) hcₙ hsrc_y w
              rw [hrot] at h1
              rw [h1]; exact (congrArg Prod.snd heq).symm
          exact congrArg Subtype.val ((utChartEquiv M cₙ hcₙ).injective hpair)
        refine ⟨hz_ball, ?_⟩
        -- Show `ballTrivInv M hb z hz_ball = (y, w)`!
        have hinv_eq : ballTrivInv M hb z hz_ball = (y, w) := by
          have hy_eq : (ballIso M hb ⟨(utProj M z).1, hz_ball⟩).1 = y := by
            have h1 : (⟨(utProj M z).1, hz_ball⟩ : Metric.ball x.1 R) = (ballIso M hb).symm ⟨y, hsub_i hyB⟩ :=
              Subtype.ext (show (utProj M z).1 = (ballPt M hb y (hsub_i hyB)).1 by rw [hpt_eq])
            rw [h1, Equiv.apply_symm_apply]
          ext1
          · exact hy_eq
          · have hmk1 : ballTrivMk M hb (ballTrivInv M hb z hz_ball).1
                ((ballIso M hb ⟨(utProj M z).1, hz_ball⟩).2) (ballTrivInv M hb z hz_ball).2 =
                ballTrivMk M hb y (hsub_i hyB) w :=
              (ballTrivMk_ballTrivInv M hb z hz_ball).trans hz_eq_mk
            have hvel1 := congrArg (fun u : UnitTangent M =>
              if hu : (utProj M u).1 ∈ cₙ.source then (utChartEquiv M cₙ hcₙ ⟨u, hu⟩).2 else w) hmk1
            have hsrc_l : (utProj M (ballTrivMk M hb (ballTrivInv M hb z hz_ball).1
                ((ballIso M hb ⟨(utProj M z).1, hz_ball⟩).2) (ballTrivInv M hb z hz_ball).2)).1 ∈ cₙ.source := by
              rw [hmk1]; exact hsrc_y
            have hsrc_r : (utProj M (ballTrivMk M hb y (hsub_i hyB) w)).1 ∈ cₙ.source := hsrc_y
            simp only [hsrc_l, hsrc_r, ↓reduceDIte] at hvel1
            have hcongr_mk : ∀ (y₁ y₂ : EuclideanVec d) (hy₁ : y₁ ∈ Metric.ball 0 R) (hy₂ : y₂ ∈ Metric.ball 0 R)
                (v : Metric.sphere (0 : EuclideanVec d) 1), y₁ = y₂ →
                ballTrivMk M hb y₁ hy₁ v = ballTrivMk M hb y₂ hy₂ v := by rintro y₁ _ hy₁ hy₂ v rfl; rfl
            have hmk_eq : (⟨ballTrivMk M hb (ballTrivInv M hb z hz_ball).1
                ((ballIso M hb ⟨(utProj M z).1, hz_ball⟩).2) (ballTrivInv M hb z hz_ball).2, hsrc_l⟩ :
                { u : UnitTangent M // (utProj M u).1 ∈ cₙ.source }) =
                ⟨ballTrivMk M hb y (hsub_i hyB) (ballTrivInv M hb z hz_ball).2, hsrc_y⟩ :=
              Subtype.ext (hcongr_mk _ _ _ _ _ hy_eq)
            rw [hmk_eq, utChartEquiv_ballTrivMk M hb (hsub_i hyB) hcₙ hsrc_y,
              utChartEquiv_ballTrivMk M hb (hsub_i hyB) hcₙ hsrc_y, hrot] at hvel1
            exact Φ_v.injective hvel1
        rw [hinv_eq]; exact hmem
    rw [hset_eq]
    refine ⟨?_, ?_⟩
    · have hdom_open : IsOpen (utChartDomain M cₙ) := isOpen_utChartDomain M cₙ
      let ψ : utChartDomain M cₙ → EuclideanVec d × Metric.sphere (0 : EuclideanVec d) 1 := fun u =>
        ((utChartHomeomorph M cₙ hcₙ u).1.1, (utChartHomeomorph M cₙ hcₙ u).2)
      have hψ_meas : Measurable ψ :=
        ((continuous_subtypeVal.comp (continuous_fst.comp (utChartHomeomorph M cₙ hcₙ).continuous)).prodMk
          (continuous_snd.comp (utChartHomeomorph M cₙ hcₙ).continuous)).measurable
      have hsub_eq : { z : UnitTangent M | ∃ (hz : (utProj M z).1 ∈ cₙ.source),
          (cₙ.toFun (utProj M z).1, (utChartEquiv M cₙ hcₙ ⟨z, hz⟩).2) ∈ Aₙ' } =
          Subtype.val '' (ψ ⁻¹' Aₙ') := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨hz, hmem⟩; exact ⟨z, hz, hmem, rfl⟩
        · rintro ⟨z', hz', hmem, rfl⟩; exact ⟨hz', hmem⟩
      rw [hsub_eq]
      exact (MeasurableEmbedding.subtype_coe hdom_open.measurableSet).measurableSet_image.mpr (hψ_meas hAₙ'_meas)
    · rw [hν_chart cₙ hcₙ Aₙ' hAₙ'_meas hAₙ'_sub]
      congr 1
      have hpre : Φₙ ⁻¹' Aₙ' = Aₙ := Φₙ.preimage_image Aₙ
      rw [← hmp_prod.measure_preimage hAₙ'_meas.nullMeasurableSet, hpre]
  -- Sum `hpiece_both n` over `n : ℕ`!
  have hdisj_z : Pairwise (Function.onFun Disjoint fun n : ℕ =>
      { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ A ∩ (E n ×ˢ Set.univ) }) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨hz1, h1⟩ ⟨hz2, h2⟩
    exact Set.disjoint_left.mp (hE_disj hmn) h1.2.1 h2.2.1
  have hunion_z : { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ A } =
      ⋃ n : ℕ, { z | ∃ (hz : (utProj M z).1 ∈ Metric.ball x.1 R), ballTrivInv M hb z hz ∈ A ∩ (E n ×ˢ Set.univ) } := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · rintro ⟨hz, hmem⟩
      have h1 : (ballTrivInv M hb z hz).1 ∈ Metric.ball (0 : EuclideanVec d) R := (hA_sub hmem).1
      rw [← hE_cov, Set.mem_iUnion] at h1
      obtain ⟨n, hn⟩ := h1
      exact ⟨n, hz, hmem, hn⟩
    · rintro ⟨n, hz, hmem, _⟩; exact ⟨hz, hmem⟩
  have hunion_A : A = ⋃ n : ℕ, (A ∩ (E n ×ˢ Set.univ)) := by
    ext q; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · intro hq; have h1 := (hA_sub hq).1; rw [← hE_cov, Set.mem_iUnion] at h1
      obtain ⟨n, hn⟩ := h1; exact ⟨n, hq, hn⟩
    · rintro ⟨_, hq, _⟩; exact hq
  have hdisj_A : Pairwise (Function.onFun Disjoint fun n : ℕ => A ∩ (E n ×ˢ Set.univ)) := fun m n hmn => by
    rw [Function.onFun, Set.disjoint_left]
    rintro q ⟨_, hm, _⟩ ⟨_, hn, _⟩
    exact Set.disjoint_left.mp (hE_disj hmn) hm hn
  rw [hunion_z, measure_iUnion hdisj_z (fun n => (hpiece_both n).1)]
  conv_rhs => rw [hunion_A, measure_iUnion hdisj_A (fun n => hA_meas.inter ((hE_meas n).prod MeasurableSet.univ)),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => (hpiece_both n).2

end GlobalBallTriv

end PolyhedralBilliards

end
