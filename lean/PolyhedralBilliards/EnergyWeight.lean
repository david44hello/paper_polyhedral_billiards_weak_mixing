-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import PolyhedralBilliards.SpectralRigidity

/-! # A bounded multiplier for finite spatial energy

The multiplier rises by two up to the last mode, then by one, then follows
a translate of the three-dimensional weight. This keeps the low-mode energy
exact and absorbs the entire remaining tail by the projected Pestov inequality.
-/

@[expose] public section
namespace PolyhedralBilliards

open Filter PolyhedralBilliards.PestovCore
open scoped Topology InnerProductSpace

section

noncomputable def energyWeight (d N k : ℕ) : ℝ :=
  if k < N then 2 * (k : ℝ) + d
  else (2 * (N : ℝ) + d - 1) * (1 + gamma3 k - gamma3 N)

variable {d N k : ℕ}

theorem energyWeight_bound (hd : 2 ≤ d) (hN : d ≤ N) (k : ℕ) :
    |energyWeight d N k| ≤ 2 * (2 * (N : ℝ) + d) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 ≤ (N:ℝ) := by positivity
  unfold energyWeight
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    have : (k:ℝ) < N := by exact_mod_cast h
    linarith
  · obtain ⟨h1,h2⟩ := gamma3_bounds k
    obtain ⟨h3,h4⟩ := gamma3_bounds N
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith [mul_nonneg (show 0 ≤ 2 * (N:ℝ) + d - 1 by linarith)
      (show 0 ≤ 1 - gamma3 k + gamma3 N by linarith)]

private theorem step_dominates (hd : 2 ≤ d) (hN : d ≤ N) (h4 : 4 ≤ N)
    (hk : N ≤ k + 1) :
    (2 * (N : ℝ) + d - 1) * (gamma3 k - gamma3 (k-1)) ≤
    energyWeight d N k - energyWeight d N (k-1) := by
  have hk1 : 1 ≤ k := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  by_cases h : N < k
  · simp only [energyWeight, if_neg (show ¬k < N by omega), if_neg (show ¬k-1 < N by omega)]
    exact le_of_eq (by ring)
  have hh : (2 * (N : ℝ) + d - 1) * (gamma3 k - gamma3 (k-1)) ≤ 1 := by
    have hk3 : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have hdN : (d:ℝ) ≤ N := by exact_mod_cast hN
    have hNk : (N:ℝ) ≤ k + 1 := by exact_mod_cast hk
    rw [gamma3_step k hk1, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine hh.trans ?_
  rcases lt_or_eq_of_le (le_of_not_gt h) with hlt|rfl
  · simp only [energyWeight, if_pos hlt, if_pos (show k-1 < N by omega), hcast]
    linarith
  · simp only [energyWeight, lt_self_iff_false, ↓reduceIte, if_pos (show k-1 < k by omega), hcast]
    linarith

private theorem energyWeight_excess (hd : 2 ≤ d) (hN : d ≤ N) (h4 : 4 ≤ N)
    (hk : N ≤ k) (x b : ℝ) (hb : b ≤ (1 + r3 k) * x ^ 2) :
    (2 * (N:ℝ) + d - 1) * delta3 k * x ^ 2 ≤
      energyWeight d N k * x ^ 2 - energyWeight d N (k-2) * b := by
  let A : ℝ := 2 * (N:ℝ) + d - 1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) N]
  have h₁ := step_dominates hd hN h4 (k := k) (by omega)
  have h₂ := step_dominates hd hN h4 (k := k-1) (by omega)
  rw [Nat.sub_sub] at h₂
  have hdiff : A * (gamma3 k - gamma3 (k-2)) ≤
      energyWeight d N k - energyWeight d N (k-2) := by
    unfold A; linarith
  have hub : energyWeight d N k ≤ A * gamma3 k := by
    rw [energyWeight, if_neg (by omega)]
    exact mul_le_mul_of_nonneg_left (by linarith [(gamma3_bounds N).1]) hA
  have hub' : energyWeight d N (k-2) ≤ A * gamma3 (k-2) := by linarith
  have hpos : 0 ≤ energyWeight d N (k-2) := by
    unfold energyWeight
    split_ifs
    · positivity
    · exact mul_nonneg hA (by linarith [(gamma3_bounds (k-2)).1, (gamma3_bounds N).2])
  have he : A * delta3 k ≤ energyWeight d N k - energyWeight d N (k-2) * (1+r3 k) := by
    unfold delta3
    linarith [mul_le_mul_of_nonneg_right hub' (r3_nonneg k (by omega))]
  change A * delta3 k * _ ≤ _
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg x), mul_le_mul_of_nonneg_left hb hpos]

private theorem energyWeight_tail (hd : 2 ≤ d) (hN : d ≤ N) (h4 : 4 ≤ N)
    (hk : N < k) (x y b c : ℝ) (hb : b ≤ (1 + r3 k) * x ^ 2) (hc : c ≤ x * y) :
    -y ^ 2 ≤ energyWeight d N k * x ^ 2 - energyWeight d N (k-2) * b -
      (energyWeight d N k - energyWeight d N (k-1)) * c := by
  let A : ℝ := 2 * (N:ℝ) + d - 1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) N]
  have he := energyWeight_excess hd hN h4 hk.le x b hb
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hdiff : energyWeight d N k - energyWeight d N (k-1) =
      A * (1 / ((k:ℝ) * (k+1))) := by
    rw [← gamma3_step k (by omega)]
    simp only [energyWeight, if_neg (show ¬k < N by omega), if_neg (show ¬k-1 < N by omega)]
    unfold A; ring
  have hcoef : A / ((k:ℝ)+1)^2 ≤ 1 := by
    have hdN : (d:ℝ) ≤ N := by exact_mod_cast hN
    have hNk : (N:ℝ) < k := by exact_mod_cast hk
    rw [div_le_one (by positivity)]; unfold A; nlinarith
  have hy : (1 / ((k:ℝ) * (k+1))) * c ≤ delta3 k * x^2 + 1 / ((k:ℝ)+1)^2 * y^2 := by
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 / ((k:ℝ) * (k+1)) by positivity)
    refine h.trans ?_
    have hxy : 1 / ((k:ℝ) * (k+1)) * (x*y) ≤
        1 / (k:ℝ)^2 * x^2 + 1 / ((k:ℝ)+1)^2 * y^2 := by
      have hh := sq_nonneg (x / (k:ℝ) - y / ((k:ℝ)+1))
      have eq : 1 / (k:ℝ)^2 * x^2 + 1 / ((k:ℝ)+1)^2 * y^2 -
          2 * (1 / ((k:ℝ) * (k+1)) * (x*y)) =
          (x / (k:ℝ) - y / ((k:ℝ)+1))^2 := by
        field_simp; ring
      linarith [show 0 ≤ 1 / (k:ℝ)^2 * x^2 by positivity,
        show 0 ≤ 1 / ((k:ℝ)+1)^2 * y^2 by positivity]
    exact hxy.trans (add_le_add (mul_le_mul_of_nonneg_right
      (delta3_gt_inv_sq k (by omega)).le (sq_nonneg x)) le_rfl)
  rw [hdiff]
  have hc' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)
  have hh := mul_le_mul_of_nonneg_left hy hA
  rw [div_eq_mul_one_div] at hc'
  unfold A at *
  linarith

/-- The endpoint correction for summing the weighted identity by parts. -/
private noncomputable def flux (d N : ℕ) (b c y : ℕ → ℝ) (k : ℕ) :=
  (if 1 ≤ k then energyWeight d N (k-1) * (b (k+1) - c k) else 0) +
  (if 2 ≤ k then energyWeight d N (k-2) * b k else 0) +
  (if k = 1 then ((d:ℝ)-2) * b 1 else 0) +
  (if k = 0 then 0 else if k ≤ N then c (k-1) else y k ^ 2)

private theorem local_energy (hd : 2 ≤ d) (hN : d ≤ N) (h4 : 4 ≤ N)
    (x b c y g : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ k ≥ 2, b k ≤ (1 + r3 k) * x k ^ 2) (hb0 : b 0 = 0)
    (hg : ∀ k, g k = (2 * (k : ℝ) + d) * x k ^ 2 - (2 * (k : ℝ) + d - 4) * b k)
    (hc : ∀ k, c k ≤ x k * y (k+1))
    (hc0 : |c 0 - y 0 ^ 2| ≤ E) (hb1 : 2 * c 0 ≤ b 1 + y 0 ^ 2)
    (ht : ∀ k ≥ 1, c k + c (k-1) ≤ y k ^ 2 + E) (k : ℕ) :
    (if k < N then g k else 0) ≤
      energyWeight d N k * (x k ^ 2 - b (k+2) - c k + c (k+1)) +
      (flux d N b c y (k+1) - flux d N b c y k) + y k ^ 2 +
      (if k ≤ N then d * E else 0) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have he : E ≤ (d:ℝ) * E := by nlinarith
  by_cases hk0 : k = 0
  · subst k
    rw [abs_le] at hc0
    have hdiff : c 0 - b 1 ≤ E := by linarith
    simp [flux, energyWeight, hg, hb0, show 0 < N by omega, show 1 ≤ N by omega]
    linarith [mul_le_mul_of_nonneg_left hdiff (show 0 ≤ (d:ℝ) - 2 by linarith)]
  by_cases hk1 : k = 1
  · subst k
    have ht1 := ht 1 le_rfl
    norm_num at ht1
    norm_num [flux, energyWeight, hg, show 0 < N by omega, show 1 < N by omega,
      show 1 ≤ N by omega, show 2 ≤ N by omega]
    linarith
  have hk : 2 ≤ k := by omega
  have hflux :
      energyWeight d N k * (x k ^ 2 - b (k+2) - c k + c (k+1)) +
      (flux d N b c y (k+1) - flux d N b c y k) =
      energyWeight d N k * x k ^ 2 - energyWeight d N (k-2) * b k -
      (energyWeight d N k - energyWeight d N (k-1)) * c k +
      (if k+1 ≤ N then c k else y (k+1) ^ 2) - (if k ≤ N then c (k-1) else y k ^ 2) := by
    simp only [flux, if_pos (show 1 ≤ k+1 by omega), if_pos (show 1 ≤ k by omega),
      if_pos (show 2 ≤ k+1 by omega), if_pos hk, if_neg (show k+1 ≠ 1 by omega),
      if_neg hk1, if_neg (show k+1 ≠ 0 by omega), if_neg hk0,
      Nat.add_sub_cancel, show k+1-2 = k-1 by omega]
    ring
  rw [hflux]
  rcases lt_trichotomy k N with h|rfl|h
  · have hstep : energyWeight d N k - energyWeight d N (k-1) = 2 := by
      simp only [energyWeight, if_pos h, if_pos (show k-1 < N by omega),
        Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
      ring
    rw [hstep, if_pos h, if_pos (show k+1 ≤ N by omega), if_pos h.le, if_pos h.le,
      hg, energyWeight, energyWeight, if_pos h, if_pos (show k-2 < N by omega),
      Nat.cast_sub hk, Nat.cast_ofNat]
    linarith [ht k (by omega)]
  · have hstep : energyWeight d k k - energyWeight d k (k-1) = 1 := by
      simp only [energyWeight, if_neg (lt_irrefl k), if_pos (show k-1 < k by omega),
        Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
      ring
    have h0 : 0 ≤ energyWeight d k k * x k ^ 2 - energyWeight d k (k-2) * b k := by
      refine le_trans ?_ (energyWeight_excess hd hN h4 le_rfl (x k) (b k) (hb k hk))
      exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (le_trans (by positivity) (delta3_gt_inv_sq k hk).le)) (sq_nonneg _)
    rw [hstep, if_neg (lt_irrefl k), if_neg (show ¬k+1 ≤ k by omega), if_pos le_rfl, if_pos le_rfl]
    linarith [ht k (by omega), sq_nonneg (y (k+1))]
  · rw [if_neg (show ¬k < N by omega), if_neg (show ¬k+1 ≤ N by omega), if_neg h.not_ge, if_neg h.not_ge]
    linarith [energyWeight_tail hd hN h4 h (x k) (y (k+1)) (b k) (c k) (hb k hk) (hc k)]


private theorem flux_zero (hd : 2 ≤ d) (hN : d ≤ N) (b c y : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0))
    (hy : Tendsto (fun k => y k ^ 2) atTop (𝓝 0)) :
    Tendsto (flux d N b c y) atTop (𝓝 0) := by
  have hmul (m : ℕ) (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun k => energyWeight d N (k-m) * f k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (show Tendsto (fun k => (2 * (2 * (N:ℝ) + d)) * ‖f k‖) atTop (𝓝 0) by
        simpa using hf.norm.const_mul (2 * (2 * (N:ℝ) + d)))
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (energyWeight_bound hd hN _) (norm_nonneg _)
  have hs := ((hmul 1 (fun k => b (k+1) - c k)
    (by simpa using (hb.comp (tendsto_add_atTop_nat 1)).sub hc)).add (hmul 2 b hb)).add hy
  simp only [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop N] with k hk
  simp [flux, show 2 ≤ k by omega, show 1 ≤ k by omega, show k ≠ 0 by omega,
    show k ≠ 1 by omega, hk.not_ge]

/-- The finite energy bound uses just a one-sided estimate on the lowering part. -/
theorem energy_bound_of_shift (hd : 2 ≤ d) (hN : d ≤ N) (h4 : 4 ≤ N)
    (x b c y g : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ k ≥ 2, b k ≤ (1 + r3 k) * x k ^ 2) (hb0 : b 0 = 0)
    (hg : ∀ k, g k = (2 * (k : ℝ) + d) * x k ^ 2 - (2 * (k : ℝ) + d - 4) * b k)
    (hc : ∀ k, c k ≤ x k * y (k+1))
    (hc0 : |c 0 - y 0 ^ 2| ≤ E) (hb1 : 2 * c 0 ≤ b 1 + y 0 ^ 2)
    (ht : ∀ k ≥ 1, c k + c (k-1) ≤ y k ^ 2 + E)
    (hbz : Tendsto b atTop (𝓝 0)) (hcz : Tendsto c atTop (𝓝 0))
    (Y S : ℝ) (hy : HasSum (fun k => y k ^ 2) Y)
    (hs : HasSum (fun k => energyWeight d N k *
        (x k ^ 2 - b (k+2) - c k + c (k+1))) S) :
    ∑ k ∈ Finset.range N, g k ≤ S + Y + ((N:ℝ)+1) * (d * E) := by
  have hz := flux_zero hd hN b c y hbz hcz hy.summable.tendsto_atTop_zero
  have hzero : flux d N b c y 0 = 0 := by simp [flux]
  have lim := ((hs.tendsto_sum_nat.add hz).add hy.tendsto_sum_nat).add_const (((N:ℝ)+1) * (d * E))
  rw [add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop N] with n hn
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun k _ => local_energy hd hN h4 x b c y g E hE hb hb0 hg hc hc0 hb1 ht k)
  have hi : (Finset.range n).filter (fun k => k < N) = Finset.range N := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hj : (Finset.range n).filter (fun k => k ≤ N) = Finset.range (N+1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [Finset.sum_add_distrib, Finset.sum_range_sub, hzero, sub_zero,
    ← Finset.sum_filter, hi, hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  exact hsum


end
end PolyhedralBilliards
end

