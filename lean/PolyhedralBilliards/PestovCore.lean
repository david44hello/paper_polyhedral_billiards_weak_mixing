-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Algebraic Pestov Identities, `d = 3` Weight, Bilinear Shift `(B1)`, and Finite-`M` Telescoping

Formalizes the exact algebraic, combinatorial, and abstract Hilbert-space core of Sections 3–4 of:
*Ergodicity and Weak Mixing of Irrational Polyhedral Billiards in Arbitrary Dimensions and Exact Classification of One-Dimensional N-Particle Hard-Point Gases*

All proofs are completely machine-checked using only Lean's standard foundations.
-/

namespace PolyhedralBilliards.PestovCore

open scoped BigOperators InnerProductSpace ComplexConjugate

/-! ## Part 1: Spherical-Harmonic Pestov Coefficients (Lemma 3.1 & Remark 3.2) -/

/-- Spherical Laplacian eigenvalue `κ_j = j(j + d - 2)`. -/
def kappa (d j : ℝ) : ℝ := j * (j + d - 2)

/-- Eigenvalue shift coefficient for `X_+ u_j` in Lemma 3.1(a), eq. (3.7). -/
theorem divperp_mode_coeff_plus (d j : ℝ) :
    (1 / 2 : ℝ) * (-kappa d (j + 1) + kappa d j - (d - 1)) = -(j + d - 1) := by
  unfold kappa
  ring

/-- Eigenvalue shift coefficient for `X_- u_j` in Lemma 3.1(a), eq. (3.7). -/
theorem divperp_mode_coeff_minus (d j : ℝ) :
    (1 / 2 : ℝ) * (-kappa d (j - 1) + kappa d j - (d - 1)) = j - 1 := by
  unfold kappa
  ring

/-- Coefficients of `(P1)` in Lemma 3.1(b). -/
theorem pestov_P1_coeffs (d j : ℝ) :
    2 * (j + d - 1) - (d - 1) = 2 * j + d - 1 ∧
    -2 * (j - 1) - (d - 1) = -(2 * j + d - 3) := by
  constructor <;> ring

/-- Subtraction of Hodge gradient component from `(P1)` in Lemma 3.1(c), giving `(P2)`. -/
theorem pestov_hodge_sub_plus (d j : ℝ) (hj : j + 1 ≠ 0) :
    (2 * j + d - 1) - (j + d - 1) / (j + 1) = j * (2 * j + d) / (j + 1) := by
  field_simp [hj]
  ring

/-- Addition of Hodge gradient component to `(P1)` in Lemma 3.1(c), giving `(P2)`. -/
theorem pestov_hodge_sub_minus (d j : ℝ) (hjd : j + d - 3 ≠ 0) :
    (2 * j + d - 3) + (j - 1) / (j + d - 3) =
      (j + d - 2) * (2 * j + d - 4) / (j + d - 3) := by
  field_simp [hjd]
  ring

/-- Key dimensional-trichotomy polynomial identity of Lemma 3.1(c):
    `(j + 1)(j + d - 2)(2j + d - 4) - j(2j + d)(j + d - 3) = (d - 4)(d - 2)`. -/
theorem pestov_polynomial_identity {R : Type*} [CommRing R] (d j : R) :
    (j + 1) * (j + d - 2) * (2 * j + d - 4) - j * (2 * j + d) * (j + d - 3) =
      (d - 4) * (d - 2) := by
  ring

/-- Equivalence of `(P2)` and `(P3)` for all `d ≥ 3` and `j ≥ 1` (Lemma 3.1(c)). -/
theorem pestov_P2_to_P3 (d j : ℕ) (hd : 3 ≤ d) (hj : 1 ≤ j) (a b p : ℝ)
    (hP2 : p = ((j : ℝ) * (2 * j + d) / (j + 1)) * a -
               (((j : ℝ) + d - 2) * (2 * j + d - 4) / (j + d - 3)) * b) :
    (1 - ((d : ℝ) - 4) * ((d : ℝ) - 2) /
          (((j : ℝ) + 1) * ((j : ℝ) + d - 2) * (2 * j + d - 4))) * a - b =
      (((j : ℝ) + d - 3) / (((j : ℝ) + d - 2) * (2 * j + d - 4))) * p := by
  have hdR : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hjR : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have h1 : (j : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (j : ℝ) + d - 2 ≠ 0 := by linarith
  have h3 : 2 * (j : ℝ) + d - 4 ≠ 0 := by linarith
  have h4 : (j : ℝ) + d - 3 ≠ 0 := by linarith
  rw [hP2]
  field_simp [h1, h2, h3, h4]
  ring

/-- Specialization of `(P3)` to `d = 3`, eq. (3.12) in Remark 3.2. -/
theorem pestov_P3_d3 (j : ℕ) (hj : 1 ≤ j) (a b p : ℝ)
    (hP2 : p = ((j : ℝ) * (2 * j + 3) / (j + 1)) * a -
               (((j : ℝ) + 1) * (2 * j - 1) / (j : ℝ)) * b) :
    (1 + 1 / (2 * (j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2 - 1)) * a - b =
      ((j : ℝ) / (((j : ℝ) + 1) * (2 * j - 1))) * p := by
  have hjR : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have hP2' : p = ((j : ℝ) * (2 * j + (3 : ℕ)) / (j + 1)) * a -
      (((j : ℝ) + (3 : ℕ) - 2) * (2 * j + (3 : ℕ) - 4) / (j + (3 : ℕ) - 3)) * b := by
    push_cast
    convert hP2 using 1
    ring_nf
  have h := pestov_P2_to_P3 3 j (le_refl 3) hj a b p hP2'
  have hfac : 2 * (j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2 - 1 = ((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) - 1) := by
    ring
  have hden : ((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) - 1) ≠ 0 := by
    have : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
    positivity
  push_cast at h
  have heq1 : ((j : ℝ) + 3 - 2) * (2 * (j : ℝ) + 3 - 4) = ((j : ℝ) + 1) * (2 * (j : ℝ) - 1) := by
    ring
  have heq2 : ((j : ℝ) + 1) * ((j : ℝ) + 3 - 2) * (2 * (j : ℝ) + 3 - 4) =
      2 * (j : ℝ) ^ 3 + 3 * (j : ℝ) ^ 2 - 1 := by
    ring
  have heq3 : (j : ℝ) + 3 - 3 = (j : ℝ) := by ring
  have heq4 : ((3 : ℝ) - 4) * ((3 : ℝ) - 2) = -1 := by norm_num
  rw [heq1, heq2, heq3, heq4] at h
  simpa [sub_neg_eq_add, neg_div] using h

/-! ## Part 2: Closed-Form `d = 3` Weight Sequence `γ_k = 2 - 1/(k+1)` (Lemma 4.2) -/

/-- Explicit bounded nondecreasing weight for `d = 3` in Lemma 4.2. -/
noncomputable def gamma3 (k : ℕ) : ℝ := 2 - 1 / ((k : ℝ) + 1)

/-- Remainder coefficient `r_k = 1 / (2k^3 + 3k^2 - 1)` for `d = 3`. -/
noncomputable def r3 (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 - 1)

/-- Effective excess weight `δ_k = γ_k - γ_{k-2}(1 + r_k)` for `k ≥ 2`. -/
noncomputable def delta3 (k : ℕ) : ℝ := gamma3 k - gamma3 (k - 2) * (1 + r3 k)

theorem gamma3_bounds (k : ℕ) : 1 ≤ gamma3 k ∧ gamma3 k < 2 := by
  unfold gamma3
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]
    exact hk
  have hgt : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hpos
  constructor <;> linarith

theorem gamma3_step (k : ℕ) (hk : 1 ≤ k) :
    gamma3 k - gamma3 (k - 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  unfold gamma3
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
  rw [hk_cast]
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h1 : (k : ℝ) ≠ 0 := by linarith
  have h2 : (k : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) - 1 + 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- Closed form of `δ_k` in Lemma 4.2:
    `γ_k - γ_{k-2}(1 + r_k) = (4k^2 + 1) / ((k - 1)(k + 1)^2(2k - 1))`. -/
theorem delta3_closed_form (k : ℕ) (hk : 2 ≤ k) :
    delta3 k = (4 * (k : ℝ) ^ 2 + 1) / (((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)) := by
  unfold delta3 gamma3 r3
  have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by simpa using Nat.cast_sub hk
  rw [hk_cast]
  have hkR : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hfac : 2 * (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 - 1 = ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1) := by
    ring
  have h1 : (k : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) - 2 + 1 ≠ 0 := by linarith
  have h4 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  rw [hfac]
  field_simp [h1, h2, h3, h4]
  ring

/-- Exact surplus of `δ_k` over `1/k^2` in Lemma 4.2. -/
theorem delta3_sub_inv_sq (k : ℕ) (hk : 2 ≤ k) :
    delta3 k - 1 / (k : ℝ) ^ 2 =
      ((k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) + 4 * (k : ℝ) ^ 2 + ((k : ℝ) - 1)) /
        ((k : ℝ) ^ 2 * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)) := by
  rw [delta3_closed_form k hk]
  have hkR : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have h0 : (k : ℝ) ≠ 0 := by linarith
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (k : ℝ) + 1 ≠ 0 := by linarith
  have h3 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have hden1 : (((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero 2 h2)) h3
  have hden2 : ((k : ℝ) ^ 2 * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) h1) (pow_ne_zero 2 h2)) h3
  rw [div_sub_div _ _ hden1 (pow_ne_zero 2 h0), div_eq_div_iff (mul_ne_zero hden1 (pow_ne_zero 2 h0)) hden2]
  ring

/-- Strict positivity `δ_k > 1/k^2` for all `k ≥ 2` (Lemma 4.2). -/
theorem delta3_gt_inv_sq (k : ℕ) (hk : 2 ≤ k) :
    1 / (k : ℝ) ^ 2 < delta3 k := by
  suffices h : 0 < delta3 k - 1 / (k : ℝ) ^ 2 by linarith
  rw [delta3_sub_inv_sq k hk]
  have hkR : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have h0 : (0 : ℝ) < k := by linarith
  have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h3 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hnum : 0 < (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) + 4 * (k : ℝ) ^ 2 + ((k : ℝ) - 1) := by
    positivity
  have hden : 0 < (k : ℝ) ^ 2 * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1) := by
    positivity
  exact div_pos hnum hden

/-- Young's inequality absorption for the `(γ_j - γ_{j-1}) |C_j|` terms in Lemma 4.2 (`j ≥ 2`). -/
theorem gamma3_young_absorption (j : ℕ) (hj : 2 ≤ j) (lam x y : ℝ) :
    (gamma3 j - gamma3 (j - 1)) * (2 * |lam| * x * y) ≤
      delta3 j * x ^ 2 + lam ^ 2 * y ^ 2 := by
  rw [gamma3_step j (by omega)]
  have hjR : (2 : ℝ) ≤ j := Nat.ofNat_le_cast.mpr hj
  have hjpos : (0 : ℝ) < j := by linarith
  have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hsq : 0 ≤ (x / (j : ℝ) - |lam| * y / ((j : ℝ) + 1)) ^ 2 := sq_nonneg _
  have hstep1 :
      1 / ((j : ℝ) * ((j : ℝ) + 1)) * (2 * |lam| * x * y) ≤
        (1 / (j : ℝ) ^ 2) * x ^ 2 + (lam ^ 2 / ((j : ℝ) + 1) ^ 2) * y ^ 2 := by
    have hlam : |lam| ^ 2 = lam ^ 2 := sq_abs lam
    have hdiff :
        (1 / (j : ℝ) ^ 2) * x ^ 2 + (lam ^ 2 / ((j : ℝ) + 1) ^ 2) * y ^ 2 -
          1 / ((j : ℝ) * ((j : ℝ) + 1)) * (2 * |lam| * x * y) =
          (x / (j : ℝ) - |lam| * y / ((j : ℝ) + 1)) ^ 2 := by
      rw [← hlam]
      field_simp [hjpos.ne', hj1pos.ne']
      ring
    linarith
  have hdelta : 1 / (j : ℝ) ^ 2 ≤ delta3 j := le_of_lt (delta3_gt_inv_sq j hj)
  have h1 : (1 / (j : ℝ) ^ 2) * x ^ 2 ≤ delta3 j * x ^ 2 :=
    mul_le_mul_of_nonneg_right hdelta (sq_nonneg x)
  have hj1ge : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : (lam ^ 2 / ((j : ℝ) + 1) ^ 2) * y ^ 2 ≤ lam ^ 2 * y ^ 2 := by
    have hdiv : lam ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ lam ^ 2 :=
      div_le_self (sq_nonneg lam) hj1ge
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg y)
  linarith

/-- Elementary tail domination `r_k ≤ 1 / (2k^3)` used in Section 4.3 Step 1 (`d = 3`). -/
theorem r3_le_inv_two_cube (k : ℕ) (hk : 1 ≤ k) :
    r3 k ≤ 1 / (2 * (k : ℝ) ^ 3) := by
  unfold r3
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hpos : 0 < 2 * (k : ℝ) ^ 3 := by positivity
  have hle : 2 * (k : ℝ) ^ 3 ≤ 2 * (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 - 1 := by nlinarith
  exact one_div_le_one_div_of_le hpos hle

/-! ## Part 3: Abstract Bilinear Shift Identity `(B1)` (Lemma 3.3(b)) -/

section BilinearIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Paper-convention inner product: linear in the first slot, conjugate-linear in the second slot. -/
noncomputable def ip (x y : H) : ℂ := ⟪y, x⟫_ℂ

@[simp] lemma ip_add_left (x y z : H) : ip (x + y) z = ip x z + ip y z := inner_add_right z x y
@[simp] lemma ip_add_right (x y z : H) : ip x (y + z) = ip x y + ip x z := inner_add_left y z x
@[simp] lemma ip_sub_left (x y z : H) : ip (x - y) z = ip x z - ip y z := inner_sub_right z x y
@[simp] lemma ip_sub_right (x y z : H) : ip x (y - z) = ip x y - ip x z := inner_sub_left y z x
@[simp] lemma ip_smul_left (a : ℂ) (x y : H) : ip (a • x) y = a * ip x y := inner_smul_right y x a
@[simp] lemma ip_smul_right (a : ℂ) (x y : H) : ip x (a • y) = star a * ip x y :=
  inner_smul_left y x a

lemma ip_conj_symm (x y : H) : star (ip x y) = ip y x := inner_conj_symm x y

lemma ip_self_eq_norm_sq (x : H) : ip x x = ((‖x‖ : ℝ) ^ 2 : ℂ) := by
  unfold ip
  exact inner_self_eq_norm_sq_to_K x

/-- Boundary sesquilinear form `C_j(u, v) = iλ ⟨X_+ u_j, v_{j+1}⟩ - iλ ⟨u_{j+1}, X_+ v_j⟩`. -/
noncomputable def CForm (lam : ℝ) (u Xp_u v Xp_v : ℕ → H) (j : ℕ) : ℂ :=
  (Complex.I * (lam : ℂ)) * ip (Xp_u j) (v (j + 1)) -
    (Complex.I * (lam : ℂ)) * ip (u (j + 1)) (Xp_v j)

/-- Diagonal identity `C_j(u, u) = -2 Re ⟨iλ u_{j+1}, X_+ u_j⟩` (Lemma 3.3(b)). -/
theorem CForm_diag (lam : ℝ) (u Xp_u : ℕ → H) (j : ℕ) :
    CForm lam u Xp_u u Xp_u j =
      ((-2 * (ip ((Complex.I * (lam : ℂ)) • u (j + 1)) (Xp_u j)).re : ℝ) : ℂ) := by
  unfold CForm
  set z : ℂ := ip ((Complex.I * (lam : ℂ)) • u (j + 1)) (Xp_u j)
  have hz : z = (Complex.I * (lam : ℂ)) * ip (u (j + 1)) (Xp_u j) := by
    simp [z]
  have hconj : star z = -(Complex.I * (lam : ℂ)) * ip (Xp_u j) (u (j + 1)) := by
    rw [hz, star_mul', star_mul', ip_conj_symm, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hsum : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  calc
    (Complex.I * (lam : ℂ)) * ip (Xp_u j) (u (j + 1)) -
        (Complex.I * (lam : ℂ)) * ip (u (j + 1)) (Xp_u j)
      = -(z + star z) := by rw [hconj, hz]; ring
    _ = -((2 * z.re : ℝ) : ℂ) := by rw [hsum]
    _ = ((-2 * z.re : ℝ) : ℂ) := by push_cast; ring

/-- Modewise `(j+1)`-st summand of `⟨Au, L_m^{(γ)} v⟩ + ⟨L_m^{(γ)} u, Av⟩` splits into
    spatial part `2 γ_j (⟨X_+ u_j, X_+ v_j⟩ - ⟨X_- u_{j+2}, X_- v_{j+2}⟩)` plus
    spectral telescoping difference `γ_j (C_j - C_{j+1})`. -/
theorem bilinear_mode_identity (lam : ℝ) (γ : ℕ → ℝ)
    (u Xp_u Xm_u v Xp_v Xm_v : ℕ → H) (j : ℕ)
    (hadj1 : ip (u (j + 1)) (Xm_v (j + 2)) = -ip (Xp_u (j + 1)) (v (j + 2)))
    (hadj2 : ip (Xm_u (j + 2)) (v (j + 1)) = -ip (u (j + 2)) (Xp_v (j + 1))) :
    let Au := Xp_u j + Xm_u (j + 2) - (Complex.I * (lam : ℂ)) • u (j + 1)
    let Av := Xp_v j + Xm_v (j + 2) - (Complex.I * (lam : ℂ)) • v (j + 1)
    let Lu := ((γ j : ℝ) : ℂ) • (Xp_u j - Xm_u (j + 2))
    let Lv := ((γ j : ℝ) : ℂ) • (Xp_v j - Xm_v (j + 2))
    ip Au Lv + ip Lu Av =
      2 * ((γ j : ℝ) : ℂ) * (ip (Xp_u j) (Xp_v j) - ip (Xm_u (j + 2)) (Xm_v (j + 2))) +
        ((γ j : ℝ) : ℂ) * (CForm lam u Xp_u v Xp_v j - CForm lam u Xp_u v Xp_v (j + 1)) := by
  intro Au Av Lu Lv
  dsimp only [Au, Av, Lu, Lv, CForm]
  simp only [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right, ip_sub_left, ip_sub_right,
    Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
  rw [hadj1, hadj2]
  ring

/-- Finite summation by parts for `∑_{j=m}^{N-1} γ_j (C_j - C_{j+1})` (`m < N`). -/
theorem sum_by_parts_C (γ : ℕ → ℂ) (C : ℕ → ℂ) (m N : ℕ) (h : m < N) :
    ∑ j ∈ Finset.Ico m N, γ j * (C j - C (j + 1)) =
      γ m * C m + ∑ j ∈ Finset.Ico (m + 1) N, (γ j - γ (j - 1)) * C j - γ (N - 1) * C N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction k with
  | zero =>
    simp
    ring
  | succ k ih =>
    have h1 : m ≤ m + k + 1 := by omega
    have h2 : m + 1 ≤ m + k + 1 := by omega
    have heq1 : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
    rw [heq1, Finset.sum_Ico_succ_top h1, ih, Finset.sum_Ico_succ_top h2]
    have hsub1 : (m + k + 1) - 1 = m + k := by omega
    have hsub2 : (m + k + 1 + 1) - 1 = m + k + 1 := by omega
    rw [hsub1, hsub2]
    ring

/-- Finite-index re-indexing of the spatial quadratic form `Q_{m,N}^{(γ)}`:
    for `N ≥ m + 2`,
    `∑_{j=m}^{N-1} γ_j (A_j - B_{j+2}) = γ_m A_m + γ_{m+1} A_{m+1} + ∑_{j=m+2}^{N-1} (γ_j A_j - γ_{j-2} B_j) - γ_{N-2} B_N - γ_{N-1} B_{N+1}`. -/
theorem spatial_form_reindex (γ A B : ℕ → ℂ) (m N : ℕ) (h : m + 2 ≤ N) :
    ∑ j ∈ Finset.Ico m N, γ j * (A j - B (j + 2)) =
      γ m * A m + γ (m + 1) * A (m + 1) +
        ∑ j ∈ Finset.Ico (m + 2) N, (γ j * A j - γ (j - 2) * B j) -
        γ (N - 2) * B N - γ (N - 1) * B (N + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero =>
    have hIco : Finset.Ico m (m + 2) = {m, m + 1} := by
      ext x; simp [Finset.mem_Ico]; omega
    rw [hIco]
    have hne : m ≠ m + 1 := by omega
    rw [Finset.sum_pair hne]
    simp
    ring
  | succ k ih =>
    have h1 : m ≤ m + 2 + k := by omega
    have h2 : m + 2 ≤ m + 2 + k := by omega
    have heq : m + 2 + (k + 1) = (m + 2 + k) + 1 := by omega
    rw [heq, Finset.sum_Ico_succ_top h1, ih, Finset.sum_Ico_succ_top h2]
    have hs1 : (m + 2 + k) - 2 = m + k := by omega
    have hs2 : (m + 2 + k) - 1 = m + k + 1 := by omega
    have hs3 : (m + 2 + k + 1) - 2 = m + k + 1 := by omega
    have hs4 : (m + 2 + k + 1) - 1 = m + 2 + k := by omega
    have hs5 : m + 2 + k + 1 + 1 = m + 2 + k + 2 := by omega
    rw [hs1, hs2, hs3, hs4, hs5]
    ring

/-- Exact finite-truncation `(B1)` identity (Lemma 3.3(b)): combining `bilinear_mode_identity`,
    `spatial_form_reindex`, and `sum_by_parts_C`. -/
theorem bilinear_B1_finite (lam : ℝ) (γ : ℕ → ℝ)
    (u Xp_u Xm_u v Xp_v Xm_v : ℕ → H) (m N : ℕ) (hN : m + 2 ≤ N)
    (hadj1 : ∀ j, ip (u (j + 1)) (Xm_v (j + 2)) = -ip (Xp_u (j + 1)) (v (j + 2)))
    (hadj2 : ∀ j, ip (Xm_u (j + 2)) (v (j + 1)) = -ip (u (j + 2)) (Xp_v (j + 1))) :
    ∑ j ∈ Finset.Ico m N,
      (ip (Xp_u j + Xm_u (j + 2) - (Complex.I * (lam : ℂ)) • u (j + 1))
          (((γ j : ℝ) : ℂ) • (Xp_v j - Xm_v (j + 2))) +
       ip (((γ j : ℝ) : ℂ) • (Xp_u j - Xm_u (j + 2)))
          (Xp_v j + Xm_v (j + 2) - (Complex.I * (lam : ℂ)) • v (j + 1))) =
    2 * (((γ m : ℝ) : ℂ) * ip (Xp_u m) (Xp_v m) +
         ((γ (m + 1) : ℝ) : ℂ) * ip (Xp_u (m + 1)) (Xp_v (m + 1)) +
         ∑ j ∈ Finset.Ico (m + 2) N,
           (((γ j : ℝ) : ℂ) * ip (Xp_u j) (Xp_v j) -
            ((γ (j - 2) : ℝ) : ℂ) * ip (Xm_u j) (Xm_v j)) -
         ((γ (N - 2) : ℝ) : ℂ) * ip (Xm_u N) (Xm_v N) -
         ((γ (N - 1) : ℝ) : ℂ) * ip (Xm_u (N + 1)) (Xm_v (N + 1))) +
    ((γ m : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v m +
    ∑ j ∈ Finset.Ico (m + 1) N,
      (((γ j : ℝ) : ℂ) - ((γ (j - 1) : ℝ) : ℂ)) * CForm lam u Xp_u v Xp_v j -
    ((γ (N - 1) : ℝ) : ℂ) * CForm lam u Xp_u v Xp_v N := by
  have hmode : ∀ j ∈ Finset.Ico m N,
      ip (Xp_u j + Xm_u (j + 2) - (Complex.I * (lam : ℂ)) • u (j + 1))
          (((γ j : ℝ) : ℂ) • (Xp_v j - Xm_v (j + 2))) +
      ip (((γ j : ℝ) : ℂ) • (Xp_u j - Xm_u (j + 2)))
          (Xp_v j + Xm_v (j + 2) - (Complex.I * (lam : ℂ)) • v (j + 1)) =
      2 * (((γ j : ℝ) : ℂ) * (ip (Xp_u j) (Xp_v j) - ip (Xm_u (j + 2)) (Xm_v (j + 2)))) +
        ((γ j : ℝ) : ℂ) * (CForm lam u Xp_u v Xp_v j - CForm lam u Xp_u v Xp_v (j + 1)) := by
    intro j _
    simpa [mul_assoc] using bilinear_mode_identity lam γ u Xp_u Xm_u v Xp_v Xm_v j (hadj1 j) (hadj2 j)
  rw [Finset.sum_congr rfl hmode, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [spatial_form_reindex (fun j => ((γ j : ℝ) : ℂ))
      (fun j => ip (Xp_u j) (Xp_v j)) (fun j => ip (Xm_u j) (Xm_v j)) m N hN]
  rw [sum_by_parts_C (fun j => ((γ j : ℝ) : ℂ)) (CForm lam u Xp_u v Xp_v) m N (by omega)]
  ring

/-! ## Part 4: Finite-`M` RHS Summation (Lemma 4.5) -/

/-- Mode-by-mode integration by parts identity eq. (4.4) from `⟨w_{m+1}, X_+ w_m⟩ = -⟨X_- w_{m+1}, w_m⟩`. -/
theorem mode_ibp_real (lam : ℝ) (w Xp Xm : ℕ → H) (m : ℕ)
    (hadj : ip (w (m + 1)) (Xp m) = -ip (Xm (m + 1)) (w m)) :
    (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re =
      (ip ((Complex.I * (lam : ℂ)) • w m) (Xm (m + 1))).re := by
  have h1 : ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m) =
      star (ip ((Complex.I * (lam : ℂ)) • w m) (Xm (m + 1))) := by
    simp only [ip_smul_left, hadj, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, ip_conj_symm]
    ring
  rw [h1, Complex.star_def, Complex.conj_re]

/-- Lemma 4.5 eq. (4.6): at `m = 0`, `Re ⟨iλ w_1, X_+ w_0⟩ = λ^2 ‖w_0‖^2 = ‖X_- w_1‖^2`. -/
theorem m0_rhs (lam : ℝ) (w Xp Xm : ℕ → H)
    (hibp0 : (ip ((Complex.I * (lam : ℂ)) • w 1) (Xp 0)).re =
             (ip ((Complex.I * (lam : ℂ)) • w 0) (Xm 1)).re)
    (heig0 : Xm 1 = (Complex.I * (lam : ℂ)) • w 0) :
    (ip ((Complex.I * (lam : ℂ)) • w 1) (Xp 0)).re = lam ^ 2 * ‖w 0‖ ^ 2 ∧
    lam ^ 2 * ‖w 0‖ ^ 2 = ‖Xm 1‖ ^ 2 := by
  have hnorm : ‖(Complex.I * (lam : ℂ)) • w 0‖ ^ 2 = lam ^ 2 * ‖w 0‖ ^ 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hself : (ip ((Complex.I * (lam : ℂ)) • w 0) ((Complex.I * (lam : ℂ)) • w 0)).re =
      lam ^ 2 * ‖w 0‖ ^ 2 := by
    rw [ip_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re, hnorm]
  constructor
  · rw [hibp0, heig0, hself]
  · rw [heig0, hnorm]

/-- Lemma 4.5 eq. (4.5): Finite-`M` right-hand side summation
    `2 ∑_{m=0}^M Re ⟨iλ w_{m+1}, X_+ w_m⟩ = λ^2 ∑_{j=0}^M ‖w_j‖^2 + Re ⟨iλ w_{M+1}, X_+ w_M⟩`. -/
theorem finite_M_rhs (lam : ℝ) (w Xp Xm : ℕ → H)
    (hibp : ∀ m, (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re =
                 (ip ((Complex.I * (lam : ℂ)) • w m) (Xm (m + 1))).re)
    (heig0 : Xm 1 = (Complex.I * (lam : ℂ)) • w 0)
    (heig : ∀ j ≥ 1, Xp (j - 1) + Xm (j + 1) = (Complex.I * (lam : ℂ)) • w j)
    (M : ℕ) :
    2 * ∑ m ∈ Finset.range (M + 1), (ip ((Complex.I * (lam : ℂ)) • w (m + 1)) (Xp m)).re =
      lam ^ 2 * ∑ j ∈ Finset.range (M + 1), ‖w j‖ ^ 2 +
        (ip ((Complex.I * (lam : ℂ)) • w (M + 1)) (Xp M)).re := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    have h0 := (m0_rhs lam w Xp Xm (hibp 0) heig0).1
    linarith
  | succ M ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_add, mul_add]
    have hstep :
        (ip ((Complex.I * (lam : ℂ)) • w (M + 1)) (Xp M)).re +
          (ip ((Complex.I * (lam : ℂ)) • w (M + 2)) (Xp (M + 1))).re =
        lam ^ 2 * ‖w (M + 1)‖ ^ 2 := by
      rw [hibp (M + 1), ← Complex.add_re, ← ip_add_right]
      have h := heig (M + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rw [h, ip_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re, norm_smul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith

end BilinearIdentity

/-! ## Part 5: Finite-`M` Step B Telescoping & Step 2 Parseval Cancellation (Theorem 1.2(a)) -/

/-- Exact finite-`M` algebraic identity for dimension `d = 2` (Section 4.3, Case 1). -/
theorem finite_M_step_B_d2 (a grad : ℕ → ℝ)
    (hg0 : grad 0 = 2 * a 0)
    (hgj : ∀ j ≥ 1, grad j = 4 * a j)
    (M : ℕ) :
    2 * ∑ m ∈ Finset.range (M + 1), (a m + a (m + 1)) =
      ∑ j ∈ Finset.range (M + 1), grad j + 2 * a (M + 1) := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, hg0]
    ring
  | succ M ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_add, hgj (M + 1) (by omega)]
    linarith

/-- Exact finite-`M` Step B telescoping identity for ALL dimensions `d ≥ 3` and `M ≥ 1`
    (Section 4.3, Case 2, Step 1).
    Here `T m` represents the tail `∑'_{k ≥ m+2} (a_k - b_k)`, satisfying only the one-step shift
    `T m = (a (m + 2) - b (m + 2)) + T (m + 1)`, and `E m = a m + a (m + 1) + T m` is the LHS of `(B2)`. -/
theorem finite_M_step_B_d_ge_3 (d : ℝ) (a b perp T : ℕ → ℝ)
    (hb0 : b 0 = 0)
    (hP1 : ∀ k : ℕ, perp k = (2 * (k : ℝ) + d - 1) * a k - (2 * (k : ℝ) + d - 3) * b k)
    (hT : ∀ m : ℕ, T m = (a (m + 2) - b (m + 2)) + T (m + 1))
    (M : ℕ) :
    let E := fun m => a m + a (m + 1) + T m
    2 * ∑ m ∈ Finset.range (M + 1), E m + (d - 3) * E 0 =
      ∑ k ∈ Finset.range (M + 1), perp k +
        2 * ∑ k ∈ Finset.Ico 1 (M + 1), b k +
        (d - 3) * b 1 + 2 * b (M + 1) +
        (2 * (M : ℝ) + d - 1) * ((a (M + 1) - b (M + 1)) + T M) := by
  intro E
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.Ico_self, Finset.sum_empty, E]
    have h0 := hP1 0
    simp only [Nat.cast_zero, mul_zero, zero_add, hb0, mul_zero, sub_zero] at h0
    rw [h0]
    ring
  | succ M ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hIco : Finset.Ico 1 (M + 2) = insert (M + 1) (Finset.Ico 1 (M + 1)) := by
      ext x; simp [Finset.mem_Ico]; omega
    have hnotmem : M + 1 ∉ Finset.Ico 1 (M + 1) := by simp
    rw [hIco, Finset.sum_insert hnotmem]
    have hEM : E (M + 1) = a (M + 1) + a (M + 2) + T (M + 1) := rfl
    have hTM : T M = (a (M + 2) - b (M + 2)) + T (M + 1) := hT M
    have hPM : perp (M + 1) =
        (2 * ((M + 1 : ℕ) : ℝ) + d - 1) * a (M + 1) -
        (2 * ((M + 1 : ℕ) : ℝ) + d - 3) * b (M + 1) := hP1 (M + 1)
    have hM2 : M + 1 + 1 = M + 2 := rfl
    simp only [hM2]
    rw [hEM, hPM]
    rw [hTM] at ih
    have hsum : 2 * ∑ m ∈ Finset.range (M + 1), E m =
        ∑ k ∈ Finset.range (M + 1), perp k +
          2 * ∑ k ∈ Finset.Ico 1 (M + 1), b k +
          (d - 3) * b 1 + 2 * b (M + 1) +
          (2 * (M : ℝ) + d - 1) * (a (M + 1) - b (M + 1) + (a (M + 2) - b (M + 2) + T (M + 1))) -
          (d - 3) * E 0 := by
      linarith
    push_cast at hsum ⊢
    rw [mul_add, hsum]
    ring

/-- Step 2 (`m = 0` balance and Parseval cancellation, Section 4.3 Case 2 Step 2):
    From `(4.8)` (`∑' k, perp k + 2 ∑' k, b k ≤ λ^2 W`) and the `m = 0` balance
    `a_0 + a_1 + ∑' k, (a_{k+2} - b_{k+2}) = b_1`, we deduce `∑' k, a k = ∑' k, b k`
    and `∑' k, (perp k + a k + b k) ≤ λ^2 W`, forcing `perp_total = 0`. -/
theorem step2_parseval_cancellation (lam W perp_total : ℝ) (a b perp : ℕ → ℝ)
    (hb0 : b 0 = 0)
    (hsum_perp : Summable perp)
    (hsum_b : Summable b)
    (hsum_diff : Summable (fun k => a (k + 2) - b (k + 2)))
    (hStepB : (∑' k, perp k) + 2 * (∑' k, b k) ≤ lam ^ 2 * W)
    (hm0 : a 0 + a 1 + (∑' k, (a (k + 2) - b (k + 2))) = b 1)
    (hpythag : perp_total + lam ^ 2 * W = ∑' k, (perp k + a k + b k))
    (hperp_nonneg : 0 ≤ perp_total) :
    Summable a ∧ (∑' k, a k = ∑' k, b k) ∧ perp_total = 0 := by
  have hsum_b2 : Summable (fun k => b (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsum_b
  have hsum_a2 : Summable (fun k => a (k + 2)) := by
    have h := hsum_diff.add hsum_b2
    simpa [sub_add_cancel] using h
  have hsum_a : Summable a := (summable_nat_add_iff 2).mp hsum_a2
  have ha_split : ∑' k, a k = a 0 + a 1 + ∑' k, a (k + 2) := by
    have h1 := hsum_a.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    linarith
  have hb_split : ∑' k, b k = b 0 + b 1 + ∑' k, b (k + 2) := by
    have h1 := hsum_b.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    linarith
  have hdiff_eq : ∑' k, (a (k + 2) - b (k + 2)) = (∑' k, a (k + 2)) - (∑' k, b (k + 2)) :=
    hsum_a2.tsum_sub hsum_b2
  have ha_eq_b : ∑' k, a k = ∑' k, b k := by
    linarith
  have hsum_pa : Summable (fun k => perp k + a k) := hsum_perp.add hsum_a
  have htotal : ∑' k, (perp k + a k + b k) = (∑' k, perp k) + 2 * (∑' k, b k) := by
    rw [hsum_pa.tsum_add hsum_b, hsum_perp.tsum_add hsum_a, ha_eq_b]
    ring
  have hzero : perp_total = 0 := by linarith
  exact ⟨hsum_a, ha_eq_b, hzero⟩

end PolyhedralBilliards.PestovCore

-- Axiom audit: verify only standard Lean/Mathlib axioms are used.

end
