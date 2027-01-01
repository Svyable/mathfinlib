/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Probability.Analysis.NearExponentialKernel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Exponential decay with an oscillation

The kernel `G(s) = e^(-s) (1 + a cos (ω s))`, for `a ≥ 0`, is strictly positive definite. If `a` is
small it is strictly decreasing, and if `a ω²` is large it is not convex. Both can hold together,
as for `a = 1 / 2000` and `ω = 100`.

For the matrix `M` of `FlatDecay.weightedMatrix`, with weight `p` for the earlier and `1` for the
later dates, this module has two opposite results on the solution of `M x = 1` at the critical
diagonal `p G 0`.

* If `a (ω + 2)` is small against `p - 1`, the solution is positive on every grid, convex or not.
* For `p = 2`, `a = 0.15` and `ω = 10` it is not: at the seven dates
  `(0, 4, 5, 6, 7, 11, 18) π / 30` one entry is negative.

The second kernel is the example of Deep and Rachev, who found no negative entry for it on evenly
spaced dates. The proof here gives integer weights `z` with `∑ᵢ zᵢ = -1` for which every entry of
`zᵀ M` is positive; no nonnegative `x` can then solve `M x = 1` (`exists_neg_of_weights`).

## Main definitions

* `oscillatingKernel`: the kernel `e^(-s) (1 + a cos (ω s))`.

## Main results

* `posDefKernel_oscillatingKernel`, `strictAntiOn_oscillatingKernel`,
  `not_convexOn_oscillatingKernel`: the kernel.
* `weightedMatrix_oscillatingKernel_pos`: a small oscillation leaves the solution positive.
* `hasNegativeEntry_oscillatingKernel`: an oscillation of fifteen percent does not.

## What is not proved

The size of `a` at which the sign changes, for a given `ω`, is not computed.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Question 4.4

## Tags

positive definite kernel, damped oscillation, convexity, Farkas certificate, JEL C61, MSC 42A82,
MSC 15B48
-/

@[expose] public section

namespace MathFinLib.NearExponential

open Finset Matrix FlatDecay

variable {a ω : ℝ}

/-- Exponential decay with an oscillation of relative size `a` and frequency `ω`. -/
noncomputable def oscillatingKernel (a ω s : ℝ) : ℝ := Real.exp (-s) * (1 + a * Real.cos (ω * s))

theorem oscillatingKernel_zero (a ω : ℝ) : oscillatingKernel a ω 0 = 1 + a := by
  simp [oscillatingKernel]

theorem continuous_oscillatingKernel (a ω : ℝ) : Continuous (oscillatingKernel a ω) := by
  unfold oscillatingKernel
  fun_prop

/-- The kernel is positive definite, whatever the frequency. -/
theorem posDefKernel_oscillatingKernel (ha : 0 ≤ a) (ω : ℝ) :
    PosDefKernel (oscillatingKernel a ω) := by
  intro n t ht x hx
  have hconv : ConvexOn ℝ (Set.Ici 0) fun s : ℝ ↦ Real.exp (-s) :=
    (convexOn_exp.comp_linearMap (-LinearMap.id)).subset (Set.subset_univ _) (convex_Ici 0)
  have hanti : AntitoneOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ici 0) :=
    fun u _ v _ huv ↦ Real.exp_le_exp.2 (neg_le_neg huv)
  have h0 (d : ℝ) (_ : 0 ≤ d) : 0 ≤ Real.exp (-d) := (Real.exp_pos _).le
  have h1 := ConvexDecay.quadForm_pos hconv hanti h0
    ⟨1, zero_le_one, by simp⟩ ht hx
  have h2 := ConvexDecay.quadForm_nonneg hconv hanti h0 t fun i ↦ x i * Real.cos (ω * t i)
  have h3 := ConvexDecay.quadForm_nonneg hconv hanti h0 t fun i ↦ x i * Real.sin (ω * t i)
  have h4 : ∑ i, ∑ j, x i * x j * oscillatingKernel a ω |t i - t j| =
      ∑ i, ∑ j, x i * x j * Real.exp (-|t i - t j|) +
      a * (∑ i, ∑ j, x i * Real.cos (ω * t i) * (x j * Real.cos (ω * t j)) *
          Real.exp (-|t i - t j|) +
        ∑ i, ∑ j, x i * Real.sin (ω * t i) * (x j * Real.sin (ω * t j)) *
          Real.exp (-|t i - t j|)) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have h5 : Real.cos (ω * |t i - t j|) =
        Real.cos (ω * t i) * Real.cos (ω * t j) + Real.sin (ω * t i) * Real.sin (ω * t j) := by
      rw [← Real.cos_sub, ← mul_sub]
      rcases abs_choice (t i - t j) with h | h
      · rw [h]
      · rw [h, mul_neg, Real.cos_neg]
    rw [oscillatingKernel, h5]
    ring
  rw [h4]
  exact add_pos_of_pos_of_nonneg h1 (mul_nonneg ha (add_nonneg h2 h3))

/-- The oscillation changes over a gap `h` by at most `a (ω + 2) (1 - e^(-h))`. -/
theorem abs_oscillation_sub_le (ha : 0 ≤ a) (hω : 0 ≤ ω) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |(1 + a * Real.cos (ω * (s + h))) - (1 + a * Real.cos (ω * s))| ≤
      a * (ω + 2) * (1 - Real.exp (-h)) := by
  have h1 : (1 + a * Real.cos (ω * (s + h))) - (1 + a * Real.cos (ω * s)) =
      a * (Real.cos (ω * (s + h)) - Real.cos (ω * s)) := by ring
  rw [h1, abs_mul, abs_of_nonneg ha, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  have h2 : h ≤ (1 - Real.exp (-h)) * (1 + h) := by
    have h3 : Real.exp (-h) * (1 + h) ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) (Real.exp_pos (-h)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
      linarith
    linarith
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 + h by linarith)
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ω + 2 by linarith)
  refine le_trans ?_ (h5.trans_eq (mul_assoc _ _ _).symm)
  rcases le_total (ω * h) 2 with h6 | h6
  · have h7 := Real.abs_cos_sub_cos_le (ω * (s + h)) (ω * s)
    rw [← mul_sub, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hω hh)] at h7
    have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ 1 + h by linarith)
    have h9 := mul_le_mul_of_nonneg_right h6 hh
    linarith
  · have h7 : |Real.cos (ω * (s + h)) - Real.cos (ω * s)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.cos_le_one (ω * (s + h)), Real.neg_one_le_cos (ω * (s + h)),
        Real.cos_le_one (ω * s), Real.neg_one_le_cos (ω * s)]
    have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ 1 + h by linarith)
    linarith

/-- A slow oscillation leaves the kernel strictly decreasing. -/
theorem strictAntiOn_oscillatingKernel (ha : 0 ≤ a) (hω : 0 ≤ ω) (haω : a * (ω + 3) < 1) :
    StrictAntiOn (oscillatingKernel a ω) (Set.Ici 0) := by
  intro u _ v _ huv
  have h1 := (abs_le.1 (abs_oscillation_sub_le ha hω u (sub_nonneg.2 huv.le))).2
  rw [add_sub_cancel] at h1
  have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (-(v - u)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(v - u)) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  rw [← hq] at h1 h2 h3
  rw [oscillatingKernel, oscillatingKernel, h2, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have h4 : 1 - a ≤ 1 + a * Real.cos (ω * u) := by
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ω * u)) ha
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 hq0.le
  have h6 : q * (a * (ω + 2)) ≤ a * (ω + 2) :=
    mul_le_of_le_one_left (mul_nonneg ha (by linarith)) h3.le
  have h7 : q * (a * (ω + 2)) < 1 + a * Real.cos (ω * u) := by linarith
  have h8 := mul_lt_mul_of_pos_left h7 (show 0 < 1 - q by linarith)
  linarith

/-- A fast oscillation makes the kernel nonconvex, however small it is. -/
theorem not_convexOn_oscillatingKernel (ha : 0 < a) (hω : 0 < ω) (haω : 5 ≤ a * ω ^ 2) :
    ¬ ConvexOn ℝ (Set.Ici 0) (oscillatingKernel a ω) := by
  intro hconv
  obtain ⟨h, hh⟩ : ∃ h, h = Real.pi / ω := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ div_pos Real.pi_pos hω
  have hωh : ω * h = Real.pi := by rw [hh, mul_div_cancel₀ _ hω.ne']
  have h1 := hconv.2 (Set.mem_Ici.2 hh0.le) (Set.mem_Ici.2 (by linarith : 0 ≤ 3 * h))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 : (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • (3 * h) = 2 * h := by
    simp only [smul_eq_mul]
    ring
  have hc1 : Real.cos (ω * h) = -1 := by rw [hωh, Real.cos_pi]
  have hc2 : Real.cos (ω * (2 * h)) = 1 := by
    rw [show ω * (2 * h) = 2 * Real.pi by rw [← hωh]; ring, Real.cos_two_pi]
  have hc3 : Real.cos (ω * (3 * h)) = -1 := by
    rw [show ω * (3 * h) = 2 * Real.pi + Real.pi by rw [← hωh]; ring, Real.cos_add_pi,
      Real.cos_two_pi]
  rw [h2] at h1
  simp only [oscillatingKernel, hc1, hc2, hc3, smul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * h)).le
  have h4 : Real.exp (2 * h) * (Real.exp (-(2 * h)) * (1 + a * 1)) = 1 + a := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  have h5 : Real.exp (2 * h) * (1 / 2 * (Real.exp (-h) * (1 + a * -1)) +
      1 / 2 * (Real.exp (-(3 * h)) * (1 + a * -1))) = (1 - a) * Real.cosh h := by
    have h6 : Real.exp (2 * h) * Real.exp (-h) = Real.exp h := by
      rw [← Real.exp_add]
      ring_nf
    have h7 : Real.exp (2 * h) * Real.exp (-(3 * h)) = Real.exp (-h) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.cosh_eq, ← h6, ← h7]
    ring
  rw [h4, h5] at h3
  have h8 : h ^ 2 / 2 ≤ a := by
    have h9 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h10 : 0 < ω ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h10
    have h11 : h ^ 2 * ω ^ 2 = Real.pi ^ 2 := by rw [← hωh]; ring
    linarith
  have h12 : (1 - a) * Real.cosh h ≤ 1 := by
    have h13 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg a) (Real.cosh_pos h).le
    have h14 := mul_le_mul_of_nonneg_left
      ((Real.cosh_le_exp_half_sq h).trans (Real.exp_le_exp.2 h8)) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h14
    exact h13.trans h14
  linarith

/-- **A small oscillation does no harm.** -/
theorem weightedMatrix_oscillatingKernel_pos {n : ℕ} {p D : ℝ} (ha : 0 ≤ a) (hω : 0 ≤ ω)
    (hp : 1 < p) (haω : 3 * (a * (ω + 2)) * (p + 3) < (p - 1) * (1 - a * (ω + 2)))
    (hD : p * oscillatingKernel a ω 0 ≤ D) {t : Fin n → ℝ} (ht : StrictMono t) {x : Fin n → ℝ}
    (hx : weightedMatrix (oscillatingKernel a ω) p 1 D t *ᵥ x = 1) (i : Fin n) : 0 < x i := by
  have h0 : 0 ≤ a * (ω + 2) := mul_nonneg ha (by linarith)
  refine weightedMatrix_pos (ρ := 1) (g := fun s ↦ 1 + a * Real.cos (ω * s))
    (posDefKernel_oscillatingKernel ha ω) one_pos hp h0 haω
    (fun s _ ↦ by rw [oscillatingKernel, neg_one_mul]) (fun s h _ hh ↦ ?_) hD ht hx i
  rw [neg_one_mul]
  refine (abs_oscillation_sub_le ha hω s hh).trans ?_
  have h1 : 0 ≤ 1 - Real.exp (-h) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    linarith
  refine mul_le_mul_of_nonneg_right ?_ h1
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact le_mul_of_one_le_right h0 (by linarith)

/-! ### A large oscillation does -/

/-- Weights `z` with `zᵀ M ≥ 0` and a negative total show that the solution of `M x = 1` has a
negative entry. -/
theorem exists_neg_of_weights {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {z x : ι → ℝ}
    (hz : ∀ j, 0 ≤ ∑ i, z i * M i j) (hz1 : ∑ i, z i < 0) (hx : M *ᵥ x = 1) : ∃ i, x i < 0 := by
  by_contra hcon
  have hx0 (i : ι) : 0 ≤ x i := not_lt.1 fun h ↦ hcon ⟨i, h⟩
  have h1 : ∑ i, z i = ∑ j, (∑ i, z i * M i j) * x j := by
    have h2 : ∑ i, z i = ∑ i, z i * (M *ᵥ x) i := by simp [hx]
    rw [h2]
    simp only [mulVec, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h3 : 0 ≤ ∑ j, (∑ i, z i * M i j) * x j := sum_nonneg fun j _ ↦ mul_nonneg (hz j) (hx0 j)
  linarith

/-- The value of `exp (-π / 30)` to five places, the discount over one step of `π / 30`. -/
theorem exp_neg_pi_div_thirty_bounds : 0.90057 ≤ Real.exp (-(Real.pi / 30)) ∧
    Real.exp (-(Real.pi / 30)) ≤ 0.90058 := by
  have h1 := Real.exp_bound (x := -(3141593 / 30000000)) (by rw [abs_neg, abs_of_pos] <;> norm_num)
    (n := 5) (by norm_num)
  have h2 := Real.exp_bound (x := -(392699 / 3750000)) (by rw [abs_neg, abs_of_pos] <;> norm_num)
    (n := 5) (by norm_num)
  have h3 : Real.exp (-(3141593 / 30000000)) ≤ Real.exp (-(Real.pi / 30)) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_lt_d6])
  have h4 : Real.exp (-(Real.pi / 30)) ≤ Real.exp (-(392699 / 3750000)) :=
    Real.exp_le_exp.2 (by linarith [Real.pi_gt_d6])
  rw [abs_neg (3141593 / 30000000 : ℝ), abs_of_pos (show (0 : ℝ) < 3141593 / 30000000 by norm_num),
    abs_le] at h1
  rw [abs_neg (392699 / 3750000 : ℝ), abs_of_pos (show (0 : ℝ) < 392699 / 3750000 by norm_num),
    abs_le] at h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h2.2]

/-- Seven dates, in units of `π / 30`. -/
private def dates : Fin 7 → ℕ := ![0, 4, 5, 6, 7, 11, 18]

private def weights : Fin 7 → ℝ := ![-46, -354, 502, -49, -22, -24, -8]

private theorem kernel_at (m : ℕ) : oscillatingKernel (3 / 20) 10 (m * (Real.pi / 30)) =
    Real.exp (-(Real.pi / 30)) ^ m * (1 + 3 / 20 * Real.cos (m * (Real.pi / 3))) := by
  rw [oscillatingKernel, ← Real.exp_nat_mul]
  congr 2
  · ring
  · congr 2
    ring

private theorem entry (i j : Fin 7) :
    weightedMatrix (oscillatingKernel (3 / 20) 10) 2 1 (2 * oscillatingKernel (3 / 20) 10 0)
      (fun i ↦ (dates i : ℝ) * (Real.pi / 30)) i j =
    if j = i then 23 / 10 else (if j < i then 2 else 1) *
      (Real.exp (-(Real.pi / 30)) ^ (dates i - dates j + (dates j - dates i)) * (1 + 3 / 20 *
        Real.cos (((dates i - dates j + (dates j - dates i) : ℕ) : ℝ) * (Real.pi / 3)))) := by
  rw [← kernel_at]
  have h1 : |(dates i : ℝ) * (Real.pi / 30) - dates j * (Real.pi / 30)| =
      ((dates i - dates j + (dates j - dates i) : ℕ) : ℝ) * (Real.pi / 30) := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 30)]
    congr 1
    rcases le_total (dates i) (dates j) with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  simp only [weightedMatrix, Matrix.of_apply]
  rw [h1, oscillatingKernel_zero]
  norm_num

/-- At the critical diagonal for two traders, the kernel `e^(-s) (1 + 0.15 cos (10 s))` has a
negative entry at the seven dates `(0, 4, 5, 6, 7, 11, 18) π / 30`. -/
theorem hasNegativeEntry_oscillatingKernel : HasNegativeEntry (oscillatingKernel (3 / 20) 10) 2 1
    (2 * oscillatingKernel (3 / 20) 10 0) := by
  have hpi : 0 < Real.pi / 30 := by positivity
  have hmono : StrictMono fun i : Fin 7 ↦ (dates i : ℝ) * (Real.pi / 30) := by
    have h1 : StrictMono dates := by decide
    exact fun i j hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.2 (h1 hij)) hpi
  have hΓ := posDefKernel_oscillatingKernel (a := 3 / 20) (by norm_num) 10
  have hdet := isUnit_det_weightedMatrix_of_quadForm_pos (p := 2) (r := 1)
    (D := 2 * oscillatingKernel (3 / 20) 10 0) (hΓ 7 _ hmono.injective) (by norm_num)
    (by linarith [hΓ.apply_zero_pos])
  refine ⟨7, _, hmono, fun i ↦ by positivity, _, mulVec_inv_one hdet,
    exists_neg_of_weights (z := weights) (fun j ↦ ?_) ?_ (mulVec_inv_one hdet)⟩
  swap
  · norm_num [Fin.sum_univ_seven, weights]
  simp only [entry]
  obtain ⟨hlo, hhi⟩ := exp_neg_pi_div_thirty_bounds
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(Real.pi / 30)) := ⟨_, rfl⟩
  rw [← hq] at hlo hhi ⊢
  have hq0 : 0 ≤ q := by linarith
  have hL (m : ℕ) : (0.90057 : ℝ) ^ m ≤ q ^ m := pow_le_pow_left₀ (by norm_num) hlo m
  have hU (m : ℕ) : q ^ m ≤ (0.90058 : ℝ) ^ m := pow_le_pow_left₀ hq0 hhi m
  have cos_third {m : ℕ} {v : ℝ} (h : Real.cos ((m : ℝ) * (Real.pi / 3)) = v) :
      Real.cos (((m + 3 : ℕ) : ℝ) * (Real.pi / 3)) = -v := by
    rw [← h, ← Real.cos_add_pi]
    congr 1
    push_cast
    ring
  have c0 : Real.cos (((0 : ℕ) : ℝ) * (Real.pi / 3)) = 1 := by simp
  have c1 : Real.cos (((1 : ℕ) : ℝ) * (Real.pi / 3)) = 1 / 2 := by
    rw [Nat.cast_one, one_mul, Real.cos_pi_div_three]
  have c2 : Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 3)) = -(1 / 2) := by
    rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have c3 : Real.cos (((3 : ℕ) : ℝ) * (Real.pi / 3)) = -1 := cos_third c0
  have c4 : Real.cos (((4 : ℕ) : ℝ) * (Real.pi / 3)) = -(1 / 2) := cos_third c1
  have c5 : Real.cos (((5 : ℕ) : ℝ) * (Real.pi / 3)) = 1 / 2 := (cos_third c2).trans (neg_neg _)
  have c6 : Real.cos (((6 : ℕ) : ℝ) * (Real.pi / 3)) = 1 := (cos_third c3).trans (neg_neg _)
  have c7 : Real.cos (((7 : ℕ) : ℝ) * (Real.pi / 3)) = 1 / 2 := (cos_third c4).trans (neg_neg _)
  have c8 : Real.cos (((8 : ℕ) : ℝ) * (Real.pi / 3)) = -(1 / 2) := cos_third c5
  have c9 : Real.cos (((9 : ℕ) : ℝ) * (Real.pi / 3)) = -1 := cos_third c6
  have c10 : Real.cos (((10 : ℕ) : ℝ) * (Real.pi / 3)) = -(1 / 2) := cos_third c7
  have c11 : Real.cos (((11 : ℕ) : ℝ) * (Real.pi / 3)) = 1 / 2 := (cos_third c8).trans (neg_neg _)
  have c12 : Real.cos (((12 : ℕ) : ℝ) * (Real.pi / 3)) = 1 := (cos_third c9).trans (neg_neg _)
  have c13 : Real.cos (((13 : ℕ) : ℝ) * (Real.pi / 3)) = 1 / 2 := (cos_third c10).trans (neg_neg _)
  have c14 : Real.cos (((14 : ℕ) : ℝ) * (Real.pi / 3)) = -(1 / 2) := cos_third c11
  have c15 : Real.cos (((15 : ℕ) : ℝ) * (Real.pi / 3)) = -1 := cos_third c12
  have c18 : Real.cos (((18 : ℕ) : ℝ) * (Real.pi / 3)) = 1 := (cos_third c15).trans (neg_neg _)
  have e1 := hL 1; have e2 := hL 2; have e3 := hL 3; have e4 := hL 4; have e5 := hL 5
  have e6 := hL 6; have e7 := hL 7; have e11 := hL 11; have e12 := hL 12; have e13 := hL 13
  have e14 := hL 14; have e18 := hL 18
  have f1 := hU 1; have f2 := hU 2; have f3 := hU 3; have f4 := hU 4; have f5 := hU 5
  have f6 := hU 6; have f7 := hU 7; have f11 := hU 11; have f12 := hU 12; have f13 := hU 13
  have f14 := hU 14; have f18 := hU 18
  norm_num at e1 e2 e3 e4 e5 e6 e7 e11 e12 e13 e14 e18 f1 f2 f3 f4 f5 f6 f7 f11 f12 f13 f14 f18
  fin_cases j
  all_goals
    simp [Fin.sum_univ_seven, dates, weights, c2, c3, c4, c5, c6, c7, c11, c12, c13, c14, c18,
      -Nat.cast_ofNat]
    linarith

end MathFinLib.NearExponential
