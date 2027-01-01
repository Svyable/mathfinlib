/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Probability.Analysis.FlatDecayKernel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Kernels flat at zero: every fine grid has a negative weight

Let `G` be a nonnegative kernel on `[0, T]` that starts flat and then falls: its slope tends to `0`
at `0` and stays away from `0` on `[s, T]` for every `s > 0`. The matrix `weightedMatrix G p r D t`
has the diagonal `D` and the entries `G |tᵢ - tⱼ|`, weighted by `p` for the earlier and by `r` for
the later dates. This module shows that, for any weights `p, r > 0`, there is a `κ > 0` such that
for every diagonal `D ≥ (p + r) / 2 · G 0`, on **every** finite set of dates in `[0, T]` that comes
within `κ / D` of each point of `[0, T]`, a solution of `M x = 1` has a negative entry
(`exists_rate_forall_neg`). Evenly spaced dates are a special case, and for them the order `1 / D`
is right: if `D` exceeds the number of dates times `max p r · G 0`, no entry is negative
(`weightedMatrix_nonneg_of_lt`).

The proof supposes `x ≥ 0` and compares rows. Among many dates near `0` one has a small weight
`xₘ`. Between its row and the row a short time `u` later, the dates near `0` change the sum by
`o(u)`, because the kernel is flat there, while every later date raises it by at least a multiple of
`u` (`mass_far_le`). So nearly all the weight lies near `0`. Then the rows cannot all have the same
sum, because the kernel falls from there to a date near the end, chosen with a small weight as well
(`level_le`). The diagonal enters only through these two small weights, which is why the number of
dates needed grows no faster than `D`. Positive definiteness plays no role.

## Main results

* `exists_rate_forall_neg`: slopes bounded as above.
* `exists_rate_forall_neg_of_hasDerivWithinAt`: a kernel with continuous derivative, `0` at `0` and
  negative on `(0, T]`.
* `nonneg_of_mulVec_eq_one`, `weightedMatrix_nonneg_of_lt`: a large diagonal leaves no negative
  entry.
* `equidistant_net`: evenly spaced dates are such grids.
* `exists_rate_forall_neg_weight_isMinOn_iff`: the least quadratic form at a prescribed sum.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Question 4.3
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

decay kernel, linear system, fine grid, negative weights, JEL C61, MSC 15A06
-/

@[expose] public section

namespace MathFinLib.FlatDecay

open Finset Matrix

variable {n : ℕ} {G : ℝ → ℝ} {p r D T : ℝ}

/-- The entry of the weighted matrix at a later and at an earlier date. -/
private theorem weightedMatrix_apply_of_lt {t : Fin n → ℝ} (ht : StrictMono t) {i j : Fin n}
    (h : j < i) : weightedMatrix G p r D t i j = p * G (t i - t j) := by
  simp only [weightedMatrix, of_apply, ite_eq_right h.ne, ite_eq_left h,
    abs_of_pos (sub_pos.2 (ht h))]

private theorem weightedMatrix_apply_of_gt {t : Fin n → ℝ} (ht : StrictMono t) {i j : Fin n}
    (h : i < j) : weightedMatrix G p r D t i j = r * G (t j - t i) := by
  simp only [weightedMatrix, of_apply, ite_eq_right h.ne', ite_eq_right h.not_gt,
    abs_sub_comm (t i), abs_of_pos (sub_pos.2 (ht h))]

private theorem weightedMatrix_apply_self (t : Fin n → ℝ) (i : Fin n) :
    weightedMatrix G p r D t i i = D := by
  simp only [weightedMatrix, of_apply, ite_true]

/-- **Two rows a time `u` apart.** If the kernel falls by at most `e` over a time `u` from any point
up to `t m`, and by at least `b` from any point at least `σ`, then the weight of the dates later
than `t m' + σ` is small as soon as `e` and the weight `x m` are. -/
private theorem mass_far_le {t x : Fin n → ℝ} (ht : StrictMono t) (ht0 : ∀ i, 0 ≤ t i)
    (htT : ∀ i, t i ≤ T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s) (hanti : AntitoneOn G (Set.Icc 0 T))
    (hr : 0 < r) (hrp : r ≤ p) (hD : r * G 0 ≤ D) (hx : ∀ i, 0 ≤ x i) {k : ℝ}
    (hk : ∀ i, (weightedMatrix G p r D t *ᵥ x) i = k) {m m' : Fin n} (hm : m < m') {e b σ : ℝ}
    (he : ∀ a, 0 ≤ a → a ≤ t m → G a - G (a + (t m' - t m)) ≤ e)
    (hb : ∀ a, σ ≤ a → a + (t m' - t m) ≤ T → b ≤ G a - G (a + (t m' - t m))) (hσ : 0 < σ) :
    r * b * ∑ j with t m' + σ ≤ t j, x j ≤ p * e * ∑ j, x j + D * x m := by
  have hp : 0 < p := hr.trans_le hrp
  have hu := sub_pos.2 (ht hm)
  have hmem {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ T) : s ∈ Set.Icc 0 T := ⟨h1, h2⟩
  have huT : t m' - t m ∈ Set.Icc 0 T := hmem hu.le (by linarith [ht0 m, htT m'])
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := hmem le_rfl (huT.1.trans huT.2)
  have hGu := hanti h0T huT hu.le
  have he0 : G 0 - G (t m' - t m) ≤ e := by simpa using he 0 le_rfl (ht0 m)
  have he1 : 0 ≤ e := (sub_nonneg.2 hGu).trans he0
  have hpe : 0 ≤ p * e := mul_nonneg hp.le he1
  have hre : r * e ≤ p * e := mul_le_mul_of_nonneg_right hrp he1
  have key (j : Fin n) : (if t m' + σ ≤ t j then r * b else 0) - p * e - (if j = m then D else 0) ≤
      weightedMatrix G p r D t m' j - weightedMatrix G p r D t m j := by
    rcases lt_trichotomy j m with h | rfl | h
    · have h1 : ¬ t m' + σ ≤ t j := by linarith [ht h]
      rw [weightedMatrix_apply_of_lt ht (h.trans hm), weightedMatrix_apply_of_lt ht h,
        ite_eq_right h1, ite_eq_right h.ne]
      have h2 := he (t m - t j) (sub_nonneg.2 (ht h).le) (by linarith [ht0 j])
      rw [show t m - t j + (t m' - t m) = t m' - t j by ring] at h2
      linarith [mul_le_mul_of_nonneg_left h2 hp.le]
    · have h1 : ¬ t m' + σ ≤ t j := by linarith
      rw [weightedMatrix_apply_of_lt ht hm, weightedMatrix_apply_self, ite_eq_right h1,
        ite_eq_left rfl]
      linarith [mul_nonneg hp.le (hG₀ _ huT)]
    · rw [weightedMatrix_apply_of_gt ht h, ite_eq_right h.ne', sub_zero]
      rcases lt_trichotomy j m' with h' | rfl | h'
      · have h1 : ¬ t m' + σ ≤ t j := by linarith [ht h']
        rw [weightedMatrix_apply_of_lt ht h', ite_eq_right h1]
        have h2 : G (t m' - t m) ≤ G (t m' - t j) :=
          hanti (hmem (sub_nonneg.2 (ht h').le) (by linarith [ht0 j, htT m'])) huT
            (by linarith [ht h])
        have h3 : G (t j - t m) ≤ G 0 :=
          hanti h0T (hmem (sub_nonneg.2 (ht h).le) (by linarith [ht0 m, htT j]))
            (sub_nonneg.2 (ht h).le)
        have h4 := hG₀ (t m' - t j) (hmem (sub_nonneg.2 (ht h').le) (by linarith [ht0 j, htT m']))
        have h5 := mul_le_mul_of_nonneg_right hrp h4
        have h6 :=
          mul_le_mul_of_nonneg_left (by linarith : G (t j - t m) - G (t m' - t j) ≤ e) hr.le
        linarith
      · have h1 : ¬ t j + σ ≤ t j := by linarith
        rw [weightedMatrix_apply_self, ite_eq_right h1]
        linarith [mul_le_mul_of_nonneg_left hGu hr.le]
      · rw [weightedMatrix_apply_of_gt ht h']
        have h2 : t j - t m = t j - t m' + (t m' - t m) := by ring
        have h3 : t j - t m ≤ T := by linarith [ht0 m, htT j]
        split_ifs with h1
        · have h4 := hb (t j - t m') (by linarith) (h2 ▸ h3)
          rw [← h2] at h4
          linarith [mul_le_mul_of_nonneg_left h4 hr.le]
        · have h4 : G (t j - t m) ≤ G (t j - t m') :=
            hanti (hmem (sub_nonneg.2 (ht h').le) (by linarith)) (hmem (by linarith [ht h']) h3)
              (by linarith)
          linarith [mul_le_mul_of_nonneg_left h4 hr.le]
  have h1 : ∑ j, ((if t m' + σ ≤ t j then r * b else 0) - p * e - (if j = m then D else 0)) * x j ≤
      ∑ j, (weightedMatrix G p r D t m' j - weightedMatrix G p r D t m j) * x j :=
    sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (key j) (hx j)
  have h2 : ∑ j, (weightedMatrix G p r D t m' j - weightedMatrix G p r D t m j) * x j = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 ((hk m').trans (hk m).symm)
  have h3 : ∑ j, ((if t m' + σ ≤ t j then r * b else 0) - p * e - (if j = m then D else 0)) * x j =
      r * b * (∑ j with t m' + σ ≤ t j, x j) - p * e * ∑ j, x j - D * x m := by
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      mul_sum, sum_filter, mul_ite, mul_zero]
  linarith

/-- **A row after the bulk of the weight and a row near the end.** If all rows agree, the fall of
the kernel between them bounds the total weight by that of the dates from `ρ` on and of the last of
the two rows. -/
private theorem level_le {t x : Fin n → ℝ} (ht : StrictMono t) (ht0 : ∀ i, 0 ≤ t i)
    (htT : ∀ i, t i ≤ T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s) (hanti : AntitoneOn G (Set.Icc 0 T))
    (hr : 0 < r) (hrp : r ≤ p) (hD₀ : 0 ≤ D) (hx : ∀ i, 0 ≤ x i) {k : ℝ}
    (hk : ∀ i, (weightedMatrix G p r D t *ᵥ x) i = k) {q l : Fin n} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hq : ρ ≤ t q) (hl : ρ ≤ t l) :
    p * (G (t q) - G (t l - ρ)) * ∑ j, x j ≤ 2 * p * G 0 * ∑ j with ρ ≤ t j, x j + D * x l := by
  have hp : 0 < p := hr.trans_le hrp
  have hT : 0 ≤ T := (ht0 q).trans (htT q)
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hle {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ T) : G s ≤ G 0 := hanti h0T ⟨h1, h2⟩ h1
  have hG0 := hG₀ 0 h0T
  have hlρ : t l - ρ ∈ Set.Icc 0 T := ⟨by linarith, by linarith [htT l]⟩
  have hnn (i j : Fin n) : 0 ≤ weightedMatrix G p r D t i j := by
    rcases lt_trichotomy j i with h | rfl | h
    · rw [weightedMatrix_apply_of_lt ht h]
      exact mul_nonneg hp.le (hG₀ _ ⟨sub_nonneg.2 (ht h).le, by linarith [ht0 j, htT i]⟩)
    · rwa [weightedMatrix_apply_self]
    · rw [weightedMatrix_apply_of_gt ht h]
      exact mul_nonneg hr.le (hG₀ _ ⟨sub_nonneg.2 (ht h).le, by linarith [ht0 i, htT j]⟩)
  have key (j : Fin n) : p * (G (t q) - G (t l - ρ)) - (if ρ ≤ t j then 2 * p * G 0 else 0) -
      (if j = l then D else 0) ≤ weightedMatrix G p r D t q j - weightedMatrix G p r D t l j := by
    by_cases h : ρ ≤ t j
    · rw [ite_eq_left h]
      have h1 : weightedMatrix G p r D t l j ≤ p * G 0 + if j = l then D else 0 := by
        have h0 := mul_nonneg hp.le hG0
        rcases lt_trichotomy j l with h2 | rfl | h2
        · rw [weightedMatrix_apply_of_lt ht h2, ite_eq_right h2.ne]
          linarith [mul_le_mul_of_nonneg_left
            (hle (sub_nonneg.2 (ht h2).le) (by linarith [ht0 j, htT l])) hp.le]
        · rw [weightedMatrix_apply_self, ite_eq_left rfl]
          linarith
        · rw [weightedMatrix_apply_of_gt ht h2, ite_eq_right h2.ne']
          linarith [mul_le_mul_of_nonneg_left
            (hle (sub_nonneg.2 (ht h2).le) (by linarith [ht0 l, htT j])) hr.le,
            mul_le_mul_of_nonneg_right hrp hG0]
      have h2 := mul_le_mul_of_nonneg_left (hle (ht0 q) (htT q)) hp.le
      linarith [hnn q j, mul_nonneg hp.le (hG₀ _ hlρ)]
    · have hj : t j < ρ := not_le.1 h
      have h1 : j < q := ht.lt_iff_lt.1 (hj.trans_le hq)
      have h2 : j < l := ht.lt_iff_lt.1 (hj.trans_le hl)
      rw [ite_eq_right h, ite_eq_right h2.ne, weightedMatrix_apply_of_lt ht h1,
        weightedMatrix_apply_of_lt ht h2]
      have h3 : G (t q) ≤ G (t q - t j) :=
        hanti ⟨sub_nonneg.2 (ht h1).le, by linarith [ht0 j, htT q]⟩ ⟨ht0 q, htT q⟩
          (by linarith [ht0 j])
      have h4 : G (t l - t j) ≤ G (t l - ρ) :=
        hanti hlρ ⟨sub_nonneg.2 (ht h2).le, by linarith [ht0 j, htT l]⟩ (by linarith)
      linarith [mul_le_mul_of_nonneg_left h3 hp.le, mul_le_mul_of_nonneg_left h4 hp.le]
  have h1 : ∑ j, (p * (G (t q) - G (t l - ρ)) - (if ρ ≤ t j then 2 * p * G 0 else 0) -
      (if j = l then D else 0)) * x j ≤
      ∑ j, (weightedMatrix G p r D t q j - weightedMatrix G p r D t l j) * x j :=
    sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (key j) (hx j)
  have h2 : ∑ j, (weightedMatrix G p r D t q j - weightedMatrix G p r D t l j) * x j = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 ((hk q).trans (hk l).symm)
  have h3 : ∑ j, (p * (G (t q) - G (t l - ρ)) - (if ρ ≤ t j then 2 * p * G 0 else 0) -
      (if j = l then D else 0)) * x j =
      p * (G (t q) - G (t l - ρ)) * ∑ j, x j - 2 * p * G 0 * (∑ j with ρ ≤ t j, x j) -
        D * x l := by
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      mul_sum, sum_filter, mul_ite, mul_zero]
  linarith

/-- If every time between `a` and `a + 3 h N` has a date within `h`, one of the dates from `a - h`
to `a + 3 h N` carries at most the `N`-th part of the total weight. -/
theorem exists_mul_le_sum_of_net {t x : Fin n → ℝ} {a h : ℝ} (hh : 0 < h) (hx : ∀ i, 0 ≤ x i)
    {N : ℕ} (hN : 0 < N) (hnet : ∀ s ∈ Set.Icc a (a + 3 * h * N), ∃ i, |t i - s| ≤ h) :
    ∃ m, a - h ≤ t m ∧ t m ≤ a + 3 * h * N ∧ N * x m ≤ ∑ i, x i := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hex (k : Fin N) : ∃ i, |t i - (a + 3 * h * (k : ℕ))| ≤ h := by
    have h1 : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast k.isLt.le
    have h2 : 0 ≤ 3 * h * ((k : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * h)
    exact hnet _ ⟨by linarith, by linarith⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro c b hab
    by_contra hne
    have h1 := abs_le.1 (hf c)
    have h2 := abs_le.1 (hf b)
    rw [hab] at h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h3 | h3
    · have h4 : ((c : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h3
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3 * h)
      linarith [h1.1, h1.2, h2.1, h2.2]
    · have h4 : ((b : ℕ) : ℝ) + 1 ≤ (c : ℕ) := by exact_mod_cast h3
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3 * h)
      linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum : ∑ k, x (f k) ≤ ∑ i, x i := by
    have h1 := sum_le_univ_sum_of_nonneg (s := univ.map ⟨f, hinj⟩) hx
    rwa [sum_map] at h1
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨k, -, hk⟩ := exists_min_image univ (fun k ↦ x (f k)) univ_nonempty
  refine ⟨f k, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ 3 * h * ((k : ℕ) : ℝ) := by positivity
    linarith [(abs_le.1 (hf k)).1]
  · have h1 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * h)
    linarith [(abs_le.1 (hf k)).2]
  · have h1 := card_nsmul_le_sum univ (fun k ↦ x (f k)) (x (f k)) fun j hj ↦ hk j hj
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.trans hsum

/-- Reading the dates backwards from `T` exchanges the weights of earlier and later dates. -/
private theorem weightedMatrix_reverse_mulVec (T : ℝ) {t x : Fin n → ℝ}
    (hx : weightedMatrix G p r D t *ᵥ x = 1) :
    weightedMatrix G r p D (fun i ↦ T - t i.rev) *ᵥ (x ∘ Fin.rev) = 1 := by
  ext k
  have h := congrFun hx k.rev
  rw [weightedMatrix_mulVec_apply] at h ⊢
  rw [Pi.one_apply] at h ⊢
  rw [← h]
  refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm _)
  refine sum_congr rfl fun l _ ↦ ?_
  have h1 : T - t k.rev - (T - t l.rev) = -(t k.rev - t l.rev) := by ring
  have h2 : l.rev = k.rev ↔ l = k := Fin.rev_inj
  simp only [Fin.revPerm_apply, Function.comp_apply, h1, abs_neg, h2, Fin.rev_lt_rev]
  rcases lt_trichotomy l k with h3 | rfl | h3
  · simp only [ite_eq_right h3.ne, ite_eq_left h3, ite_eq_right h3.not_gt]
  · simp only [ite_true]
  · simp only [ite_eq_right h3.ne', ite_eq_left h3, ite_eq_right h3.not_gt]

private theorem exists_rate_forall_neg_aux (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hanti : AntitoneOn G (Set.Icc 0 T))
    (hflat : ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ η → G a - G b ≤ ε * (b - a))
    (hfall : ∀ s, 0 < s → ∃ β, 0 < β ∧ ∀ a b, s ≤ a → a ≤ b → b ≤ T → β * (b - a) ≤ G a - G b)
    (hr : 0 < r) (hrp : r ≤ p) :
    ∃ κ, 0 < κ ∧ ∀ D, (p + r) / 2 * G 0 ≤ D → ∀ (n : ℕ) (t x : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc 0 T) → (∀ s ∈ Set.Icc 0 T, ∃ i, |t i - s| ≤ κ / D) →
      weightedMatrix G p r D t *ᵥ x = 1 → ∃ i, x i < 0 := by
  have hp : 0 < p := hr.trans_le hrp
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨β, hβ, hfall⟩ := hfall (T / 8) (by positivity)
  obtain ⟨g, hg⟩ : ∃ g, g = G (T / 2) - G (11 * T / 16) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    have h1 := hfall (T / 2) (11 * T / 16) (by linarith) (by linarith) (by linarith)
    have h2 : 0 < β * (11 * T / 16 - T / 2) := mul_pos hβ (by linarith)
    linarith
  have ha : 0 < G 0 := by
    have h1 := hanti h0T (⟨by positivity, by linarith⟩ : T / 2 ∈ Set.Icc 0 T) (by positivity)
    have h2 := hG₀ (11 * T / 16) ⟨by positivity, by linarith⟩
    linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * p * G 0 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = K * (p + 1) + r * β * T := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = p * g * (r * β) / (2 * E) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεe : 2 * E * ε = p * g * (r * β) := by
    rw [hε]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨η₀, hη₀, hflat⟩ := hflat ε hε0
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min η₀ (T / 8) / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : 4 * δ ≤ η₀ := by rw [hδ]; linarith [min_le_left η₀ (T / 8)]
  have hδ2 : 4 * δ ≤ T / 8 := by rw [hδ]; linarith [min_le_right η₀ (T / 8)]
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (p + r) / 2 * G 0 := ⟨_, rfl⟩
  have hD₀0 : 0 < D₀ := by rw [hD₀]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 1 / (ε * δ) + 1 / D₀ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨δ / (4 * C), by positivity, fun D hD n t x ht htm hnet hMx ↦ ?_⟩
  rw [← hD₀] at hD
  have hDpos : 0 < D := hD₀0.trans_le hD
  have hDr : r * G 0 ≤ D := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : r ≤ (p + r) / 2) ha.le
    linarith
  -- the number of dates compared grows in proportion to the diagonal
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈D / (ε * δ)⌉₊ := ⟨_, rfl⟩
  have hN3 : D / (ε * δ) ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hN0 : (0 : ℝ) < N := (by positivity : 0 < D / (ε * δ)).trans_le hN3
  have hN1 : D ≤ N * (ε * δ) := (div_le_iff₀ (by positivity)).1 hN3
  have hN2 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.cast_pos.1 hN0
  have hN4 : (N : ℝ) ≤ C * D := by
    have h1 : (N : ℝ) < D / (ε * δ) + 1 := by
      rw [hN]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / D₀ * D := by
      rw [one_div, inv_mul_eq_div]
      exact (one_le_div hD₀0).2 hD
    have h3 : C * D = D / (ε * δ) + 1 / D₀ * D := by rw [hC]; ring
    linarith
  have hκ : δ / (4 * C) / D ≤ δ / (4 * N) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have hhN : 3 * (δ / (4 * N)) * N = 3 / 4 * δ := by
    field_simp
  have hhδ : δ / (4 * N) ≤ δ / 4 := by
    rw [← div_div]
    exact div_le_self (by positivity) hN2
  by_contra hno
  have hx (i : Fin n) : 0 ≤ x i := by
    by_contra hi
    exact hno ⟨i, not_le.1 hi⟩
  have hk (i : Fin n) : (weightedMatrix G p r D t *ᵥ x) i = 1 := congrFun hMx i
  have hnetN {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ T) : ∃ i, |t i - s| ≤ δ / (4 * N) := by
    obtain ⟨i, hi⟩ := hnet s ⟨h1, h2⟩
    exact ⟨i, hi.trans hκ⟩
  have hnet' {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ T) : ∃ i, |t i - s| ≤ δ := by
    obtain ⟨i, hi⟩ := hnetN h1 h2
    exact ⟨i, by linarith⟩
  have ht0 (i : Fin n) := (htm i).1
  have htT (i : Fin n) := (htm i).2
  obtain ⟨m, -, hm1, hm2⟩ := exists_mul_le_sum_of_net (t := t) (x := x) (a := 0) (by positivity) hx
    (Nat.cast_pos.1 hN0) fun s hs ↦ hnetN hs.1 (by linarith [hs.2])
  obtain ⟨l, hl, -, hl2⟩ := exists_mul_le_sum_of_net (t := t) (x := x) (a := T - 3 / 4 * δ)
    (by positivity) hx (Nat.cast_pos.1 hN0) fun s hs ↦
      hnetN (by linarith [hs.1]) (by linarith [hs.2])
  rw [hhN] at hm1
  have hl1 : T - δ ≤ t l := by linarith
  obtain ⟨m', hm'⟩ := hnet' (s := t m + 2 * δ) (by linarith [ht0 m]) (by linarith)
  obtain ⟨q, hq⟩ := hnet' (s := 3 * T / 8) (by positivity) (by linarith)
  rw [abs_le] at hm' hq
  have hu : δ ≤ t m' - t m := by linarith [hm'.1]
  have hu0 := hδ0.trans_le hu
  have hmm : m < m' := ht.lt_iff_lt.1 (sub_pos.1 hu0)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, x i := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ j with T / 4 ≤ t j, x j := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    refine (sum_nonneg fun i _ ↦ hx i).lt_of_ne fun h ↦ ?_
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i).1 h.symm
    have h2 := hk m
    rw [weightedMatrix_mulVec_apply, sum_eq_zero fun j hj ↦ by rw [h1 j hj, mul_zero]] at h2
    exact zero_ne_one h2
  have hsmall {i : Fin n} (hi : N * x i ≤ ∑ j, x j) : D * x i ≤ ε * δ * S := by
    have h1 : ε * δ * (N * x i) ≤ ε * δ * S :=
      mul_le_mul_of_nonneg_left (hS ▸ hi) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hN1 (hx i)
    linarith
  have hxm : D * x m ≤ ε * (t m' - t m) * S :=
    (hsmall hm2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hε0.le) hS0.le)
  have hxl : D * x l ≤ ε * T * S := (hsmall hl2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hε0.le) hS0.le)
  have hA := mass_far_le (e := ε * (t m' - t m)) (b := β * (t m' - t m)) (σ := T / 8) ht ht0 htT
    hG₀ hanti hr hrp hDr hx hk hmm
    (fun a h1 h2 ↦ (hflat a _ h1 (by linarith) (by linarith [hm'.2])).trans_eq (by ring))
    (fun a h1 h2 ↦ (by ring : _ = β * (a + (t m' - t m) - a)).trans_le
      (hfall a _ h1 (by linarith) h2))
    (by positivity)
  have hPP : P ≤ ∑ j with t m' + T / 8 ≤ t j, x j := by
    rw [hP]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun i _ _ ↦ hx i
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2, hm'.2]⟩
  have hB := level_le (q := q) (l := l) (ρ := T / 4) ht ht0 htT hG₀ hanti hr hrp hDpos.le hx hk
    (by positivity) (by linarith [hq.1]) (by linarith)
  rw [← hS, ← hP, ← hK] at hB
  rw [← hS] at hA
  have hgB : g ≤ G (t q) - G (t l - T / 4) := by
    have h1 := hanti ⟨ht0 q, htT q⟩ (⟨by positivity, by linarith⟩ : T / 2 ∈ Set.Icc 0 T)
      (by linarith [hq.2])
    have h2 := hanti (⟨by positivity, by linarith⟩ : 11 * T / 16 ∈ Set.Icc 0 T)
      (⟨by linarith, by linarith [htT l]⟩ : t l - T / 4 ∈ Set.Icc 0 T) (by linarith)
    linarith
  have h1 : p * g * S ≤ K * P + ε * T * S :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgB hp.le) hS0.le).trans
      (hB.trans (by linarith))
  have h2 : r * β * P ≤ (p + 1) * ε * S := by
    have h3 := mul_le_mul_of_nonneg_left hPP (by positivity : 0 ≤ r * (β * (t m' - t m)))
    refine le_of_mul_le_mul_left ?_ hu0
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r * β)
  have h4 := mul_le_mul_of_nonneg_left h2 hK0.le
  have h5 : 0 < p * g * (r * β) * S := by positivity
  have h6 : 2 * ((K * (p + 1) + r * β * T) * ε * S) = p * g * (r * β) * S := by
    rw [← hεe, hE]
    ring
  linarith

/-- **Every fine grid has a negative weight, and the mesh may shrink like the inverse of the
diagonal.** Let `G` be nonnegative and nonincreasing on `[0, T]`, with slopes that vanish at `0` and
are bounded away from `0` on `[s, T]` for every `s > 0`. For all weights `p, r > 0` there is a
`κ > 0` such that, for every diagonal `D ≥ (p + r) / 2 · G 0` and every finite set of dates in
`[0, T]` within `κ / D` of each point of `[0, T]`, a solution of `M x = 1` has a negative entry. -/
theorem exists_rate_forall_neg (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hanti : AntitoneOn G (Set.Icc 0 T))
    (hflat : ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ η → G a - G b ≤ ε * (b - a))
    (hfall : ∀ s, 0 < s → ∃ β, 0 < β ∧ ∀ a b, s ≤ a → a ≤ b → b ≤ T → β * (b - a) ≤ G a - G b)
    (hp : 0 < p) (hr : 0 < r) :
    ∃ κ, 0 < κ ∧ ∀ D, (p + r) / 2 * G 0 ≤ D → ∀ (n : ℕ) (t x : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc 0 T) → (∀ s ∈ Set.Icc 0 T, ∃ i, |t i - s| ≤ κ / D) →
      weightedMatrix G p r D t *ᵥ x = 1 → ∃ i, x i < 0 := by
  rcases le_total r p with hrp | hpr
  · exact exists_rate_forall_neg_aux hT hG₀ hanti hflat hfall hr hrp
  obtain ⟨κ, hκ, H⟩ := exists_rate_forall_neg_aux hT hG₀ hanti hflat hfall hp hpr
  refine ⟨κ, hκ, fun D hD n t x ht htm hnet hMx ↦ ?_⟩
  have hnet' : ∀ s ∈ Set.Icc 0 T, ∃ i : Fin n, |T - t i.rev - s| ≤ κ / D := fun s hs ↦ by
    obtain ⟨i, hi⟩ := hnet (T - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    refine ⟨i.rev, ?_⟩
    have e : T - t i.rev.rev - s = -(t i - (T - s)) := by rw [Fin.rev_rev]; ring
    rwa [e, abs_neg]
  obtain ⟨i, hi⟩ := H D (by rwa [add_comm r p]) n (fun i ↦ T - t i.rev) (x ∘ Fin.rev)
    (fun a b hab ↦ sub_lt_sub_left (ht (Fin.rev_lt_rev.2 hab)) _)
    (fun i ↦ ⟨sub_nonneg.2 (htm _).2, sub_le_self _ (htm _).1⟩) hnet'
    (weightedMatrix_reverse_mulVec T hMx)
  exact ⟨i.rev, hi⟩

/-- **Every fine grid has a negative weight, for smooth kernels.** The kernel is nonnegative on
`[0, T]` and has a continuous derivative there, which is `0` at `0` and negative on `(0, T]`. A mesh
of the order of `1 / D` is fine enough. -/
theorem exists_rate_forall_neg_of_hasDerivWithinAt {G' : ℝ → ℝ} (hT : 0 < T)
    (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hc : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0)
    (hp : 0 < p) (hr : 0 < r) :
    ∃ κ, 0 < κ ∧ ∀ D, (p + r) / 2 * G 0 ≤ D → ∀ (n : ℕ) (t x : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc 0 T) → (∀ s ∈ Set.Icc 0 T, ∃ i, |t i - s| ≤ κ / D) →
      weightedMatrix G p r D t *ᵥ x = 1 → ∃ i, x i < 0 := by
  have hcG : ContinuousOn G (Set.Icc 0 T) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) : Set.Icc a b ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc ha hb
  have hdκ (κ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) : ∀ s ∈ interior (Set.Icc a b),
      HasDerivWithinAt (fun s ↦ G s + κ * s) (G' s + κ) (interior (Set.Icc a b)) s := by
    intro s hs
    have h1 := (hd s (hsub ha hb (interior_subset hs))).mono
      (interior_subset.trans (hsub ha hb))
    exact h1.add (((hasDerivWithinAt_id s _).const_mul κ).congr_deriv (mul_one κ))
  have hcκ (κ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
      ContinuousOn (fun s ↦ G s + κ * s) (Set.Icc a b) :=
    (hcG.mono (hsub ha hb)).add (by fun_prop)
  have hfall {a b β : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hβ : ∀ s ∈ Set.Icc a b, G' s ≤ -β) :
      AntitoneOn (fun s ↦ G s + β * s) (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (hcκ β ha hb) (hdκ β ha hb)
      fun s hs ↦ by linarith [hβ s (interior_subset hs)]
  refine exists_rate_forall_neg hT hG₀ ?_ (fun ε hε ↦ ?_) (fun s hs ↦ ?_) hp hr
  · have h1 := hfall (β := 0) le_rfl le_rfl fun s hs ↦ by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, h0, neg_zero]
      · linarith [hneg s ⟨h, hs.2⟩]
    simpa using h1
  · obtain ⟨η, hη, h1⟩ := Metric.continuousWithinAt_iff.1 (hc 0 ⟨le_rfl, hT.le⟩) ε hε
    refine ⟨min (η / 2) T, by positivity, fun a b ha hab hb ↦ ?_⟩
    have hbT : b ≤ T := hb.trans (min_le_right _ _)
    have h2 : MonotoneOn (fun s ↦ G s + ε * s) (Set.Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hcκ ε ha hbT) (hdκ ε ha hbT)
        fun s hs ↦ by
          have h3 := interior_subset hs
          have h4 := h1 (hsub ha hbT h3) (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha.trans h3.1)]
            linarith [h3.2, hb.trans (min_le_left _ _)])
          rw [h0, Real.dist_eq, sub_zero] at h4
          linarith [(abs_lt.1 h4).1]
    have h3 := h2 (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
    simp only at h3
    linarith
  · rcases lt_or_ge T s with hTs | hsT
    · exact ⟨1, one_pos, fun a b h1 h2 h3 ↦ absurd (h1.trans (h2.trans h3)) (not_le.2 hTs)⟩
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hsT)
      (hc.mono (hsub hs.le le_rfl))
    refine ⟨-G' z, neg_pos.2 (hneg z ⟨hs.trans_le hz.1, hz.2⟩), fun a b ha hab hb ↦ ?_⟩
    have h1 := hfall (a := s) (b := T) (β := -G' z) hs.le le_rfl fun y hy ↦ by
      rw [neg_neg]
      exact hmax hy
    have h2 := h1 ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
    simp only at h2
    linarith

/-- **A diagonal that grows with the number of dates is enough.** If the entries off the diagonal
lie between `0` and `b` and the diagonal `D` exceeds `(n - 1) b`, a solution of `M x = 1` has no
negative entry. With `b = max p r · G 0` this shows that the order `1 / D` of the mesh in
`exists_rate_forall_neg` is right for evenly spaced dates. -/
theorem nonneg_of_mulVec_eq_one {M : Matrix (Fin n) (Fin n) ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hdiag : ∀ i, M i i = D) (hoff : ∀ i j, j ≠ i → M i j ∈ Set.Icc 0 b) (hD : (n - 1) * b < D)
    {x : Fin n → ℝ} (hx : M *ᵥ x = 1) (i : Fin n) : 0 ≤ x i := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨u, -, hu⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨v, -, hv⟩ := exists_max_image univ x univ_nonempty
  refine le_trans ?_ (hu i (mem_univ i))
  by_contra hneg
  have hneg := not_le.1 hneg
  obtain ⟨d, hd⟩ : ∃ d, d = (n - 1) * b := ⟨_, rfl⟩
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos i
  have hd0 : 0 ≤ d := by rw [hd]; exact mul_nonneg (by linarith) hb
  rw [← hd] at hD
  have hcard (k : Fin n) (a : ℝ) : ∑ _j ∈ univ.erase k, b * a = d * a := by
    rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Fin.pos i), Nat.cast_one, hd]
    ring
  have hrow (k : Fin n) : D * x k + ∑ j ∈ univ.erase k, M k j * x j = 1 := by
    have h1 := congrFun hx k
    rw [mulVec, dotProduct, ← add_sum_erase univ _ (mem_univ k), hdiag] at h1
    exact h1
  have h1 : 1 ≤ D * x u + d * max (x v) 0 := by
    rw [← hrow u, ← hcard u]
    refine add_le_add_right (sum_le_sum fun j hj ↦ ?_) _
    have h2 := hoff u j (ne_of_mem_erase hj)
    exact (mul_le_mul_of_nonneg_left ((hv j (mem_univ j)).trans (le_max_left _ _)) h2.1).trans
      (mul_le_mul_of_nonneg_right h2.2 (le_max_right _ _))
  have h2 : D * x v + d * x u ≤ 1 := by
    rw [← hrow v, ← hcard v]
    refine add_le_add_right (sum_le_sum fun j hj ↦ ?_) _
    have h2 := hoff v j (ne_of_mem_erase hj)
    exact (mul_le_mul_of_nonpos_right h2.2 hneg.le).trans
      (mul_le_mul_of_nonneg_left (hu j (mem_univ j)) h2.1)
  have hDu : D * x u < 0 := mul_neg_of_pos_of_neg (hd0.trans_lt hD) hneg
  rcases le_total (x v) 0 with h | h
  · rw [max_eq_right h, mul_zero] at h1
    linarith
  · rw [max_eq_left h] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (hd0.trans hD.le)
    have h4 := mul_le_mul_of_nonneg_left h2 hd0
    have h5 : (D - d) * (D + d) * x u < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hD) (by linarith)) hneg
    linarith

/-- A large diagonal leaves no negative entry, for the matrix of a kernel between `0` and `G 0`. -/
theorem weightedMatrix_nonneg_of_lt {t x : Fin n → ℝ} (htm : ∀ i, t i ∈ Set.Icc 0 T)
    (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s) (hG₁ : ∀ s ∈ Set.Icc 0 T, G s ≤ G 0) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hD : (n - 1) * (max p r * G 0) < D) (hx : weightedMatrix G p r D t *ᵥ x = 1)
    (i : Fin n) : 0 ≤ x i := by
  have hT : 0 ≤ T := (htm i).1.trans (htm i).2
  have h0 : 0 ≤ G 0 := hG₀ 0 ⟨le_rfl, hT⟩
  have hm : 0 ≤ max p r := hp.trans (le_max_left _ _)
  refine nonneg_of_mulVec_eq_one (mul_nonneg hm h0) (fun k ↦ weightedMatrix_apply_self t k)
    (fun k j hj ↦ ?_) hD hx i
  have hlag : |t k - t j| ∈ Set.Icc 0 T := ⟨abs_nonneg _, abs_le.2
    ⟨by linarith [(htm k).1, (htm j).2], by linarith [(htm k).2, (htm j).1]⟩⟩
  have h1 : weightedMatrix G p r D t k j = (if j < k then p else r) * G |t k - t j| := by
    simp only [weightedMatrix, of_apply, ite_eq_right hj]
  have h2 : 0 ≤ (if j < k then p else r) ∧ (if j < k then p else r) ≤ max p r := by
    split_ifs
    · exact ⟨hp, le_max_left _ _⟩
    · exact ⟨hr, le_max_right _ _⟩
  rw [h1]
  exact ⟨mul_nonneg h2.1 (hG₀ _ hlag),
    mul_le_mul h2.2 (hG₁ _ hlag) (hG₀ _ hlag) hm⟩

/-- The evenly spaced dates `k T / N` lie in `[0, T]` and come within `T / N` of each of its
points. -/
theorem equidistant_net (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    StrictMono (fun k : Fin (N + 1) ↦ ((k : ℕ) : ℝ) * (T / N)) ∧
      (∀ k : Fin (N + 1), ((k : ℕ) : ℝ) * (T / N) ∈ Set.Icc 0 T) ∧
      ∀ s ∈ Set.Icc 0 T, ∃ k : Fin (N + 1), |((k : ℕ) : ℝ) * (T / N) - s| ≤ T / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hτ : 0 < T / N := div_pos hT hN0
  have hNτ : N * (T / N) = T := mul_div_cancel₀ T hN0.ne'
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ⟨by positivity, ?_⟩, fun s hs ↦ ?_⟩
  · exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hτ
  · have h1 : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    exact (mul_le_mul_of_nonneg_right h1 hτ.le).trans_eq hNτ
  · have h1 : 0 ≤ s / (T / N) := div_nonneg hs.1 hτ.le
    have h2 : s / (T / N) ≤ N := by
      rw [div_le_iff₀ hτ, hNτ]
      exact hs.2
    have h3 : ⌊s / (T / N)⌋₊ < N + 1 := Nat.lt_succ_of_le (Nat.floor_le_of_le h2)
    refine ⟨⟨⌊s / (T / N)⌋₊, h3⟩, ?_⟩
    have h4 := (le_div_iff₀ hτ).1 (Nat.floor_le h1)
    have h5 := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (s / (T / N)))
    rw [abs_le]
    constructor <;> simp only <;> linarith

/-- **The least quadratic form at a prescribed sum needs a negative weight on every fine grid.** Let
the kernel be positive definite and nonnegative on `[0, T]`, with a continuous derivative that is
`0` at `0` and negative on `(0, T]`. There is a `κ > 0` such that for every `σ ≥ 0`, on every grid
of `[0, T]` within `κ / (G 0 + σ)` of each of its points, one vector `y` of sum one has a negative
entry and `V • y` is the only minimizer of `∑ᵢ ∑ⱼ zᵢ zⱼ G |tᵢ - tⱼ| + σ ∑ᵢ zᵢ²` among the vectors of
sum `V`. -/
theorem exists_rate_forall_neg_weight_isMinOn_iff {G' : ℝ → ℝ} (hΓ : PosDefKernel G) (hT : 0 < T)
    (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hc : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0) :
    ∃ κ, 0 < κ ∧ ∀ σ, 0 ≤ σ → ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc 0 T) → (∀ s ∈ Set.Icc 0 T, ∃ i, |t i - s| ≤ κ / (G 0 + σ)) →
      ∃ y : Fin n → ℝ, (∃ i, y i < 0) ∧ ∑ i, y i = 1 ∧ ∀ (V : ℝ) (x : Fin n → ℝ),
        (∑ i, x i = V ∧
          IsMinOn (fun z : Fin n → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j| + σ * ∑ i, z i ^ 2)
            {z | ∑ i, z i = V} x) ↔ x = V • y := by
  obtain ⟨κ, hκ, H⟩ :=
    exists_rate_forall_neg_of_hasDerivWithinAt hT hG₀ hd hc h0 hneg one_pos one_pos
  refine ⟨κ, hκ, fun σ hσ n t ht htm hnet ↦ ?_⟩
  have hD : (1 + 1) / 2 * G 0 ≤ G 0 + σ := by linarith
  have hx := mulVec_inv_one
    (isUnit_det_weightedMatrix_of_quadForm_pos (hΓ n t ht.injective) (by norm_num) hD)
  obtain ⟨i, hi⟩ := H _ hD n t _ ht htm hnet hx
  obtain ⟨hS, Hmin⟩ :=
    isMinOn_quadForm_add_sq_iff hΓ ht.injective hσ (fun hz ↦ by simp [hz] at hi) hx
  refine ⟨_, ⟨i, mul_neg_of_pos_of_neg (inv_pos.2 hS) hi⟩, ?_, Hmin⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hS.ne'

end MathFinLib.FlatDecay
