/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Averaging chances within a class never lowers a convex mean loss

Independent losses `i` of size `e i ≥ 0` occur with chance `p i`. Sort them into classes of equal
size and give every loss the average chance of its class. This module proves that the mean of every
convex function of the total loss does not fall (`lossMean_le_gradeMean`). The function need not be
increasing, and the sizes may differ between classes.

The proof moves two chances of a class towards each other. That changes the mean by the change of
their product times a second difference of a mean of `φ`, and second differences of a convex
function are nonnegative. Two losses show that this is the exact condition
(`lossMean_pair_le_average_iff`).

With a common factor the chances depend on its value `z`. If all of them fall as `z` rises, and the
chances of each loss under two models have the same mean and cross once, then the model that is
larger at low `z` has the larger convex mean loss (`integral_lossMean_le_of_crossing`).

## Main definitions

* `lossMean φ e p T x`: the mean of `φ (x + loss)` for the independent losses in `T`.
* `gradeMean b p i`: the average of `p` over the class of `i`, where `b` names the classes.
* `IncrementMono φ`: the increment of `φ` over a step of fixed length is nondecreasing.

## Main results

* `lossMean_le_gradeMean`: class averages are the worst case for a convex mean loss.
* `lossMean_pair_le_average_iff`: for two equal losses, averaging is safe for all chances exactly
  when the second difference of `φ` is nonnegative.
* `lossMean_increment_mono`: increments of the mean loss rise with every chance.
* `integral_lossMean_pi`: the mean loss averages over independent draws.
* `integral_lossMean_le_of_crossing`: the comparison under a common factor.

## References

* [W. Hoeffding, *On the distribution of the number of successes in independent
  trials*][Hoeffding1956], Theorem 3: the case of a single class of equal sizes. Charles Arnal
  formalized that case first, with its uniqueness, as `equal_bias_convex_count_maximum` in
  atlas-lean (December 2026); nothing here is taken from that proof.
* [J. Ansari and E. Lütkebohmert, *Robust Bernoulli mixture models for credit portfolio
  risk*][AnsariLutkebohmert2026], Theorem 2.1: the comparison of mixtures, for each obligor by the
  integrated conditional default probability. Chances that cross once are a special case.

## Tags

independent losses, convex order, Poisson binomial, averaging, Bernoulli mixture, single crossing,
MSC 60E15, MSC 91G40, JEL G32
-/

@[expose] public section

namespace MathFinLib

open Finset

variable {ι κ : Type*}

/-! ### Increments of convex functions -/

/-- The increment of `φ` over a step of fixed length is nondecreasing. -/
def IncrementMono (φ : ℝ → ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x y : ℝ⦄, x ≤ y → φ (x + s) - φ x ≤ φ (y + s) - φ y

/-- A convex function has nondecreasing increments. -/
theorem _root_.ConvexOn.incrementMono {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IncrementMono φ := by
  intro s hs x y hxy
  rcases (add_nonneg (sub_nonneg.2 hxy) hs).eq_or_lt with h0 | h0
  · have h1 : x = y := by linarith
    rw [h1]
  · have hα : 0 ≤ (y - x) / (y - x + s) := div_nonneg (sub_nonneg.2 hxy) h0.le
    have hβ : 0 ≤ s / (y - x + s) := div_nonneg hs h0.le
    have hαβ : (y - x) / (y - x + s) + s / (y - x + s) = 1 := by
      rw [← add_div, div_self h0.ne']
    have h1 := hφ.2 (Set.mem_univ x) (Set.mem_univ (y + s)) hα hβ hαβ
    have h2 := hφ.2 (Set.mem_univ x) (Set.mem_univ (y + s)) hβ hα (by rw [add_comm, hαβ])
    have e1 : ((y - x) / (y - x + s)) • x + (s / (y - x + s)) • (y + s) = x + s := by
      simp only [smul_eq_mul]
      field_simp
      ring
    have e2 : (s / (y - x + s)) • x + ((y - x) / (y - x + s)) • (y + s) = y := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e1] at h1
    rw [e2] at h2
    simp only [smul_eq_mul] at h1 h2
    have h3 : (y - x) / (y - x + s) * φ x + s / (y - x + s) * φ x = φ x := by
      rw [← add_mul, hαβ, one_mul]
    have h4 : (y - x) / (y - x + s) * φ (y + s) + s / (y - x + s) * φ (y + s) = φ (y + s) := by
      rw [← add_mul, hαβ, one_mul]
    linarith

/-! ### The mean loss -/

section Mean

variable [DecidableEq ι] {φ : ℝ → ℝ} {e p q : ι → ℝ} {T : Finset ι}

/-- The mean of `φ (x + loss)` when the losses in `T` occur independently, loss `i` of size `e i`
with chance `p i`. -/
noncomputable def lossMean (φ : ℝ → ℝ) (e p : ι → ℝ) (T : Finset ι) (x : ℝ) : ℝ :=
  ∑ S ∈ T.powerset, (∏ i ∈ T, if i ∈ S then p i else 1 - p i) * φ (x + ∑ i ∈ S, e i)

@[simp] lemma lossMean_empty (φ : ℝ → ℝ) (e p : ι → ℝ) (x : ℝ) : lossMean φ e p ∅ x = φ x := by
  simp [lossMean]

/-- Condition on one loss. -/
lemma lossMean_insert (φ : ℝ → ℝ) (e p : ι → ℝ) {i : ι} (hi : i ∉ T) (x : ℝ) :
    lossMean φ e p (insert i T) x =
      p i * lossMean φ e p T (x + e i) + (1 - p i) * lossMean φ e p T x := by
  rw [lossMean, sum_powerset_insert hi, lossMean, lossMean, mul_sum, mul_sum, add_comm]
  congr 1 <;> refine sum_congr rfl fun S hS ↦ ?_
  · have hiS : i ∉ S := fun h ↦ hi (mem_powerset.1 hS h)
    rw [prod_insert hi, ite_eq_left (mem_insert_self i S), sum_insert hiS, mul_assoc, add_assoc]
    congr 2
    refine prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp only [mem_insert, hji, false_or]
  · have hiS : i ∉ S := fun h ↦ hi (mem_powerset.1 hS h)
    rw [prod_insert hi, ite_eq_right hiS, mul_assoc]

lemma lossMean_congr (h : ∀ i ∈ T, p i = q i) (x : ℝ) :
    lossMean φ e p T x = lossMean φ e q T x := by
  refine sum_congr rfl fun S _ ↦ ?_
  congr 1
  exact prod_congr rfl fun i hi ↦ by rw [h i hi]

/-- With chances `0` and `1` the loss is certain. -/
lemma lossMean_of_zero_or_one (h : ∀ i, p i = 0 ∨ p i = 1) (T : Finset ι) (x : ℝ) :
    lossMean φ e p T x = φ (x + ∑ i ∈ T, p i * e i) := by
  induction T using Finset.induction_on generalizing x with
  | empty => simp
  | insert i T hi ih =>
    rw [lossMean_insert φ e p hi, ih, ih, sum_insert hi]
    rcases h i with h0 | h1
    · simp [h0]
    · simp [h1, add_assoc]

/-- **Increments of the mean loss rise with every chance.** If `φ` has nondecreasing increments,
the increment of the mean loss over a step `s ≥ 0` is nondecreasing in the offset and in each of the
chances. -/
theorem lossMean_increment_mono (hφ : IncrementMono φ) (he : ∀ i, 0 ≤ e i)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1) (hpq : ∀ i, p i ≤ q i)
    (T : Finset ι) {s : ℝ} (hs : 0 ≤ s) {x y : ℝ} (hxy : x ≤ y) :
    lossMean φ e p T (x + s) - lossMean φ e p T x ≤
      lossMean φ e q T (y + s) - lossMean φ e q T y := by
  induction T using Finset.induction_on generalizing x y p with
  | empty => simpa using hφ hs hxy
  | insert i T hi ih =>
    have h1 := ih hp hpq (x := x + e i) (y := y + e i) (by linarith)
    have h2 := ih hp hpq hxy
    have h3 := ih hq (fun _ ↦ le_rfl) (x := y) (y := y + e i) (by linarith [he i])
    simp only [lossMean_insert _ _ _ hi]
    rw [show x + s + e i = x + e i + s by ring, show y + s + e i = y + e i + s by ring]
    have h4 := mul_le_mul_of_nonneg_left h1 (hp i).1
    have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hp i).2)
    have h6 := mul_nonneg (sub_nonneg.2 (hpq i)) (sub_nonneg.2 h3)
    linarith

/-- The mean loss as a function of the offset inherits nondecreasing increments. -/
theorem incrementMono_lossMean (hφ : IncrementMono φ) (he : ∀ i, 0 ≤ e i)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (T : Finset ι) : IncrementMono (lossMean φ e p T) :=
  fun _ hs _ _ hxy ↦ lossMean_increment_mono hφ he hp hp (fun _ ↦ le_rfl) T hs hxy

/-- Two equal losses, conditioned on the others: the chances enter through their sum and their
product, and the product is multiplied by a second difference. -/
private lemma lossMean_two {i j : ι} (hi : i ∉ insert j T) (hj : j ∉ T) (he : e i = e j) (x : ℝ) :
    lossMean φ e p (insert i (insert j T)) x =
      lossMean φ e p T x + (p i + p j) * (lossMean φ e p T (x + e j) - lossMean φ e p T x) +
        p i * p j * (lossMean φ e p T (x + e j + e j) - lossMean φ e p T (x + e j) -
          (lossMean φ e p T (x + e j) - lossMean φ e p T x)) := by
  rw [lossMean_insert _ _ _ hi, lossMean_insert _ _ _ hj, lossMean_insert _ _ _ hj, he]
  ring

/-- Moving two chances of equal losses towards each other does not lower the mean loss. -/
private lemma lossMean_le_of_mul_le [Fintype ι] (hφ : IncrementMono φ) (he : ∀ i, 0 ≤ e i)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {i j : ι} (hij : i ≠ j) (heq : e i = e j)
    (hpq : ∀ k, k ≠ i → k ≠ j → p k = q k) (hsum : p i + p j = q i + q j)
    (hmul : p i * p j ≤ q i * q j) (x : ℝ) :
    lossMean φ e p univ x ≤ lossMean φ e q univ x := by
  obtain ⟨T, hT⟩ : ∃ T, T = (univ.erase i).erase j := ⟨_, rfl⟩
  have hj : j ∉ T := by simp [hT]
  have hi : i ∉ insert j T := by simp [hT, hij]
  have huniv : univ = insert i (insert j T) := by
    rw [hT, insert_erase (by simp [hij.symm]), insert_erase (mem_univ i)]
  have hc (y : ℝ) : lossMean φ e q T y = lossMean φ e p T y :=
    lossMean_congr (fun k hk ↦ (hpq k (by rintro rfl; exact hi (mem_insert_of_mem hk))
      (by rintro rfl; exact hj hk)).symm) y
  rw [huniv, lossMean_two hi hj heq, lossMean_two hi hj heq, hc, hc, hc, hsum]
  have h := incrementMono_lossMean hφ he hp T (he j) (x := x) (y := x + e j) (by linarith [he j])
  have := mul_le_mul_of_nonneg_right hmul (sub_nonneg.2 h)
  linarith

/-- **The exact condition for two equal losses.** Giving both their average chance never lowers the
mean loss, whatever the chances, exactly when the second difference of `φ` is nonnegative. -/
theorem lossMean_pair_le_average_iff (φ : ℝ → ℝ) (x s : ℝ) :
    (∀ p : Fin 2 → ℝ, (∀ i, p i ∈ Set.Icc 0 1) →
      lossMean φ (fun _ ↦ s) p univ x ≤
        lossMean φ (fun _ ↦ s) (fun _ : Fin 2 ↦ (p 0 + p 1) / 2) univ x) ↔
      φ (x + s) - φ x ≤ φ (x + s + s) - φ (x + s) := by
  have hu : (univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by decide
  have h2 (p : Fin 2 → ℝ) := lossMean_two (φ := φ) (e := fun _ : Fin 2 ↦ s) (p := p) (T := ∅)
    (i := 0) (j := 1) (by decide) (by decide) rfl x
  simp only [← hu, lossMean_empty] at h2
  constructor
  · intro h
    have h1 := h ![0, 1] (by intro i; fin_cases i <;> simp)
    rw [h2, h2] at h1
    simp at h1
    linarith
  · intro h p _
    rw [h2, h2]
    have h3 := mul_nonneg (sq_nonneg (p 0 - p 1)) (sub_nonneg.2 h)
    linarith

end Mean

/-! ### Class averages -/

section Grade

variable [Fintype ι] [DecidableEq κ]

/-- The average of `p` over the class of `i`, where `b` names the class of each index. -/
noncomputable def gradeMean (b : ι → κ) (p : ι → ℝ) (i : ι) : ℝ :=
  (∑ j with b j = b i, p j) / #{j | b j = b i}

variable {b : ι → κ} {p : ι → ℝ}

lemma card_grade_pos (b : ι → κ) (i : ι) : (0 : ℝ) < #{j | b j = b i} :=
  Nat.cast_pos.2 (card_pos.2 ⟨i, by simp⟩)

lemma gradeMean_eq_of_eq {i j : ι} (h : b i = b j) : gradeMean b p i = gradeMean b p j := by
  simp only [gradeMean, h]

lemma gradeMean_mem_Icc (hp : ∀ i, p i ∈ Set.Icc 0 1) (i : ι) :
    gradeMean b p i ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (sum_nonneg fun j _ ↦ (hp j).1) (card_grade_pos b i).le, ?_⟩
  rw [gradeMean, div_le_one (card_grade_pos b i)]
  exact (sum_le_card_nsmul _ _ 1 fun j _ ↦ (hp j).2).trans_eq (by simp)

lemma gradeMean_mem_Ioo (hp : ∀ i, p i ∈ Set.Ioo 0 1) (i : ι) :
    gradeMean b p i ∈ Set.Ioo 0 1 := by
  have hne : ({j | b j = b i} : Finset ι).Nonempty := ⟨i, by simp⟩
  refine ⟨div_pos (sum_pos (fun j _ ↦ (hp j).1) hne) (card_grade_pos b i), ?_⟩
  rw [gradeMean, div_lt_one (card_grade_pos b i)]
  exact (sum_lt_sum_of_nonempty hne fun j _ ↦ (hp j).2).trans_eq (by simp)

lemma gradeMean_mono {p q : ι → ℝ} (h : ∀ i, p i ≤ q i) (i : ι) :
    gradeMean b p i ≤ gradeMean b q i :=
  div_le_div_of_nonneg_right (sum_le_sum fun j _ ↦ h j) (card_grade_pos b i).le

/-- If some chance differs from its class average, one of its class lies below and one above. -/
private lemma exists_below_above {i : ι} (h : p i ≠ gradeMean b p i) :
    ∃ j k, b j = b i ∧ b k = b i ∧ p j < gradeMean b p i ∧ gradeMean b p i < p k := by
  have h0 : ∑ j with b j = b i, (p j - gradeMean b p i) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, gradeMean,
      mul_div_cancel₀ _ (card_grade_pos b i).ne', sub_self]
  have hi : i ∈ ({j | b j = b i} : Finset ι) := by simp
  have hj : ∃ j, b j = b i ∧ p j < gradeMean b p i := by
    by_contra! hc
    refine h (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j hj ↦ ?_).1 h0 i hi))
    exact sub_nonneg.2 (hc j (by simpa using hj))
  have hk : ∃ k, b k = b i ∧ gradeMean b p i < p k := by
    by_contra! hc
    refine h (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonpos fun j hj ↦ ?_).1 h0 i hi))
    exact sub_nonpos.2 (hc j (by simpa using hj))
  obtain ⟨j, hj, hj'⟩ := hj
  obtain ⟨k, hk, hk'⟩ := hk
  exact ⟨j, k, hj, hk, hj', hk'⟩

/-- **Class averages are the worst case for a convex mean loss.** Independent losses of sizes
`e i ≥ 0`, equal within each class of `b`, occur with chances `p i`. Giving every loss the average
chance of its class does not lower the mean of `φ (x + total loss)` if `φ` has nondecreasing
increments, as every convex function has (`ConvexOn.incrementMono`). -/
theorem lossMean_le_gradeMean [DecidableEq ι] {φ : ℝ → ℝ} {e : ι → ℝ} (hφ : IncrementMono φ)
    (he : ∀ i, 0 ≤ e i) (heb : ∀ i j, b i = b j → e i = e j) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (x : ℝ) : lossMean φ e p univ x ≤ lossMean φ e (gradeMean b p) univ x := by
  obtain ⟨n, hn⟩ : ∃ n, n = #{i | p i ≠ gradeMean b p i} := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hall : ∀ i, p i = gradeMean b p i
  · exact (lossMean_congr (fun i _ ↦ hall i) x).le
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  obtain ⟨i, j, hi, hj, hlt, hgt⟩ := exists_below_above hi₀
  have hij : i ≠ j := by rintro rfl; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = gradeMean b p i₀ - p i := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ι → ℝ, q = fun k ↦ p k + (if k = i then d else 0) -
    (if k = j then d else 0) := ⟨_, rfl⟩
  have hqi : q i = p i + d := by simp [hq, hij]
  have hqj : q j = p j - d := by simp [hq, hij.symm]
  have hqk (k : ι) (h1 : k ≠ i) (h2 : k ≠ j) : q k = p k := by simp [hq, h1, h2]
  have hmean (k : ι) : gradeMean b q k = gradeMean b p k := by
    have hmem : (i ∈ ({l | b l = b k} : Finset ι)) ↔ j ∈ ({l | b l = b k} : Finset ι) := by
      simp [hi, hj]
    simp only [gradeMean]
    congr 1
    simp only [hq, sum_sub_distrib, sum_add_distrib, sum_ite_eq', hmem, add_sub_cancel_right]
  have hqI (k : ι) : q k ∈ Set.Icc 0 1 := by
    by_cases h1 : k = i
    · rw [h1, hqi, hd]
      exact ⟨by linarith [(hp i).1], by linarith [(hp j).2]⟩
    by_cases h2 : k = j
    · rw [h2, hqj, hd]
      exact ⟨by linarith [(hp i).1], by linarith [(hp j).2]⟩
    rw [hqk k h1 h2]
    exact hp k
  have hcard : #{k | q k ≠ gradeMean b q k} < n := by
    rw [hn]
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun k hk ↦ ?_, fun hEq ↦ ?_⟩)
    · simp only [mem_filter_univ, hmean] at hk ⊢
      by_cases h1 : k = i
      · exact absurd (by rw [h1, hqi, hd, gradeMean_eq_of_eq hi]; ring) hk
      by_cases h2 : k = j
      · rw [h2, gradeMean_eq_of_eq hj]
        exact hgt.ne'
      rwa [hqk k h1 h2] at hk
    · have h1 : i ∈ ({k | p k ≠ gradeMean b p k} : Finset ι) := by
        rw [mem_filter_univ, gradeMean_eq_of_eq hi]
        exact hlt.ne
      rw [← hEq, mem_filter_univ, hmean, gradeMean_eq_of_eq hi, hqi, hd] at h1
      exact h1 (by ring)
  have hstep : lossMean φ e p univ x ≤ lossMean φ e q univ x := by
    refine lossMean_le_of_mul_le hφ he hp hij (heb i j (hi.trans hj.symm))
      (fun k h1 h2 ↦ (hqk k h1 h2).symm) (by rw [hqi, hqj]; ring) ?_ x
    rw [hqi, hqj]
    have h1 : 0 ≤ d * (p j - gradeMean b p i₀) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : (p i + d) * (p j - d) = p i * p j + d * (p j - gradeMean b p i₀) := by
      rw [hd]; ring
    linarith
  refine hstep.trans ((ih _ hcard hqI rfl).trans_eq ?_)
  exact lossMean_congr (fun k _ ↦ hmean k) x

end Grade

/-! ### A common factor -/

section Mixture

open MeasureTheory

variable {Z : Type*} {mZ : MeasurableSpace Z} {μ : Measure Z}

/-- The chance that, among the losses in `T`, exactly those in `S` occur is integrable in the
factor. -/
lemma integrable_prod_ite [DecidableEq ι] [IsFiniteMeasure μ] {q : ι → Z → ℝ}
    (hq : ∀ i, Measurable (q i)) (hqI : ∀ i z, q i z ∈ Set.Icc 0 1) (T S : Finset ι) :
    Integrable (fun z ↦ ∏ i ∈ T, if i ∈ S then q i z else 1 - q i z) μ := by
  have hm : Measurable fun z ↦ ∏ i ∈ T, if i ∈ S then q i z else 1 - q i z := by
    refine Finset.measurable_fun_prod _ fun i _ ↦ ?_
    split_ifs
    · exact hq i
    · exact measurable_const.sub (hq i)
  have h01 (i : ι) (z : Z) : 0 ≤ (if i ∈ S then q i z else 1 - q i z) ∧
      (if i ∈ S then q i z else 1 - q i z) ≤ 1 := by
    have := hqI i z
    split_ifs
    · exact this
    · exact ⟨by linarith [this.2], by linarith [this.1]⟩
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (prod_nonneg fun i _ ↦ (h01 i z).1)]
  exact prod_le_one₀ (fun i _ ↦ (h01 i z).1) fun i _ ↦ (h01 i z).2

/-- The mean loss is integrable in the factor. -/
lemma integrable_lossMean [DecidableEq ι] [IsFiniteMeasure μ] {φ : ℝ → ℝ} {e : ι → ℝ}
    {q : ι → Z → ℝ} (hq : ∀ i, Measurable (q i)) (hqI : ∀ i z, q i z ∈ Set.Icc 0 1)
    (T : Finset ι) (x : ℝ) : Integrable (fun z ↦ lossMean φ e (fun i ↦ q i z) T x) μ :=
  integrable_finsetSum _ fun S _ ↦ (integrable_prod_ite hq hqI T S).mul_const _

/-- **Averaging over independent draws.** If the chance of loss `i` depends on its own draw `v i`,
and the draws are independent, the mean loss averages to the mean loss at the mean chances. -/
theorem integral_lossMean_pi [Fintype ι] [DecidableEq ι] {φ : ℝ → ℝ} {e : ι → ℝ}
    {ν : ι → Measure Z} [∀ i, IsProbabilityMeasure (ν i)] {r : ι → Z → ℝ}
    (hr : ∀ i, Measurable (r i)) (hrI : ∀ i z, r i z ∈ Set.Icc 0 1) (x : ℝ) :
    ∫ v, lossMean φ e (fun i ↦ r i (v i)) univ x ∂Measure.pi ν =
      lossMean φ e (fun i ↦ ∫ t, r i t ∂ν i) univ x := by
  have hr' (i : ι) : Integrable (r i) (ν i) :=
    Integrable.of_bound (hr i).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hrI i z).1]
      exact (hrI i z).2)
  simp only [lossMean]
  rw [integral_finsetSum _ fun S _ ↦ (integrable_prod_ite
    (q := fun i (v : ι → Z) ↦ r i (v i)) (fun i ↦ (hr i).comp (measurable_pi_apply i))
    (fun i v ↦ hrI i (v i)) univ S).mul_const _]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [integral_mul_const]
  congr 1
  rw [integral_fintype_prod_eq_prod (fun i t ↦ if i ∈ S then r i t else 1 - r i t)]
  refine prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · rfl
  · rw [integral_sub (integrable_const 1) (hr' i)]
    simp

/-- **Single crossing.** If `d` has mean zero and never turns positive after it was negative, then
its product with a nonincreasing function has nonnegative mean. -/
theorem integral_mul_nonneg_of_crossing [LinearOrder Z] {d D : Z → ℝ} (hd : Integrable d μ)
    (h0 : ∫ z, d z ∂μ = 0) (hD : Antitone D) (hdD : Integrable (fun z ↦ d z * D z) μ)
    (hc : ∀ x y, x ≤ y → d x < 0 → d y ≤ 0) : 0 ≤ ∫ z, d z * D z ∂μ := by
  by_cases hneg : ∃ y, d y < 0
  swap
  · push Not at hneg
    have h1 := (integral_eq_zero_iff_of_nonneg hneg hd).1 h0
    refine (integral_eq_zero_of_ae ?_).ge
    filter_upwards [h1] with z hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [hz, zero_mul]
  by_cases hpos : ∃ x, 0 < d x
  swap
  · push Not at hpos
    have h1 := (integral_eq_zero_iff_of_nonneg (f := fun z ↦ -d z)
      (fun z ↦ neg_nonneg.2 (hpos z)) hd.neg).1 (by rw [integral_neg, h0, neg_zero])
    refine (integral_eq_zero_of_ae ?_).ge
    filter_upwards [h1] with z hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [neg_eq_zero.1 hz, zero_mul]
  have hlt (x y : Z) (hx : 0 < d x) (hy : d y < 0) : D y ≤ D x := by
    refine hD (le_of_not_ge fun hyx ↦ ?_)
    linarith [hc y x hyx hy]
  obtain ⟨y₀, hy₀⟩ := hneg
  obtain ⟨x₀, hx₀⟩ := hpos
  have hbdd : BddAbove (D '' {y | d y < 0}) := ⟨D x₀, by
    rintro _ ⟨y, hy, rfl⟩
    exact hlt x₀ y hx₀ hy⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = sSup (D '' {y | d y < 0}) := ⟨_, rfl⟩
  have h2 (z : Z) : 0 ≤ d z * (D z - c) := by
    rcases lt_trichotomy (d z) 0 with h | h | h
    · refine mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.2 ?_)
      rw [hcdef]
      exact le_csSup hbdd ⟨z, h, rfl⟩
    · rw [h, zero_mul]
    · refine mul_nonneg h.le (sub_nonneg.2 ?_)
      rw [hcdef]
      refine csSup_le ⟨_, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hlt z y h hy
  have h3 : ∫ z, d z * D z ∂μ = ∫ z, d z * (D z - c) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub hdD (hd.mul_const c), integral_mul_const, h0, zero_mul, sub_zero]
  rw [h3]
  exact integral_nonneg h2

/-- **Comparison under a common factor.** Given the factor `z`, losses of sizes `e i ≥ 0` occur
independently, with chances `q i z` in one model and `h i z` in the other, all nonincreasing in
`z`. If for each loss both chances have the same mean and `h i` stays below `q i` once it is below,
then the second model has the larger mean of `φ (x + total loss)`. -/
theorem integral_lossMean_le_of_crossing [LinearOrder Z] [Fintype ι] [DecidableEq ι]
    [IsFiniteMeasure μ] {φ : ℝ → ℝ} {e : ι → ℝ} {q h : ι → Z → ℝ} (hφ : IncrementMono φ)
    (he : ∀ i, 0 ≤ e i)
    (hqm : ∀ i, Measurable (q i)) (hhm : ∀ i, Measurable (h i))
    (hqI : ∀ i z, q i z ∈ Set.Icc 0 1) (hhI : ∀ i z, h i z ∈ Set.Icc 0 1)
    (hqa : ∀ i, Antitone (q i)) (hha : ∀ i, Antitone (h i))
    (hint : ∀ i, ∫ z, q i z ∂μ = ∫ z, h i z ∂μ)
    (hc : ∀ i x y, x ≤ y → h i x < q i x → h i y ≤ q i y) (x : ℝ) :
    ∫ z, lossMean φ e (fun i ↦ q i z) univ x ∂μ ≤
      ∫ z, lossMean φ e (fun i ↦ h i z) univ x ∂μ := by
  -- replace the chances one loss at a time
  suffices H : ∀ A : Finset ι, ∫ z, lossMean φ e (fun i ↦ q i z) univ x ∂μ ≤
      ∫ z, lossMean φ e (fun i ↦ if i ∈ A then h i z else q i z) univ x ∂μ by
    simpa using H univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
  refine ih.trans ?_
  have hrm (B : Finset ι) (k : ι) : Measurable fun z ↦ if k ∈ B then h k z else q k z := by
    split_ifs
    exacts [hhm k, hqm k]
  have hrI (B : Finset ι) (k : ι) (z : Z) :
      (if k ∈ B then h k z else q k z) ∈ Set.Icc (0 : ℝ) 1 := by
    split_ifs
    exacts [hhI k z, hqI k z]
  have hiT : i ∉ univ.erase i := by simp
  have huniv : univ = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  obtain ⟨D, hDdef⟩ : ∃ D : Z → ℝ, D = fun z ↦
    lossMean φ e (fun k ↦ if k ∈ A then h k z else q k z) (univ.erase i) (x + e i) -
      lossMean φ e (fun k ↦ if k ∈ A then h k z else q k z) (univ.erase i) x := ⟨_, rfl⟩
  have hD : Antitone D := by
    intro z z' hzz
    simp only [hDdef]
    refine lossMean_increment_mono hφ he (fun k ↦ hrI A k z') (fun k ↦ hrI A k z) (fun k ↦ ?_) _
      (he i) le_rfl
    split_ifs
    exacts [hha k hzz, hqa k hzz]
  have hdiff (z : Z) :
      lossMean φ e (fun k ↦ if k ∈ insert i A then h k z else q k z) univ x -
        lossMean φ e (fun k ↦ if k ∈ A then h k z else q k z) univ x = (h i z - q i z) * D z := by
    have hcg (y : ℝ) : lossMean φ e (fun k ↦ if k ∈ insert i A then h k z else q k z)
        (univ.erase i) y = lossMean φ e (fun k ↦ if k ∈ A then h k z else q k z)
          (univ.erase i) y :=
      lossMean_congr (fun k hk ↦ by simp [(mem_erase.1 hk).1]) y
    rw [huniv, lossMean_insert _ _ _ hiT, lossMean_insert _ _ _ hiT, hcg, hcg]
    simp only [mem_insert_self, ite_true, hi, ite_false, hDdef]
    ring
  have hI1 := integrable_lossMean (μ := μ) (φ := φ) (e := e) (hrm (insert i A))
    (hrI (insert i A)) univ x
  have hI2 := integrable_lossMean (μ := μ) (φ := φ) (e := e) (hrm A) (hrI A) univ x
  have hbd (r : Z → ℝ) (hr : Measurable r) (hrI : ∀ z, r z ∈ Set.Icc 0 1) : Integrable r μ :=
    Integrable.of_bound hr.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hrI z).1]
      exact (hrI z).2)
  have hq1 := hbd (q i) (hqm i) (hqI i)
  have hh1 := hbd (h i) (hhm i) (hhI i)
  have key := integral_mul_nonneg_of_crossing (hh1.sub hq1)
    (by rw [integral_sub' hh1 hq1, hint i, sub_self]) hD
    ((hI1.sub hI2).congr (ae_of_all _ fun z ↦ hdiff z))
    (fun a c hac hlt ↦ sub_nonpos.2 (hc i a c hac (sub_neg.1 hlt)))
  have h3 : ∫ z, (h i - q i) z * D z ∂μ =
      ∫ z, lossMean φ e (fun k ↦ if k ∈ insert i A then h k z else q k z) univ x ∂μ -
        ∫ z, lossMean φ e (fun k ↦ if k ∈ A then h k z else q k z) univ x ∂μ := by
    rw [← integral_sub hI1 hI2]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (hdiff z).symm)
  rw [h3] at key
  linarith

end Mixture

end MathFinLib
