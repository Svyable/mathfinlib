/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Quadratic forms of convex decay kernels

Let `G` be convex and nonincreasing on `[0, ∞)` and let `t` be finitely many dates. This module
studies the quadratic form `∑ᵢ ∑ⱼ xᵢ xⱼ G |tᵢ - tⱼ|`.

On finitely many distances `G` is a constant plus a nonnegative combination of the tents
`d ↦ max (c - d) 0` (`exists_eq_add_sum_tent`), and the form of a tent is the integral of a square
(`sum_tent_eq_integral`). So the form is nonnegative on vectors of zero sum, strictly positive
there when `G` is not constant and the dates are distinct, and positive on every nonzero vector
when `G` is nonnegative as well.

The form has one minimizer at each prescribed sum, and it is a multiple of a single probability
vector (`exists_weights_isMinOn_iff`). Nonnegative weights are not a constraint but a conclusion:
a minimizer over the simplex has equal potentials on its support, and convexity between
neighbouring support dates with monotonicity outside them keeps the potential at the remaining
dates from being larger. For strictly convex `G` every weight is positive.

## Main results

* `exists_eq_add_sum_tent`: the finite tent representation.
* `quadForm_nonneg_of_sum_eq_zero`, `quadForm_pos_of_sum_eq_zero`: vectors of zero sum.
* `quadForm_nonneg`, `quadForm_pos`: all vectors, for a nonnegative kernel.
* `exists_weights_potential_eq`: nonnegative weights of unit sum with equal potentials.
* `exists_weights_isMinOn_iff`, `exists_pos_weights_isMinOn_iff`: the minimizers at every sum.

## References

* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

convex function, positive definite kernel, quadratic form, positive portfolio problem,
JEL C61, MSC 42A82, MSC 90C20
-/

@[expose] public section

namespace MathFinLib.ConvexDecay

open Finset MeasureTheory Filter Topology

variable {ι : Type*} [Fintype ι] {G : ℝ → ℝ}

/-! ### Tents -/

/-- On finitely many distances, a convex nonincreasing function on `[0, ∞)` is one of its values
plus a nonnegative combination of tents `d ↦ max (c - d) 0` with `c` among the distances. -/
theorem exists_eq_add_sum_tent (hG : ConvexOn ℝ (Set.Ici 0) G) (hA : AntitoneOn G (Set.Ici 0))
    (s : Finset ℝ) (hs : ∀ d ∈ s, 0 ≤ d) :
    ∃ e, 0 ≤ e ∧ ∃ w : ℝ → ℝ, (∀ c, 0 ≤ w c) ∧
      ∀ d ∈ s, G d = G e + ∑ c ∈ s, w c * max (c - d) 0 := by
  suffices h : ∃ e, 0 ≤ e ∧ ∃ w : ℝ → ℝ, (∀ c, 0 ≤ w c) ∧
      (∀ d ∈ s, G d = G e + ∑ c ∈ s, w c * max (c - d) 0) ∧
      (s.Nonempty → ∀ d, 0 ≤ d → (∀ c ∈ s, d ≤ c) →
        G e + ∑ c ∈ s, w c * max (c - d) 0 ≤ G d) by
    obtain ⟨e, he, w, hw, h, -⟩ := h
    exact ⟨e, he, w, hw, h⟩
  induction s using Finset.induction_on_min with
  | empty => exact ⟨0, le_rfl, 0, fun _ ↦ le_rfl, by simp, by simp⟩
  | insert a s has ih =>
    have ha0 : 0 ≤ a := hs a (mem_insert_self a s)
    have hs' : ∀ d ∈ s, 0 ≤ d := fun d hd ↦ hs d (mem_insert_of_mem hd)
    have hans : a ∉ s := fun h ↦ (has a h).false
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, ha0, 0, fun _ ↦ le_rfl, by simp, fun _ d hd hda ↦ ?_⟩
      simpa using hA hd ha0 (hda a (mem_insert_self a ∅))
    obtain ⟨e, he, w, hw, hrep, hbelow⟩ := ih hs'
    set R : ℝ → ℝ := fun d ↦ G e + ∑ c ∈ s, w c * max (c - d) 0 with hR
    obtain ⟨m, hm, hmin⟩ := exists_min_image s id hne
    simp only [id] at hmin
    have ham : a < m := has m hm
    have hRa : R a ≤ G a := hbelow hne a ha0 fun c hc ↦ (has c hc).le
    set δ := (G a - R a) / (m - a) with hδ
    have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.2 hRa) (sub_pos.2 ham).le
    let w' : ℝ → ℝ := fun c ↦ if c = a then 0 else w c + if c = m then δ else 0
    have hsum (d : ℝ) : G e + ∑ c ∈ insert a s, w' c * max (c - d) 0 =
        R d + δ * max (m - d) 0 := by
      have h1 : ∑ c ∈ s, w' c * max (c - d) 0 =
          ∑ c ∈ s, (w c * max (c - d) 0 + if c = m then δ * max (m - d) 0 else 0) := by
        refine sum_congr rfl fun c hc ↦ ?_
        have hca : c ≠ a := fun h ↦ hans (h ▸ hc)
        by_cases hcm : c = m
        · simp [w', hcm, ham.ne', add_mul]
        · simp [w', hca, hcm]
      rw [sum_insert hans, h1, sum_add_distrib, sum_ite_eq' s m, ite_eq_left hm]
      simp [w', hR, add_assoc]
    -- below `m` the representation is affine
    have haff (d : ℝ) (hd : d ≤ m) : R d + δ * max (m - d) 0 =
        (G e + ∑ c ∈ s, w c * c + δ * m) - (∑ c ∈ s, w c + δ) * d := by
      have h1 : ∑ c ∈ s, w c * max (c - d) 0 = ∑ c ∈ s, w c * c - (∑ c ∈ s, w c) * d := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun c hc ↦ by
          rw [max_eq_left (sub_nonneg.2 (hd.trans (hmin c hc)))]; ring
      simp only [hR]
      rw [h1, max_eq_left (sub_nonneg.2 hd)]
      ring
    have hata : R a + δ * max (m - a) 0 = G a := by
      rw [max_eq_left (sub_pos.2 ham).le, hδ, div_mul_cancel₀ _ (sub_pos.2 ham).ne']
      ring
    have hatm : R m + δ * max (m - m) 0 = G m := by
      rw [sub_self, max_self, mul_zero, add_zero]
      exact (hrep m hm).symm
    refine ⟨e, he, w', fun c ↦ ?_, fun d hd ↦ ?_, fun _ d hd hda ↦ ?_⟩
    · dsimp only [w']
      split_ifs
      · exact le_rfl
      · exact add_nonneg (hw c) hδ0
      · exact add_nonneg (hw c) le_rfl
    · rw [hsum]
      rcases mem_insert.1 hd with rfl | hd
      · exact hata.symm
      · rw [max_eq_right (sub_nonpos.2 (hmin d hd)), mul_zero, add_zero]
        exact hrep d hd
    · rw [hsum]
      have hda' : d ≤ a := hda a (mem_insert_self a s)
      rcases hda'.eq_or_lt with rfl | hlt
      · exact hata.le
      have hslope := hG.slope_mono_adjacent (Set.mem_Ici.2 hd) (Set.mem_Ici.2 (hs' m hm)) hlt ham
      rw [haff a ham.le] at hata
      rw [haff m le_rfl] at hatm
      rw [haff d (hda'.trans ham.le)]
      set B := ∑ c ∈ s, w c + δ
      have hright : (G m - G a) / (m - a) = -B := by
        rw [div_eq_iff (sub_pos.2 ham).ne', ← hatm, ← hata]
        ring
      rw [hright, div_le_iff₀ (sub_pos.2 hlt)] at hslope
      linarith

private theorem integral_indicator_mul_indicator (a b c : ℝ) :
    ∫ s, (Set.Ico a (a + c)).indicator 1 s * (Set.Ico b (b + c)).indicator 1 s =
      max (c - |a - b|) 0 := by
  have h : (fun s : ℝ ↦ (Set.Ico a (a + c)).indicator (1 : ℝ → ℝ) s *
      (Set.Ico b (b + c)).indicator (1 : ℝ → ℝ) s) =
      (Set.Ico (max a b) (min (a + c) (b + c))).indicator 1 := by
    rw [← Set.Ico_inter_Ico, Set.inter_indicator_one]
    rfl
  rw [h, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico]
  congr 1
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left hab, min_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- The step function that carries the weight `x i` during `[t i, t i + c)`. -/
private noncomputable def occupation (t x : ι → ℝ) (c s : ℝ) : ℝ :=
  ∑ i, x i * (Set.Ico (t i) (t i + c)).indicator 1 s

private theorem occupation_sq (t x : ι → ℝ) (c s : ℝ) :
    occupation t x c s ^ 2 = ∑ i, ∑ j, x i * x j *
      ((Set.Ico (t i) (t i + c)).indicator 1 s * (Set.Ico (t j) (t j + c)).indicator 1 s) := by
  rw [occupation, sq, sum_mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

private theorem integrable_indicator_mul_indicator (a b c : ℝ) :
    Integrable fun s : ℝ ↦ (Set.Ico a (a + c)).indicator (1 : ℝ → ℝ) s *
      (Set.Ico b (b + c)).indicator (1 : ℝ → ℝ) s := by
  have h : (fun s : ℝ ↦ (Set.Ico a (a + c)).indicator (1 : ℝ → ℝ) s *
      (Set.Ico b (b + c)).indicator (1 : ℝ → ℝ) s) =
      (Set.Ico (max a b) (min (a + c) (b + c))).indicator fun _ ↦ (1 : ℝ) := by
    rw [← Set.Ico_inter_Ico]
    exact (Set.inter_indicator_one (M₀ := ℝ)).symm
  rw [h, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

private theorem integrable_occupation_sq (t x : ι → ℝ) (c : ℝ) :
    Integrable fun s ↦ occupation t x c s ^ 2 := by
  simp only [occupation_sq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_indicator_mul_indicator _ _ _).const_mul _

/-- The quadratic form of the tent `d ↦ max (c - d) 0` is the integral of the square of the step
function that carries the weight `x i` during `[t i, t i + c)`. -/
private theorem sum_tent_eq_integral (t x : ι → ℝ) (c : ℝ) :
    ∑ i, ∑ j, x i * x j * max (c - |t i - t j|) 0 = ∫ s, occupation t x c s ^ 2 := by
  simp only [occupation_sq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_indicator_mul_indicator _ _ _).const_mul _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_indicator_mul_indicator _ _ _).const_mul _]
  exact sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, integral_indicator_mul_indicator]

/-- The quadratic form of a tent is nonnegative. -/
theorem sum_tent_nonneg (t x : ι → ℝ) (c : ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * max (c - |t i - t j|) 0 := by
  rw [sum_tent_eq_integral]
  exact integral_nonneg fun s ↦ sq_nonneg _

/-- At distinct dates the quadratic form of a tent of positive width is positive definite: just
after the first date with a nonzero weight, that weight is alone. -/
theorem sum_tent_pos {t x : ι → ℝ} (ht : Function.Injective t) (hx : x ≠ 0) {c : ℝ}
    (hc : 0 < c) : 0 < ∑ i, ∑ j, x i * x j * max (c - |t i - t j|) 0 := by
  classical
  rw [sum_tent_eq_integral]
  have hne : (univ.filter fun i ↦ x i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hi, hfirst⟩ := exists_min_image _ t hne
  simp only [mem_filter, mem_univ, true_and] at hi hfirst
  have hlater (j : ι) (hj : x j ≠ 0) (hji : j ≠ i) : t i < t j :=
    (hfirst j hj).lt_of_ne fun h ↦ hji (ht h).symm
  have hgap : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, x j ≠ 0 → j ≠ i → t i + r ≤ t j := by
    refine eventually_all.2 fun j ↦ ?_
    by_cases hj : x j ≠ 0 ∧ j ≠ i
    · filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 (hlater j hj.1 hj.2))] with r hr _ _
      linarith [hr.2]
    · exact Eventually.of_forall fun r h1 h2 ↦ absurd ⟨h1, h2⟩ hj
  obtain ⟨r, hr, hr0, hrc⟩ := (hgap.and (Ioc_mem_nhdsGT hc)).exists
  have hval (s : ℝ) (hs : s ∈ Set.Ico (t i) (t i + r)) : occupation t x c s = x i := by
    rw [occupation, sum_eq_single_of_mem i (mem_univ i)]
    · rw [Set.indicator_of_mem (show s ∈ Set.Ico (t i) (t i + c) from
        ⟨hs.1, hs.2.trans_le (by linarith)⟩)]
      simp
    · intro j _ hji
      by_cases hj : x j = 0
      · simp [hj]
      · rw [Set.indicator_of_notMem fun h ↦ ?_, mul_zero]
        exact absurd (hs.2.trans_le (hr j hj hji)) (not_lt.2 h.1)
  refine (integral_pos_iff_support_of_nonneg (fun s ↦ sq_nonneg _)
    (integrable_occupation_sq t x c)).2 ?_
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ico (t i) (t i + r)) fun s hs ↦ ?_)
  · rw [Real.volume_Ico, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.2 hr0
  · rw [Function.mem_support, hval s hs]
    exact pow_ne_zero 2 hi

/-! ### The quadratic form of the kernel -/

/-- A convex nonincreasing function that is not constant lies strictly below its initial value
at every positive distance. -/
theorem lt_apply_zero (hG : ConvexOn ℝ (Set.Ici 0) G) (hA : AntitoneOn G (Set.Ici 0))
    (hne : ∃ e, 0 ≤ e ∧ G e ≠ G 0) {d : ℝ} (hd : 0 < d) : G d < G 0 := by
  obtain ⟨e, he, hGe⟩ := hne
  have he0 : 0 < e := he.lt_of_ne fun h ↦ hGe (h ▸ rfl)
  have hlt : G e < G 0 := (hA Set.self_mem_Ici he he).lt_of_ne hGe
  rcases le_or_gt e d with hed | hde
  · exact (hA he hd.le hed).trans_lt hlt
  refine (hA Set.self_mem_Ici hd.le hd.le).lt_of_ne fun h ↦ ?_
  have := hG.slope_mono_adjacent Set.self_mem_Ici (Set.mem_Ici.2 he) hd hde
  rw [h, sub_self, zero_div, le_div_iff₀ (sub_pos.2 hde), zero_mul] at this
  linarith

/-- The quadratic form as a square of the sum plus a nonnegative combination of tents. When the
kernel is not constant some tent of positive width has a positive weight. -/
private theorem exists_quadForm_eq (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (t : ι → ℝ) :
    ∃ e, 0 ≤ e ∧ ∃ (s : Finset ℝ) (w : ℝ → ℝ), (∀ c, 0 ≤ w c) ∧
      (∀ x : ι → ℝ, ∑ i, ∑ j, x i * x j * G |t i - t j| =
        G e * (∑ i, x i) ^ 2 +
          ∑ c ∈ s, w c * ∑ i, ∑ j, x i * x j * max (c - |t i - t j|) 0) ∧
      ((∃ e, 0 ≤ e ∧ G e ≠ G 0) → ∃ c ∈ s, 0 < c ∧ 0 < w c) := by
  classical
  let s : Finset ℝ := {0, 1} ∪ univ.image fun p : ι × ι ↦ |t p.1 - t p.2|
  have hs : ∀ d ∈ s, 0 ≤ d := by
    intro d hd
    simp only [s, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hd
    rcases hd with (rfl | rfl) | ⟨p, rfl⟩
    · exact le_rfl
    · exact zero_le_one
    · exact abs_nonneg _
  obtain ⟨e, he, w, hw, hrep⟩ := exists_eq_add_sum_tent hG hA s hs
  refine ⟨e, he, s, w, hw, fun x ↦ ?_, fun hne ↦ ?_⟩
  · have hterm (i j : ι) : x i * x j * G |t i - t j| =
        G e * (x i * x j) + ∑ c ∈ s, w c * (x i * x j * max (c - |t i - t j|) 0) := by
      rw [hrep _ (mem_union_right _ (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩)), mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun c _ ↦ by ring
    simp only [hterm, sum_add_distrib, ← mul_sum]
    congr 1
    · rw [sq, sum_mul_sum]
      simp only [mul_sum]
    · simp only [mul_sum]
      rw [sum_congr rfl fun i _ ↦ sum_comm, sum_comm]
  · by_contra! hcon
    have h0 := hrep 0 (by simp [s])
    have h1 := hrep 1 (by simp [s])
    have hzero : ∑ c ∈ s, w c * max (c - 0) 0 = 0 := by
      refine sum_eq_zero fun c hc ↦ ?_
      rcases (hs c hc).eq_or_lt with rfl | hc0
      · simp
      · rw [le_antisymm (hcon c hc hc0) (hw c), zero_mul]
    have hnn : 0 ≤ ∑ c ∈ s, w c * max (c - 1) 0 :=
      sum_nonneg fun c _ ↦ mul_nonneg (hw c) (le_max_right _ _)
    have := lt_apply_zero hG hA hne one_pos
    linarith

/-- **A convex decay kernel is positive semidefinite on vectors of zero sum.** No sign of the
kernel is assumed. -/
theorem quadForm_nonneg_of_sum_eq_zero (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (t : ι → ℝ) {x : ι → ℝ} (hx : ∑ i, x i = 0) :
    0 ≤ ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  obtain ⟨e, -, s, w, hw, hQ, -⟩ := exists_quadForm_eq hG hA t
  rw [hQ, hx]
  have := sum_nonneg fun c (_ : c ∈ s) ↦ mul_nonneg (hw c) (sum_tent_nonneg t x c)
  simpa using this

/-- **A nonconstant convex decay kernel is positive definite on vectors of zero sum**, at
distinct dates. No sign of the kernel is assumed. -/
theorem quadForm_pos_of_sum_eq_zero (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (hne : ∃ e, 0 ≤ e ∧ G e ≠ G 0) {t : ι → ℝ}
    (ht : Function.Injective t) {x : ι → ℝ} (hx : ∑ i, x i = 0) (hx0 : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  obtain ⟨e, -, s, w, hw, hQ, hpos⟩ := exists_quadForm_eq hG hA t
  obtain ⟨c, hc, hc0, hwc⟩ := hpos hne
  rw [hQ, hx]
  have := sum_pos' (fun c (_ : c ∈ s) ↦ mul_nonneg (hw c) (sum_tent_nonneg t x c))
    ⟨c, hc, mul_pos hwc (sum_tent_pos ht hx0 hc0)⟩
  simpa using this

/-- **A nonnegative convex decay kernel is positive semidefinite.** -/
theorem quadForm_nonneg (hG : ConvexOn ℝ (Set.Ici 0) G) (hA : AntitoneOn G (Set.Ici 0))
    (h0 : ∀ d, 0 ≤ d → 0 ≤ G d) (t x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  obtain ⟨e, he, s, w, hw, hQ, -⟩ := exists_quadForm_eq hG hA t
  rw [hQ]
  exact add_nonneg (mul_nonneg (h0 e he) (sq_nonneg _))
    (sum_nonneg fun c _ ↦ mul_nonneg (hw c) (sum_tent_nonneg t x c))

/-- **A nonnegative nonconstant convex decay kernel is positive definite**, at distinct dates. -/
theorem quadForm_pos (hG : ConvexOn ℝ (Set.Ici 0) G) (hA : AntitoneOn G (Set.Ici 0))
    (h0 : ∀ d, 0 ≤ d → 0 ≤ G d) (hne : ∃ e, 0 ≤ e ∧ G e ≠ G 0) {t : ι → ℝ}
    (ht : Function.Injective t) {x : ι → ℝ} (hx0 : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * x j * G |t i - t j| := by
  obtain ⟨e, he, s, w, hw, hQ, hpos⟩ := exists_quadForm_eq hG hA t
  obtain ⟨c, hc, hc0, hwc⟩ := hpos hne
  rw [hQ]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (h0 e he) (sq_nonneg _))
    (sum_pos' (fun c _ ↦ mul_nonneg (hw c) (sum_tent_nonneg t x c))
      ⟨c, hc, mul_pos hwc (sum_tent_pos ht hx0 hc0)⟩)

/-! ### Weights with equal potentials -/

private theorem quadForm_add_smul (G : ℝ → ℝ) (t y d : ι → ℝ) (ε : ℝ) :
    ∑ i, ∑ j, (y i + ε * d i) * (y j + ε * d j) * G |t i - t j| =
      ∑ i, ∑ j, y i * y j * G |t i - t j| +
        2 * ε * ∑ i, d i * ∑ j, G |t i - t j| * y j +
        ε ^ 2 * ∑ i, ∑ j, d i * d j * G |t i - t j| := by
  have hcross : ∑ i, ∑ j, y i * d j * G |t i - t j| =
      ∑ i, d i * ∑ j, G |t i - t j| * y j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [abs_sub_comm]; ring
  have hcross' : ∑ i, ∑ j, d i * y j * G |t i - t j| =
      ∑ i, d i * ∑ j, G |t i - t j| * y j := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hterm (i j : ι) : (y i + ε * d i) * (y j + ε * d j) * G |t i - t j| =
      y i * y j * G |t i - t j| + ε * (y i * d j * G |t i - t j|) +
        ε * (d i * y j * G |t i - t j|) + ε ^ 2 * (d i * d j * G |t i - t j|) := by ring
  simp only [hterm, sum_add_distrib, ← mul_sum, hcross, hcross']
  ring

/-- A minimizer of the form over the simplex has equal potentials on its support and no smaller
potential elsewhere. -/
private theorem exists_simplex_weights [Nonempty ι] (G : ℝ → ℝ) (t : ι → ℝ) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ l : ℝ,
      (∀ k, l ≤ ∑ j, G |t k - t j| * y j) ∧
      ∀ k, 0 < y k → ∑ j, G |t k - t j| * y j = l := by
  classical
  let Q : (ι → ℝ) → ℝ := fun x ↦ ∑ i, ∑ j, x i * x j * G |t i - t j|
  have hQc : Continuous Q := by fun_prop
  let K : Set (ι → ℝ) := Set.Ici 0 ∩ {x | ∑ i, x i = 1}
  have hvertex (k : ι) : Pi.single k 1 ∈ K :=
    ⟨Pi.single_nonneg.2 zero_le_one, by simp [Pi.single_apply]⟩
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)) fun x hx ↦ ⟨hx.1, ?_⟩
    intro i
    rw [Pi.one_apply, ← hx.2]
    exact single_le_sum (fun j _ ↦ hx.1 j) (mem_univ i)
  obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn ⟨_, hvertex (Classical.arbitrary ι)⟩
    hQc.continuousOn
  have hy1 : ∑ i, y i = 1 := hy.2
  let g : ι → ℝ := fun k ↦ ∑ j, G |t k - t j| * y j
  let l := ∑ i, y i * g i
  -- moving towards the vertex `k` cannot lower the form
  have hl (k : ι) : l ≤ g k := by
    by_contra! hlt
    let d : ι → ℝ := Pi.single k 1 - y
    have hdir : ∑ i, d i * g i = g k - l := by
      simp only [d, Pi.sub_apply, sub_mul, sum_sub_distrib, l]
      simp [Pi.single_apply]
    set q := ∑ i, ∑ j, d i * d j * G |t i - t j| with hq
    have hstep (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 0 ≤ 2 * ε * (g k - l) + ε ^ 2 * q := by
      have hmem : (fun i ↦ y i + ε * d i) ∈ K := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · have h2 := mul_nonneg (sub_nonneg.2 h1) (hy.1 i)
          have h3 := mul_nonneg h0 ((hvertex k).1 i)
          simp only [d, Pi.zero_apply, Pi.sub_apply] at h2 h3 ⊢
          linarith
        · simp only [Set.mem_setOf_eq, d, Pi.sub_apply, sum_add_distrib, ← mul_sum,
            sum_sub_distrib, hy1]
          simp [Pi.single_apply]
      have h := isMinOn_iff.1 hmin _ hmem
      simp only [Q] at h
      rw [quadForm_add_smul, hdir] at h
      linarith
    have hpos : 0 < |q| + 1 := by positivity
    set ε := min 1 ((l - g k) / (|q| + 1)) with hε
    have hε0 : 0 < ε := lt_min one_pos (div_pos (sub_pos.2 hlt) hpos)
    have hεq : ε * q ≤ l - g k := by
      calc ε * q ≤ ε * (|q| + 1) :=
            mul_le_mul_of_nonneg_left ((le_abs_self q).trans (by linarith)) hε0.le
        _ ≤ (l - g k) / (|q| + 1) * (|q| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = l - g k := div_mul_cancel₀ _ hpos.ne'
    have h := hstep ε hε0.le (min_le_left _ _)
    have h' : 0 ≤ ε * (2 * (g k - l) + ε * q) := by linarith [h, sq ε]
    have := nonneg_of_mul_nonneg_right h' hε0
    linarith
  refine ⟨y, hy.1, hy1, l, hl, fun k hk ↦ ?_⟩
  have hzero : ∑ i, y i * (g i - l) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hy1, one_mul]
    exact sub_self _
  have := (sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hy.1 i) (sub_nonneg.2 (hl i))).1 hzero k (mem_univ k)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hk.ne')

/-- A date off the support of the weights lies either between two neighbouring support dates or
on one side of all of them. -/
private theorem exists_neighbours {κ : Type*} [Finite κ] {t y : κ → ℝ} (ht : Function.Injective t)
    (hy : ∃ j, 0 < y j) {k : κ} (hk : ¬ 0 < y k) :
    (∃ l r, 0 < y l ∧ 0 < y r ∧ t l < t k ∧ t k < t r ∧
      ∀ j, 0 < y j → t j ≤ t l ∨ t r ≤ t j) ∨
    ∃ r, 0 < y r ∧ ∀ j, 0 < y j → |t r - t j| < |t k - t j| := by
  classical
  cases nonempty_fintype κ
  have hne (j : κ) (hj : 0 < y j) : t j ≠ t k := fun h ↦ hk (ht h ▸ hj)
  let L := univ.filter fun j ↦ 0 < y j ∧ t j < t k
  let R := univ.filter fun j ↦ 0 < y j ∧ t k < t j
  have hL (j : κ) : j ∈ L ↔ 0 < y j ∧ t j < t k := by simp [L]
  have hR (j : κ) : j ∈ R ↔ 0 < y j ∧ t k < t j := by simp [R]
  have hside (j : κ) (hj : 0 < y j) : j ∈ L ∨ j ∈ R := by
    rcases lt_or_gt_of_ne (hne j hj) with h | h
    · exact Or.inl ((hL j).2 ⟨hj, h⟩)
    · exact Or.inr ((hR j).2 ⟨hj, h⟩)
  rcases L.eq_empty_or_nonempty with hLe | hLn
  · have hRn : R.Nonempty := by
      obtain ⟨j, hj⟩ := hy
      exact ⟨j, (hside j hj).resolve_left (by simp [hLe])⟩
    obtain ⟨r, hr, hmin⟩ := exists_min_image R t hRn
    refine Or.inr ⟨r, ((hR r).1 hr).1, fun j hj ↦ ?_⟩
    have hjR := (hside j hj).resolve_left (by simp [hLe])
    have h1 := hmin j hjR
    have h2 := ((hR r).1 hr).2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨l, hl, hmax⟩ := exists_max_image L t hLn
  rcases R.eq_empty_or_nonempty with hRe | hRn
  · refine Or.inr ⟨l, ((hL l).1 hl).1, fun j hj ↦ ?_⟩
    have hjL := (hside j hj).resolve_right (by simp [hRe])
    have h1 := hmax j hjL
    have h2 := ((hL l).1 hl).2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨r, hr, hmin⟩ := exists_min_image R t hRn
  exact Or.inl ⟨l, r, ((hL l).1 hl).1, ((hR r).1 hr).1, ((hL l).1 hl).2, ((hR r).1 hr).2,
    fun j hj ↦ (hside j hj).imp (hmax j) (hmin j)⟩

/-- Between two neighbouring support dates, each distance to the support is the same convex
combination of the distances from the two neighbours. -/
private theorem abs_sub_eq_combination {a b s u : ℝ} (hab : a < b) (has : a < s) (hsb : s < b)
    (hu : u ≤ a ∨ b ≤ u) :
    |s - u| = (b - s) / (b - a) * |a - u| + (s - a) / (b - a) * |b - u| := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rcases hu with hu | hu
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp
    ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    field_simp
    ring

private theorem sum_support_le {y a b : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    (h : ∀ j, 0 < y j → a j ≤ b j) : ∑ j, a j * y j ≤ ∑ j, b j * y j :=
  sum_le_sum fun j _ ↦ (hy j).eq_or_lt.elim (fun h0 ↦ by simp [← h0])
    fun hj ↦ mul_le_mul_of_nonneg_right (h j hj) hj.le

private theorem sum_support_lt {y a b : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (hpos : ∃ j, 0 < y j)
    (h : ∀ j, 0 < y j → a j < b j) : ∑ j, a j * y j < ∑ j, b j * y j := by
  obtain ⟨j, hj⟩ := hpos
  exact sum_lt_sum
    (fun j _ ↦ (hy j).eq_or_lt.elim (fun h0 ↦ by simp [← h0])
      fun hj ↦ mul_le_mul_of_nonneg_right (h j hj).le hj.le)
    ⟨j, mem_univ j, mul_lt_mul_of_pos_right (h j hj) hj⟩

private theorem exists_pos_of_sum_eq_one {y : ι → ℝ} (h1 : ∑ i, y i = 1) : ∃ j, 0 < y j := by
  by_contra! h
  linarith [sum_nonpos fun i (_ : i ∈ univ) ↦ h i]

/-- **Nonnegative weights that equalize the potential.** For a convex nonincreasing kernel and
distinct dates, some probability vector `y` has the same potential `∑ⱼ G |tₖ - tⱼ| yⱼ` at every
date. -/
theorem exists_weights_potential_eq [Nonempty ι] (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) {t : ι → ℝ} (ht : Function.Injective t) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ l : ℝ,
      ∀ k, ∑ j, G |t k - t j| * y j = l := by
  obtain ⟨y, hy, h1, l, hl, hsupp⟩ := exists_simplex_weights G t
  refine ⟨y, hy, h1, l, fun k ↦ ?_⟩
  by_cases hk : 0 < y k
  · exact hsupp k hk
  refine le_antisymm ?_ (hl k)
  rcases exists_neighbours ht (exists_pos_of_sum_eq_one h1) hk with
    ⟨a, b, ha, hb, hak, hkb, hout⟩ | ⟨r, hr, hfar⟩
  · have hab := hak.trans hkb
    set θ := (t b - t k) / (t b - t a) with hθ
    set η := (t k - t a) / (t b - t a) with hη
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hη0 : 0 ≤ η := div_nonneg (by linarith) (by linarith)
    have hsum : θ + η = 1 := by
      rw [hθ, hη, ← add_div, div_eq_one_iff_eq (by linarith : t b - t a ≠ 0)]
      ring
    calc ∑ j, G |t k - t j| * y j
        ≤ ∑ j, (θ * G |t a - t j| + η * G |t b - t j|) * y j :=
          sum_support_le hy fun j hj ↦ by
            rw [abs_sub_eq_combination hab hak hkb (hout j hj)]
            exact hG.2 (abs_nonneg _) (abs_nonneg _) hθ0 hη0 hsum
      _ = θ * ∑ j, G |t a - t j| * y j + η * ∑ j, G |t b - t j| * y j := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = l := by rw [hsupp a ha, hsupp b hb, ← add_mul, hsum, one_mul]
  · rw [← hsupp r hr]
    exact sum_support_le hy fun j hj ↦ hA (abs_nonneg _) (abs_nonneg _) (hfar j hj).le

/-- A strictly convex nonincreasing function is strictly decreasing. -/
theorem strictAntiOn_of_strictConvexOn (hG : StrictConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) : StrictAntiOn G (Set.Ici 0) := by
  intro a ha b hb hab
  refine (hA ha hb hab.le).lt_of_ne fun h ↦ ?_
  have hb' : b + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 hb])
  have := hG.slope_strict_mono_adjacent ha hb' hab (lt_add_one b)
  rw [h, sub_self, zero_div, add_sub_cancel_left, div_one] at this
  linarith [hA hb hb' (lt_add_one b).le]

/-- For a strictly convex kernel the equalizing weights are all positive. -/
theorem exists_pos_weights_potential_eq [Nonempty ι] (hG : StrictConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) {t : ι → ℝ} (ht : Function.Injective t) :
    ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ ∑ i, y i = 1 ∧ ∃ l : ℝ,
      ∀ k, ∑ j, G |t k - t j| * y j = l := by
  obtain ⟨y, hy, h1, l, hl, hsupp⟩ := exists_simplex_weights G t
  have hex := exists_pos_of_sum_eq_one h1
  suffices hpos : ∀ k, 0 < y k from ⟨y, hpos, h1, l, fun k ↦ hsupp k (hpos k)⟩
  intro k
  by_contra hk
  refine (hl k).not_gt ?_
  rcases exists_neighbours ht hex hk with ⟨a, b, ha, hb, hak, hkb, hout⟩ | ⟨r, hr, hfar⟩
  · have hab := hak.trans hkb
    set θ := (t b - t k) / (t b - t a) with hθ
    set η := (t k - t a) / (t b - t a) with hη
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hη0 : 0 < η := div_pos (by linarith) (by linarith)
    have hsum : θ + η = 1 := by
      rw [hθ, hη, ← add_div, div_eq_one_iff_eq (by linarith : t b - t a ≠ 0)]
      ring
    calc ∑ j, G |t k - t j| * y j
        < ∑ j, (θ * G |t a - t j| + η * G |t b - t j|) * y j :=
          sum_support_lt hy hex fun j hj ↦ by
            rw [abs_sub_eq_combination hab hak hkb (hout j hj)]
            refine hG.2 (abs_nonneg _) (abs_nonneg _) (fun h ↦ ?_) hθ0 hη0 hsum
            rcases hout j hj with hj | hj
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
              linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
              linarith
      _ = θ * ∑ j, G |t a - t j| * y j + η * ∑ j, G |t b - t j| * y j := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = l := by rw [hsupp a ha, hsupp b hb, ← add_mul, hsum, one_mul]
  · rw [← hsupp r hr]
    exact sum_support_lt hy hex fun j hj ↦
      strictAntiOn_of_strictConvexOn hG hA (abs_nonneg _) (abs_nonneg _) (hfar j hj)

/-! ### Minimizers at a prescribed sum -/

/-- Weights with equal potentials give the minimizer at every sum, when the form is positive on
nonzero vectors of zero sum. -/
theorem isMinOn_quadForm_iff_eq_smul {t y : ι → ℝ}
    (hpos : ∀ x : ι → ℝ, ∑ i, x i = 0 → x ≠ 0 → 0 < ∑ i, ∑ j, x i * x j * G |t i - t j|)
    (h1 : ∑ i, y i = 1) {l : ℝ} (hl : ∀ k, ∑ j, G |t k - t j| * y j = l) (V : ℝ) (x : ι → ℝ) :
    (∑ i, x i = V ∧ IsMinOn (fun z : ι → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j|)
      {z | ∑ i, z i = V} x) ↔ x = V • y := by
  have hVy : ∑ i, (V • y) i = V := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h1, mul_one]
  have hgap (z : ι → ℝ) (hz : ∑ i, z i = V) : ∑ i, ∑ j, z i * z j * G |t i - t j| =
      ∑ i, ∑ j, (V • y) i * (V • y) j * G |t i - t j| +
        ∑ i, ∑ j, (z - V • y) i * (z - V • y) j * G |t i - t j| := by
    have h := quadForm_add_smul G t (V • y) (z - V • y) 1
    have hpot (k : ι) : ∑ j, G |t k - t j| * (V • y) j = V * l := by
      rw [← hl k, mul_sum]
      exact sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hcross : ∑ i, (z - V • y) i * ∑ j, G |t i - t j| * (V • y) j = 0 := by
      simp only [hpot, ← sum_mul, Pi.sub_apply, sum_sub_distrib]
      rw [hz, hVy, sub_self, zero_mul]
    rw [hcross] at h
    simpa using h
  constructor
  · rintro ⟨hx, hmin⟩
    by_contra hne
    have h := isMinOn_iff.1 hmin (V • y) hVy
    have hd : ∑ i, (x - V • y) i = 0 := by
      simp only [Pi.sub_apply, sum_sub_distrib, hx]
      rw [hVy, sub_self]
    have hp := hpos _ hd (sub_ne_zero.2 hne)
    rw [hgap x hx] at h
    linarith
  · rintro rfl
    refine ⟨hVy, isMinOn_iff.2 fun z hz ↦ ?_⟩
    rw [hgap z hz]
    by_cases hne : z = V • y
    · simp [hne]
    have hd : ∑ i, (z - V • y) i = 0 := by
      simp only [Pi.sub_apply, sum_sub_distrib, Set.mem_setOf_eq.1 hz]
      rw [hVy, sub_self]
    exact le_add_of_nonneg_right (hpos _ hd (sub_ne_zero.2 hne)).le

/-- **One probability vector minimizes the form at every sum.** For a nonconstant convex
nonincreasing kernel and distinct dates there are nonnegative weights `y` of unit sum such that,
for every `V`, the vector `V • y` is the only minimizer of `∑ᵢ ∑ⱼ xᵢ xⱼ G |tᵢ - tⱼ|` among the
signed vectors of sum `V`. -/
theorem exists_weights_isMinOn_iff [Nonempty ι] (hG : ConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) (hne : ∃ e, 0 ≤ e ∧ G e ≠ G 0) {t : ι → ℝ}
    (ht : Function.Injective t) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ (V : ℝ) (x : ι → ℝ),
      (∑ i, x i = V ∧ IsMinOn (fun z : ι → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j|)
        {z | ∑ i, z i = V} x) ↔ x = V • y := by
  obtain ⟨y, hy, h1, l, hl⟩ := exists_weights_potential_eq hG hA ht
  exact ⟨y, hy, h1, isMinOn_quadForm_iff_eq_smul
    (fun _ h h0 ↦ quadForm_pos_of_sum_eq_zero hG hA hne ht h h0) h1 hl⟩

/-- **For a strictly convex kernel every weight of the minimizer is positive.** -/
theorem exists_pos_weights_isMinOn_iff [Nonempty ι] (hG : StrictConvexOn ℝ (Set.Ici 0) G)
    (hA : AntitoneOn G (Set.Ici 0)) {t : ι → ℝ} (ht : Function.Injective t) :
    ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ ∑ i, y i = 1 ∧ ∀ (V : ℝ) (x : ι → ℝ),
      (∑ i, x i = V ∧ IsMinOn (fun z : ι → ℝ ↦ ∑ i, ∑ j, z i * z j * G |t i - t j|)
        {z | ∑ i, z i = V} x) ↔ x = V • y := by
  have hne : ∃ e, 0 ≤ e ∧ G e ≠ G 0 :=
    ⟨1, zero_le_one, (strictAntiOn_of_strictConvexOn hG hA Set.self_mem_Ici
      (Set.mem_Ici.2 zero_le_one) one_pos).ne⟩
  obtain ⟨y, hy, h1, l, hl⟩ := exists_pos_weights_potential_eq hG hA ht
  exact ⟨y, hy, h1, isMinOn_quadForm_iff_eq_smul
    (fun _ h h0 ↦ quadForm_pos_of_sum_eq_zero hG.convexOn hA hne ht h h0) h1 hl⟩

end MathFinLib.ConvexDecay
