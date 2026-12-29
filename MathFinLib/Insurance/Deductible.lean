/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Laws.ConvexOrder
public import MathFinLib.Risk.ExpectedShortfall
public import MathFinLib.Risk.ConvexOrderSums

/-!
# Arrow's theorem: the deductible is the best contract for its price

A loss `X` is insured under a contract that leaves the insured `R`, with `0 ≤ R ≤ X` pointwise.
If the premium depends on the contract only through the expected payment and two contracts cost
the same, then the deductible contract that retains `min(X, d)` is best for the insured: it
retains the least risk in convex order. Every risk-averse buyer — an expected utility maximiser
with a concave `u`, and every observer of the second moment, the variance, or the expected
shortfall — agrees.

## Main definitions

* none new; the worked example reuses `uniform3` from `MathFinLib.Risk.ConvexOrderSums`.

## Main results

* `deductible_convexOrder`: the convex-order inequality. If `0 ≤ R ≤ X` pointwise, `0 ≤ d` and
  `∫ R = ∫ min(X, d)`, then `min(X, d)` is below `R` in convex order.
* `deductible_expectedShortfall_le`: the deductible minimises the expected shortfall of what is
  kept, at every level, among contracts of the same price.
* `deductible_sqIntegral_le`: the deductible minimises the second moment of what is kept.
* `deductible_variance_le`: the deductible minimises the variance of what is kept.
* `deductible_expectedUtility_ge`: the deductible maximises the expected utility of terminal
  wealth `u(W − R)` for every concave `u`.
* `deductible_proportional_example`: a worked example. For the loss uniform on `2, 5, 5`, the
  deductible `d = 3` and the proportional contract `R = (2/3) X` cost the same `8/3`; the second
  moments of what is kept are `22/3` and `8`.

## References

* [Arrow, *Uncertainty and the welfare economics of medical care*][Arrow1963], appendix
* [Ohlin, *On a class of measures of dispersion with application to optimal reinsurance*][Ohlin1969]

## Tags

deductible, insurance, reinsurance, coinsurance, convex order, expected utility, expected
shortfall, MSC 91G70, JEL G22
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X R : Ω → ℝ} {d : ℝ}

/-- A convex function on the whole line has a subgradient at every point: some `s` with
`φ x + s * (y - x) ≤ φ y` for all `y`. The subgradient is the supremum of the secant slopes of
the chords ending at `x` from the left; `ConvexOn.slope_mono_adjacent` bounds it above by every
chord leaving `x` to the right. -/
private theorem exists_subgradient_of_convexOn_univ {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (x : ℝ) : ∃ s : ℝ, ∀ y, φ x + s * (y - x) ≤ φ y := by
  set S : Set ℝ := {u : ℝ | ∃ t < x, (φ x - φ t) / (x - t) = u} with hS_def
  have hne : S.Nonempty := ⟨(φ x - φ (x - 1)) / (x - (x - 1)), x - 1, by linarith, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨(φ (x + 1) - φ x) / (x + 1 - x), fun u hu ↦ ?_⟩
    obtain ⟨t, ht, heq⟩ := hu
    rw [← heq]
    exact hφ.slope_mono_adjacent (mem_univ t) (mem_univ (x + 1)) ht (by linarith)
  refine ⟨sSup S, fun y ↦ ?_⟩
  have hlo : ∀ t < x, (φ x - φ t) / (x - t) ≤ sSup S := fun t ht ↦
    le_csSup hbdd ⟨t, ht, rfl⟩
  have hhi : ∀ y > x, sSup S ≤ (φ y - φ x) / (y - x) := by
    intro y hy
    refine csSup_le hne fun u hu ↦ ?_
    obtain ⟨t, ht, heq⟩ := hu
    rw [← heq]
    exact hφ.slope_mono_adjacent (mem_univ t) (mem_univ y) ht hy
  rcases lt_trichotomy y x with hy | hy | hy
  · have h1 := hlo y hy
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < x - y)] at h1
    linarith
  · rw [hy, sub_self, mul_zero, add_zero]
  · have h1 := hhi y hy
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < y - x)] at h1
    linarith

/-- The pointwise bound of Arrow's argument: with `s` a subgradient of the convex view `φ` at
`d`, the deductible's view plus the linear term is below the view of any dominating contract.
Where `X > d` the deductible keeps exactly `d` and the subgradient inequality applies at `d`.
Where `X ≤ d` the retained `R` is below `min(X, d) ≤ d`, and the secant slopes
`R → min(X, d)` and `R → d` are both below `s` (`ConvexOn.secant_mono_aux2` and the subgradient
inequality at `R`). -/
private theorem deductible_pointwise {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) {s : ℝ}
    (hs : ∀ y, φ d + s * (y - d) ≤ φ y) (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω) :
    ∀ ω, φ (min (X ω) d) + s * (R ω - min (X ω) d) ≤ φ (R ω) := by
  intro ω
  rcases le_or_gt d (X ω) with hXd | hXd
  · rw [min_eq_right hXd]
    exact hs (R ω)
  · rw [min_eq_left hXd.le]
    rcases eq_or_lt_of_le (hRX ω).2 with hRXω | hRXω
    · rw [hRXω, sub_self, mul_zero, add_zero]
    · have h3 : (φ (X ω) - φ (R ω)) / (X ω - R ω) ≤ (φ d - φ (R ω)) / (d - R ω) :=
        hφ.secant_mono_aux2 (mem_univ (R ω)) (mem_univ d) hRXω hXd
      have h4 : (φ d - φ (R ω)) / (d - R ω) ≤ s := by
        have hR' := hs (R ω)
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < d - R ω)]
        linarith
      have h5 : (φ (X ω) - φ (R ω)) / (X ω - R ω) ≤ s := le_trans h3 h4
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < X ω - R ω)] at h5
      linarith

/-- The retained loss under a deductible is integrable: it is bounded between `0` and `d`. -/
private theorem integrable_min (hXm : Measurable X) (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω)
    (hd : 0 ≤ d) : Integrable (fun ω ↦ min (X ω) d) P :=
  Integrable.mono' (integrable_const d)
    (Measurable.min hXm (measurable_const (a := d))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rcases min_cases (X ω) d with h | h
      · rw [h.1, Real.norm_eq_abs, abs_of_nonneg (le_trans (hRX ω).1 (hRX ω).2)]
        exact h.2
      · rw [h.1, Real.norm_eq_abs, abs_of_nonneg hd])

/-- The square of the retained loss under a deductible is integrable: it is bounded by `d * d`. -/
private theorem integrable_min_sq (hXm : Measurable X) (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω)
    (hd : 0 ≤ d) : Integrable (fun ω ↦ (min (X ω) d) ^ 2) P :=
  Integrable.mono' (integrable_const (d * d))
    (Measurable.pow_const (Measurable.min hXm (measurable_const (a := d))) 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rcases min_cases (X ω) d with h | h
      · rw [h.1, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ X ω ^ 2)]
        nlinarith [mul_nonneg (sub_nonneg.2 h.2) (le_trans (hRX ω).1 (hRX ω).2),
          mul_nonneg (sub_nonneg.2 h.2) hd]
      · rw [h.1, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d ^ 2)]
        rw [pow_two])

/-- A view `φ` of a loss `Y` dominated by `R` with the pointwise subgradient bound of Arrow's
argument is integrable: the bound squeezes `φ (Y ω)` between two integrable views. -/
private theorem integrable_app_of_subgrad {Y : Ω → ℝ} {φ : ℝ → ℝ} {s : ℝ}
    (hφm : Measurable φ) (hs : ∀ y, φ d + s * (y - d) ≤ φ y)
    (hkey : ∀ ω, φ (Y ω) + s * (R ω - Y ω) ≤ φ (R ω))
    (hRφ : Integrable (fun ω ↦ φ (R ω)) P) (hR : Integrable R P) (hY : Integrable Y P) :
    Integrable (fun ω ↦ φ (Y ω)) P := by
  have h1 : Integrable (fun ω ↦ |φ (R ω) + s * (Y ω - R ω)|) P :=
    (hRφ.add ((hY.sub hR).const_mul s)).abs
  have h2 : Integrable (fun ω ↦ |(φ d - s * d) + s * Y ω|) P :=
    ((integrable_const (φ d - s * d)).add (hY.const_mul s)).abs
  refine Integrable.mono' (h1.add h2) ((aestronglyMeasurable_iff_aemeasurable).2
    (hφm.comp_aemeasurable hY.aemeasurable)) ?_
  filter_upwards with ω
  show ‖φ (Y ω)‖ ≤ |φ (R ω) + s * (Y ω - R ω)| + |(φ d - s * d) + s * Y ω|
  rw [Real.norm_eq_abs]
  have h3 : φ (Y ω) ≤ φ (R ω) + s * (Y ω - R ω) := by linarith [hkey ω]
  have h4 : (φ d - s * d) + s * Y ω ≤ φ (Y ω) := by linarith [hs (Y ω)]
  rcases le_total 0 (φ (R ω) + s * (Y ω - R ω)) with hB | hB
  · rw [abs_of_nonneg hB]
    rcases le_total 0 ((φ d - s * d) + s * Y ω) with hC | hC
    · rw [abs_of_nonneg hC]
      rcases le_total 0 (φ (Y ω)) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith
      · rw [abs_of_nonpos (by linarith : φ (Y ω) ≤ 0)]
        linarith
    · rw [abs_of_nonpos (by linarith : (φ d - s * d) + s * Y ω ≤ 0)]
      rcases le_total 0 (φ (Y ω)) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith
      · rw [abs_of_nonpos (by linarith : φ (Y ω) ≤ 0)]
        linarith
  · rw [abs_of_nonpos (by linarith : φ (R ω) + s * (Y ω - R ω) ≤ 0)]
    rcases le_total 0 ((φ d - s * d) + s * Y ω) with hC | hC
    · rw [abs_of_nonneg hC]
      rcases le_total 0 (φ (Y ω)) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith
      · rw [abs_of_nonpos (by linarith : φ (Y ω) ≤ 0)]
        linarith
    · rw [abs_of_nonpos (by linarith : (φ d - s * d) + s * Y ω ≤ 0)]
      rcases le_total 0 (φ (Y ω)) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith
      · rw [abs_of_nonpos (by linarith : φ (Y ω) ≤ 0)]
        linarith

/-- **Arrow's theorem, in convex order.** A contract keeps `R` of the loss `X`, with
`0 ≤ R ≤ X` pointwise. If the deductible `min(X, d)` costs the same — the premium depends only
on the expected payment, and the expected payments agree — then the deductible keeps the least
risk: `min(X, d)` is below `R` in convex order, so every convex risk view of what is kept,
integrable under both contracts, prefers it. -/
theorem deductible_convexOrder (hXm : Measurable X) (hR : Integrable R P)
    (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω) (hd : 0 ≤ d)
    (hprem : ∫ ω, R ω ∂P = ∫ ω, min (X ω) d ∂P) :
    ConvexOrder (P.map fun ω ↦ min (X ω) d) (P.map R) := by
  have hgMeas : Measurable (fun ω ↦ min (X ω) d) :=
    Measurable.min hXm (measurable_const (a := d))
  have hgInt : Integrable (fun ω ↦ min (X ω) d) P := integrable_min hXm hRX hd
  intro φ hφ hgφint hRφint
  obtain ⟨s, hs⟩ := exists_subgradient_of_convexOn_univ hφ d
  have hφcont : Continuous φ := by
    have h := hφ.continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hφm : Measurable φ := hφcont.measurable
  rw [integral_map hgMeas.aemeasurable hφm.aestronglyMeasurable,
    integral_map hR.aemeasurable hφm.aestronglyMeasurable]
  have hRφΩ : Integrable (fun ω ↦ φ (R ω)) P :=
    (integrable_map_measure hφm.aestronglyMeasurable hR.aemeasurable).mp hRφint
  have hgφΩ : Integrable (fun ω ↦ φ (min (X ω) d)) P :=
    (integrable_map_measure hφm.aestronglyMeasurable hgMeas.aemeasurable).mp hgφint
  have key := deductible_pointwise hφ hs hRX
  have hsmul : Integrable (fun ω ↦ s * (R ω - min (X ω) d)) P := by
    simpa only [Pi.sub_apply] using (hR.sub hgInt).const_mul s
  have hsplit : ∫ ω, φ (min (X ω) d) + s * (R ω - min (X ω) d) ∂P
      = ∫ ω, φ (min (X ω) d) ∂P + s * (∫ ω, R ω ∂P - ∫ ω, min (X ω) d ∂P) := by
    rw [integral_add hgφΩ hsmul, integral_const_mul, integral_sub hR hgInt]
  have hmono : ∫ ω, φ (min (X ω) d) + s * (R ω - min (X ω) d) ∂P ≤ ∫ ω, φ (R ω) ∂P :=
    integral_mono_ae (hgφΩ.add hsmul) hRφΩ (Eventually.of_forall key)
  rw [hprem] at hsplit
  rw [hsplit, sub_self, mul_zero, add_zero] at hmono
  exact hmono

/-- The expected shortfall of what is kept is least under the deductible, at every level,
among contracts of the same price. -/
theorem deductible_expectedShortfall_le (hXm : Measurable X) (hR : Integrable R P)
    (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω) (hd : 0 ≤ d)
    (hprem : ∫ ω, R ω ∂P = ∫ ω, min (X ω) d ∂P) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    expectedShortfall (fun ω ↦ min (X ω) d) P α ≤ expectedShortfall R P α :=
  expectedShortfall_le_of_convexOrder (integrable_min hXm hRX hd) hR
    (deductible_convexOrder hXm hR hRX hd hprem) hα

/-- A square-integrable retained loss is integrable: `|x| ≤ 1/2 + x²/2`. -/
private theorem integrable_of_sq {R : Ω → ℝ} (hRm : Measurable R)
    (hR2 : Integrable (fun ω ↦ R ω ^ 2) P) : Integrable R P := by
  have hb := (integrable_const ((1 : ℝ) / 2)).add (hR2.const_mul (1 / 2))
  refine Integrable.mono' hb hRm.aestronglyMeasurable ?_
  filter_upwards with ω
  show ‖R ω‖ ≤ (1 : ℝ) / 2 + 1 / 2 * R ω ^ 2
  rcases le_total 0 (R ω) with h0 | h0
  · rw [Real.norm_eq_abs, abs_of_nonneg h0]
    nlinarith [sq_nonneg (R ω - 1)]
  · rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : R ω ≤ 0)]
    nlinarith [sq_nonneg (R ω + 1)]

/-- The second moment of what is kept is least under the deductible, among contracts of the
same price. -/
theorem deductible_sqIntegral_le (hXm : Measurable X) (hRm : Measurable R)
    (hR2 : Integrable (fun ω ↦ R ω ^ 2) P) (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω) (hd : 0 ≤ d)
    (hprem : ∫ ω, R ω ∂P = ∫ ω, min (X ω) d ∂P) :
    Integrable (fun ω ↦ (min (X ω) d) ^ 2) P ∧
      ∫ ω, (min (X ω) d) ^ 2 ∂P ≤ ∫ ω, R ω ^ 2 ∂P := by
  have hg2 : Integrable (fun ω ↦ (min (X ω) d) ^ 2) P := integrable_min_sq hXm hRX hd
  refine ⟨hg2, ?_⟩
  have hco0 := deductible_convexOrder hXm (integrable_of_sq hRm hR2) hRX hd hprem
  have hI1 : Integrable (fun x : ℝ ↦ x ^ 2) (P.map fun ω ↦ min (X ω) d) :=
    (integrable_map_measure (f := fun ω ↦ min (X ω) d) (g := fun x : ℝ ↦ x ^ 2) (μ := P)
      (Measurable.aestronglyMeasurable (μ := P.map fun ω ↦ min (X ω) d)
        (Measurable.pow_const measurable_id' 2))
      (Measurable.min hXm (measurable_const (a := d))).aemeasurable).mpr hg2
  have hI2 : Integrable (fun x : ℝ ↦ x ^ 2) (P.map R) :=
    (integrable_map_measure (f := R) (g := fun x : ℝ ↦ x ^ 2) (μ := P)
      (Measurable.aestronglyMeasurable (μ := P.map R) (Measurable.pow_const measurable_id' 2))
      hRm.aemeasurable).mpr hR2
  have hco := hco0 (φ := fun x : ℝ ↦ x ^ 2)
    (Even.convexOn_pow (show Even (2 : ℕ) from ⟨1, by norm_num⟩)) hI1 hI2
  rw [integral_map (Measurable.min hXm (measurable_const (a := d))).aemeasurable
      (Measurable.aestronglyMeasurable (μ := P.map fun ω ↦ min (X ω) d)
        (Measurable.pow_const measurable_id' 2)),
    integral_map hRm.aemeasurable
      (Measurable.aestronglyMeasurable (μ := P.map R)
        (Measurable.pow_const measurable_id' 2))] at hco
  exact hco

/-- The second moment of a variable around a constant expands into the second moment, the
mean and the constant. -/
private theorem integral_sq_sub_const {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - 2 * c * ∫ ω, f ω ∂P + c ^ 2 := by
  have hmid : Integrable (fun ω ↦ 2 * c * f ω) P := hf.const_mul (2 * c)
  have hpt : ∀ ω, (f ω - c) ^ 2 = f ω ^ 2 - 2 * c * f ω + c ^ 2 := fun ω ↦ by
    simp only [pow_two]
    ring
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P := hf2.sub hmid
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add hsub (integrable_const (μ := P) (c ^ 2)),
    integral_sub hf2 hmid, integral_const_mul, integral_const]
  rw [show P.real univ = 1 from by simp [Measure.real, measure_univ]]
  ring

/-- The variance of what is kept is least under the deductible, among contracts of the same
price. -/
theorem deductible_variance_le (hXm : Measurable X) (hRm : Measurable R)
    (hR2 : Integrable (fun ω ↦ R ω ^ 2) P) (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω) (hd : 0 ≤ d)
    (hprem : ∫ ω, R ω ∂P = ∫ ω, min (X ω) d ∂P) :
    variance (fun ω ↦ min (X ω) d) P ≤ variance R P := by
  have hg : Integrable (fun ω ↦ min (X ω) d) P := integrable_min hXm hRX hd
  have hg2 : Integrable (fun ω ↦ (min (X ω) d) ^ 2) P := integrable_min_sq hXm hRX hd
  rw [variance_eq_integral hg.aemeasurable, variance_eq_integral hRm.aemeasurable,
    hprem, integral_sq_sub_const hg hg2, integral_sq_sub_const (integrable_of_sq hRm hR2) hR2,
    hprem]
  have hsq := (deductible_sqIntegral_le hXm hRm hR2 hRX hd hprem).2
  linarith

/-- The expected utility of terminal wealth `u(w₀ - R)` is greatest under the deductible, for
every concave `u` and every wealth level `w₀`, among contracts of the same price. -/
theorem deductible_expectedUtility_ge {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u) (w₀ : ℝ)
    (hXm : Measurable X) (hR : Integrable R P) (hRX : ∀ ω, 0 ≤ R ω ∧ R ω ≤ X ω) (hd : 0 ≤ d)
    (hprem : ∫ ω, R ω ∂P = ∫ ω, min (X ω) d ∂P)
    (hInt : Integrable (fun ω ↦ u (w₀ - R ω)) P) :
    ∫ ω, u (w₀ - min (X ω) d) ∂P ≥ ∫ ω, u (w₀ - R ω) ∂P := by
  have hgMeas : Measurable (fun ω ↦ min (X ω) d) :=
    Measurable.min hXm (measurable_const (a := d))
  have hgInt : Integrable (fun ω ↦ min (X ω) d) P := integrable_min hXm hRX hd
  have hφcvx : ConvexOn ℝ univ (fun x : ℝ ↦ -u (w₀ - x)) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hW : a * (w₀ - x) + b * (w₀ - y) = w₀ - (a * x + b * y) := by
      have h1 : (a + b) * w₀ = w₀ := by rw [hab]; ring
      linear_combination h1
    have hconc : a * u (w₀ - x) + b * u (w₀ - y) ≤ u (w₀ - (a * x + b * y)) := by
      have h := hu.2 (x := w₀ - x) (y := w₀ - y) (mem_univ (w₀ - x)) (mem_univ (w₀ - y)) ha hb hab
      simp only [smul_eq_mul] at h
      rw [hW] at h
      exact h
    show -u (w₀ - (a • x + b • y)) ≤ a • -u (w₀ - x) + b • -u (w₀ - y)
    have h2 : -(a • u (w₀ - x)) + -(b • u (w₀ - y))
        = -(a • u (w₀ - x) + b • u (w₀ - y)) := by rw [neg_add]
    simp only [smul_neg]
    rw [h2, neg_le_neg_iff]
    exact hconc
  have hφm : Measurable (fun x : ℝ ↦ -u (w₀ - x)) := by
    have h := hφcvx.continuousOn_interior
    rw [interior_univ, continuousOn_univ] at h
    exact h.measurable
  obtain ⟨s, hs⟩ := exists_subgradient_of_convexOn_univ hφcvx d
  have hRφΩ : Integrable (fun ω ↦ -u (w₀ - R ω)) P := hInt.neg
  have key := deductible_pointwise hφcvx hs hRX
  have hgφΩ : Integrable (fun ω ↦ -u (w₀ - min (X ω) d)) P :=
    integrable_app_of_subgrad (φ := fun x : ℝ ↦ -u (w₀ - x)) hφm hs key hRφΩ hR hgInt
  have hco0 := deductible_convexOrder hXm hR hRX hd hprem
  have hco := hco0 (φ := fun x : ℝ ↦ -u (w₀ - x)) hφcvx
    ((integrable_map_measure hφm.aestronglyMeasurable hgMeas.aemeasurable).mpr hgφΩ)
    ((integrable_map_measure hφm.aestronglyMeasurable hR.aemeasurable).mpr hInt.neg)
  rw [integral_map hgMeas.aemeasurable hφm.aestronglyMeasurable,
    integral_map hR.aemeasurable hφm.aestronglyMeasurable,
    integral_neg, integral_neg, neg_le_neg_iff] at hco
  exact hco

/-- **A worked example: a proportional contract of the same price keeps strictly more risk.**
For the loss uniform on `2, 5, 5`, the deductible `d = 3` retains `2, 3, 3` and the proportional
contract `(2/3) X` retains `4/3, 10/3, 10/3`; both cost `8/3`. The second moments of what is
kept are `22/3` and `8`. -/
theorem deductible_proportional_example :
    (22 : ℝ) / 3 = ∫ ω, (min (![(2 : ℝ), 5, 5] ω) 3) ^ 2 ∂(uniform3 (0 : Fin 3) 1 2) ∧
    8 = ∫ ω, ((2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω) ^ 2 ∂(uniform3 (0 : Fin 3) 1 2) ∧
    ∫ ω, (min (![(2 : ℝ), 5, 5] ω) 3) ^ 2 ∂(uniform3 (0 : Fin 3) 1 2) ≤
      ∫ ω, ((2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω) ^ 2 ∂(uniform3 (0 : Fin 3) 1 2) := by
  have hXm : Measurable (fun ω : Fin 3 ↦ ![(2 : ℝ), 5, 5] ω) := Measurable.of_discrete
  have hRm : Measurable (fun ω : Fin 3 ↦ (2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω) :=
    Measurable.of_discrete
  have hRX : ∀ ω : Fin 3, 0 ≤ (2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω ∧
      (2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω ≤ ![(2 : ℝ), 5, 5] ω := by
    intro ω
    fin_cases ω <;> simp <;> norm_num
  have hR2 : Integrable (fun ω : Fin 3 ↦ ((2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω) ^ 2)
      (uniform3 (0 : Fin 3) 1 2) :=
    Integrable.mono' (integrable_const ((10 : ℝ) ^ 2 / 3 ^ 2))
      Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        fin_cases ω <;> simp <;> norm_num)
  have hprem : ∫ ω, (2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω ∂(uniform3 (0 : Fin 3) 1 2)
      = ∫ ω, min (![(2 : ℝ), 5, 5] ω) 3 ∂(uniform3 (0 : Fin 3) 1 2) := by
    rw [integral_uniform3 Measurable.of_discrete, integral_uniform3 Measurable.of_discrete]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  obtain ⟨_, hsq⟩ := deductible_sqIntegral_le hXm hRm hR2 hRX (by norm_num) hprem
  have hgv : ∫ ω, (min (![(2 : ℝ), 5, 5] ω) 3) ^ 2 ∂(uniform3 (0 : Fin 3) 1 2) = 22 / 3 := by
    rw [integral_uniform3 (Measurable.pow_const Measurable.of_discrete 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hRv : ∫ ω, ((2 : ℝ) / 3 * ![(2 : ℝ), 5, 5] ω) ^ 2 ∂(uniform3 (0 : Fin 3) 1 2) = 8 := by
    rw [integral_uniform3 (Measurable.pow_const Measurable.of_discrete 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hgv.symm, hRv.symm, by rw [hgv, hRv]; norm_num⟩

end MathFinLib
