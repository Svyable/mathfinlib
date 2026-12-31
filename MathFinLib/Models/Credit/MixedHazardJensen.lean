/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Models.Credit.Cox
public import MathFinLib.Probability.Analysis.MixingJensen
import MathFinLib.Probability.Laws.ExponentialClock

/-!
# Jensen's inequality for the mixed survival

Bagaria ch. 16, Calculation 16.10: under a random intensity the survival curve (16.7),
`Q(0, T) = E[exp(−∫₀ᵀ λₛ ds)]`, is a convex function of the integrated intensity, so
`E[e⁻ˣ] ≥ e⁻ᴱ[ˣ]`, strictly unless `x` is almost surely constant: "a random intensity survives
better than its own average".

Here the mixing law is a probability measure `μ₁`, the random intensity is a hazard rate `h`
jointly measurable in `(s, ω)`, and the integrated intensity is the lintegral
`Λ(ω) = ∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)`, so negative values of `h` count as zero.
`Λ` may be infinite, and the survival `EReal.exp (-Λ)` is then `0`. No integrability is assumed:
Tonelli writes the mean of `Λ` as `∫⁻ s in Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁`, and
`MixingJensen.exp_jensen_lintegral` gives the inequality with its equality case.

For a nonnegative `h` with `0 ≤ T`, paths interval-integrable on `[0, T]` almost surely and an
integrable integrated intensity, the same statements read with the real integrals: the mixed
survival is the Cox mixing integral of `Models/Credit/Cox.lean`, and the bound is
`survivalFromIntensity (fun s ↦ ∫ ω, h s ω ∂μ₁) T` (`Models/Credit/HazardCurve.lean`).

Scope: the inequality at a single horizon `T`. The dichotomy's first branch (the integrated
intensity equals its mean almost surely) is the degenerate case; Bagaria's strict reading is the
other branch, and a lower bound on the strictness gap is not derived.

## Main definitions

The module adds no definition; its results are inequalities for Cox mixing objects.

## Main results

* `cox_mixingSurvival_ge_expNeg_meanLIntegral`, `cox_mixingSurvival_gt_or_lintegralConst`: the
  mixed survival is at least the survival at the mean integrated intensity, strictly unless the
  integrated intensity is almost surely its mean.
* `cox_mixedSurvival_ge_expNeg_meanLIntegral`: the same lower bound for the survival probability
  of a Cox default time on the product of the path space with the unit-exponential clock.
* `cox_mixingSurvival_ge_meanIntensitySurvival`, `cox_mixingSurvival_gt_or_intensityConst`,
  `cox_mixedSurvival_ge_meanIntensitySurvival`: the three statements against the survival curve of
  the mean-intensity hazard, for interval-integrable paths and an integrable integrated intensity.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 16, eq. 16.7 and
  Calc. 16.10.
* [D. Lando, *Credit Risk Modeling*][Lando2004], ch. 5.

## Tags

mixed survival, stochastic intensity, Jensen's inequality, Cox process, credit spread
convexity, default probability, MSC 91G40, MSC 60G55, JEL G12
-/

@[expose] public section

namespace MathFinLib.Cox

open MeasureTheory ProbabilityTheory Real MathFinLib MathFinLib.MixingJensen
open scoped NNReal ENNReal

/-- **Jensen's inequality for the mixed survival, with no integrability hypothesis** — Bagaria
ch. 16, eq. 16.7 and Calc. 16.10: under a probability mixing law `μ₁`, for a hazard rate `h`
jointly measurable in `(s, ω)`, the mean of `EReal.exp (-Λ)`, with
`Λ(ω) = ∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)`, is at least `EReal.exp` of minus the integral
over `(0, T]` of the mean intensity. `EReal.exp` is `0` at `-∞`. -/
theorem cox_mixingSurvival_ge_expNeg_meanLIntegral
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) :
    EReal.exp (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal))
      ≤ ∫⁻ ω, EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) : ℝ≥0∞) : EReal)) ∂μ₁ := by
  rw [← lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (h s ω))
    hmeas.ennreal_ofReal.aemeasurable]
  exact (exp_jensen_lintegral hmeas.ennreal_ofReal.lintegral_prod_right').1

/-- **The strict dichotomy of Calculation 16.10, with no integrability hypothesis**: either the
integrated intensity `∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)` is almost surely the integral of
the mean intensity, or the inequality of `cox_mixingSurvival_ge_expNeg_meanLIntegral` is strict.
When that mean is infinite, the first branch says that the integrated intensity is almost surely
infinite. -/
theorem cox_mixingSurvival_gt_or_lintegralConst
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1) :
    (∀ᵐ ω ∂μ₁, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω)
        = ∫⁻ s in Set.Ioc 0 T, ∫⁻ ω', ENNReal.ofReal (h s ω') ∂μ₁)
    ∨ EReal.exp (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal))
      < ∫⁻ ω, EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) : ℝ≥0∞) : EReal)) ∂μ₁ := by
  rw [← lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (h s ω))
    hmeas.ennreal_ofReal.aemeasurable]
  obtain ⟨hle, hiff⟩ :=
    exp_jensen_lintegral (μ := μ₁) (hmeas.ennreal_ofReal.lintegral_prod_right'
      (ν := volume.restrict (Set.Ioc 0 T)))
  exact hle.eq_or_lt.imp_left hiff.1

/-- **The survival probability of a Cox default time, with no integrability hypothesis**: a
default time on the product of the path space with the unit-exponential clock, which survives `T`
exactly when the clock beats the integrated intensity
`∫⁻ s in Ioc 0 T, ENNReal.ofReal (h s ω)`, survives `T` with probability at least `EReal.exp` of
minus the integral over `(0, T]` of the mean intensity. -/
theorem cox_mixedSurvival_ge_expNeg_meanLIntegral
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    {τ : Ω₁ × ℝ → ℝ}
    (hτ : ∀ p : Ω₁ × ℝ,
      T < τ p ↔ (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s p.1)) < ENNReal.ofReal p.2) :
    EReal.exp (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal))
      ≤ (μ₁.prod (expMeasure 1)) {p : Ω₁ × ℝ | T < τ p} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hΛ : Measurable fun ω ↦ ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) :=
    hmeas.ennreal_ofReal.lintegral_prod_right'
  have hs : MeasurableSet
      {p : Ω₁ × ℝ | (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s p.1)) < ENNReal.ofReal p.2} :=
    measurableSet_lt (hΛ.comp measurable_fst) measurable_snd.ennreal_ofReal
  refine (cox_mixingSurvival_ge_expNeg_meanLIntegral hmeas).trans_eq ?_
  rw [show {p : Ω₁ × ℝ | T < τ p} = {p : Ω₁ × ℝ |
      (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s p.1)) < ENNReal.ofReal p.2} from Set.ext hτ,
    Measure.prod_apply hs]
  refine lintegral_congr fun ω ↦ ?_
  simp only [Set.preimage_ofPred_eq]
  generalize hx : ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) = x
  rcases eq_or_ne x ∞ with rfl | hfin
  · simp
  have hset : {ξ : ℝ | x < ENNReal.ofReal ξ} = Set.Ioi x.toReal :=
    Set.ext fun ξ ↦ ENNReal.lt_ofReal_iff_toReal_lt hfin
  rw [hset, expClock_Ioi ENNReal.toReal_nonneg, ← EReal.coe_ennreal_toReal hfin,
    ← EReal.coe_neg, EReal.exp_coe]

/-- The two sides of the integrable forms, as the sides of the `lintegral` forms: the mean
integrated intensity is the integral of the mean intensity (`runningIntegral_mean_eq`), and the
pathwise lintegral is the pathwise integral almost surely. -/
private theorem lintegral_forms_of_integrable
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    (∀ᵐ ω ∂μ₁, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω)
        = ENNReal.ofReal (∫ s in (0)..T, h s ω)) ∧
      ∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁
        = ENNReal.ofReal (∫ s in (0)..T, ∫ ω, h s ω ∂μ₁) ∧
      ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
        = EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁ : ℝ≥0∞) : EReal)) ∧
      ∫⁻ ω, ENNReal.ofReal (rexp (-(∫ s in (0)..T, h s ω))) ∂μ₁
        = ∫⁻ ω, EReal.exp
          (-((∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω) : ℝ≥0∞) : EReal)) ∂μ₁ := by
  have hΛnn : ∀ ω : Ω₁, 0 ≤ ∫ s in (0)..T, h s ω :=
    fun ω ↦ intervalIntegral.integral_nonneg_of_forall hT fun s ↦ hnn s ω
  have hpath : ∀ᵐ ω ∂μ₁, ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (h s ω)
      = ENNReal.ofReal (∫ s in (0)..T, h s ω) := by
    filter_upwards [hωint] with ω hω
    rw [intervalIntegral.integral_of_le hT]
    exact (ofReal_integral_eq_lintegral_ofReal hω.1 (ae_of_all _ fun s ↦ hnn s ω)).symm
  have hmean : ∫⁻ s in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (h s ω) ∂μ₁
      = ENNReal.ofReal (∫ s in (0)..T, ∫ ω, h s ω ∂μ₁) := by
    rw [← lintegral_lintegral_swap (f := fun ω s ↦ ENNReal.ofReal (h s ω))
        hmeas.ennreal_ofReal.aemeasurable, lintegral_congr_ae hpath,
      ← ofReal_integral_eq_lintegral_ofReal hΛint (ae_of_all _ hΛnn),
      runningIntegral_mean_eq hT hmeas hnn hωint hΛint]
  have hexp : ∀ x : ℝ, 0 ≤ x →
      EReal.exp (-(ENNReal.ofReal x : EReal)) = ENNReal.ofReal (rexp (-x)) := fun x hx ↦ by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hx, ← EReal.coe_neg, EReal.exp_coe]
  refine ⟨hpath, hmean, ?_, lintegral_congr_ae (hpath.mono fun ω hω ↦ ?_)⟩
  · rw [hmean, hexp _ (intervalIntegral.integral_nonneg_of_forall hT fun s ↦
      integral_nonneg fun ω ↦ hnn s ω)]
    rfl
  · dsimp only
    rw [hω, hexp _ (hΛnn ω)]

/-- **Jensen's inequality for the mixed survival** — Bagaria ch. 16, eq. 16.7 and Calc. 16.10:
under a probability mixing law `μ₁` at a horizon `T ≥ 0`, for a random hazard rate `h` with
nonnegative sections, jointly measurable in `(s, ω)`, whose paths are interval-integrable on
`[0, T]` almost surely and whose integrated intensity is integrable in the mean, the mixed
survival integral `∫⁻ ω, e^(−∫₀ᵀ h s ω) dμ₁` is at least the survival curve of the
mean-intensity hazard, `survivalFromIntensity (fun s ↦ ∫ ω, h s ω) T`. -/
theorem cox_mixingSurvival_ge_meanIntensitySurvival
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
      ≤ ∫⁻ ω : Ω₁, ENNReal.ofReal (rexp (-(∫ s in (0)..T, h s ω))) ∂μ₁ := by
  obtain ⟨-, -, hL, hR⟩ := lintegral_forms_of_integrable hT hmeas hnn hωint hΛint
  rw [hL, hR]
  exact cox_mixingSurvival_ge_expNeg_meanLIntegral hmeas

/-- **The strict dichotomy of Calculation 16.10** — under the hypotheses of
`cox_mixingSurvival_ge_meanIntensitySurvival`, either the integrated intensity equals its own
mean almost surely, or the mixed survival integral is strictly greater than the survival curve
of the mean-intensity hazard: an intensity whose integrated value is not almost surely constant
survives strictly better than the mean-intensity hazard. -/
theorem cox_mixingSurvival_gt_or_intensityConst
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁) :
    (∀ᵐ ω ∂μ₁, (∫ s in (0)..T, h s ω) = ∫ s in (0)..T, ∫ ω' : Ω₁, h s ω' ∂μ₁)
    ∨ ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T)
        < ∫⁻ ω : Ω₁, ENNReal.ofReal (rexp (-(∫ s in (0)..T, h s ω))) ∂μ₁ := by
  obtain ⟨hpath, hmean, hL, hR⟩ := lintegral_forms_of_integrable hT hmeas hnn hωint hΛint
  rw [hL, hR]
  refine (cox_mixingSurvival_gt_or_lintegralConst hmeas).imp_left fun hconst ↦ ?_
  filter_upwards [hconst, hpath] with ω hω hω'
  rwa [hω', hmean, ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg_of_forall hT fun s ↦ hnn s ω)
    (intervalIntegral.integral_nonneg_of_forall hT fun s ↦
      integral_nonneg fun ω' ↦ hnn s ω')] at hω

/-- **The survival probability of a Cox default time against the mean-intensity hazard** —
under the hypotheses of `cox_mixingSurvival_ge_meanIntensitySurvival`, through
`cox_mixing_survival`: a default time on the product of the path space with the unit-exponential
clock whose survival event is the clock beating the integrated intensity has survival
probability at least `survivalFromIntensity` of the mean-intensity hazard. -/
theorem cox_mixedSurvival_ge_meanIntensitySurvival
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {h : ℝ → Ω₁ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hmeas : Measurable fun p : Ω₁ × ℝ ↦ h p.2 p.1)
    (hnn : ∀ s ω, 0 ≤ h s ω)
    (hωint : ∀ᵐ ω ∂μ₁, IntervalIntegrable (fun s ↦ h s ω) volume 0 T)
    (hΛint : Integrable (fun ω ↦ ∫ s in (0)..T, h s ω) μ₁)
    {τ : Ω₁ × ℝ → ℝ}
    (hτ : ∀ p : Ω₁ × ℝ, T < τ p ↔ (∫ s in (0)..T, h s p.1) < p.2) :
    (μ₁.prod (expMeasure 1)) {p : Ω₁ × ℝ | T < τ p}
      ≥ ENNReal.ofReal (survivalFromIntensity (fun s ↦ ∫ ω : Ω₁, h s ω ∂μ₁) T) := by
  rw [show {p : Ω₁ × ℝ | T < τ p} = {p | (∫ s in (0)..T, h s p.1) < p.2} from Set.ext hτ,
    cox_mixing_survival (runningIntegral_measurable hmeas hT)
      (ae_of_all _ fun ω ↦ intervalIntegral.integral_nonneg_of_forall hT fun s ↦ hnn s ω)]
  exact cox_mixingSurvival_ge_meanIntensitySurvival hT hmeas hnn hωint hΛint

end MathFinLib.Cox
