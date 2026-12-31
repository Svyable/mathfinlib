/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# How far the expected short rate lies above the forward rate

A forward rate is often read as the market's expectation of the future short rate. In the Ho–Lee
model, under the measure that prices its bonds (`HJM.hoLee_isPricingMeasure`), the expected short
rate at `T` is today's forward rate for `T` plus `σ² T² / 2` (`integral_shortRate`). The expected
rate lies above the forward. With `σ = 1%` and `T = 30` years the gap is `0.045`, that is `4.5`
percentage points (`thirty_years`).

The expectation is under the pricing measure. It is not the forecast under the physical measure,
which also depends on the price of interest rate risk, and the model here says nothing about that.
The Ho–Lee model has no mean reversion, so the gap grows with the square of the horizon. Models with
mean reversion are not treated here.

## Main results

* `integral_shortRate`: the expected short rate is the forward rate plus `σ² T² / 2`.
* `thirty_years`: the gap at `σ = 1%` and thirty years.

## References

* [T. Ho and S.-B. Lee, *Term structure movements and pricing interest rate contingent
  claims*][HoLee1986]
* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992]

## Tags

expectations hypothesis, forward rate, short rate, convexity, Ho–Lee model, JEL E43, MSC 91G30
-/

@[expose] public section

namespace MathFinLib.Examples.ExpectedRateAboveForward

open MeasureTheory ProbabilityTheory Set
open MathFinLib MathFinLib.HJM
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {f₀ : ℝ≥0 → ℝ}

/-- **The expected short rate lies above the forward rate**: `E[r_T] = f(0,T) + σ² T² / 2` in the
Ho–Lee model with initial forward curve `f₀`. -/
theorem integral_shortRate (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (hf₀ : Continuous f₀) (T : ℝ≥0) :
    ∫ ω, (hoLee hB hBc H σ f₀ hf₀).shortRate T ω ∂μ = f₀ T + σ ^ 2 * (T : ℝ) ^ 2 / 2 := by
  have h : (fun ω ↦ (hoLee hB hBc H σ f₀ hf₀).shortRate T ω)
      = fun ω ↦ (f₀ T + σ ^ 2 * (T : ℝ) ^ 2 / 2) + σ * (B T ω - B 0 ω) := by
    funext ω
    change hoLeeFwd σ f₀ B T T ω = _
    simp only [hoLeeFwd]
    ring
  have hW := hB.toIsPreBrownianReal
  have hi (t : ℝ≥0) : Integrable (B t) μ := hW.integrable_eval t
  rw [h, integral_add (integrable_const _) (((hi T).sub' (hi 0)).const_mul σ), integral_const_mul,
    integral_sub (hi T) (hi 0), hW.integral_eval, hW.integral_eval]
  simp

/-- The forward rate seen today is the initial curve. -/
theorem forward_today (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (σ : ℝ) (hf₀ : Continuous f₀) (T : ℝ≥0)
    (ω : Ω) : (hoLee hB hBc H σ f₀ hf₀).fwd 0 T ω = f₀ T := by
  change hoLeeFwd σ f₀ B 0 T ω = f₀ T
  simp [hoLeeFwd]

/-- **Thirty years at `σ = 1%`**: the expected short rate is `4.5` percentage points above the
forward rate. -/
theorem thirty_years (hB : IsMeasurablePathPreBrownian B μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (H : ℝ≥0) (hf₀ : Continuous f₀) (ω₀ : Ω) :
    ∫ ω, (hoLee hB hBc H 0.01 f₀ hf₀).shortRate 30 ω ∂μ
      - (hoLee hB hBc H 0.01 f₀ hf₀).fwd 0 30 ω₀ = 0.045 := by
  rw [integral_shortRate, forward_today, NNReal.coe_ofNat]
  ring

end MathFinLib.Examples.ExpectedRateAboveForward
