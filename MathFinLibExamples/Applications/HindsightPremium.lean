/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What it costs to buy at the lowest price

A floating-strike lookback call, bought at inception, pays `S_T - min_{t ≤ T} S_t`: its holder buys
at the lowest price of the period. An at-the-money call pays `max (S_T - S_0) 0`: its holder can buy
at today's price. Hindsight should cost more.

In the Black–Scholes market without dividends and with a rate `r ≠ 0`, under every pricing measure
up to the maturity, the lookback call is worth at least the at-the-money call
(`price_europeanCall_le_price_lookback`). Both prices are closed forms, and the comparison of the
two formulas is `lookbackFloatingCall_ge_bsCallFormula`. The physical drift does not enter.

The minimum is monitored continuously. Monitoring at discrete dates is not treated. The inequality
does not say how large the premium is. There are no trading costs, and the rate and the volatility
are constant.

## Main results

* `price_europeanCall_le_price_lookback`: the price of hindsight is not negative.

## References

* [M. B. Goldman, H. B. Sosin and M. A. Gatto, *Path dependent options: 'Buy at the low,
  sell at the high'*][GoldmanSosinGatto1979]
* [F. Black and M. Scholes, *The Pricing of Options and Corporate Liabilities*][BlackScholes1973]

## Tags

lookback option, hindsight, at-the-money call, path-dependent option, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.HindsightPremium

open MeasureTheory ProbabilityTheory
open MathFinLib MathFinLib.Contracts MathFinLib.Contracts.BlackScholes MathFinLib.Market
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ R : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ≥0 → Ω → ℝ}

/-- **Buying at the lowest price costs at least as much as buying at today's price**: under every
pricing measure up to `T`, the floating-strike lookback call started at the spot `S` is worth at
least the call struck at `S`. -/
theorem price_europeanCall_le_price_lookback (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {S a r σ : ℝ} {T : ℝ≥0} (hR : (market μ hWmeas S a r σ).IsPricingMeasure T R) (hS : 0 < S)
    (hr : r ≠ 0) (hσ : 0 < σ) (hT : 0 < T) :
    (market μ hWmeas S a r σ).price R (europeanCall S T)
      ≤ (market μ hWmeas S a r σ).price R (FloatingLookbackCall.mk T S) := by
  rw [price_europeanCall_of_isPricingMeasure (m := a) (r := r) hW hWmeas hWcont hS hS hσ
      (NNReal.coe_pos.2 hT) hR,
    price_floatingLookbackCall_of_isPricingMeasure hW hWmeas hWcont hR hr hS le_rfl hσ hT le_rfl]
  exact lookbackFloatingCall_ge_bsCallFormula hS hS hr hσ (NNReal.coe_pos.2 hT)

end MathFinLib.Examples.HindsightPremium
