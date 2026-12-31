/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# A flat credit curve from three properties of the default arrivals

An analyst models default as the first event of a counting process and assumes no formula for it.
The events in disjoint periods are independent, the law of the number of events in a period depends
only on its length, and two events do not arrive at once. How does the fair spread of a credit
default swap depend on the maturity?

It does not. The three properties make the process a Poisson process of some rate `lam`
(`exists_isPoissonProcess_of_indepIncrements`), so the survival probability is `exp (-lam t)`. With
a constant discount rate and a constant recovery `R`, the swap is fair at every maturity exactly for
the spread `lam (1 - R)`. So a credit curve that is not flat contradicts one of the assumptions.

**Inputs.** The three properties, a default time that is the first event, a constant discount rate
and a constant recovery. The probability is the pricing one.

**Limits.** The premium is paid continuously until the default. The rate `lam` exists and is not
computed. It is positive because the default time is a real number, so default comes at some time.

## Main results

* `exists_flat_spread`: one rate gives the survival probabilities and the fair spread at every
  maturity.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Theorem 2.5
* [D. Lando, *Credit Risk Modeling: Theory and Applications*][Lando2004], for the premium of a
  credit default swap

## Tags

credit default swap, credit curve, default intensity, Poisson process, independent increments,
MSC 60G55, MSC 91G40, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib Filter Topology Set Asymptotics
open scoped NNReal

namespace MathFinLib.Examples.DefaultArrivals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Let default be the first event of a counting process with stationary independent increments and
`P(N_h ≥ 2) = o(h)`. Then there is one rate `lam > 0` with survival probability `exp (-lam t)` for
every `t`, and at every maturity `T > 0` the premium leg equals the protection leg exactly for the
spread `lam (1 - R)`. -/
theorem exists_flat_spread {N : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (N t)) (h0 : ∀ ω, N 0 ω = 0)
    (hmono : ∀ ω, Monotone fun t ↦ N t ω)
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t) (hind : HasIndepIncrements N μ)
    (hstat : ∀ s h, μ.map (fun ω ↦ N (s + h) ω - N s ω) = μ.map (N h))
    (htwo : (fun h ↦ μ.real {ω | 2 ≤ N h ω}) =o[𝓝[>] 0] fun h : ℝ≥0 ↦ (h : ℝ))
    {τ : Ω → ℝ} (hτ : ∀ t : ℝ≥0, ∀ᵐ ω ∂μ, (t : ℝ) < τ ω ↔ N t ω = 0) :
    ∃ lam : ℝ≥0, 0 < lam ∧
      (∀ t : ℝ≥0, μ {ω | (t : ℝ) < τ ω} = ENNReal.ofReal (Real.exp (-(lam * t)))) ∧
      ∀ r R T c : ℝ, 0 < T →
        (c * Cox.riskyAnnuity r lam T = (1 - R) * ∫ s in (0 : ℝ)..T,
            Real.exp (-(r * s)) * (lam * Real.exp (-(lam * s))) ↔
          c = cdsFairSpread lam R) := by
  obtain ⟨lam, hN⟩ := exists_isPoissonProcess_of_indepIncrements hm h0 hmono hrc hind hstat htwo
  have hsurv (t : ℝ≥0) := Cox.defaultSurvival_const hN (hτ t)
  refine ⟨lam, pos_iff_ne_zero.2 fun hlam ↦ ?_, hsurv, fun r R T c hT ↦ ?_⟩
  · have := hN.isProbabilityMeasure
    have h1 (n : ℕ) : ∀ᵐ ω ∂μ, (n : ℝ) < τ ω := by
      have hzero : μ {ω | N n ω = 0} = 1 := by simpa [hlam] using hN.measure_count_eq_zero n
      have hae : ∀ᵐ ω ∂μ, N n ω = 0 :=
        (prob_compl_eq_zero_iff (hm n (measurableSet_singleton 0))).2 hzero
      filter_upwards [hτ n, hae] with ω h h0
      exact_mod_cast h.2 h0
    obtain ⟨ω, hω⟩ := (ae_all_iff.2 h1).exists
    obtain ⟨n, hn⟩ := exists_nat_gt (τ ω)
    exact (hω n).not_gt hn
  rw [Cox.protectionLeg_const]
  exact Cox.cdsLegs_balance_const r lam R T c hT

end MathFinLib.Examples.DefaultArrivals
