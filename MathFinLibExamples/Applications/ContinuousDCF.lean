/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib

/-!
# A finite firm whose tax shield rate equals its payout yield

Suppose a valuation at t is available in the form delivered by
`gbmValue_wacc_from_gains` for any continuous version of the physical means.
How much of the value comes from interim payments if τ r l = d?
The terminal payment contributes the current unlevered value. The interim
payments add d times that value per year remaining. For instance, a yield
of 4% over five years adds 20% of the current unlevered value.

The rates and horizon are illustrative. The example takes the valuation
identity as input. It does not construct an equivalent gains measure.
-/

@[expose] public section

namespace MathFinLib.Examples.ContinuousDCF

open MeasureTheory ProbabilityTheory MathFinLib.DCF.ContinuousTCF
open MathFinLib.DCF.ContinuousTCF renaming gbmValue → unleveredValue
open scoped NNReal

/-- If the payout yield equals the interest tax saving per unit of levered value,
the finite-horizon WACC formula gives a multiple linear in the remaining lifetime. -/
theorem value_of_equal_rates {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X F P] (V₀ μ σ d r τ l : ℝ) (L : Ω → ℝ)
    {t T : ℝ≥0} (_ht : t ≤ T) (hrate : τ * r * l = d)
    (hval : ∀ p : ℝ → Ω → ℝ,
      (∀ s ∈ Set.Icc (t : ℝ) (T : ℝ), p s =ᵐ[P] P[unleveredValue V₀ μ σ X s.toNNReal | F t]) →
      (∀ᵐ ω ∂Q, Continuous (fun s => p s ω)) →
      ∀ᵐ ω ∂Q, L ω =
        (∫ s in (t : ℝ)..(T : ℝ),
          Real.exp (-((μ + d) - τ * r * l) * (s - (t : ℝ))) * (d * p s ω)) +
        Real.exp (-((μ + d) - τ * r * l) * ((T : ℝ) - (t : ℝ))) * p T ω) :
    ∀ᵐ ω ∂Q, L ω = (1 + d * ((T : ℝ) - (t : ℝ))) * unleveredValue V₀ μ σ X t ω := by
  let p := fun (s : ℝ) (ω : Ω) =>
    Real.exp (μ * (s - (t : ℝ))) * unleveredValue V₀ μ σ X t ω
  have hp (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      p s =ᵐ[P] P[unleveredValue V₀ μ σ X s.toNNReal | F t] := by
    have hs0 := t.coe_nonneg.trans hs.1
    have hts : t ≤ s.toNNReal := by
      change (t : ℝ) ≤ (s.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hs0]
      exact hs.1
    have h := gbmValue_condExp (P := P) (𝓕 := F) (X := X) V₀ μ σ hts
    rw [Real.coe_toNNReal _ hs0] at h
    exact h.symm
  have hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) := by
    apply Filter.Eventually.of_forall
    intro ω
    unfold p
    fun_prop
  filter_upwards [hval p hp hc] with ω h
  have hdisc (s : ℝ) :
      Real.exp (-μ * (s - (t : ℝ))) * p s ω = unleveredValue V₀ μ σ X t ω := by
    unfold p
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h, hrate, add_sub_cancel_right, hdisc]
  have hflow (s : ℝ) :
      Real.exp (-μ * (s - (t : ℝ))) * (d * p s ω) = d * unleveredValue V₀ μ σ X t ω := by
    rw [mul_left_comm, hdisc]
  simp_rw [hflow]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- At four percent over five years the value multiple is 1.2. -/
theorem five_year_multiple : multiple (fun _ => 0.04) (fun _ => 0.04) 5 0 = 1.2 := by
  rw [multiple_formula continuous_const continuous_const, sub_self]
  have hu (s : ℝ) : uplift 0 0 s = 1 := by
    have hz : -(fun _ : ℝ => (0 : ℝ)) = 0 := by
      funext u
      simp
    simpa only [hz, neg_zero, zero_mul, Real.exp_zero] using uplift_neg_const 0 0 s
  simp_rw [hu]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

end MathFinLib.Examples.ContinuousDCF
