/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
public import MathFinLibExamples.Applications.Attainability

/-!
# Funding withdrawals and a bequest in a three-state market

The stock costs one at date zero and ends at zero, one or two. The interest rate is
zero and the investor trades the stock and cash. The plan consumes one immediately,
then consumes the payoff of a strike-one call at date one. It leaves a bequest of
at least one at date one.

The budget theorem uses the open interval of equivalent-martingale-measure call
prices in the illustrative market of `Examples.Attainability`.

## Main definitions

* `withdrawal` records the two dated payments.

## Main results

* `withdrawal_and_bequest_financeable_iff` gives five halves as the least capital
  that supports both withdrawals and the bequest. The plan is financeable at this
  capital, and every equivalent martingale measure values it strictly below that amount.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], chapter 5.

## Tags

consumption, bequest, three-state market, dynamic budget, MSC 91G10, MSC 91G20
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFinLib.Examples.ConsumptionBudget

open DCF

local notation "𝓕" => Filtration.twoStep (Fin 3)

/-- One unit today and the strike-one call payoff at the end of the trading period. -/
noncomputable def withdrawal (t : ℕ) (ω : Fin 3) : ℝ :=
  if t = 0 then 1 else Attainability.callPayoff ω

private theorem total_liability (ω : Fin 3) :
    discountedPayments (fun _ ↦ 0) withdrawal 1 ω + 1 = 2 + Attainability.callPayoff ω := by
  have hd (n : ℕ) : discountDenom (fun _ ↦ 0) 0 n = 1 := by
    rw [discountDenom_zero_eq_pow (fun _ _ ↦ rfl)]
    norm_num
  calc
    _ = 1 + Attainability.callPayoff ω + 1 := by
      norm_num [discountedPayments, Finset.sum_range_succ, withdrawal, hd]
    _ = _ := by ring

/-- Five halves is necessary and sufficient to consume the two withdrawals without
negative wealth and leave a bequest of at least one. -/
theorem withdrawal_and_bequest_financeable_iff {P : Measure (Fin 3)} [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) (x : ℝ) :
    (∃ φ : ℕ → Fin 3 → ℝ, (∀ t < 1, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
      (∀ n ≤ 1, 0 ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ Attainability.stock n ω -
        discountedPayments (fun _ ↦ 0) withdrawal n ω) ∧
      (fun _ ↦ (1 : ℝ)) ≤ᵐ[P] fun ω ↦ x + martingaleTransform φ Attainability.stock 1 ω -
        discountedPayments (fun _ ↦ 0) withdrawal 1 ω) ↔ 5 / 2 ≤ x := by
  have hrange := Attainability.threeState_call_priceRange hP
  have hw : (1 / 4 : ℝ) ∈ emmPriceRange 𝓕 P Attainability.stock 1 Attainability.callPayoff := by
    rw [hrange]
    norm_num
  obtain ⟨Q₀, hQ₀, -⟩ := hw
  change IsEMM 𝓕 P Attainability.stock 1 Q₀ at hQ₀
  have hc (i : ℕ) : Measurable[𝓕 i] (withdrawal i) := by
    by_cases hi : i = 0
    · subst i
      change Measurable[𝓕 0] (fun _ : Fin 3 ↦ (1 : ℝ))
      exact measurable_const
    · rw [Filtration.twoStep_of_ne_zero hi]
      exact measurable_of_finite _
  have hc₀ : ∀ᵐ ω ∂P, ∀ i ≤ (1 : ℕ), 0 ≤ withdrawal i ω :=
    ae_of_all P fun ω i _ ↦ by
      by_cases hi : i = 0 <;> simp [withdrawal, hi, Attainability.callPayoff]
  have hprice (Q : Measure (Fin 3)) (hQ : IsEMM 𝓕 P Attainability.stock 1 Q) :
      (∫ ω, (discountedPayments (fun _ ↦ 0) withdrawal 1 + (fun _ : Fin 3 ↦ (1 : ℝ))) ω ∂Q) =
        2 + ∫ ω, Attainability.callPayoff ω ∂Q := by
    have := hQ.isProb
    change (∫ ω, discountedPayments (fun _ ↦ 0) withdrawal 1 ω + 1 ∂Q) = _
    rw [integral_congr_ae (ae_of_all Q total_liability),
      integral_add (integrable_const _) Integrable.of_finite]
    simp
  refine (exists_solvent_consumption_iff_forall_integral_le (x := x)
    (fun _ hj ↦ hQ₀.adapted hj) hQ₀.noArbitrage (fun _ _ ↦ by norm_num)
    (fun i _ ↦ hc i) hc₀ measurable_const
    (ae_of_all _ fun _ ↦ zero_le_one)).trans ?_
  constructor
  · intro h
    have hne : (emmPriceRange 𝓕 P Attainability.stock 1 Attainability.callPayoff).Nonempty :=
      ⟨_, ⟨Q₀, hQ₀, rfl⟩⟩
    have hsup : sSup (emmPriceRange 𝓕 P Attainability.stock 1 Attainability.callPayoff)
        ≤ x - 2 := by
      refine csSup_le hne ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have := hQ.isProb
      have hle := h Q hQ Integrable.of_finite
      rw [hprice Q hQ] at hle
      linarith
    rw [(Attainability.threeState_call_checked hP).2.2.2] at hsup
    linarith
  · intro hx Q hQ _
    rw [hprice Q hQ]
    have hp : (∫ ω, Attainability.callPayoff ω ∂Q) ∈
        emmPriceRange 𝓕 P Attainability.stock 1 Attainability.callPayoff := ⟨Q, hQ, rfl⟩
    rw [hrange] at hp
    linarith [hp.2]

end MathFinLib.Examples.ConsumptionBudget
