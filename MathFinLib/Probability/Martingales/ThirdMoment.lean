/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.DiscreteItoPolynomial
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# Third moments of a martingale increment

In the cubing identity for a price martingale, the predictable factor times the increment has
mean zero. The second-order term need not vanish: the current price can be related to the
conditional variance of the next increment. Third moments of increments alone therefore do not
in general determine the change in the third moment of the price.

## Main results

* `integral_cube_sub_cube_of_martingale`: the one-step moment identity for a martingale bounded
  at the current date, with the second- and third-order terms integrable.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch. 7

## Tags

martingale, third moment, discrete Itô formula, MSC 60G42, MSC 60H05
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib

/-- The first-order term in the discrete cubing identity has zero expectation for a martingale
with bounded current value. This leaves the level times the squared increment and the cubed
increment. -/
theorem integral_cube_sub_cube_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {F : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Martingale X F P) {k : ℕ} {K : ℝ} (hK : ∀ ω, |X k ω| ≤ K)
    (hVar : Integrable (fun ω ↦ X k ω * (X (k + 1) ω - X k ω) ^ 2) P)
    (hCube : Integrable (fun ω ↦ (X (k + 1) ω - X k ω) ^ 3) P) :
    (∫ ω, X (k + 1) ω ^ 3 - X k ω ^ 3 ∂P) =
      3 * (∫ ω, X k ω * (X (k + 1) ω - X k ω) ^ 2 ∂P) +
        ∫ ω, (X (k + 1) ω - X k ω) ^ 3 ∂P := by
  have hbound (ω : Ω) : |X k ω ^ 2| ≤ K ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK ω) _
  obtain ⟨hlinear, hmean⟩ := integral_mul_sub_condExp_eq_zero (F.le k)
    ((hX.1 k).pow 2) hbound (hX.integrable (k + 1))
    (hX.condExp_ae_eq (Nat.le_succ k)).symm
  have hstep (ω : Ω) : X (k + 1) ω ^ 3 - X k ω ^ 3 =
      3 * (X k ω ^ 2 * (X (k + 1) ω - X k ω)) +
      3 * (X k ω * (X (k + 1) ω - X k ω) ^ 2) +
      (X (k + 1) ω - X k ω) ^ 3 := by
    simpa only [Finset.sum_range_one, Nat.add_zero] using
      discrete_cubing_identity 1 (fun j ↦ X (k + j) ω)
  have hsum₁ := integral_add (hlinear.const_mul 3) (hVar.const_mul 3)
  have hsum₂ := integral_add ((hlinear.const_mul 3).add (hVar.const_mul 3)) hCube
  simp only [Pi.add_apply, Pi.pow_apply] at hsum₁ hsum₂ hmean
  simp_rw [hstep]
  rw [hsum₂, hsum₁, integral_const_mul, integral_const_mul, hmean, mul_zero, zero_add]

end MathFinLib
