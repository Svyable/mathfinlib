/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib

/-!
# Using the library: two loans of one rating grade

A bank has two loans of the same size in one rating grade. Their true default probabilities are 1%
and 3%, and the bank gives both the average of the grade, 2%. The defaults follow the one-factor
Gaussian threshold model with the same asset correlation `ρ ∈ [0, 1)` for both loans. Does the
average overstate or understate the chance of a default?

Both, and which one depends on the event, at every correlation:

1. the chance that both loans default is at most the chance with the averages
   (`measureReal_both_le_average`);
2. the chance that at least one of them defaults is at least the chance with the averages
   (`measureReal_any_average_le`).

So a first-loss position, which pays at the first default, is priced too low with grade averages,
and a position that loses only when both default is priced too high. `sample_checked` states both
for 1% and 3%.

## What the library supplies

* `MathFinLib.integral_comp_oneFactorLoss_le_gradeMean`: grade averages do not lower the mean of a
  convex function of the portfolio loss. The excess of the loss over one loan is convex, and it is
  one when both loans default and zero otherwise.
* `MathFinLib.oneFactor_measureReal_default`: each loan defaults with its own probability, so the
  two events together have the same total probability in both portfolios.

## What it does not

The two loans have the same size and the same asset correlation. No numerical value of a joint
default probability is proved. Recoveries are not modelled.

## Source

The probabilities 1%, 3% and 2% are illustrative.
-/

@[expose] public section

namespace MathFinLib.Examples.TwoLoansOneGrade

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Ω → ℝ} {ε : Fin 2 → Ω → ℝ}
  {ρ : ℝ} {π : Fin 2 → ℝ}

/-- Loan `i` with default probability `π i` defaults: `√ρ F + √(1 − ρ) εᵢ ≤ Φ⁻¹(πᵢ)`. -/
def Default (ρ : ℝ) (π : Fin 2 → ℝ) (F : Ω → ℝ) (ε : Fin 2 → Ω → ℝ) (i : Fin 2) : Set Ω :=
  {ω | √ρ * F ω + √(1 - ρ) * ε i ω ≤ PhiInv (π i)}

private lemma posPart_two_indicators (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then (1 : ℝ) else 0) + (if B then 1 else 0) - 1)⁺ = if A ∧ B then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

private lemma nullMeasurableSet_default (hF : AEMeasurable F P) (hε : ∀ i, AEMeasurable (ε i) P)
    (i : Fin 2) : NullMeasurableSet (Default ρ π F ε i) P :=
  nullMeasurableSet_le ((hF.const_mul _).add ((hε i).const_mul _)) aemeasurable_const

/-- The chance that both loans default is the mean excess of the number of defaults over one. -/
private lemma measureReal_both_eq (hF : AEMeasurable F P) (hε : ∀ i, AEMeasurable (ε i) P) :
    P.real (Default ρ π F ε 0 ∩ Default ρ π F ε 1) =
      ∫ ω, (oneFactorLoss 1 (fun _ ↦ ρ) π F ε ω - 1)⁺ ∂P := by
  have h : (fun ω ↦ (oneFactorLoss 1 (fun _ ↦ ρ) π F ε ω - 1)⁺) =
      (Default ρ π F ε 0 ∩ Default ρ π F ε 1).indicator 1 := by
    ext ω
    simp only [oneFactorLoss, Fin.sum_univ_two, Pi.one_apply, posPart_two_indicators, indicator,
      mem_inter_iff, Default, mem_ofPred_eq]
  rw [h, integral_indicator₀ ((nullMeasurableSet_default hF hε 0).inter
    (nullMeasurableSet_default hF hε 1))]
  simp

/-- **Grade averages overstate the chance that both loans default**, or leave it unchanged. -/
theorem measureReal_both_le_average [IsProbabilityMeasure P] (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ : ρ ∈ Ico 0 1) :
    P.real (Default ρ π F ε 0 ∩ Default ρ π F ε 1) ≤
      P.real (Default ρ (fun _ ↦ (π 0 + π 1) / 2) F ε 0 ∩
        Default ρ (fun _ ↦ (π 0 + π 1) / 2) F ε 1) := by
  have hmean : gradeMean (fun _ ↦ ()) π = fun _ ↦ (π 0 + π 1) / 2 := by
    funext i
    simp [gradeMean, Fin.sum_univ_two]
  have hconv : ConvexOn ℝ univ fun x : ℝ ↦ (x - 1)⁺ :=
    ((convexOn_id convex_univ).sub (concaveOn_const 1 convex_univ)).sup
      (convexOn_const 0 convex_univ)
  rw [measureReal_both_eq hF.aemeasurable fun i ↦ (hε i).aemeasurable,
    measureReal_both_eq hF.aemeasurable fun i ↦ (hε i).aemeasurable, ← hmean]
  exact integral_comp_oneFactorLoss_le_gradeMean hF hε hεind hFε hπ (fun _ ↦ hρ.1)
    (fun _ ↦ hρ.2) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hconv

/-- **Grade averages understate the chance that at least one loan defaults**, or leave it
unchanged. -/
theorem measureReal_any_average_le [IsProbabilityMeasure P] (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hπ : ∀ i, π i ∈ Ioo 0 1) (hρ : ρ ∈ Ico 0 1) :
    P.real (Default ρ (fun _ ↦ (π 0 + π 1) / 2) F ε 0 ∪
        Default ρ (fun _ ↦ (π 0 + π 1) / 2) F ε 1) ≤
      P.real (Default ρ π F ε 0 ∪ Default ρ π F ε 1) := by
  have hone {p : Fin 2 → ℝ} (hp : ∀ i, p i ∈ Ioo 0 1) (i : Fin 2) :
      P.real (Default ρ p F ε i) = p i :=
    oneFactor_measureReal_default hF (hε i) (hFε.comp measurable_id (measurable_pi_apply i))
      (hp i) hρ.1 hρ.2.le
  have havg (i : Fin 2) : (fun _ : Fin 2 ↦ (π 0 + π 1) / 2) i ∈ Ioo 0 1 :=
    ⟨by linarith [(hπ 0).1, (hπ 1).1], by linarith [(hπ 0).2, (hπ 1).2]⟩
  have hunion {p : Fin 2 → ℝ} (hp : ∀ i, p i ∈ Ioo 0 1) :
      P.real (Default ρ p F ε 0 ∪ Default ρ p F ε 1) +
        P.real (Default ρ p F ε 0 ∩ Default ρ p F ε 1) = p 0 + p 1 := by
    rw [measureReal_union_add_inter₀ (nullMeasurableSet_default hF.aemeasurable
      (fun i ↦ (hε i).aemeasurable) 1), hone hp, hone hp]
  have h1 := hunion hπ
  have h2 := hunion havg
  have h3 := measureReal_both_le_average hF hε hεind hFε hπ hρ
  linarith

/-- **The statement the build certifies**: loans with default probabilities 1% and 3% that are both
given 2%, at any asset correlation `ρ ∈ [0, 1)`. -/
theorem sample_checked [IsProbabilityMeasure P] (hF : HasLaw F (gaussianReal 0 1) P)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) (hεind : iIndepFun ε P)
    (hFε : F ⟂ᵢ[P] fun ω i ↦ ε i ω) (hρ : ρ ∈ Ico 0 1) :
    P.real (Default ρ ![1 / 100, 3 / 100] F ε 0 ∩ Default ρ ![1 / 100, 3 / 100] F ε 1) ≤
        P.real (Default ρ (fun _ ↦ 2 / 100) F ε 0 ∩ Default ρ (fun _ ↦ 2 / 100) F ε 1) ∧
      P.real (Default ρ (fun _ ↦ 2 / 100) F ε 0 ∪ Default ρ (fun _ ↦ 2 / 100) F ε 1) ≤
        P.real (Default ρ ![1 / 100, 3 / 100] F ε 0 ∪ Default ρ ![1 / 100, 3 / 100] F ε 1) := by
  have hπ (i : Fin 2) : ![(1 / 100 : ℝ), 3 / 100] i ∈ Ioo 0 1 := by
    fin_cases i <;> norm_num
  have h : (![(1 / 100 : ℝ), 3 / 100] 0 + ![(1 / 100 : ℝ), 3 / 100] 1) / 2 = 2 / 100 := by
    norm_num
  have h1 := measureReal_both_le_average hF hε hεind hFε hπ hρ
  have h2 := measureReal_any_average_le hF hε hεind hFε hπ hρ
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

end MathFinLib.Examples.TwoLoansOneGrade
