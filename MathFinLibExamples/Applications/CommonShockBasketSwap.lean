/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib
import MathFinLib.Models.Credit.FirstToDefaultCDS

/-!
# A one-payment first-to-default basket swap

The two idiosyncratic shocks and the shared shock are independent unit-rate exponential clocks.
Each name has individual hazard two. The basket has hazard three, since one shared event can
trigger both defaults. Cash is undiscounted, recovery is zero and the only payment date is one.

## Main results

* `fairRate` computes the unique spread that makes the protection buyer's contract worth zero.

## References

* [A. W. Marshall and I. Olkin, *A multivariate exponential distribution*][MarshallOlkin1967].
* [D. Lando, *Credit Risk Modeling*][Lando2004], chapter 5.

## Tags

basket default swap, common shock, par spread, MSC 91G40, JEL G33
-/

@[expose] public section

namespace MathFinLib.Examples.CommonShockBasketSwap

open MeasureTheory ProbabilityTheory Contracts
open scoped NNReal

/-- The product law of the three shock clocks. -/
noncomputable def law : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 ↦ expMeasure 1)

instance : IsProbabilityMeasure law := by
  have : ∀ _ : Fin 3, IsProbabilityMeasure (expMeasure 1) := fun _ ↦
    isProbabilityMeasure_expMeasure one_pos
  unfold law
  infer_instance

/-- The dates zero and one are used by the one-payment buyer's contract. -/
def dates (n : ℕ) : ℝ≥0 := n

/-- The one-period, zero-recovery buyer's contract has par spread `exp 3 - 1`. -/
theorem fairRate (s : ℝ) :
    (cdsBuyer dates s 0 1).value law (fun _ _ ↦ 1)
        (defaultIndicator (fun ω : Fin 3 → ℝ ↦ min (min (ω 0) (ω 2)) (min (ω 1) (ω 2))))
        = 0 ↔ s = Real.exp 3 - 1 := by
  have hprob : ∀ _ : Fin 3, IsProbabilityMeasure (expMeasure 1) := fun _ ↦
    isProbabilityMeasure_expMeasure one_pos
  have hclock (i : Fin 3) : HasLaw (fun ω : Fin 3 → ℝ ↦ ω i) (expMeasure 1) law :=
    (@measurePreserving_eval _ _ _ _ (fun _ : Fin 3 ↦ expMeasure 1) hprob i).hasLaw
  have hind : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) law :=
    @iIndepFun_pi _ _ _ _ (fun _ : Fin 3 ↦ expMeasure 1) hprob _ _
      (fun _ : Fin 3 ↦ id) (fun _ ↦ aemeasurable_id)
  rw [value_cdsBuyer_marshallOlkin_eq_zero_iff (rate := fun _ ↦ 1)
    (fun i ↦ measurable_pi_apply i) (fun _ ↦ one_pos) hclock hind _ _ _ _ _
    Nat.zero_lt_one (fun _ _ ↦ one_pos) (fun i _ ↦ by
      simpa only [dates, Nat.cast_lt] using Nat.lt_succ_self i)]
  congr 1
  norm_num [cdsParSpreadGrid, cdsLossesGrid, cdsAnnuityGrid, dates,
    survivalFromIntensity_const_exp, Finset.sum_range_one]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]

end MathFinLib.Examples.CommonShockBasketSwap
