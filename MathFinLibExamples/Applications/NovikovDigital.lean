/-
Copyright (c) 2026 Félix Alfonso Camacho Moya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Félix Alfonso Camacho Moya
-/
module

public import MathFinLib

/-!
# Valuing a binary payoff at its observation date

A contract pays one unit of numéraire at T on an event observed at s, and zero otherwise.
Under the terminal Novikov tilt the expected payoff is the integral of the terminal density
over the event. The same value can be computed with the density at s, even if the drift
changes after s. The inputs are a Brownian driver, a predictable drift and an event in the
driver's natural filtration. No replication or uniqueness of the pricing measure is assumed.
-/

@[expose] public section

namespace MathFinLib.Examples.NovikovDigital

open MeasureTheory ProbabilityTheory
open MathFinLib.ItoIntegralL2 MathFinLib.FilteredIto
open scoped NNReal ENNReal

/-- The terminal tilt assigns the same mass to an observed event as the earlier density. -/
theorem value_at_observation {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {s T : ℝ≥0} (hs : s ≤ T) {A : Set Ω} (hA : MeasurableSet[natFiltration hBm s] A)
    {θ : ℝ≥0 → Ω → ℝ} (hθ : IsStronglyPredictable (natFiltration hBm) θ)
    (hslice : ∀ᵐ ω ∂P, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤) :
    let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
    let I := itoProcessCLM (hB.isFilteredPreBrownian hBm) T
    (∫ ω in A, contDoleansExp (⇑(I T φ)) θ T ω ∂P) =
      ∫ ω in A, contDoleansExp (⇑(I s φ)) θ s ω ∂P := by
  let hF := hB.isFilteredPreBrownian hBm
  let hf := memLp_trim_of_novikov T hθ hslice hNov
  let φ := hf.toLp (Function.uncurry θ)
  have hi : Integrable (contDoleansExp (⇑(itoProcessCLM hF T T φ)) θ T) P := by
    rw [itoProcessCLM_terminal_eq hF T φ]
    have hm := integral_contDoleansExp_eq_one_of_novikov hF T hθ φ hf.coeFn_toLp hNov
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  exact (setIntegral_condExp ((natFiltration hBm).le s) hi hA).symm.trans
    (integral_congr_ae (ae_restrict_of_ae
      (novikovDensity_condExp_ae_eq hF T hθ hslice hNov hs le_rfl)))

end MathFinLib.Examples.NovikovDigital
