/-
Copyright (c) 2026 Félix Alfonso Camacho Moya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Félix Alfonso Camacho Moya
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.NovikovDensityMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHalfLine

/-!
# A continuous version of the Novikov density

The Itô integral has a continuous martingale version on the null augmentation. On a
single full-measure set the accumulated energy is continuous up to T. Setting the
energy to zero on the exceptional set preserves adaptedness on the same augmentation.
Exponentiation gives positive paths, and freezing at T extends the martingale to all times.

## Main results

* `exists_continuous_novikovDensity` identifies the version with the explicit exponential
  almost surely at each fixed time, including the terminal tilt.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.7 (Novikov condition)

## Tags

Novikov condition, continuous martingale, stochastic exponential, MSC 60H05, 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoIntegralL2 FilteredIto
open ItoLocalMartingale (nullsAlg nullAugmentation condExp_sup_nulls exists_nullsAlg_of_ae
  continuous_indicator_min)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 m}

/-- For a continuous driver and a predictable drift with almost surely finite energy
and Novikov's exponential bound at T, the density has a strictly positive continuous
martingale version on the null augmentation. It starts at one and is constant after T.
The comparison with the original Itô representatives is for each deterministic time. -/
theorem exists_continuous_novikovDensity (hB : IsFilteredPreBrownian B ℱ P)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyPredictable ℱ θ)
    (hslice : ∀ᵐ ω ∂P, Integrable (fun u ↦ θ u ω ^ 2) (timeMeasureT T))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ u in Set.Ioc (0 : ℝ≥0) T, θ u ω ^ 2 ∂timeMeasure)) ∂P ≠ ⊤) :
    let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
    ∃ Z : ℝ≥0 → Ω → ℝ, Martingale Z (nullAugmentation ℱ P) P ∧
      (∀ ω, Continuous (Z · ω)) ∧ (∀ t ω, 0 < Z t ω) ∧ (∀ ω, Z 0 ω = 1) ∧
      (∀ t, T ≤ t → Z t = Z T) ∧
      ∀ t ≤ T, Z t =ᵐ[P] contDoleansExp (⇑(itoProcessCLM hB T t φ)) θ t := by
  let φ := (memLp_trim_of_novikov T hθ hslice hNov).toLp (Function.uncurry θ)
  let D := fun t ↦ contDoleansExp (⇑(itoProcessCLM hB T t φ)) θ t
  obtain ⟨I, hI, hIc, hI0, hIm⟩ := exists_continuous_martingale_itoProcessCLM hB hBc T φ
  obtain ⟨G, hG, hGc, hgood⟩ := exists_nullsAlg_of_ae hslice
  let E := AdaptedDrift.driftPath (fun v ω ↦ θ v ω ^ 2)
  let R := fun t ω ↦ Real.exp (-I t ω - 2⁻¹ * G.indicator (E t) ω)
  have heq (t : ℝ≥0) : R t =ᵐ[P] D t := by
    have hg : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.mpr hGc
    filter_upwards [hg, hI t] with ω hω hi
    simp only [R, D, Set.indicator_of_mem hω, hi, contDoleansExp, E, AdaptedDrift.driftPath]
  have had (t : ℝ≥0) : StronglyMeasurable[nullAugmentation ℱ P t] (R t) := by
    have hsq : IsStronglyPredictable ℱ (fun v ω ↦ θ v ω ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable hθ
    have he : StronglyMeasurable[nullAugmentation ℱ P t] (E t) :=
      (AdaptedDrift.stronglyAdapted_driftPath_of_isStronglyPredictable hsq t).mono le_sup_left
    have hg : MeasurableSet[nullAugmentation ℱ P t] G :=
      (le_sup_right : nullsAlg m P ≤ ℱ t ⊔ nullsAlg m P) _ hG
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hIm.stronglyMeasurable t).neg.sub ((he.indicator hg).const_mul (2⁻¹ : ℝ)))
  have hint (t : ℝ≥0) (ht : t ≤ T) : Integrable (R t) P :=
    integrable_condExp.congr
      ((novikovDensity_condExp_ae_eq hB T hθ hslice hNov le_rfl ht).trans (heq t).symm)
  refine ⟨fun t ↦ R (min t T), martingale_min_iff.mpr ⟨fun t _ ↦ had t, hint, ?_⟩,
    ?_, fun _ _ ↦ Real.exp_pos _, ?_, ?_, ?_⟩
  · intro s t hst ht
    exact (heq s).trans ((novikovDensity_condExp_ae_eq hB T hθ hslice hNov hst ht).symm.trans
      ((condExp_congr_ae (m := ℱ s) (heq t).symm).trans
        (condExp_sup_nulls (ℱ.le s) (hint t ht)).symm))
  · intro ω
    have hc : ∀ ω ∈ G, ContinuousOn (fun t ↦ E t ω) (Set.Icc 0 T) :=
      fun ω hw ↦ AdaptedDrift.continuousOn_setIntegral_Ioc (hgood ω hw)
    exact Real.continuous_exp.comp
      (((hIc ω).comp (continuous_id.min continuous_const)).neg.sub
        ((continuous_indicator_min hc ω).const_mul (2⁻¹ : ℝ)))
  · intro ω
    simp [R, hI0, E, AdaptedDrift.driftPath, Set.indicator]
  · intro t ht
    simp only [min_eq_right ht, min_self]
  · intro t ht
    simpa only [min_eq_left ht] using heq t

end MathFinLib
