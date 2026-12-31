/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.FractionalResolventMeasure
public import MathFinLib.Probability.Brownian.Ito.StochasticFubiniIto
import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto

/-!
# Fixed-time recovery of a fractional Itô convolution

The first-kind fractional resolvent undoes the Volterra weighting of the Itô integrands.
The absolute integral in each time column is exactly the absolute value of the original
loading. Thus Fubini's joint integrability follows from the loading's square integrability
on the finite predictable trim. Bochner integrability of the family of weighted integrands
is still required; the equation here is in `L²` at a fixed time, not a process identity.

## Main results

* `integral_ito_fractionalKernel_resolvent`: the outer resolvent integral of the weighted
  Itô integrals equals the unweighted Itô integral.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Lemma 2.6.

## Tags

Volterra equation, fractional kernel, Itô integral, stochastic Fubini, MSC 60H05
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

private theorem integral_fractionalKernel_resolventMeasure_on_horizon {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) {s t : ℝ≥0} (hst : s < t) :
    IntegrableOn (fun u ↦ fractionalKernel α (t - u - s)) (Ioc 0 t)
      (fractionalResolventMeasure α) ∧
      (∫ u in Ioc 0 t, fractionalKernel α (t - u - s) ∂fractionalResolventMeasure α) = 1 := by
  let L := fractionalResolventMeasure α
  let ν := L.restrict (Ioc 0 t)
  let A := Ioc 0 (t - s)
  let k (u : ℝ≥0) := fractionalKernel α (t - s - u)
  have hz : fractionalKernel α 0 = 0 := by
    rw [fractionalKernel, NNReal.coe_zero, Real.zero_rpow (sub_ne_zero.mpr hα₁.ne), zero_div]
  have hA : MeasurableSet A := measurableSet_Ioc
  have hsub : ν.restrict A = L.restrict A :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right tsub_le_self)
  have he : (fun u ↦ fractionalKernel α (t - u - s)) =ᵐ[ν] A.indicator k := by
    filter_upwards [ae_restrict_mem (μ := L) (s := Ioc 0 t) measurableSet_Ioc] with u hu
    rw [tsub_right_comm]
    by_cases h : u ∈ A
    · rw [indicator_of_mem h]
    · have hle : t - s ≤ u := le_of_not_ge fun hlt ↦ h ⟨hu.1, hlt⟩
      rw [tsub_eq_zero_of_le hle, hz, indicator_of_notMem h]
  obtain ⟨hi, hk⟩ := integral_fractionalKernel_resolventMeasure hα hα₁ (tsub_pos_of_lt hst)
  have hi' : IntegrableOn k A ν := by
    rw [IntegrableOn, hsub]
    exact hi
  refine ⟨(hi'.integrable_indicator hA).congr he.symm, ?_⟩
  change (∫ u, fractionalKernel α (t - u - s) ∂ν) = 1
  rw [integral_congr_ae he, integral_indicator hA, hsub]
  exact hk

/-- Under the indicated Bochner integrability of the family, applying the resolvent at time
`T` to the Itô convolutions removes the fractional kernel. The representatives are zero on
future times by the zero value of the fractional kernel at truncated lag zero. -/
theorem integral_ito_fractionalKernel_resolvent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (T : ℝ≥0)
    (φ : ℝ≥0 → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) (g : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ))
    (hφ : IntegrableOn φ (Ioc 0 T) (fractionalResolventMeasure α))
    (hrep : ∀ᵐ u ∂(fractionalResolventMeasure α).restrict (Ioc 0 T),
      ⇑(φ u) =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦ fractionalKernel α (T - u - z.1) * g z) :
    (∫ u in Ioc 0 T, ItoIntegralCovariation.itoIsometry hB T (φ u) ∂fractionalResolventMeasure α) =
      ItoIntegralCovariation.itoIsometry hB T g := by
  let m := trimMeasureT (μ := μ) T ℱ
  let ν := (fractionalResolventMeasure α).restrict (Ioc 0 T)
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ T)⟩
  letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let ψ (u : ℝ≥0) (z : ℝ≥0 × Ω) := fractionalKernel α (T - u - z.1) * g z
  have hm : Measurable (Function.uncurry ψ) :=
    ((measurable_fractionalKernel _).comp ((measurable_const.sub measurable_fst).sub
      ((WienerIntegralIto.measurable_fst_predictable ℱ).comp measurable_snd))).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have ht : ∀ᵐ z ∂m, z.1 < T := by
    have hmp := WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) T ℱ
    have hmap : ∀ᵐ s ∂Measure.map Prod.fst m, s < T := by
      rw [hmp.map_eq]
      exact ae_lt_timeMeasureT T
    exact ae_of_ae_map hmp.measurable.aemeasurable hmap
  have hcol : ∀ᵐ z ∂m, Integrable (fun u ↦ ψ u z) ν ∧
      (∫ u, ψ u z ∂ν) = g z ∧ (∫ u, ‖ψ u z‖ ∂ν) = ‖g z‖ := by
    filter_upwards [ht] with z hz
    obtain ⟨hi, he⟩ := integral_fractionalKernel_resolventMeasure_on_horizon hα hα₁ hz
    change (∫ u, fractionalKernel α (T - u - z.1) ∂ν) = 1 at he
    refine ⟨hi.mul_const _, ?_, ?_⟩
    · simp only [ψ, integral_mul_const, he, one_mul]
    · simp only [ψ, norm_mul, Real.norm_of_nonneg (fractionalKernel_nonneg hα _),
        integral_mul_const, he, one_mul]
  have hj : StochasticFubini.JointIntegrable ψ ν m :=
    (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨hcol.mono fun _ h ↦ h.1, ((Lp.memLp g).integrable one_le_two).norm.congr
        (hcol.mono fun _ h ↦ h.2.2.symm)⟩
  exact StochasticFubini.stochFubini_ito hB T φ hφ ψ hj hrep g
    (hcol.mono fun _ h ↦ h.2.1.symm)

end MathFinLib.FilteredIto
