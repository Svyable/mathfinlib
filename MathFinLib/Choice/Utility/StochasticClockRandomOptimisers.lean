/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RandomUtilityConjugacy
public import MathFinLib.Choice.Utility.StochasticClockOptimisers
public import MathFinLib.Choice.Utility.StochasticClockLocalDeflators
public import MathFinLib.Choice.Utility.StochasticClockDeflatorInfimum

/-!
# Attained random utility for financed clock consumption

The clock's optional measure need not be a probability. The same utility proof works whenever
an exact financing criterion identifies the normalized feasible rates with a polar. The proofs
use that criterion to lift the optional version of the abstract optimiser to a financed rate.
When the original market has no assumed separating law, locally bounded gains and a continuous
reference deflator suffice on a finite horizon; the dual infimum is then also over bare local
martingale deflators. There is no asymptotic elasticity assumption.

## Main definitions

* `IsCadlagIncreasing.HasRandomClockUtilityOptimum`: attained and unique optional rates with
  the matching marginal utility and saturated capital budget.

## Main results

* `IsCadlagIncreasing.exists_optimalRandomRate`: attained random utility under separating laws.
* `IsCadlagIncreasing.randomUtilityDuality_of_localDeflators`: finite-horizon financed utility
  duality, the bare-deflator infimum, and primal and dual regularity without a separating law.

## References

* [O. Mostovyi, *Necessary and sufficient conditions in the problem of optimal investment with
  intermediate consumption*][Mostovyi2015IntermediateConsumption], Theorem 3.2.
* [H. N. Chau, A. Cosso, C. Fontana and O. Mostovyi, *Optimal investment with intermediate
  consumption under no unbounded profit with bounded risk*][ChauCossoFontanaMostovyi2017],
  Theorem 2.4. Here the budget converse is for locally bounded gains and a continuous reference.

## Tags

random utility, stochastic clock, optional consumption, utility duality, MSC 91G10, MSC 91B16
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace MathFinLib.IsCadlagIncreasing

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private theorem exists_optional_nonneg_rep
    {μ : @Measure (ℝ≥0 × Ω) (optionalSigmaAlgebra 𝓕)} {f : ℝ≥0 × Ω → ℝ}
    (hf : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      AEMeasurable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    ∃ f₀, IsOptionalProcess 𝓕 (curry f₀) ∧ (∀ z, 0 ≤ f₀ z) ∧ f₀ =ᵐ[μ] f := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let f₀ z := max (hf.mk f z) 0
  refine ⟨f₀, hf.measurable_mk.max measurable_const, fun _ ↦ le_max_right _ _, ?_⟩
  filter_upwards [hf.ae_eq_mk, hf₀] with z he hz
  change max (hf.mk f z) 0 = f z
  rw [← he]
  exact max_eq_left hz

variable {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsComplete P]
  {S : ι → ℝ≥0 → Ω → ℝ} {κ : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {x : ℝ} {U : (ℝ≥0 × Ω) → ℝ → ℝ}
  (hκ : IsCadlagIncreasing 𝓕 κ)

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- Actual optimal financing, with the optional dual price rate in the polar of the normalized
primal domain. Both rates are unique on the clock measure. -/
def HasRandomClockUtilityOptimum (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (x : ℝ)
    (U : (ℝ≥0 × Ω) → ℝ → ℝ) (C : Set (ℝ≥0 × Ω → ℝ)) : Prop :=
  letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let D := polarL0 μ C
  let u := randomPrimalUtilityValue μ U C
  let v := randomDualUtilityValue μ U D
  let y := deriv (fun a ↦ (u a).toReal) x
  0 < y ∧ u x = (⨅ b ∈ Ioi (0 : ℝ), v b + ((x * b : ℝ) : EReal)) ∧
    u x = v y + ((x * y : ℝ) : EReal) ∧
    ∃ Z ∈ D, IsOptionalProcess 𝓕 (curry Z) ∧ (∀ᵐ z ∂μ, 0 < Z z) ∧
      erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * Z z)) = v y ∧
      (∀ R ∈ D, erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * R z)) = v y → R =ᵐ[μ] Z) ∧
      ∃ c : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c) ∧ (∀ z, 0 ≤ c z) ∧
        hκ.FinancesRate P S T x c ∧
        (∀ᵐ z ∂μ, 0 < c z ∧ deriv (U z) (c z) = y * Z z) ∧
        (∫ z, c z * (y * Z z) ∂μ) = x * y ∧
        erealIntegral μ (fun z ↦ extendedUtility (U z) (c z)) = u x ∧
        ∀ f : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry f) → (∀ z, 0 ≤ f z) →
          hκ.FinancesRate P S T x f →
          erealIntegral μ (fun z ↦ extendedUtility (U z) (f z)) ≤ u x ∧
          (erealIntegral μ (fun z ↦ extendedUtility (U z) (f z)) = u x ↔ f =ᵐ[μ] c)

omit [𝓕.IsComplete P] in
private theorem hasRandomClockUtilityOptimum_of_finances_iff_polar
    {C : Set (ℝ≥0 × Ω → ℝ)} (hi : Integrable (κ T) P) (hμ : hκ.optionalClockMeasure T P ≠ 0)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) (hx : 0 < x)
    (hCD : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      IsUtilityDualPair μ C (polarL0 μ C))
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      ∀ a > 0, ⊥ < randomPrimalUtilityValue (hκ.optionalClockMeasure T P) U C a)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      ∀ b > 0, randomDualUtilityValue μ U (polarL0 μ C) b < ⊤)
    (hfinance : ∀ c : ℝ≥0 × Ω → ℝ, IsOptionalProcess 𝓕 (curry c) → (∀ z, 0 ≤ c z) →
      (hκ.FinancesRate P S T x (fun z ↦ x * c z) ↔ c ∈ C)) :
    hκ.HasRandomClockUtilityOptimum P S T x U C := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let D := polarL0 μ C
  let u := randomPrimalUtilityValue μ U C
  let v := randomDualUtilityValue μ U D
  let y := deriv (fun a ↦ (u a).toReal) x
  let : NeZero μ := ⟨hμ⟩
  have : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure hi
  have hI := hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv
  have hy : 0 < y := hI.deriv_pos hx
  have hgap : u x = v y + ((x * y : ℝ) : EReal) := by
    change _ = randomDualUtilityValue μ U D y + _
    rw [hCD.randomDualUtilityValue_eq_utilityConjugate hU hu hv hy, hI.utilityConjugate_eq hy,
      show inverseMarginal (fun a ↦ (u a).toReal) y = x from hI.inverseMarginal_deriv hx,
      ← EReal.coe_add, sub_add_cancel]
    exact (hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos)).symm
  obtain ⟨Z, hZ, hZpos, hZv, hZUnique, g, hg, hgMarg, hgBudget, hgVal, hgUnique⟩ :=
    hCD.exists_randomUtilityOptimisers hU hu hv hx
  obtain ⟨Z₀, hZ₀opt, _, hZe⟩ := exists_optional_nonneg_rep
    (hCD.right_subset hZ).1 (hCD.right_subset hZ).2
  obtain ⟨g₀, hg₀opt, hg₀nonneg, hge⟩ := exists_optional_nonneg_rep
    (hCD.left_subset hg).1 (hCD.left_subset hg).2
  let c : ℝ≥0 × Ω → ℝ := fun z ↦ x * g₀ z
  have hce : c =ᵐ[μ] fun z ↦ x * g z := hge.fun_comp (x * ·)
  have hval : erealIntegral μ (fun z ↦ extendedUtility (U z) (c z)) = u x :=
    (erealIntegral_congr (hce.mono fun z hz ↦ congrArg (extendedUtility (U z)) hz)).trans hgVal
  have hdual : erealIntegral μ (fun z ↦ utilityConjugate (U z) (y * Z₀ z)) = v y :=
    (erealIntegral_congr (hZe.mono fun z hz ↦ congrArg (fun r ↦ utilityConjugate (U z) (y * r)) hz)
      ).trans hZv
  have hg₀m : Measurable g₀ := hg₀opt
  refine ⟨hy, hCD.randomPrimalUtilityValue_eq_iInf hU hu hv hx, hgap, Z₀,
    hCD.isConvexSolidClosed_right.congr_ae hZ hZe, hZ₀opt, ?_, hdual, ?_, c, hg₀m.const_mul x,
    fun z ↦ mul_nonneg hx.le (hg₀nonneg z), ?_, ?_, ?_, hval, ?_⟩
  · filter_upwards [hZe, hZpos] with z he hp
    rwa [he]
  · exact fun R hR hRval ↦ (hZUnique R hR hRval).trans hZe.symm
  · exact (hfinance g₀ hg₀opt hg₀nonneg).2 (hCD.isConvexSolidClosed_left.congr_ae hg hge)
  · filter_upwards [hce, hZe, hgMarg] with z he hZeω hm
    simpa only [he, hZeω] using hm
  · refine (integral_congr_ae ?_).trans hgBudget
    filter_upwards [hce, hZe] with z he hZeω
    rw [he, hZeω]
  · intro f hf hf₀ hfF
    let j : ℝ≥0 × Ω → ℝ := fun z ↦ f z / x
    have hfm : Measurable f := hf
    have hjopt : IsOptionalProcess 𝓕 (curry j) := show Measurable j from hfm.div_const x
    have hjx (z) : x * j z = f z := mul_div_cancel₀ _ hx.ne'
    have hj : j ∈ C := (hfinance j hjopt (fun z ↦ div_nonneg (hf₀ z) hx.le)).1
      (by simpa only [hjx] using hfF)
    have hjVal : erealIntegral μ (fun z ↦ extendedUtility (U z) (x * j z)) ≤ u x :=
      le_iSup₂_of_le j hj le_rfl
    refine ⟨by simpa only [hjx] using hjVal, ?_⟩
    constructor
    · intro he
      have he' : erealIntegral μ (fun z ↦ extendedUtility (U z) (x * j z)) = u x := by
        simpa only [hjx] using he
      filter_upwards [hgUnique j hj he', hce] with z hjg hcEq
      rw [← hjx z, hjg, hcEq]
    · intro he
      exact (erealIntegral_congr
        (he.mono fun z hz ↦ congrArg (extendedUtility (U z)) hz)).trans hval

/-- Under the separating-law criterion, random utility has an optimal financed optional rate and
matching optional dual rate in the separating-law density bipolar. -/
theorem exists_optimalRandomRate (hb : ∀ᵐ ω ∂P, κ T ω ≤ 1)
    (hμ : hκ.optionalClockMeasure T P ≠ 0) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U) (hx : 0 < x)
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
      ∀ a > 0, ⊥ < randomPrimalUtilityValue μ U C a)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
      ∀ b > 0, randomDualUtilityValue μ U (polarL0 μ C) b < ⊤) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let C := polarL0 μ (lawDensities μ (hκ.clockPricingMeasures P S T))
    hκ.HasRandomClockUtilityOptimum P S T x U C :=
  hκ.hasRandomClockUtilityOptimum_of_finances_iff_polar (hκ.integrable_of_le hb) hμ hU hx
    (hκ.isUtilityDualPair_clockPricingMeasures hb hne) hu hv fun _ hc hc₀ ↦
    (hκ.financesRate_mul_iff hc hx hS hne).trans
      (hκ.financesRate_one_iff_mem_polar hc hc₀ hb hS hne)

/-- Random Inada utility under a stochastic clock of mass at most one, with trivial initial
information, locally bounded gains and a continuous local martingale deflator. The primal optimizer
is actually financed; the optional dual optimizer is unique in the bipolar, and the dual value is
the infimum over bare local martingale deflators. The theorem does not assume a separating law. -/
theorem randomUtilityDuality_of_localDeflators [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsClockDeflator 𝓕 P S T Z) (hZc : ∀ ω, Continuous (Z · ω))
    (hT : 0 < T) (hκT : ∀ᵐ ω ∂P, κ T ω ≤ 1) (hμ : hκ.optionalClockMeasure T P ≠ 0)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a)
    (hU : @IsRandomInadaUtility _ (optionalSigmaAlgebra 𝓕) U)
    (hu : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      ∀ x > 0, ⊥ < randomPrimalUtilityValue μ U (polarL0 μ (clockDeflatorRates 𝓕 P S T)) x)
    (hv : letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
      let μ := hκ.optionalClockMeasure T P
      let C := polarL0 μ (clockDeflatorRates 𝓕 P S T)
      ∀ y > 0, randomDualUtilityValue μ U (polarL0 μ C) y < ⊤) :
    letI : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
    let μ := hκ.optionalClockMeasure T P
    let G := clockDeflatorRates 𝓕 P S T
    let C := polarL0 μ G
    let u := randomPrimalUtilityValue μ U C
    let v := randomDualUtilityValue μ U (polarL0 μ C)
    (∀ x > 0, u x ∈ Ioo ⊥ ⊤ ∧ hκ.HasRandomClockUtilityOptimum P S T x U C) ∧
      (∀ y > 0, v y ∈ Ioo ⊥ ⊤ ∧ v y = (⨆ x ∈ Ioi (0 : ℝ), u x - ((x * y : ℝ) : EReal)) ∧
        v y = randomDualUtilityValue μ U G y) ∧
      IsInadaUtility (fun x ↦ (u x).toReal) ∧ ContDiffOn ℝ 1 (fun y ↦ (v y).toReal) (Ioi 0) ∧
      Tendsto (deriv fun y ↦ (v y).toReal) (𝓝[>] 0) atBot ∧
      Tendsto (deriv fun y ↦ (v y).toReal) atTop (𝓝 0) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := optionalSigmaAlgebra 𝓕
  let μ := hκ.optionalClockMeasure T P
  let G := clockDeflatorRates 𝓕 P S T
  let C := polarL0 μ G
  let D := polarL0 μ C
  have hi := hκ.integrable_of_le hκT
  let : NeZero μ := ⟨hμ⟩
  have : IsFiniteMeasure μ := hκ.isFiniteMeasure_optionalClockMeasure hi
  have hCD : IsUtilityDualPair μ C D := hκ.isUtilityDualPair_of_bounded_clock hZ hS hκT
  have hne : G.Nonempty := ⟨uncurry Z, Z, hZ, rfl⟩
  refine ⟨fun x hx ↦ ⟨⟨hu x hx, ?_⟩, ?_⟩, fun y hy ↦ ⟨?_, ?_, ?_⟩,
    hCD.isInadaUtility_randomPrimalUtilityValue hU hu hv,
    hCD.contDiffOn_randomDualUtilityValue hU hu hv,
    hCD.tendsto_deriv_randomDualUtilityValue_zero hU hu hv,
    hCD.tendsto_deriv_randomDualUtilityValue_atTop hU hu hv⟩
  · change randomPrimalUtilityValue μ U C x < ⊤
    rw [← hCD.coe_toReal_randomPrimalUtilityValue hU hx (hu x hx) (hv 1 one_pos)]
    exact EReal.coe_lt_top _
  · exact hκ.hasRandomClockUtilityOptimum_of_finances_iff_polar hi hμ hU hx hCD hu hv
      fun _ hc hc₀ ↦
        hκ.financesRate_mul_iff_mem_polar_clockDeflatorRates hc hc₀ hZ hZc hT hS hb h₀ hx
  · exact ⟨hCD.bot_lt_randomDualUtilityValue hU one_pos hy (hu 1 one_pos), hv y hy⟩
  · exact hCD.randomDualUtilityValue_eq_iSup hU hu hv hy
  · exact hκ.randomDualUtilityValue_clockDeflatorRates hi hne hU hy hCD.one_mem hu hv

end MathFinLib.IsCadlagIncreasing
