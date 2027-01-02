/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun, Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Insurance.CredibilityModel
public import MathFinLib.Probability.Laws.FiniteWeights
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The credibility model on finite spaces

A risk with a latent parameter `Θ`, of prior weights `p`, produces `n` observations that are
independent given `Θ` with the weights `w Θ` on a finite alphabet. The joint law `mixtureLaw` has
the weight `p θ * ∏ i, w θ (x i)`. It is the credibility model `claimsLaw` of
`Insurance/CredibilityModel.lean` for the prior `Measure.ofWeights p` and the kernel
`latentKernel w` (`mixtureLaw_eq_claimsLaw`), so Bühlmann's theorems hold for it. On finite spaces
every observation has a second moment.

## Main definitions

* `MathFinLib.IsLatentModel`: `p` and each `w θ` are probability weights.
* `MathFinLib.mixtureLaw`: the law on `Θ × (Fin n → Ξ)` with weight `p θ * ∏ i, w θ (x i)`.
* `MathFinLib.latentKernel`: the kernel `θ ↦ w θ` of one observation.

## Main results

* `MathFinLib.isProbabilityMeasure_mixtureLaw`: the mixture is a probability measure.
* `MathFinLib.IsLatentModel.isProbabilityMeasure_prior`, `MathFinLib.IsLatentModel.isMarkovKernel`:
  the weights give a prior and a Markov kernel.
* `MathFinLib.mixtureLaw_eq_claimsLaw`: the finite mixture is an instance of `claimsLaw`.

## References

* [H. Bühlmann and A. Gisler, *A Course in Credibility Theory and its
  Applications*][BuhlmannGisler2005], §3.1

## Tags

credibility, latent mixture, finite mixture, MSC 62P05, JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathFinLib

variable {Θ Ξ : Type*} [Fintype Θ] [Fintype Ξ] [MeasurableSpace Θ] [MeasurableSpace Ξ]
  [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ]

/-- A latent model: `p` are the prior weights on the risk parameter and `w θ` the weights of an
observation given `θ`. -/
structure IsLatentModel (p : Θ → ℝ) (w : Θ → Ξ → ℝ) : Prop where
  p_nonneg : ∀ θ, 0 ≤ p θ
  p_sum : ∑ θ, p θ = 1
  w_nonneg : ∀ θ ξ, 0 ≤ w θ ξ
  w_sum : ∀ θ, ∑ ξ, w θ ξ = 1

/-- **The finite latent mixture**: the law on `Θ × (Fin n → Ξ)` with weight
`p θ * ∏ i, w θ (x i)`, so the `n` observations are iid with law `w θ` given the parameter `θ`. -/
noncomputable def mixtureLaw (n : ℕ) (p : Θ → ℝ) (w : Θ → Ξ → ℝ) : Measure (Θ × (Fin n → Ξ)) :=
  Measure.ofWeights Finset.univ fun ω ↦ p ω.1 * ∏ i, w ω.1 (ω.2 i)

variable {n : ℕ} {p : Θ → ℝ} {w : Θ → Ξ → ℝ}

omit [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] in
theorem isProbabilityMeasure_mixtureLaw (hm : IsLatentModel p w) :
    IsProbabilityMeasure (mixtureLaw n p w) :=
  Measure.isProbabilityMeasure_ofWeights
    (fun ω _ ↦ mul_nonneg (hm.p_nonneg _) (Finset.prod_nonneg fun i _ ↦ hm.w_nonneg _ _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Fintype.prod_sum, hm.w_sum, hm.p_sum])

/-! ### The finite mixture as an instance of the general model -/

omit [Fintype Θ] [MeasurableSingletonClass Ξ] in
/-- The kernel of one observation: the parameter `θ` goes to the law with weights `w θ`. -/
noncomputable def latentKernel [Countable Θ] (w : Θ → Ξ → ℝ) : Kernel Θ Ξ :=
  Kernel.ofFunOfCountable fun θ ↦ Measure.ofWeights Finset.univ (w θ)

omit [MeasurableSpace Ξ] [MeasurableSingletonClass Θ] [MeasurableSingletonClass Ξ] in
lemma IsLatentModel.isProbabilityMeasure_prior (hm : IsLatentModel p w) :
    IsProbabilityMeasure (Measure.ofWeights Finset.univ p) :=
  Measure.isProbabilityMeasure_ofWeights (fun θ _ ↦ hm.p_nonneg θ) hm.p_sum

omit [MeasurableSingletonClass Ξ] in
lemma IsLatentModel.isMarkovKernel (hm : IsLatentModel p w) : IsMarkovKernel (latentKernel w) :=
  ⟨fun θ ↦ Measure.isProbabilityMeasure_ofWeights (fun ξ _ ↦ hm.w_nonneg θ ξ) (hm.w_sum θ)⟩

/-- **The finite latent mixture is the credibility model** `claimsLaw` with the prior weights `p`
and the kernel of the weights `w`. -/
theorem mixtureLaw_eq_claimsLaw (hm : IsLatentModel p w) [IsMarkovKernel (latentKernel w)] :
    mixtureLaw n p w = claimsLaw n (Measure.ofWeights Finset.univ p) (latentKernel w) := by
  have := hm.isProbabilityMeasure_prior
  refine Measure.ext_of_singleton fun ⟨θ, x⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, mixtureLaw, Set.singleton_prod_singleton, Measure.ofWeights_singleton,
    Measure.ofWeights_singleton, iidClaims_apply, Measure.pi_singleton,
    ENNReal.ofReal_mul (hm.p_nonneg θ),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hm.w_nonneg θ (x i), mul_comm]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦
    (Measure.ofWeights_singleton (w θ) (x i)).symm)

end MathFinLib
