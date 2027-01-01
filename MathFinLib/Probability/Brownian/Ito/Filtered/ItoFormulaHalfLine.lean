/-
Copyright (c) 2027 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoProcess

/-!
# Itô's formula on the half-line

`HasItoDifferential hB T X a σ` is a statement about one horizon `T`. Let it hold on every horizon
with the same coefficients, as it does for the solution of an equation with no last date. Then the
noise of `X` is one process `M` on `[0, ∞)`, not one for each horizon: a continuous local martingale
from `0` with

`X_t = X_0 + ∫₀ᵗ a ds + M_t` for all `t ≥ 0`, almost surely.

On every `[0, T]` it is the sum of the Itô integrals of the `σⱼ`, and this is stated as
`dM = ∑ⱼ σⱼ dBʲ` on every horizon. `HasItoDifferential.ae_forall_eq` turns it into an equation
with `localItoMod`, for any predictable versions of the `σⱼ` that are square integrable in time on
every path. No second integral is defined. For given integrands of that kind, without a process `X`,
`FilteredIto.LocalIto.exists_isLocalMartingale_forall_sum_localItoMod` already gives the local
martingale.

Itô's formula holds on every horizon, so it is such an equation on `[0, ∞)` too. The Brownian paths
are continuous and the filtration contains the measurable null sets from time zero on. It need not
be right-continuous. `IsFilteredPreBrownian.isLocalMartingale_ito` is the case of one Brownian
motion and a function on the whole plane, for a filtration that need not contain the null sets.

For a complete filtration `ito_formula_continuous` states the formula for continuous semimartingales
with `stochInt`, the integral of locally bounded predictable processes. Against a Brownian motion
that integral is `localItoMod` on every horizon (`IsIntegralOperator.localItoMod_ae_eq`). Here the
coefficients need only be integrable and square integrable in time.

## Main results

* `HasItoDifferential.exists_isLocalMartingale_forall`: an Itô process on `[0, ∞)` is its start,
  the integral of its drift and one local martingale, the Itô integral on every horizon.
* `HasItoDifferential.exists_isLocalMartingale_comp_time`: Itô's formula on `[0, ∞)`, for a function
  of time and of finitely many Itô processes, of class `C^{1,2}` on an open set.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2.D and Theorem 3.3.6
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §IV.2 and §IV.3

## Tags

Itô formula, Itô process, local martingale, half-line, stochastic integral, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.HasItoDifferential

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ}

/-- **An Itô process on the half-line.** Let `dX = a dt + ∑ⱼ σⱼ dBʲ` on every `[0, T]`, with the
same coefficients. There is one local martingale `M` on `[0, ∞)`, adapted, with every path
continuous and started at `0`, such that `dM = ∑ⱼ σⱼ dBʲ` on every `[0, T]` and, almost surely,
`X_t = X_0 + ∫₀ᵗ a ds + M_t` for all `t ≥ 0` at once. The Brownian paths are continuous and the
filtration contains the null sets at time zero. -/
theorem exists_isLocalMartingale_forall (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}
    (hX : ∀ T, HasItoDifferential hB T X a σ) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ T, HasItoDifferential hB T M (fun _ _ ↦ 0) σ) ∧
      ∀ᵐ ω ∂μ, ∀ t, X t ω = X 0 ω + driftPath a t ω + M t ω := by
  choose N _ hNa hNc hN0 hNd hNX using fun n : ℕ ↦ (hX n).exists_isLocalMartingale h0 hBc
  have hNe (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), X t ω = X 0 ω + driftPath a t ω + N n t ω := by
    filter_upwards [hNX n] with ω h t ht
    simpa only [min_eq_left ht] using h t
  obtain ⟨M, hMa, hMc, hM0, hM⟩ := exists_continuous_version_of_forall h0
    (Y := fun t ω ↦ X t ω - X 0 ω - driftPath a t ω) fun n ↦
      ⟨N n, hNa n, hNc n, hN0 n, fun t ht ↦ by
        filter_upwards [hNe n] with ω h
        rw [h t ht]
        ring⟩
  have hMN (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (n : ℝ≥0), N n t ω = M t ω :=
    ae_forall_eq_of_continuousOn (n : ℝ≥0) (ae_of_all _ fun ω ↦ (hNc n ω).continuousOn)
      (ae_of_all _ fun ω ↦ (hMc ω).continuousOn) fun t ht ↦ by
        filter_upwards [hNe n, hM t] with ω h1 h2
        rw [h2, h1 t ht]
        ring
  have hMd (T : ℝ≥0) : HasItoDifferential hB T M (fun _ _ ↦ 0) σ := by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact ((hNd n).congr (hMN n) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl).mono_horizon hBc hn
  refine ⟨M, isLocalMartingale h0 hBc hMa (fun ω ↦ (hMc ω).isCadlag) fun T ↦ ⟨σ, hMd T⟩,
    hMa, hMc, hM0, hMd, ?_⟩
  filter_upwards [ae_all_iff.2 hNe, ae_all_iff.2 hMN] with ω h1 h2 t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rw [h1 n t hn, h2 n t hn]

/-- **Itô's formula on the half-line.** Let `dXⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on every `[0, T]` for
finitely many `i`, and let `f` be of class `C^{1,2}` on an open set that `(t, X_t)` almost surely
never leaves. There is one local martingale `M` on `[0, ∞)`, adapted, with every path continuous
and started at `0`, such that, almost surely, for all `t ≥ 0` at once,
`f(t, X_t) = f(0, X_0) + ∫₀ᵗ (∂ₜf + ∑ᵢ ∂ᵢf aⁱ + ½ ∑ᵢₖ ∂ᵢₖf ∑ⱼ σⁱʲ σᵏʲ) ds + M_t`,
and on every `[0, T]` it is the sum of Itô integrals `dM = ∑ⱼ (∑ᵢ ∂ᵢf σⁱʲ) dBʲ`. The derivatives
are taken at `(s, X_s)`. Nothing is assumed about the growth of `f`. The Brownian paths are
continuous and the filtration contains the null sets at time zero. -/
theorem exists_isLocalMartingale_comp_time {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X a : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {f f_t : ℝ × (ι → ℝ) → ℝ}
    {f_x : ι → ℝ × (ι → ℝ) → ℝ} {f_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {U : Set (ℝ × (ι → ℝ))}
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : ∀ i T, HasItoDifferential hB T (X i) (a i) (σ i)) (hU : IsOpen U)
    (hf : HasC12On f f_t f_x f_xx U)
    (hXU : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ((t : ℝ), fun i ↦ X i t ω) ∈ U) :
    ∃ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M ℱ μ ∧ StronglyAdapted ℱ M ∧
      (∀ ω, Continuous fun t ↦ M t ω) ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ T, HasItoDifferential hB T M (fun _ _ ↦ 0)
        fun j s ω ↦ ∑ i, f_x i ((s : ℝ), fun k ↦ X k s ω) * σ i j s ω) ∧
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, f ((t : ℝ), fun i ↦ X i t ω) = f (0, fun i ↦ X i 0 ω)
        + driftPath (fun s ω ↦ itoDriftND f_t f_x f_xx ((s : ℝ), fun i ↦ X i s ω)
            (fun i ↦ a i s ω) fun i j ↦ σ i j s ω) t ω
        + M t ω := by
  simpa only [NNReal.coe_zero] using exists_isLocalMartingale_forall h0 hBc fun T ↦
    comp_time_of_isOpen hBc h0 (fun i ↦ hX i T) hU hf (hXU.mono fun ω h t _ ↦ h t)

end MathFinLib.HasItoDifferential
