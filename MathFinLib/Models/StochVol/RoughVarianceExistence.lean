/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.StochVol.RoughVarianceLaw
public import MathFinLib.Models.StochVol.RoughVariancePositivity
public import MathFinLib.Probability.Martingales.BracketCompensator
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Existence of the rough variance

For `0 < H < 1/2`, `0 ≤ v₀` and `0 ≤ κ θ` there are a probability space, a Brownian motion and a
continuous nonnegative process on `[0, T]` that solves

`V t = v₀ + ∫₀ᵗ K (t - s) κ (θ - V s) ds + ∫₀ᵗ K (t - s) ξ √(V s) dW s`

with the fractional kernel `K` of Hurst index `H`. The solution is weak: the space and the Brownian
motion are part of the conclusion. Nothing is said about uniqueness.

The cutoff solutions have tight laws. Along a weakly convergent subsequence the resolved process
and its square minus the bracket are martingales, so the limit law solves the martingale problem
of the rough variance, and that problem gives back the equation.

## Main results

* `exists_isRoughVarianceLaw`: the martingale problem of the rough variance has a solution.
* `exists_isVolterraSolution_roughVariance`: weak existence of a nonnegative rough variance.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Theorems 3.4 and 3.6.
* [O. El Euch and M. Rosenbaum, *The characteristic function of rough Heston
  models*][ElEuchRosenbaum2019].

## Tags

rough volatility, rough Heston, stochastic Volterra equation, weak existence, MSC 60H10, MSC 45D05,
JEL G13
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Heston

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullAugmentation)
open MathFinLib.BracketCompensator (bracketProcess bracketProcess_eq bracketProcess_adapted
  condExp_sq_sub_bracket)
open MathFinLib.PointwiseBracket (bracketRep)
open scoped NNReal ENNReal Topology

variable {T : ℝ≥0}

private theorem rpow_four_eq_pow (a : ℝ≥0∞) : a ^ (4 : ℝ) = a ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

private theorem sq_le_one_add_rpow_four (a : ℝ≥0∞) : a ^ 2 ≤ 1 + a ^ (4 : ℝ) := by
  rw [rpow_four_eq_pow]
  rcases le_total a 1 with h | h
  · exact (pow_le_one' h 2).trans le_self_add
  · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self

private theorem le_one_add_rpow_four (a : ℝ≥0∞) : a ≤ 1 + a ^ (4 : ℝ) := by
  rw [rpow_four_eq_pow]
  rcases le_total a 1 with h | h
  · exact h.trans le_self_add
  · exact (le_self_pow₀ h (by norm_num)).trans le_add_self

/-- A second moment is at most one plus the fourth moment. -/
private theorem lintegral_sq_le_one_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ≥0∞}
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂μ ≤ C) : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ ≤ 1 + C := by
  refine (lintegral_mono fun ω ↦ sq_le_one_add_rpow_four _).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
  exact add_le_add le_rfl h

/-! ### Moments -/

/-- Along random paths whose coordinates have uniformly bounded fourth moments, the resolved
process and the bracket have uniformly bounded fourth moments. -/
private theorem exists_lintegral_resolvedPath_rpow_four_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα₁ : α < 1) (κ θ ξ : ℝ) (T : ℝ≥0)
    {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ U : ι → Ω → C(Icc (0 : ℝ≥0) T, ℝ), (∀ i, Measurable (U i)) →
      (∀ i r, ∫⁻ ω, ‖U i ω r‖ₑ ^ (4 : ℝ) ∂μ ≤ M4) → ∀ i t,
        ∫⁻ ω, ‖resolvedPath α κ θ t (U i ω)‖ₑ ^ (4 : ℝ) ∂μ ≤ C ∧
          ∫⁻ ω, ‖bracketPath ξ t (U i ω)‖ₑ ^ (4 : ℝ) ∂μ ≤ C := by
  set L := fractionalResolventMeasure α with hL
  have hLfin (t : ℝ≥0) : IsFiniteMeasure (L.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (fractionalResolventMeasure_Icc_lt_top hα₁ t)⟩
  have htfin (t : ℝ≥0) : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hadd4 (a b : ℝ≥0∞) : (a + b) ^ (4 : ℝ) ≤ 8 * (a ^ (4 : ℝ) + b ^ (4 : ℝ)) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 4) (by norm_num)
    rwa [show (2 : ℝ≥0∞) ^ ((4 : ℝ) - 1) = 8 by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num] at h
  set mL : ℝ≥0∞ := L (Ioc 0 T) with hmL
  have hmLtop : mL ≠ ∞ := by
    have := hLfin T
    rw [hmL, ← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  set CF : ℝ≥0∞ := 8 * (M4 + M4) with hCF
  set CG : ℝ≥0∞ := ‖κ‖ₑ ^ (4 : ℝ) * (8 * (‖θ‖ₑ ^ (4 : ℝ) + M4)) with hCG
  set CΦ : ℝ≥0∞ := 8 * (mL ^ (4 : ℝ) * CF + (T : ℝ≥0∞) ^ (4 : ℝ) * CG) with hCΦ
  have h8 : (8 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hr4 {a : ℝ≥0∞} (ha : a ≠ ∞) : a ^ (4 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha
  have hCFtop : CF ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hM4, hM4⟩)
  have hCGtop : CG ≠ ∞ := ENNReal.mul_ne_top (hr4 eNorm_ne_top)
    (ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2 ⟨hr4 eNorm_ne_top, hM4⟩))
  have hCΦtop : CΦ ≠ ∞ := ENNReal.mul_ne_top h8 (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (hr4 hmLtop) hCFtop,
      ENNReal.mul_ne_top (hr4 ENNReal.coe_ne_top) hCGtop⟩)
  have htime (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ _ in Ioc 0 t, (1 : ℝ≥0∞) ∂timeMeasure ≤ T := by
    rw [setLIntegral_one, timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.2 ht
  set CA : ℝ≥0∞ := (T : ℝ≥0∞) ^ (4 : ℝ) * (‖ξ ^ 2‖ₑ ^ (4 : ℝ) * M4) with hCA
  have hCAtop : CA ≠ ∞ := ENNReal.mul_ne_top (hr4 ENNReal.coe_ne_top)
    (ENNReal.mul_ne_top (hr4 eNorm_ne_top) hM4)
  refine ⟨CΦ + CA, ENNReal.add_ne_top.2 ⟨hCΦtop, hCAtop⟩, fun U hUm hU i t ↦ ?_⟩
  have hUX (s : ℝ≥0) : ∫⁻ ω, ‖U i ω (projIcc 0 T zero_le s)‖ₑ ^ (4 : ℝ) ∂μ ≤ M4 := hU _ _
  have hUj : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ ‖U i ω (projIcc 0 T zero_le s)‖ₑ) :=
    (continuous_eval_projIcc.measurable.comp
      (((hUm i).comp measurable_snd).prodMk measurable_fst)).eNorm
  have htT : min t T ≤ T := min_le_right _ _
  have := hLfin (min t T)
  have := htfin (min t T)
  constructor
  · refine le_trans ?_ (le_self_add : CΦ ≤ CΦ + CA)
    let F (u : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
      ‖U i ω (projIcc 0 T zero_le (min t T - u))‖ₑ + ‖U i ω (projIcc 0 T zero_le 0)‖ₑ
    let G (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ‖κ‖ₑ * (‖θ‖ₑ + ‖U i ω (projIcc 0 T zero_le s)‖ₑ)
    have hFm : Measurable (Function.uncurry F) :=
      ((hUj).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).add
        ((hUj).comp (measurable_const.prodMk measurable_snd))
    have hGm : Measurable (Function.uncurry G) :=
      (measurable_const.add (hUj)).const_mul _
    have hF4 (u : ℝ≥0) : ∫⁻ ω, F u ω ^ (4 : ℝ) ∂μ ≤ CF := by
      refine (lintegral_mono fun ω ↦ hadd4 _ _).trans ?_
      have hm : Measurable fun ω ↦ ‖U i ω (projIcc 0 T zero_le (min t T - u))‖ₑ ^ (4 : ℝ) :=
        ((hUj).comp (measurable_prodMk_left (x := min t T - u))).pow_const _
      rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm]
      exact mul_le_mul' le_rfl (add_le_add (hUX _) (hUX _))
    have hG4 (s : ℝ≥0) : ∫⁻ ω, G s ω ^ (4 : ℝ) ∂μ ≤ CG := by
      simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
      refine mul_le_mul' le_rfl ((lintegral_mono fun ω ↦ hadd4 _ _).trans ?_)
      rw [lintegral_const_mul' _ _ h8, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one]
      exact mul_le_mul' le_rfl (add_le_add le_rfl (hUX s))
    have hpt (ω : Ω) : ‖resolvedPath α κ θ t (U i ω)‖ₑ ≤
        (∫⁻ u in Ioc 0 (min t T), 1 * F u ω ∂L)
          + ∫⁻ s in Ioc 0 (min t T), 1 * G s ω ∂timeMeasure := by
      simp only [one_mul]
      refine eNorm_sub_le.trans (add_le_add ?_ ?_)
      · exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ eNorm_sub_le)
      · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
        simp only [G, eNorm_mul]
        exact mul_le_mul' le_rfl eNorm_sub_le
    refine (lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (hpt ω) (by norm_num)).trans
      (hadd4 _ _)).trans ?_
    have hm1 : Measurable fun ω ↦ (∫⁻ u in Ioc 0 (min t T), 1 * F u ω ∂L) ^ (4 : ℝ) := by
      simp only [one_mul]
      exact (hFm.comp measurable_swap).lintegral_prod_right'.pow_const _
    rw [lintegral_const_mul' _ _ h8, lintegral_add_left hm1]
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · refine (lintegral_rpow_lintegral_mul_le measurable_const hFm (by norm_num : (1 : ℝ) ≤ 4)
        (ae_of_all _ hF4)).trans ?_
      refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl
      rw [setLIntegral_one]
      exact measure_mono (Ioc_subset_Ioc_right htT)
    · refine (lintegral_rpow_lintegral_mul_le measurable_const hGm (by norm_num : (1 : ℝ) ≤ 4)
        (ae_of_all _ hG4)).trans ?_
      exact mul_le_mul' (ENNReal.rpow_le_rpow (htime (min t T) htT) (by norm_num)) le_rfl
  · refine le_trans ?_ (le_add_self : CA ≤ CΦ + CA)
    let G (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ‖ξ ^ 2‖ₑ * ‖U i ω (projIcc 0 T zero_le s)‖ₑ
    have hGm : Measurable (Function.uncurry G) := (hUj).const_mul _
    have hG4 (s : ℝ≥0) : ∫⁻ ω, G s ω ^ (4 : ℝ) ∂μ ≤ ‖ξ ^ 2‖ₑ ^ (4 : ℝ) * M4 := by
      simp only [G, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ (hr4 eNorm_ne_top)]
      exact mul_le_mul' le_rfl (hUX s)
    have hpt (ω : Ω) : ‖bracketPath ξ t (U i ω)‖ₑ ≤
        ∫⁻ s in Ioc 0 (min t T), 1 * G s ω ∂timeMeasure := by
      simp only [one_mul]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
      simp only [G, eNorm_mul]
      refine mul_le_mul' le_rfl (eNorm_le_iff_norm_le.2 ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hpt ω) (by norm_num)).trans ?_
    refine (lintegral_rpow_lintegral_mul_le measurable_const hGm (by norm_num : (1 : ℝ) ≤ 4)
        (ae_of_all _ hG4)).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (htime (min t T) htT) (by norm_num)) le_rfl

/-! ### The cutoff equations -/

/-- For a solution of the cutoff equation with fourth moments at most `M4`, read as a random path:
its paths are nonnegative and start at `v₀`, and the resolved process and its square minus the
bracket are within `K √δ` in `L¹` of processes with the martingale property up to `T`. The constant
`K` does not depend on the cutoff `δ ≤ 1` or on the solution. -/
private theorem exists_roughVarianceApprox_martingale_error {Ω : Type} [mΩ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B (nullAugmentation 𝓕 Q) Q) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {H κ θ ξ v₀ : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2) (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0)
    {M4 : ℝ≥0∞} (hM4 : M4 ≠ ∞) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ X : ℝ≥0 → Ω → Unit → ℝ,
      IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ x _ ↦ roughVarianceDriftApprox κ θ δ (x ())))
        (convCoeff (roughVarianceKernel H)
          (fun _ x _ _ ↦ roughVarianceDiffusionApprox ξ δ (x ())))
        T (fun _ _ _ ↦ v₀) X →
      (∀ᵐ ω ∂Q, X 0 ω () = v₀) → (∀ t ≤ T, ∫⁻ ω, ‖X t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ M4) →
      ∀ U : Ω → C(Icc (0 : ℝ≥0) T, ℝ), (∀ ω r, U ω r = X r ω ()) → Measurable U →
        (∀ᵐ ω ∂Q, (∀ r, 0 ≤ U ω r) ∧ U ω (projIcc 0 T zero_le 0) = v₀) ∧
        ∃ M N : ℝ≥0 → Ω → ℝ,
          (∀ s t, s ≤ t → t ≤ T → Q[M t | nullAugmentation 𝓕 Q s] =ᵐ[Q] M s) ∧
          (∀ s t, s ≤ t → t ≤ T → Q[N t | nullAugmentation 𝓕 Q s] =ᵐ[Q] N s) ∧
          ∀ t ≤ T, Integrable (M t) Q ∧ Integrable (N t) Q ∧
            ∫ ω, |resolvedPath (H + 1 / 2) κ θ t (U ω) - M t ω| ∂Q ≤ K * Real.sqrt δ ∧
            ∫ ω, |resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2 - bracketPath ξ t (U ω) - N t ω| ∂Q
              ≤ K * Real.sqrt δ := by
  have hα : 1 / 2 < H + 1 / 2 := by linarith only [hH]
  have hα₁ : H + 1 / 2 < 1 := by linarith only [hH₂]
  set L := fractionalResolventMeasure (H + 1 / 2) with hL
  have htfin (t : ℝ≥0) : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨CΦ, hCΦtop, hmom⟩ := exists_lintegral_resolvedPath_rpow_four_le (Ω := Ω)
    (ι := {U : Ω → C(Icc (0 : ℝ≥0) T, ℝ) // Measurable U ∧
      ∀ r, ∫⁻ ω, ‖U ω r‖ₑ ^ (4 : ℝ) ∂Q ≤ M4}) (μ := Q) hα₁ κ θ ξ T hM4
  set c : ℝ := |κ| * T with hc
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) T.coe_nonneg
  set KW : ℝ := ξ ^ 2 * (T * (3 + M4.toReal)) with hKW
  set KΦ : ℝ := (1 + CΦ).toReal with hKΦ
  refine ⟨max c (2 * c * KΦ + 3 * c ^ 2 + KW),
    fun δ hδ hδ1 X hX hX0 h4 U hU hUm ↦ ?_⟩
  have hXadm (s : ℝ≥0) : Measurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ X s ω () :=
    (measurable_pi_apply _).comp (hX.adapted s).measurable
  have hXmeas (s : ℝ≥0) : Measurable fun ω ↦ X s ω () :=
    (hXadm s).mono ((nullAugmentation 𝓕 Q).le s) le_rfl
  have hXc (ω : Ω) : Continuous fun s ↦ X s ω () := (continuous_apply _).comp (hX.continuous ω)
  have hXj : Measurable (Function.uncurry fun s ω ↦ X s ω ()) :=
    measurable_uncurry_of_continuous_of_measurable hXc hXmeas
  have hUe (ω : Ω) (s : ℝ≥0) : U ω (projIcc 0 T zero_le s) = X (min s T) ω () := by
    rw [hU, coe_projIcc_zero]
  have hUX (r : Icc (0 : ℝ≥0) T) : ∫⁻ ω, ‖U ω r‖ₑ ^ (4 : ℝ) ∂Q ≤ M4 := by
    simp only [hU]
    exact h4 _ r.2.2
  have hΦ4 (t : ℝ≥0) : ∫⁻ ω, ‖resolvedPath (H + 1 / 2) κ θ t (U ω)‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ :=
    (hmom (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2) ⟨U, hUm, hUX⟩ t).1
  have hA4 (t : ℝ≥0) : ∫⁻ ω, ‖bracketPath ξ t (U ω)‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ :=
    (hmom (fun i ↦ i.1) (fun i ↦ i.2.1) (fun i ↦ i.2.2) ⟨U, hUm, hUX⟩ t).2
  let σ (s : ℝ≥0) (ω : Ω) := roughVarianceDiffusionApprox ξ δ (X s ω ())
  have hσsq {x : ℝ} (hx : 0 ≤ x) :
      |roughVarianceDiffusionApprox ξ δ x ^ 2 - ξ ^ 2 * x| ≤
        ξ ^ 2 * (Real.sqrt δ * (2 + x)) ∨ 1 < δ := by
    rcases le_or_gt δ 1 with hd | hd
    swap
    · exact Or.inr hd
    refine Or.inl ?_
    have hd0 := hδ.le
    have hsd : δ ≤ Real.sqrt δ := by
      have h := Real.sq_sqrt hd0
      have h1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.2 hd
      nlinarith only [h, h1, Real.sqrt_nonneg δ]
    rw [roughVarianceDiffusionApprox, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ξ)
    rcases le_total x δ with h | h
    · rw [max_eq_left h, sub_self, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg hx]
      refine h.trans (hsd.trans ?_)
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith only [hx])
    · rw [max_eq_right h]
      have h1 := Real.sq_sqrt hx
      have h2 := Real.sq_sqrt hd0
      have h3 : Real.sqrt x ≤ (1 + x) / 2 := by
        nlinarith only [h1, sq_nonneg (Real.sqrt x - 1)]
      have h4 : (Real.sqrt x - Real.sqrt δ) ^ 2 - x
          = δ - 2 * (Real.sqrt δ * Real.sqrt x) := by
        rw [sub_sq, h1, h2]; ring
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg δ)
      have h6 := mul_nonneg (Real.sqrt_nonneg δ) (Real.sqrt_nonneg x)
      have h7 := mul_nonneg (Real.sqrt_nonneg δ) hx
      rw [h4, abs_le]
      constructor <;> nlinarith only [h5, h6, h7, hsd, hd0]
  have hσle (x : ℝ) :
      ‖roughVarianceDiffusionApprox ξ δ x‖ₑ ^ 2 ≤ ‖ξ‖ₑ ^ 2 * (1 + ‖x‖ₑ ^ (4 : ℝ)) := by
    have hr : |roughVarianceDiffusionApprox ξ δ x| ^ 2 ≤ |ξ| ^ 2 * (1 + |x| ^ 4) := by
      rw [roughVarianceDiffusionApprox, abs_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hd0 := hδ.le
      have hm : δ ≤ max δ x := le_max_left _ _
      have h0 : 0 ≤ Real.sqrt (max δ x) - Real.sqrt δ :=
        sub_nonneg.2 (Real.sqrt_le_sqrt hm)
      rw [abs_of_nonneg h0]
      have h1 := Real.sq_sqrt (hd0.trans hm)
      have h2 := Real.sq_sqrt hd0
      have h3 : (Real.sqrt (max δ x) - Real.sqrt δ) ^ 2 ≤ max δ x - δ := by
        have h4 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg δ)
        nlinarith only [h1, h2, h4]
      have h5 : max δ x - δ ≤ |x| := by
        rcases le_total x δ with h | h
        · rw [max_eq_left h, sub_self]; exact abs_nonneg _
        · rw [max_eq_right h]; linarith only [le_abs_self x, hd0]
      refine h3.trans (h5.trans ?_)
      nlinarith only [sq_nonneg (|x| ^ 2 - 1), sq_nonneg (|x| - 1), abs_nonneg x]
    have h := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_one] at h
    simpa only [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast] using h
  have hσM (s : ℝ≥0) (hs : s ≤ T) : ∫⁻ ω, ‖σ s ω‖ₑ ^ 2 ∂Q ≤ ‖ξ‖ₑ ^ 2 * (1 + M4) := by
    refine (lintegral_mono fun ω ↦ hσle (X s ω ())).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (h4 s hs))
  have hMσ : ‖ξ‖ₑ ^ 2 * (1 + M4) ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)
  have hσp : PathwiseSquareIntegrable (nullAugmentation 𝓕 Q) T σ :=
    PathwiseSquareIntegrable.ofContinuous
      (fun s ↦ (lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous.comp_stronglyMeasurable
        (hXadm s).stronglyMeasurable)
      fun ω ↦ (lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous.comp (hXc ω)
  have hXsq (s : ℝ≥0) (hs : s ≤ T) :
      ∫⁻ ω, ‖X s ω ()‖ₑ ^ 2 ∂Q ≤ ((1 + M4).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩)]
    refine (lintegral_mono fun ω ↦ sq_le_one_add_rpow_four _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact add_le_add le_rfl (h4 s hs)
  have hdec :
      ∀ᵐ ω ∂Q, (∀ t ≤ T, ∫ u in Ioc 0 t, (X (t - u) ω () - v₀) ∂L =
          (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ δ (X s ω ()) ∂timeMeasure) +
            localItoMod (hB.filtered ()) hσp t ω) ∧
        (∀ t ≤ T, 0 ≤ X t ω ()) ∧ X 0 ω () = v₀ := by
    filter_upwards [roughVarianceApprox_deconvolution hB hBc hH hH₂ hδ hX
        hXsq hσp,
      roughVarianceApprox_nonneg hB hBc hH hH₂ hδ hv₀ hκθ hX hXsq,
      hX0] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the Itô term in `L²`
  have hσm : Measurable[(nullAugmentation 𝓕 Q).predictable] (Function.uncurry σ) :=
    hσp.predictable.measurable
  have hσM' : ∀ s ∈ Ioc 0 T, ∫⁻ ω, ‖Function.uncurry σ (s, ω)‖ₑ ^ 2 ∂Q ≤
      ((‖ξ‖ₑ ^ 2 * (1 + M4)).toNNReal : ℝ≥0∞) := fun s hs ↦ by
    rw [ENNReal.coe_toNNReal hMσ]
    exact hσM s hs.2
  have hmem := memLp_loading_of_lintegral_sq_le hσm hσM'
  let φσ : Lp ℝ 2 (trimMeasureT (μ := Q) T (nullAugmentation 𝓕 Q)) :=
    hmem.toLp _
  let I (t : ℝ≥0) (ω : Ω) : ℝ :=
    itoProcessCLM (hB.filtered ()) T t φσ ω
  have hI (t : ℝ≥0) (ht : t ≤ T) :
      localItoMod (hB.filtered ()) hσp t =ᵐ[Q] I t :=
    localItoMod_ae_eq_itoProcessCLM (hB.filtered ()) (hBc ()) hσp hmem ht
  have hI2 (t : ℝ≥0) : MemLp (I t) 2 Q := Lp.memLp _
  let br (t : ℝ≥0) (ω : Ω) : ℝ :=
    bracketProcess (μ := Q) T φσ t ω
  have hφσ : ∀ᵐ ω ∂Q, ∀ᵐ s ∂timeMeasureT T, (φσ : ℝ≥0 × Ω → ℝ) (s, ω) = σ s ω :=
    ae_ae_of_ae_trimMeasureT hmem.coeFn_toLp
  let e (t : ℝ≥0) (ω : Ω) : ℝ :=
    ∫ s in Ioc 0 t, (roughVarianceDriftApprox κ θ δ (X s ω ())
      - κ * (θ - X s ω ())) ∂timeMeasure
  have hΦU (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂Q, resolvedPath (H + 1 / 2) κ θ t (U ω) = I t ω + e t ω ∧ |e t ω| ≤ c * δ := by
    filter_upwards [hdec, hI t ht] with ω ⟨h1, h2, h3⟩ h4'
    have := htfin t
    have hdi : IntegrableOn (fun s ↦ roughVarianceDriftApprox κ θ δ (X s ω ()))
        (Ioc 0 t) timeMeasure :=
      (((lipschitzWith_roughVarianceDriftApprox κ θ δ).continuous.comp
        (hXc ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hli : IntegrableOn (fun s ↦ κ * (θ - X s ω ())) (Ioc 0 t) timeMeasure :=
      ((continuous_const.mul (continuous_const.sub (hXc ω))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    constructor
    · have hL1 : (∫ u in Ioc 0 t,
          (U ω (projIcc 0 T zero_le (t - u)) - U ω (projIcc 0 T zero_le 0)) ∂L) =
          ∫ u in Ioc 0 t, (X (t - u) ω () - v₀) ∂L := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        simp only [hUe, min_eq_left (tsub_le_self.trans ht : t - u ≤ T), min_eq_left zero_le, h3]
      have hL2 : (∫ s in Ioc 0 t, κ * (θ - U ω (projIcc 0 T zero_le s)) ∂timeMeasure) =
          ∫ s in Ioc 0 t, κ * (θ - X s ω ()) ∂timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [hUe, min_eq_left (hs.2.trans ht)]
      have he : e t ω = (∫ s in Ioc 0 t, roughVarianceDriftApprox κ θ δ (X s ω ())
          ∂timeMeasure) - ∫ s in Ioc 0 t, κ * (θ - X s ω ()) ∂timeMeasure :=
        integral_sub hdi hli
      simp only [resolvedPath, min_eq_left ht]
      rw [hL1, hL2, h1 t ht, he, h4']
      ring
    · have hb : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t),
          ‖roughVarianceDriftApprox κ θ δ (X s ω ()) - κ * (θ - X s ω ())‖ ≤
            |κ| * δ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hx := h2 s (hs.2.trans ht)
        have hm : |X s ω () - max (X s ω () - δ) 0| ≤ δ := by
          rcases le_total (X s ω () - δ) 0 with h | h
          · rw [max_eq_right h, sub_zero, abs_of_nonneg hx]
            linarith only [h]
          · rw [max_eq_left h, sub_sub_cancel, abs_of_nonneg hδ.le]
        rw [Real.norm_eq_abs, roughVarianceDriftApprox, ← mul_sub, abs_mul,
          show θ - max (X s ω () - δ) 0 - (θ - X s ω ())
            = X s ω () - max (X s ω () - δ) 0 by ring]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      have h := norm_integral_le_of_norm_le_const hb
      rw [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg] at h
      refine h.trans ?_
      rw [hc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg _)) hδ.le
  have hW :
      ∃ W : Ω → ℝ, Integrable W Q ∧ ∫ ω, W ω ∂Q ≤ ξ ^ 2 * (T * (3 + M4.toReal)) ∧
        (∀ ω, 0 ≤ W ω) ∧ ∀ᵐ ω ∂Q, ∀ t ≤ T, δ ≤ 1 →
          |br t ω - bracketPath ξ t (U ω)| ≤ Real.sqrt δ * W ω := by
    let μT := timeMeasure.restrict (Ioc 0 T)
    have := htfin T
    have hμT : μT.real univ = (T : ℝ) := by
      rw [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal T.coe_nonneg]
    let W (ω : Ω) : ℝ := ∫ s, ξ ^ 2 * (2 + |X s ω ()|) ∂μT
    have hXi : Integrable (fun p : ℝ≥0 × Ω ↦ |X p.1 p.2 ()|) (μT.prod Q) := by
      refine ⟨hXj.abs.aestronglyMeasurable, ?_⟩
      change ∫⁻ p, ‖|X p.1 p.2 ()|‖ₑ ∂(μT.prod Q) < ∞
      have hm : Measurable fun p : ℝ≥0 × Ω ↦ ‖|X p.1 p.2 ()|‖ₑ := hXj.abs.eNorm
      rw [lintegral_prod _ hm.aemeasurable]
      have hb : ∫⁻ s, ∫⁻ ω, ‖|X s ω ()|‖ₑ ∂Q ∂μT ≤ ∫⁻ _, (1 + M4) ∂μT := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have h1 (ω : Ω) : ‖|X s ω ()|‖ₑ ≤ 1 + ‖X s ω ()‖ₑ ^ (4 : ℝ) :=
          (Real.eNorm_abs _).trans_le (le_one_add_rpow_four _)
        refine (lintegral_mono h1).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        exact add_le_add le_rfl (h4 s hs.2)
      refine hb.trans_lt ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hM4.lt_top⟩)
        (measure_lt_top _ _)
    have hfi : Integrable (fun p : ℝ≥0 × Ω ↦ ξ ^ 2 * (2 + |X p.1 p.2 ()|)) (μT.prod Q) :=
      ((integrable_const 2).add hXi).const_mul _
    have hWi : Integrable W Q := hfi.integral_prod_right
    have hXs (s : ℝ≥0) (hs : s ≤ T) : Integrable (fun ω ↦ |X s ω ()|) Q ∧
        ∫ ω, |X s ω ()| ∂Q ≤ 1 + M4.toReal := by
      have h1 (ω : Ω) : ‖|X s ω ()|‖ₑ ≤ 1 + ‖X s ω ()‖ₑ ^ (4 : ℝ) :=
        (Real.eNorm_abs _).trans_le (le_one_add_rpow_four _)
      have hb : ∫⁻ ω, ‖|X s ω ()|‖ₑ ∂Q ≤ 1 + M4 := by
        refine (lintegral_mono h1).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
        exact add_le_add le_rfl (h4 s hs)
      have hfin : 1 + M4 ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hM4⟩
      refine ⟨⟨(hXmeas s).abs.aestronglyMeasurable, hb.trans_lt hfin.lt_top⟩, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hXmeas s).abs.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hM4]
      refine (lintegral_mono fun ω ↦ ?_).trans hb
      rw [Real.eNorm_eq_ofReal (abs_nonneg _)]
    refine ⟨W, hWi, ?_, fun ω ↦ integral_nonneg fun s ↦ by positivity, ?_⟩
    · have hsw : ∫ ω, W ω ∂Q = ∫ s, ∫ ω, ξ ^ 2 * (2 + |X s ω ()|) ∂Q ∂μT :=
        (integral_integral_swap hfi).symm
      rw [hsw]
      have hb : ∀ᵐ s ∂μT, (∫ ω, ξ ^ 2 * (2 + |X s ω ()|) ∂Q) ≤ ξ ^ 2 * (3 + M4.toReal) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        obtain ⟨hi, hle⟩ := hXs s hs.2
        rw [integral_const_mul, integral_add (integrable_const 2) hi, integral_const,
          probReal_univ, one_smul]
        exact mul_le_mul_of_nonneg_left (by linarith only [hle]) (sq_nonneg _)
      refine (integral_mono_ae hfi.integral_prod_left (integrable_const _) hb).trans_eq ?_
      rw [integral_const, hμT, smul_eq_mul]
      ring
    · filter_upwards [hdec, hφσ] with ω ⟨h1', h2, h3'⟩ h3 t ht hd
      have hμle : timeMeasure.restrict (Ioc 0 t) ≤ μT :=
        Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)
      have hσc : Continuous fun s ↦ σ s ω :=
        (lipschitzWith_roughVarianceDiffusionApprox ξ hδ).continuous.comp (hXc ω)
      have hbr : br t ω = ∫ s in Ioc 0 t, σ s ω ^ 2 ∂timeMeasure := by
        simp only [br]
        rw [bracketProcess_eq (μ := Q) T φσ ht, bracketRep]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono hμle h3] with s hs
        rw [hs]
      have hAe : bracketPath ξ t (U ω) = ∫ s in Ioc 0 t, ξ ^ 2 * X s ω () ∂timeMeasure := by
        unfold bracketPath
        rw [min_eq_left ht]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [hUe, min_eq_left (hs.2.trans ht)]
        rw [max_eq_left (h2 s (hs.2.trans ht))]
      have hci {f : ℝ≥0 → ℝ} (hf : Continuous f) : Integrable f μT :=
        (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := T))).mono_set
          Ioc_subset_Icc_self
      have h1 : Integrable (fun s ↦ σ s ω ^ 2) (timeMeasure.restrict (Ioc 0 t)) :=
        (hci (hσc.pow 2)).mono_measure hμle
      have h1' : Integrable (fun s ↦ ξ ^ 2 * X s ω ()) (timeMeasure.restrict (Ioc 0 t)) :=
        (hci (continuous_const.mul (hXc ω))).mono_measure hμle
      have hg : Integrable (fun s ↦ Real.sqrt δ * (ξ ^ 2 * (2 + |X s ω ()|))) μT :=
        hci (continuous_const.mul (continuous_const.mul (continuous_const.add (hXc ω).abs)))
      have hb : ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 t), ‖σ s ω ^ 2 - ξ ^ 2 * X s ω ()‖ ≤
          Real.sqrt δ * (ξ ^ 2 * (2 + |X s ω ()|)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hx := h2 s (hs.2.trans ht)
        rcases hσsq hx with h | h
        · rw [Real.norm_eq_abs, abs_of_nonneg hx]
          exact h.trans_eq (by ring)
        · exact absurd hd (not_le.2 h)
      rw [hbr, hAe, ← integral_sub h1 h1', ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hg.mono_measure hμle) hb).trans ?_
      rw [← integral_const_mul]
      exact integral_mono_measure hμle (ae_of_all _ fun s ↦ by positivity) hg
  have hδc : c * δ ≤ c * Real.sqrt δ ∧ Real.sqrt δ ≤ 1 ∧ δ ≤ Real.sqrt δ := by
    have h1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    have h2 : δ ≤ Real.sqrt δ := by
      have h := Real.sq_sqrt hδ.le
      nlinarith only [h, h1, Real.sqrt_nonneg δ]
    exact ⟨mul_le_mul_of_nonneg_left h2 hc0, h1, h2⟩
  have h1CΦ : 1 + CΦ ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCΦtop⟩
  have hint {f : Ω → ℝ} (hf : AEStronglyMeasurable f Q)
      (h : ∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂Q ≤ CΦ) : Integrable f Q ∧ ∫ ω, |f ω| ∂Q ≤ KΦ := by
    have hb : ∫⁻ ω, ‖f ω‖ₑ ∂Q ≤ 1 + CΦ := by
      refine (lintegral_mono fun ω ↦ le_one_add_rpow_four _).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      exact add_le_add le_rfl h
    refine ⟨⟨hf, hb.trans_lt h1CΦ.lt_top⟩, ?_⟩
    simp only [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_eNorm hf]
    exact ENNReal.toReal_mono h1CΦ hb
  have hΦi (t : ℝ≥0) := hint (f := fun ω ↦ resolvedPath (H + 1 / 2) κ θ t (U ω))
    ((continuous_resolvedPath hα₁ t).comp_aestronglyMeasurable hUm.aestronglyMeasurable) (hΦ4 t)
  have hAi (t : ℝ≥0) := (hint (f := fun ω ↦ bracketPath ξ t (U ω))
    ((continuous_bracketPath t).comp_aestronglyMeasurable hUm.aestronglyMeasurable) (hA4 t)).1
  obtain ⟨W, hWi, hWle, hW0, hWb⟩ := hW
  have hbri (t : ℝ≥0) (ht : t ≤ T) : Integrable (br t) Q := by
    have hdiff : Integrable (fun ω ↦ br t ω - bracketPath ξ t (U ω)) Q := by
      refine (hWi.const_mul (Real.sqrt δ)).mono' ?_ ?_
      · have hbm : AEStronglyMeasurable (br t) Q :=
          ((bracketProcess_adapted (μ := Q) T φσ t).mono
            ((nullAugmentation 𝓕 Q).le t) le_rfl).aestronglyMeasurable
        exact hbm.sub (hAi t).1
      · filter_upwards [hWb] with ω h
        rw [Real.norm_eq_abs]
        exact h t ht hδ1
    have he : br t = fun ω ↦ (br t ω - bracketPath ξ t (U ω)) + bracketPath ξ t (U ω) :=
      funext fun ω ↦ (sub_add_cancel _ _).symm
    rw [he]
    exact hdiff.add (hAi t)
  have hpaths : ∀ᵐ ω ∂Q, (∀ r, 0 ≤ U ω r) ∧ U ω (projIcc 0 T zero_le 0) = v₀ := by
    filter_upwards [hdec] with ω h
    refine ⟨fun r ↦ ?_, ?_⟩
    · rw [hU]
      exact h.2.1 _ r.2.2
    · rw [hUe, min_eq_left zero_le]
      exact h.2.2
  refine ⟨hpaths, I, fun t ω ↦ I t ω ^ 2 - br t ω,
    fun s t hst _ ↦ itoIntegralProcessGen_isMartingale (hB.filtered ()) T φσ hst,
    fun s t hst ht ↦ condExp_sq_sub_bracket (hB.filtered ()) T φσ hst ht, fun t ht ↦ ?_⟩
  have hIi : Integrable (I t) Q := (hI2 t).integrable one_le_two
  have hMqi : Integrable (fun ω ↦ I t ω ^ 2 - br t ω) Q := (hI2 t).integrable_sq.sub (hbri t ht)
  have hΦsq : Integrable (fun ω ↦ resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2) Q := by
    have hm : AEStronglyMeasurable (fun ω ↦ resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2) Q :=
      (((continuous_resolvedPath hα₁ t).pow 2).comp_aestronglyMeasurable hUm.aestronglyMeasurable)
    refine ⟨hm, ?_⟩
    have hb : ∫⁻ ω, ‖resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2‖ₑ ∂Q ≤ 1 + CΦ := by
      simp only [eNorm_pow]
      exact lintegral_sq_le_one_add (hΦ4 t)
    exact hb.trans_lt h1CΦ.lt_top
  have hsd := Real.sqrt_nonneg δ
  refine ⟨hIi, hMqi, ?_, ?_⟩
  · have h : ∀ᵐ ω ∂Q, |resolvedPath (H + 1 / 2) κ θ t (U ω) - I t ω| ≤ c * Real.sqrt δ := by
      filter_upwards [hΦU t ht] with ω h
      rw [h.1, add_sub_cancel_left]
      exact h.2.trans hδc.1
    refine (integral_mono_ae ((hΦi t).1.sub hIi).abs (integrable_const _) h).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hsd
  · have h : ∀ᵐ ω ∂Q, |resolvedPath (H + 1 / 2) κ θ t (U ω) ^ 2 - bracketPath ξ t (U ω)
        - (I t ω ^ 2 - br t ω)| ≤ Real.sqrt δ *
          (2 * c * |resolvedPath (H + 1 / 2) κ θ t (U ω)| + 3 * c ^ 2 + W ω) := by
      filter_upwards [hΦU t ht, hWb] with ω h1 h2
      have hb := h2 t ht hδ1
      obtain ⟨hcd, hs1, hds⟩ := hδc
      set x := resolvedPath (H + 1 / 2) κ θ t (U ω)
      set y := e t ω
      have hIe : I t ω = x - y := by rw [h1.1]; ring
      have hy : |y| ≤ c * δ := h1.2
      have hD : x ^ 2 - bracketPath ξ t (U ω) - (I t ω ^ 2 - br t ω)
          = 2 * x * y - y ^ 2 + (br t ω - bracketPath ξ t (U ω)) := by
        rw [hIe]
        ring
      have h2xy : |2 * x * y| ≤ 2 * c * |x| * Real.sqrt δ := by
        rw [abs_mul, abs_mul, abs_two]
        have h := mul_le_mul_of_nonneg_left (hy.trans hcd) (by positivity : (0 : ℝ) ≤ 2 * |x|)
        linarith only [h]
      have hy2 : |y ^ 2| ≤ 3 * c ^ 2 * Real.sqrt δ := by
        rw [abs_pow]
        have h := pow_le_pow_left₀ (abs_nonneg y) hy 2
        have hdd : δ ^ 2 ≤ Real.sqrt δ := by
          refine le_trans ?_ hds
          nlinarith only [hδ.le, hδ1]
        have h' := mul_le_mul_of_nonneg_left hdd (sq_nonneg c)
        have h'' := mul_nonneg (sq_nonneg c) (Real.sqrt_nonneg δ)
        rw [mul_pow] at h
        linarith only [h, h', h'']
      rw [hD]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hb).trans ?_)
      linarith only [h2xy, hy2]
    have h1 : Integrable
        (fun ω ↦ 2 * c * |resolvedPath (H + 1 / 2) κ θ t (U ω)| + 3 * c ^ 2) Q :=
      ((hΦi t).1.abs.const_mul _).add (integrable_const _)
    have h2 : Integrable
        (fun ω ↦ 2 * c * |resolvedPath (H + 1 / 2) κ θ t (U ω)| + 3 * c ^ 2 + W ω) Q := h1.add hWi
    refine (integral_mono_ae ((hΦsq.sub (hAi t)).sub hMqi).abs (h2.const_mul _) h).trans ?_
    rw [integral_const_mul, integral_add h1 hWi,
      integral_add ((hΦi t).1.abs.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hsd
    have h3 := mul_le_mul_of_nonneg_left (hΦi t).2 (by positivity : (0 : ℝ) ≤ 2 * c)
    linarith only [h3, hWle]

/-! ### The limit law -/

/-- **The martingale problem of the rough variance has a solution.** For `0 < H < 1/2`, a
nonnegative start and `0 ≤ κ θ`, some law on `C([0, T], ℝ)` solves it: a weak limit of the laws of
the cutoff solutions. -/
theorem exists_isRoughVarianceLaw {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2) (κ θ ξ v₀ : ℝ)
    (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0) :
    ∃ P : Measure C(Icc (0 : ℝ≥0) T, ℝ),
      IsProbabilityMeasure P ∧ IsRoughVarianceLaw H κ θ ξ v₀ T P := by
  have hα₁ : H + 1 / 2 < 1 := by linarith only [hH₂]
  -- the cutoff solutions
  obtain ⟨Ω, _, Q, _, 𝓕, B, hB₀, hBc, -⟩ := exists_isBrownianFamily Unit
  have hB := hB₀.nullAugmentation
  obtain ⟨X, hX, hX0, hXm⟩ := exists_roughVarianceApprox_family hB hBc le_sup_right
    hH hH₂.le κ θ ξ v₀
  let δ (n : ℕ) : {δ : ℝ // 0 < δ} := ⟨1 / (n + 1), by positivity⟩
  have hδ1 (n : ℕ) : (δ n).1 ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hδ0 : Tendsto (fun n ↦ (δ n).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M4, hM4, h4⟩ := hXm 4 (by norm_num) T
  obtain ⟨Mt, hMt, hmt⟩ := hXm (2 / H) ((le_div_iff₀ hH).2 (by linarith only [hH₂])) T
  obtain ⟨U, hU, htight⟩ := roughVarianceApprox_family_tight hB hBc hH hH₂.le κ θ ξ v₀
    (fun d ↦ hX d T) hMt hmt
  have hUm (d) : Measurable (U d) := ContinuousMap.measurable_iff_eval.2 fun r ↦ by
    simp only [hU]
    exact (measurable_pi_apply _).comp
      ((((hX d T).adapted r.1).mono ((nullAugmentation 𝓕 Q).le _)).measurable)
  -- a weakly convergent subsequence of the laws
  let ν (n : ℕ) : ProbabilityMeasure C(Icc (0 : ℝ≥0) T, ℝ) :=
    ⟨Q.map (U (δ n)), ⟨by
      rw [Measure.map_apply (hUm _) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hcpt : IsCompact (closure (range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨δ n, rfl⟩
  obtain ⟨P, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  refine ⟨P, inferInstance, ?_⟩
  -- the approximate martingales along the subsequence
  obtain ⟨K, hK⟩ := exists_roughVarianceApprox_martingale_error (ξ := ξ) hB hBc hH hH₂ hv₀ hκθ T
    hM4
  choose hpos M N hM hN herr using fun n ↦ hK (δ (φ n)).1 (δ (φ n)).2 (hδ1 _) (X (δ (φ n)))
    (hX _ T) (hX0 _) (fun t ht ↦ h4 _ t ht) (U (δ (φ n))) (hU _) (hUm _)
  have hUad (n : ℕ) (s : ℝ≥0) :
      Measurable[(nullAugmentation 𝓕 Q) s] fun ω ↦ stopPath s (U (δ (φ n)) ω) := by
    refine measurable_stopPath_comp (m := (nullAugmentation 𝓕 Q) s) fun u hu ↦ ?_
    simp only [hU]
    refine (measurable_pi_apply _).comp
      ((((hX _ T).adapted _).mono ((nullAugmentation 𝓕 Q).mono ?_)).measurable)
    rw [coe_projIcc_zero]
    exact (min_le_left _ _).trans hu
  have herr0 : Tendsto (fun n ↦ K * Real.sqrt (δ (φ n)).1) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp (hδ0.comp hφ.tendsto_atTop)).const_mul K
    rwa [Real.sqrt_zero, mul_zero] at h
  -- the moments of the two tested processes
  obtain ⟨C, hC, hmom⟩ := exists_lintegral_resolvedPath_rpow_four_le (Ω := Ω) (ι := ℕ) (μ := Q)
    hα₁ κ θ ξ T hM4
  have hmomU := hmom (fun n ↦ U (δ (φ n))) (fun _ ↦ hUm _) fun n r ↦ by
    simp only [hU]
    exact h4 _ _ r.2.2
  have h1C : 1 + C ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩
  have hlimit {F : ℝ≥0 → C(Icc (0 : ℝ≥0) T, ℝ) → ℝ} (hFc : ∀ t, Continuous (F t))
      (hFs : ∀ s t, t ≤ s → ∀ w, F t (stopPath s w) = F t w) (hFT : ∀ t, F t = F (min t T))
      {C2 : ℝ≥0∞} (hC2 : C2 ≠ ∞) (h2 : ∀ n t, ∫⁻ ω, ‖F t (U (δ (φ n)) ω)‖ₑ ^ 2 ∂Q ≤ C2)
      (Z : ℕ → ℝ≥0 → Ω → ℝ)
      (hZ : ∀ n s t, s ≤ t → t ≤ T → Q[Z n t | nullAugmentation 𝓕 Q s] =ᵐ[Q] Z n s)
      (hZe : ∀ n, ∀ t ≤ T, Integrable (Z n t) Q ∧
        ∫ ω, |F t (U (δ (φ n)) ω) - Z n t ω| ∂Q ≤ K * Real.sqrt (δ (φ n)).1) :
      Martingale F (pathFiltration T) (P : Measure C(Icc (0 : ℝ≥0) T, ℝ)) :=
    (martingale_pathFiltration_of_tendsto (fun n ↦ hUm (δ (φ n))) hUad (ν := ν ∘ φ)
      (fun _ ↦ rfl) hlim hFc hFs hFT hC2 h2 hZ (fun n t ht ↦ (hZe n t ht).1) fun t ht ↦
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          (fun n ↦ (hZe n t ht).2) herr0).1
  have hΦm : Martingale (resolvedPath (H + 1 / 2) κ θ) (pathFiltration T)
      (P : Measure C(Icc (0 : ℝ≥0) T, ℝ)) :=
    hlimit (continuous_resolvedPath hα₁) (fun _ _ h w ↦ resolvedPath_stopPath h w)
      (fun t ↦ funext (resolvedPath_min t)) h1C
      (fun n t ↦ lintegral_sq_le_one_add (hmomU n t).1) M hM
      fun n t ht ↦ ⟨(herr n t ht).1, (herr n t ht).2.2.1⟩
  have hadd2 (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
    simpa only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using h
  have hNm : Martingale (fun t w ↦ resolvedPath (H + 1 / 2) κ θ t w ^ 2 - bracketPath ξ t w)
      (pathFiltration T) (P : Measure C(Icc (0 : ℝ≥0) T, ℝ)) := by
    refine hlimit (C2 := 2 * (C + (1 + C)))
      (fun t ↦ ((continuous_resolvedPath hα₁ t).pow 2).sub (continuous_bracketPath t))
      (fun s t h w ↦ by rw [resolvedPath_stopPath h, bracketPath_stopPath h])
      (fun t ↦ funext fun w ↦ by rw [resolvedPath_min, bracketPath_min])
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hC, h1C⟩))
      (fun n t ↦ ?_) N hN fun n t ht ↦ ⟨(herr n t ht).2.1, (herr n t ht).2.2.2⟩
    have hpt (ω : Ω) : ‖resolvedPath (H + 1 / 2) κ θ t (U (δ (φ n)) ω) ^ 2
        - bracketPath ξ t (U (δ (φ n)) ω)‖ₑ ^ 2 ≤
        2 * (‖resolvedPath (H + 1 / 2) κ θ t (U (δ (φ n)) ω)‖ₑ ^ (4 : ℝ)
          + (1 + ‖bracketPath ξ t (U (δ (φ n)) ω)‖ₑ ^ (4 : ℝ))) := by
      refine (pow_le_pow_left' eNorm_sub_le 2).trans ((hadd2 _ _).trans ?_)
      rw [eNorm_pow, ← pow_mul, rpow_four_eq_pow (‖resolvedPath _ _ _ _ _‖ₑ)]
      exact mul_le_mul' le_rfl (add_le_add le_rfl (sq_le_one_add_rpow_four _))
    have hm : Measurable fun ω ↦
        ‖resolvedPath (H + 1 / 2) κ θ t (U (δ (φ n)) ω)‖ₑ ^ (4 : ℝ) :=
      (((continuous_resolvedPath hα₁ t).measurable.comp (hUm _)).eNorm).pow_const _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hm,
      lintegral_add_left measurable_const, lintegral_one, measure_univ]
    exact mul_le_mul' le_rfl (add_le_add (hmomU n t).1 (add_le_add le_rfl (hmomU n t).2))
  refine ⟨?_, ⟨M4, hM4, fun r ↦ ?_⟩, hasMatrixBracket_resolvedPath hα₁ hΦm hNm⟩
  -- the limit law is carried by nonnegative paths from `v₀`
  · let F : Set C(Icc (0 : ℝ≥0) T, ℝ) :=
      {w | (∀ r, 0 ≤ w r) ∧ w (projIcc 0 T zero_le 0) = v₀}
    have hFc : IsClosed F := by
      have h1 : IsClosed {w : C(Icc (0 : ℝ≥0) T, ℝ) | ∀ r, 0 ≤ w r} := by
        rw [ofPred_forall]
        exact isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_eval_const r)
      exact h1.inter (isClosed_eq (continuous_eval_const _) continuous_const)
    have h1 (n : ℕ) : (ν (φ n) : Measure C(Icc (0 : ℝ≥0) T, ℝ)) F = 1 := by
      change Q.map (U (δ (φ n))) F = 1
      rw [Measure.map_apply (hUm _) hFc.measurableSet, ← measure_univ (μ := Q)]
      exact measure_congr (eventuallyEqSet_univ.2 (hpos n))
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hFc
    simp only [Function.comp_apply, h1, limsup_const] at h
    change ∀ᵐ w ∂(P : Measure C(Icc (0 : ℝ≥0) T, ℝ)), w ∈ F
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hFc.measurableSet).2 (le_antisymm prob_le_one h)
  -- the fourth moments pass to the limit
  · have hsq (x : ℝ) : ‖x ^ 2‖ₑ ^ 2 = ‖x‖ₑ ^ (4 : ℝ) := by
      rw [eNorm_pow, ← pow_mul, rpow_four_eq_pow]
    have h := lintegral_enorm_sq_le_of_tendsto hlim
      (φ := fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦ w r ^ 2) (C := M4)
      ((continuous_eval_const _).pow 2) fun n ↦ by
        have hm : Measurable fun w : C(Icc (0 : ℝ≥0) T, ℝ) ↦ ‖w r ^ 2‖ₑ ^ 2 :=
          (((continuous_eval_const _).measurable.pow_const 2).eNorm).pow_const _
        change ∫⁻ w, ‖w r ^ 2‖ₑ ^ 2 ∂Q.map (U (δ (φ n))) ≤ M4
        rw [lintegral_map hm (hUm _)]
        simp only [hsq, hU]
        exact h4 _ _ r.2.2
    simpa only [hsq] using h

/-- **Weak existence of the rough variance.** For `0 < H < 1/2`, a nonnegative start and
`0 ≤ κ θ`, there are a probability space, a Brownian motion `B` and a solution on `[0, T]` of the
Volterra equation with the fractional kernel, drift `κ (θ - v)` and diffusion `ξ √v`. Almost surely
the solution is nonnegative at all times and starts at `v₀`, and its fourth moments are bounded. -/
theorem exists_isVolterraSolution_roughVariance {H : ℝ} (hH : 0 < H) (hH₂ : H < 1 / 2)
    (κ θ ξ v₀ : ℝ) (hv₀ : 0 ≤ v₀) (hκθ : 0 ≤ κ * θ) (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Unit → ℝ≥0 → Ω → ℝ)
      (hB : IsBrownianFamily B ℱ Q) (V : ℝ≥0 → Ω → Unit → ℝ),
      (∀ j ω, Continuous fun t ↦ B j t ω) ∧
      IsVolterraSolution hB
        (convCoeff (roughVarianceKernel H) (fun _ v _ ↦ κ * (θ - v ())))
        (convCoeff (roughVarianceKernel H) (fun _ v _ _ ↦ ξ * Real.sqrt (v ())))
        T (fun _ _ _ ↦ v₀) V ∧
      (∀ᵐ ω ∂Q, (∀ t, 0 ≤ V t ω ()) ∧ V 0 ω () = v₀) ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, ∫⁻ ω, ‖V t ω ()‖ₑ ^ (4 : ℝ) ∂Q ≤ C := by
  obtain ⟨P, _, hP⟩ := exists_isRoughVarianceLaw hH hH₂ κ θ ξ v₀ hv₀ hκθ T
  exact hP.exists_isVolterraSolution hH hH₂

end MathFinLib.Heston
