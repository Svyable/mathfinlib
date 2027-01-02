/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# What it costs not to know which scenario is true

In a complete one-period market with finitely many states, a payoff `W` costs
`∑ ω, price ω * W ω`. An investor who knows the probabilities `p` of the states reaches at best the
expected log wealth `bestGrowth price p`. Suppose only a finite list `p θ` of scenarios is known,
one of which is true. A single payoff then falls short of the best growth in some scenario. This
file finds the smallest shortfall that one payoff can guarantee in all scenarios. It is the
largest mutual information between scenario and state over all priors on the scenarios. Prices do
not enter.

## Main definitions

* `IsLaw`: nonnegative weights which add up to one.
* `IsAffordable`, `IsSolvent`: nonnegative payoffs of cost at most one, and payoffs that are
  positive wherever the scenario has positive probability. Wealth zero has log growth `-∞`, which
  `Real.log` does not see, so solvency is a hypothesis.
* `growth`, `bestGrowth`: expected log wealth, and its largest value when the scenario is known.
* `information`: mutual information between scenario and state under a prior.

## Main results

* `isGreatest_growth`: `bestGrowth` is the best growth in a known scenario.
* `exists_isLeast_shortfall`: the least guaranteed shortfall is the largest mutual information.
* `exists_shortfall_le_log_card`, `exists_log_card_le_shortfall`: it is at most the log of the
  number of scenarios, and no less when the scenarios exclude each other.
* `exists_shortfall_rounds_le`: over any number of independent rounds the whole shortfall stays
  below the log of the number of scenarios.
* `coin_growth_nonpos`: at even odds, when a coin lands on one side with chance `a` and it is
  unknown which side, every stake has nonpositive growth in one of the two cases.

## References

For codes the identity between least worst-case excess and capacity is due to Gallager and Ryabko.
Growth and information were first linked by Kelly.

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Theorem 13.1.1
* [R. G. Gallager, *Source coding with side information and universal coding*][Gallager1979]
* [B. Ya. Ryabko, *Encoding a source with unknown but ordered probabilities*][Ryabko1979]
* [L. D. Davisson and A. Leon-Garcia, *A source matching approach to finding minimax
  codes*][DavissonLeonGarcia1980]
* [J. L. Kelly, *A new interpretation of information rate*][Kelly1956]

## Tags

Kelly criterion, model uncertainty, minimax regret, channel capacity, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib.ScenarioCost

open Finset Real Filter Topology

variable {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]

/-- Nonnegative weights which add up to one. Mathlib's `stdSimplex`, the set of these functions, is
deprecated. -/
def IsLaw {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A nonnegative payoff which costs at most one. -/
def IsAffordable (price W : Ω → ℝ) : Prop := (∀ ω, 0 ≤ W ω) ∧ ∑ ω, price ω * W ω ≤ 1

/-- The payoff is positive in every state which the scenario can reach. -/
def IsSolvent (p W : Ω → ℝ) : Prop := ∀ ω, 0 < p ω → 0 < W ω

/-- Expected log wealth. -/
noncomputable def growth (p W : Ω → ℝ) : ℝ := ∑ ω, p ω * log (W ω)

/-- The best expected log wealth in a known scenario, see `isGreatest_growth`. -/
noncomputable def bestGrowth (price p : Ω → ℝ) : ℝ := ∑ ω, p ω * log (p ω / price ω)

/-- The chance of a state when the scenario is drawn from the prior `w`. -/
def mixture (w : Θ → ℝ) (p : Θ → Ω → ℝ) (ω : Ω) : ℝ := ∑ θ, w θ * p θ ω

/-- Mutual information between scenario and state under the prior `w`. -/
noncomputable def information (w : Θ → ℝ) (p : Θ → Ω → ℝ) : ℝ :=
  ∑ ω, negMulLog (mixture w p ω) - ∑ θ, w θ * ∑ ω, negMulLog (p θ ω)

/-- Expected log ratio of `p` to `q`. -/
noncomputable def excess (p q : Ω → ℝ) : ℝ := ∑ ω, p ω * (log (p ω) - log (q ω))

theorem isLaw_single [DecidableEq Θ] (θ : Θ) : IsLaw (Pi.single θ (1 : ℝ)) :=
  ⟨fun i ↦ by by_cases h : i = θ <;> simp [h], by simp⟩

theorem isLaw_mix {v w : Θ → ℝ} (hw : IsLaw w) (hv : IsLaw v) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsLaw ((1 - t) • w + t • v) := by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (hw.1 i)) (mul_nonneg ht (hv.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw.2, hv.2]
  ring

theorem isCompact_isLaw : IsCompact {w : Θ → ℝ | IsLaw w} := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_
    fun w hw i _ ↦ ⟨hw.1 i, hw.2 ▸ single_le_sum (fun j _ ↦ hw.1 j) (mem_univ i)⟩
  have h : {w : Θ → ℝ | IsLaw w} = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
    ext w
    simp [IsLaw]
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

/-- Gibbs' inequality. -/
theorem excess_nonneg {p q : Ω → ℝ} (hp : IsLaw p) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω ≤ 1) (hs : IsSolvent p q) : 0 ≤ excess p q := by
  have h : ∑ ω, (p ω - q ω) ≤ excess p q := by
    refine sum_le_sum fun ω _ ↦ ?_
    rcases (hp.1 ω).eq_or_lt with h0 | h0
    · simp [← h0, hq ω]
    · have hl := log_le_sub_one_of_pos (div_pos (hs ω h0) h0)
      rw [log_div (hs ω h0).ne' h0.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl h0.le
      have e : p ω * (q ω / p ω - 1) = q ω - p ω := by field_simp
      rw [e] at this
      linarith
  rw [sum_sub_distrib, hp.2] at h
  linarith

/-- The shortfall of a payoff is an expected log ratio in which the prices cancel. -/
theorem bestGrowth_sub_growth {price p W : Ω → ℝ} (hprice : ∀ ω, 0 < price ω)
    (hp : ∀ ω, 0 ≤ p ω) (hs : IsSolvent p W) :
    bestGrowth price p - growth p W = excess p fun ω ↦ price ω * W ω := by
  rw [bestGrowth, growth, excess, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ ↦ ?_
  rcases (hp ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [log_div h0.ne' (hprice ω).ne', log_mul (hprice ω).ne' (hs ω h0).ne']
    ring

omit [Fintype Ω] in
theorem isSolvent_mul {price p W : Ω → ℝ} (hprice : ∀ ω, 0 < price ω) (hs : IsSolvent p W) :
    IsSolvent p fun ω ↦ price ω * W ω := fun ω h ↦ mul_pos (hprice ω) (hs ω h)

/-- Buying the state claims in proportion to `q` is affordable. -/
theorem isAffordable_div {price q : Ω → ℝ} (hprice : ∀ ω, 0 < price ω) (hq : ∀ ω, 0 ≤ q ω)
    (hq1 : ∑ ω, q ω ≤ 1) : IsAffordable price fun ω ↦ q ω / price ω := by
  refine ⟨fun ω ↦ div_nonneg (hq ω) (hprice ω).le, ?_⟩
  calc ∑ ω, price ω * (q ω / price ω) = ∑ ω, q ω :=
        sum_congr rfl fun ω _ ↦ mul_div_cancel₀ _ (hprice ω).ne'
    _ ≤ 1 := hq1

/-- Its shortfall is the expected log ratio to `q`. -/
theorem bestGrowth_sub_growth_div {price p q : Ω → ℝ} (hprice : ∀ ω, 0 < price ω)
    (hp : ∀ ω, 0 ≤ p ω) (hs : IsSolvent p q) :
    bestGrowth price p - growth p (fun ω ↦ q ω / price ω) = excess p q := by
  rw [bestGrowth_sub_growth hprice hp fun ω h ↦ div_pos (hs ω h) (hprice ω)]
  congr 1
  funext ω
  exact mul_div_cancel₀ _ (hprice ω).ne'

/-- In a known scenario `bestGrowth` is the best growth. -/
theorem isGreatest_growth {price p : Ω → ℝ} (hprice : ∀ ω, 0 < price ω)
    (hp : IsLaw p) :
    IsGreatest {g | ∃ W, IsAffordable price W ∧ IsSolvent p W ∧ growth p W = g}
      (bestGrowth price p) := by
  constructor
  · exact ⟨fun ω ↦ p ω / price ω, isAffordable_div hprice hp.1 hp.2.le,
      fun ω h ↦ div_pos h (hprice ω), rfl⟩
  · rintro _ ⟨W, hW, hs, rfl⟩
    have h := excess_nonneg hp (fun ω ↦ mul_nonneg (hprice ω).le (hW.1 ω)) hW.2
      (isSolvent_mul hprice hs)
    rw [← bestGrowth_sub_growth hprice hp.1 hs] at h
    linarith

omit [Fintype Ω] in
theorem mixture_nonneg {w : Θ → ℝ} {p : Θ → Ω → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hp : ∀ θ ω, 0 ≤ p θ ω)
    (ω : Ω) : 0 ≤ mixture w p ω := sum_nonneg fun θ _ ↦ mul_nonneg (hw θ) (hp θ ω)

omit [Fintype Ω] in
theorem mul_le_mixture {w : Θ → ℝ} {p : Θ → Ω → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hp : ∀ θ ω, 0 ≤ p θ ω)
    (θ : Θ) (ω : Ω) : w θ * p θ ω ≤ mixture w p ω :=
  single_le_sum (f := fun θ ↦ w θ * p θ ω) (fun θ _ ↦ mul_nonneg (hw θ) (hp θ ω)) (mem_univ θ)

theorem mixture_mem {w : Θ → ℝ} {p : Θ → Ω → ℝ} (hw : IsLaw w)
    (hp : ∀ θ, IsLaw (p θ)) : IsLaw (mixture w p) := by
  refine ⟨mixture_nonneg hw.1 fun θ ↦ (hp θ).1, ?_⟩
  simp only [mixture]
  rw [sum_comm]
  simp_rw [← mul_sum, (hp _).2, mul_one]
  exact hw.2

/-- Averaging the log ratios to `q` over the prior gives the mutual information and the log ratio
of the mixture to `q`. -/
theorem sum_mul_excess (w : Θ → ℝ) (p : Θ → Ω → ℝ) (q : Ω → ℝ) :
    ∑ θ, w θ * excess (p θ) q = information w p + excess (mixture w p) q := by
  have h1 : ∀ θ, excess (p θ) q = -∑ ω, negMulLog (p θ ω) - ∑ ω, p θ ω * log (q ω) := fun θ ↦ by
    rw [excess, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ ↦ by rw [negMulLog]; ring
  have h2 : excess (mixture w p) q =
      -∑ ω, negMulLog (mixture w p ω) - ∑ ω, mixture w p ω * log (q ω) := by
    rw [excess, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ ↦ by rw [negMulLog]; ring
  have h3 : ∑ ω, mixture w p ω * log (q ω) = ∑ θ, w θ * ∑ ω, p θ ω * log (q ω) := by
    simp_rw [mixture, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun ω _ ↦ by ring
  rw [h2, h3, information]
  simp_rw [h1, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
  ring

/-- No single `q` keeps the average log ratio below the mutual information. -/
theorem information_le {w : Θ → ℝ} {p : Θ → Ω → ℝ} {q : Ω → ℝ} (hw : IsLaw w)
    (hp : ∀ θ, IsLaw (p θ)) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω ≤ 1)
    (hs : ∀ θ, IsSolvent (p θ) q) : information w p ≤ ∑ θ, w θ * excess (p θ) q := by
  rw [sum_mul_excess]
  have h : 0 ≤ excess (mixture w p) q := by
    refine excess_nonneg (mixture_mem hw hp) hq hq1 fun ω h ↦ ?_
    obtain ⟨θ, -, hθ⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Θ ↦ (0 : ℝ))
      (g := fun θ ↦ w θ * p θ ω) (by simpa [mixture] using h)
    exact hs θ ω (pos_of_mul_pos_right hθ (hw.1 θ))
  linarith

/-- Every payoff falls short by at least the mutual information in some scenario. -/
theorem exists_information_le_shortfall {price W : Ω → ℝ} {w : Θ → ℝ} {p : Θ → Ω → ℝ}
    (hprice : ∀ ω, 0 < price ω) (hw : IsLaw w) (hp : ∀ θ, IsLaw (p θ))
    (hW : IsAffordable price W) (hs : ∀ θ, IsSolvent (p θ) W) :
    ∃ θ, information w p ≤ bestGrowth price (p θ) - growth (p θ) W := by
  by_contra! h
  have h1 := information_le hw hp (fun ω ↦ mul_nonneg (hprice ω).le (hW.1 ω)) hW.2
    fun θ ↦ isSolvent_mul hprice (hs θ)
  simp_rw [← bestGrowth_sub_growth hprice (hp _).1 (hs _)] at h1
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ univ, 0 < w θ := by
    by_contra! h0
    have := sum_nonpos h0
    rw [hw.2] at this
    linarith
  have h2 : ∑ θ, w θ * (bestGrowth price (p θ) - growth (p θ) W) < ∑ θ, w θ * information w p :=
    sum_lt_sum (fun θ _ ↦ mul_le_mul_of_nonneg_left (h θ).le (hw.1 θ))
      ⟨θ, mem_univ θ, mul_lt_mul_of_pos_left (h θ) hθ⟩
  rw [← sum_mul, hw.2, one_mul] at h2
  linarith

theorem continuous_information (p : Θ → Ω → ℝ) : Continuous fun w ↦ information w p := by
  unfold information mixture
  fun_prop

/-- Some prior has the largest mutual information. -/
theorem exists_information_max [Nonempty Θ] (p : Θ → Ω → ℝ) :
    ∃ w : Θ → ℝ, IsLaw w ∧ ∀ v, IsLaw v → information v p ≤ information w p := by
  classical
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  obtain ⟨w, hw, hmax⟩ := isCompact_isLaw.exists_isMaxOn
    ⟨_, isLaw_single θ⟩ (continuous_information p).continuousOn
  exact ⟨w, hw, fun v hv ↦ hmax hv⟩

/-- At a prior with the largest mutual information the mixture is within it of every scenario. -/
theorem excess_mixture_le {w : Θ → ℝ} {p : Θ → Ω → ℝ} (hw : IsLaw w)
    (hp : ∀ θ, IsLaw (p θ))
    (hmax : ∀ v, IsLaw v → information v p ≤ information w p) (θ : Θ) :
    IsSolvent (p θ) (mixture w p) ∧ excess (p θ) (mixture w p) ≤ information w p := by
  classical
  set I := information w p
  let v : ℝ → Θ → ℝ := fun t ↦ (1 - t) • w + t • Pi.single θ 1
  let q : ℝ → Ω → ℝ := fun t ↦ mixture (v t) p
  have hv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IsLaw (v t) := fun t ht ↦
    isLaw_mix hw (isLaw_single θ) ht.1.le ht.2
  have hvθ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ≤ v t θ := fun t ht ↦ by
    have := mul_nonneg (sub_nonneg.2 ht.2) (hw.1 θ)
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    linarith
  have hqθ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IsSolvent (p θ) (q t) := fun t ht ω h ↦
    (mul_pos (ht.1.trans_le (hvθ t ht)) h).trans_le
      (mul_le_mixture (hv t ht).1 (fun θ ↦ (hp θ).1) θ ω)
  have hqc : Continuous q := by
    refine continuous_pi fun ω ↦ ?_
    simp only [q, v, mixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hq0 : q 0 = mixture w p := by simp [q, v]
  -- along the way from `w` to the scenario the bound holds
  have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1, excess (p θ) (q t) ≤ I := by
    intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hqt := mixture_mem (hv t ht') hp
    have hself : excess (mixture (v t) p) (q t) = 0 := by simp [excess, q]
    have h1 := sum_mul_excess (v t) p (q t)
    rw [hself, add_zero] at h1
    have h2 : ∑ θ', v t θ' * excess (p θ') (q t) =
        (1 - t) * ∑ θ', w θ' * excess (p θ') (q t) + t * excess (p θ) (q t) := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun _ _ ↦ by ring
      · rw [sum_eq_single θ (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
        simp
    have h3 : I ≤ ∑ θ', w θ' * excess (p θ') (q t) := by
      rw [sum_mul_excess]
      have : 0 ≤ excess (mixture w p) (q t) := by
        refine excess_nonneg (mixture_mem hw hp) hqt.1 hqt.2.le fun ω h ↦ ?_
        have e : q t ω = (1 - t) * mixture w p ω + t * p θ ω := by
          simp only [q, v, mixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            sum_add_distrib, mul_sum]
          congr 1
          · exact sum_congr rfl fun _ _ ↦ by ring
          · rw [sum_eq_single θ (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
            simp
        rw [e]
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht.2) h)
          (mul_nonneg ht.1.le ((hp θ).1 ω))
      linarith
    have h4 := hmax _ (hv t ht')
    have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 ht.2.le)
    have h6 : t * excess (p θ) (q t) ≤ t * I := by linarith
    exact le_of_mul_le_mul_left h6 ht.1
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 (mixture w p)) :=
    hq0 ▸ (hqc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- so the mixture cannot vanish where the scenario does not
  have hsolv : IsSolvent (p θ) (mixture w p) := by
    intro ω hω
    have hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        exp (-((I + ∑ ω, negMulLog (p θ ω)) / p θ ω)) ≤ q t ω := by
      intro t ht
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hqt := mixture_mem (hv t ht') hp
      have hle : ∀ ω', 0 ≤ p θ ω' * -log (q t ω') := fun ω' ↦
        mul_nonneg ((hp θ).1 ω') (neg_nonneg.2 (log_nonpos (hqt.1 ω')
          (hqt.2 ▸ single_le_sum (fun i _ ↦ hqt.1 i) (mem_univ ω'))))
      have h1 := single_le_sum (fun ω' _ ↦ hle ω') (mem_univ ω)
      have h2 : ∑ ω', p θ ω' * -log (q t ω') =
          excess (p θ) (q t) + ∑ ω', negMulLog (p θ ω') := by
        rw [excess, ← sum_add_distrib]
        exact sum_congr rfl fun ω' _ ↦ by rw [negMulLog]; ring
      have h3 := key t ht
      rw [← le_log_iff_exp_le (hqθ t ht' ω hω), neg_le, le_div_iff₀ hω]
      linarith
    exact (exp_pos _).trans_le (ge_of_tendsto (tendsto_pi_nhds.1 hlim ω) (hev.mono hb))
  refine ⟨hsolv, le_of_tendsto (f := fun t ↦ excess (p θ) (q t)) ?_ (hev.mono key)⟩
  refine tendsto_finsetSum _ fun ω _ ↦ ?_
  rcases ((hp θ).1 ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact ((((tendsto_pi_nhds.1 hlim ω).log (hsolv ω h0).ne').const_sub _).const_mul _)

/-- The least shortfall which one payoff can guarantee in all scenarios is the largest mutual
information between scenario and state. The prices do not enter. -/
theorem exists_isLeast_shortfall [Nonempty Θ] {price : Ω → ℝ} {p : Θ → Ω → ℝ}
    (hprice : ∀ ω, 0 < price ω) (hp : ∀ θ, IsLaw (p θ)) :
    ∃ w : Θ → ℝ, IsLaw w ∧ (∀ v, IsLaw v → information v p ≤ information w p) ∧
      IsLeast {c | ∃ W, IsAffordable price W ∧ (∀ θ, IsSolvent (p θ) W) ∧
        ∀ θ, bestGrowth price (p θ) - growth (p θ) W ≤ c} (information w p) := by
  obtain ⟨w, hw, hmax⟩ := exists_information_max p
  have h := excess_mixture_le hw hp hmax
  have hm := mixture_mem hw hp
  refine ⟨w, hw, hmax, ⟨fun ω ↦ mixture w p ω / price ω, isAffordable_div hprice hm.1 hm.2.le,
    fun θ ω hω ↦ div_pos ((h θ).1 ω hω) (hprice ω), fun θ ↦ ?_⟩, ?_⟩
  · rw [bestGrowth_sub_growth_div hprice (hp θ).1 (h θ).1]
    exact (h θ).2
  · rintro c ⟨W, hW, hs, hc⟩
    obtain ⟨θ, hθ⟩ := exists_information_le_shortfall hprice hw hp hW hs
    exact hθ.trans (hc θ)

/-- Splitting the money evenly over the scenarios' best payoffs loses at most the log of their
number. -/
theorem exists_shortfall_le_log_card [Nonempty Θ] {price : Ω → ℝ} {p : Θ → Ω → ℝ}
    (hprice : ∀ ω, 0 < price ω) (hp : ∀ θ, IsLaw (p θ)) :
    ∃ W, IsAffordable price W ∧ (∀ θ, IsSolvent (p θ) W) ∧
      ∀ θ, bestGrowth price (p θ) - growth (p θ) W ≤ log (Fintype.card Θ) := by
  have hm : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  let w : Θ → ℝ := fun _ ↦ (Fintype.card Θ : ℝ)⁻¹
  have hw : IsLaw w := ⟨fun _ ↦ (inv_pos.2 hm).le, by simp [w, hm.ne']⟩
  have hq := mixture_mem hw hp
  have hle : ∀ θ ω, (Fintype.card Θ : ℝ)⁻¹ * p θ ω ≤ mixture w p ω := fun θ ω ↦
    mul_le_mixture hw.1 (fun θ ↦ (hp θ).1) θ ω
  have hs : ∀ θ, IsSolvent (p θ) (mixture w p) := fun θ ω h ↦
    (mul_pos (inv_pos.2 hm) h).trans_le (hle θ ω)
  refine ⟨fun ω ↦ mixture w p ω / price ω, isAffordable_div hprice hq.1 hq.2.le,
    fun θ ω h ↦ div_pos (hs θ ω h) (hprice ω), fun θ ↦ ?_⟩
  rw [bestGrowth_sub_growth_div hprice (hp θ).1 (hs θ)]
  calc excess (p θ) (mixture w p) ≤ ∑ ω, p θ ω * log (Fintype.card Θ) := by
        refine sum_le_sum fun ω _ ↦ ?_
        rcases ((hp θ).1 ω).eq_or_lt with h0 | h0
        · simp [← h0]
        · refine mul_le_mul_of_nonneg_left ?_ h0.le
          have := log_le_log (mul_pos (inv_pos.2 hm) h0) (hle θ ω)
          rw [log_mul (inv_pos.2 hm).ne' h0.ne', log_inv] at this
          linarith
    _ = log (Fintype.card Θ) := by rw [← sum_mul, (hp θ).2, one_mul]

/-- When no state is possible in two scenarios, every payoff loses the log of their number in one
of them. -/
theorem exists_log_card_le_shortfall [Nonempty Θ] {price W : Ω → ℝ} {p : Θ → Ω → ℝ}
    (hprice : ∀ ω, 0 < price ω) (hp : ∀ θ, IsLaw (p θ))
    (hd : ∀ θ θ' ω, 0 < p θ ω → 0 < p θ' ω → θ = θ')
    (hW : IsAffordable price W) (hs : ∀ θ, IsSolvent (p θ) W) :
    ∃ θ, log (Fintype.card Θ) ≤ bestGrowth price (p θ) - growth (p θ) W := by
  have hm : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  let w : Θ → ℝ := fun _ ↦ (Fintype.card Θ : ℝ)⁻¹
  have hw : IsLaw w := ⟨fun _ ↦ (inv_pos.2 hm).le, by simp [w, hm.ne']⟩
  have hI : information w p = log (Fintype.card Θ) := by
    have h : ∀ ω, negMulLog (mixture w p ω) =
        ∑ θ, w θ * negMulLog (p θ ω) + mixture w p ω * log (Fintype.card Θ) := by
      intro ω
      by_cases h0 : ∃ θ, 0 < p θ ω
      · obtain ⟨θ, hθ⟩ := h0
        have hz : ∀ b ∈ univ, b ≠ θ → p b ω = 0 := fun b _ hb ↦
          (((hp b).1 ω).eq_or_lt.resolve_right fun hb' ↦ hb (hd b θ ω hb' hθ)).symm
        have e1 : mixture w p ω = (Fintype.card Θ : ℝ)⁻¹ * p θ ω :=
          sum_eq_single θ (fun b hb hbθ ↦ by simp [hz b hb hbθ]) (by simp)
        have e2 : ∑ θ, w θ * negMulLog (p θ ω) = (Fintype.card Θ : ℝ)⁻¹ * negMulLog (p θ ω) :=
          sum_eq_single θ (fun b hb hbθ ↦ by simp [hz b hb hbθ]) (by simp)
        rw [e1, e2, negMulLog_mul, negMulLog, log_inv]
        ring
      · push Not at h0
        have hz : ∀ θ, p θ ω = 0 := fun θ ↦ le_antisymm (h0 θ) ((hp θ).1 ω)
        simp [mixture, hz]
    rw [information, sum_congr rfl fun ω _ ↦ h ω, sum_add_distrib, sum_comm, ← sum_mul,
      (mixture_mem hw hp).2]
    simp_rw [mul_sum]
    ring
  rw [← hI]
  exact exists_information_le_shortfall hprice hw hp hW hs

/-! ### Independent rounds -/

variable {n : ℕ}

/-- Independent rounds multiply the chances. -/
theorem isLaw_prod {p : Ω → ℝ} (hp : IsLaw p) : IsLaw fun x : Fin n → Ω ↦ ∏ i, p (x i) := by
  classical
  refine ⟨fun x ↦ prod_nonneg fun i _ ↦ hp.1 _, ?_⟩
  have h := prod_univ_sum (fun _ : Fin n ↦ (univ : Finset Ω)) fun _ ω ↦ p ω
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [hp.2]

/-- The mean over independent rounds of a function of one round. -/
theorem sum_prod_mul_apply {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) (f : Ω → ℝ) (i : Fin n) :
    ∑ x : Fin n → Ω, (∏ j, p (x j)) * f (x i) = ∑ ω, p ω * f ω := by
  classical
  have h := prod_univ_sum (fun _ : Fin n ↦ (univ : Finset Ω))
    fun j ω ↦ p ω * if j = i then f ω else 1
  rw [Fintype.piFinset_univ] at h
  calc ∑ x : Fin n → Ω, (∏ j, p (x j)) * f (x i)
      = ∑ x : Fin n → Ω, ∏ j, p (x j) * (if j = i then f (x j) else 1) :=
        sum_congr rfl fun x _ ↦ by
          rw [prod_mul_distrib, prod_ite_eq' univ i fun j ↦ f (x j)]
          simp only [mem_univ, ite_true]
    _ = ∏ j : Fin n, ∑ ω, p ω * (if j = i then f ω else 1) := h.symm
    _ = ∑ ω, p ω * f ω := by
        rw [prod_eq_single i (fun j _ hj ↦ by simp [hj, hp]) (by simp)]
        simp

/-- Over independent rounds in a known scenario the best growth adds up. -/
theorem bestGrowth_rounds {price p : Ω → ℝ} (hprice : ∀ ω, 0 < price ω)
    (hp : IsLaw p) :
    bestGrowth (fun x : Fin n → Ω ↦ ∏ i, price (x i)) (fun x ↦ ∏ i, p (x i)) =
      n * bestGrowth price p := by
  have h : ∀ x : Fin n → Ω, (∏ i, p (x i)) * log ((∏ i, p (x i)) / ∏ i, price (x i)) =
      ∑ i, (∏ j, p (x j)) * log (p (x i) / price (x i)) := by
    intro x
    by_cases h0 : ∏ i, p (x i) = 0
    · simp [h0]
    · rw [← prod_div_distrib, log_prod fun i hi ↦
        div_ne_zero (prod_ne_zero_iff.1 h0 i hi) (hprice _).ne', mul_sum]
  simp only [bestGrowth]
  rw [sum_congr rfl fun x _ ↦ h x, sum_comm]
  simp [sum_prod_mul_apply hp.2 fun ω ↦ log (p ω / price ω)]

/-- Over any number of independent rounds, one plan loses in total at most the log of the number
of scenarios. A plan here is a payoff on whole histories, as every self-financing strategy in a
complete market gives. -/
theorem exists_shortfall_rounds_le [Nonempty Θ] {price : Ω → ℝ} {p : Θ → Ω → ℝ}
    (hprice : ∀ ω, 0 < price ω) (hp : ∀ θ, IsLaw (p θ)) (n : ℕ) :
    ∃ W : (Fin n → Ω) → ℝ, IsAffordable (fun x ↦ ∏ i, price (x i)) W ∧
      (∀ θ, IsSolvent (fun x ↦ ∏ i, p θ (x i)) W) ∧
      ∀ θ, n * bestGrowth price (p θ) - log (Fintype.card Θ) ≤
        growth (fun x ↦ ∏ i, p θ (x i)) W := by
  obtain ⟨W, hW, hs, h⟩ := exists_shortfall_le_log_card (Θ := Θ)
    (price := fun x : Fin n → Ω ↦ ∏ i, price (x i)) (p := fun θ x ↦ ∏ i, p θ (x i))
    (fun x ↦ prod_pos fun i _ ↦ hprice _) fun θ ↦ isLaw_prod (hp θ)
  refine ⟨W, hW, hs, fun θ ↦ ?_⟩
  have := h θ
  rw [bestGrowth_rounds hprice (hp θ)] at this
  linarith

/-! ### A coin with an unknown better side -/

/-- At even odds, when a coin shows one side with chance `a` and it is unknown which, every way to
split the money has nonpositive growth in one of the two cases. Knowing the side would earn
`log 2 - binEntropy a`, so the doubt costs the whole edge. -/
theorem coin_growth_nonpos (a : ℝ) {W : Fin 2 → ℝ} (hW : IsAffordable (fun _ ↦ 1 / 2) W)
    (hs : ∀ ω, 0 < W ω) : growth ![a, 1 - a] W ≤ 0 ∨ growth ![1 - a, a] W ≤ 0 := by
  have h1 : log (W 0) + log (W 1) ≤ 0 := by
    have hc := hW.2
    rw [Fin.sum_univ_two] at hc
    have := log_le_sub_one_of_pos (hs 0)
    have := log_le_sub_one_of_pos (hs 1)
    linarith
  by_contra! h
  obtain ⟨h2, h3⟩ := h
  simp only [growth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
  linarith

/-- Knowing the better side earns `log 2 - binEntropy a` per round. -/
theorem coin_bestGrowth {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    bestGrowth (fun _ ↦ 1 / 2) ![a, 1 - a] = log 2 - binEntropy a := by
  have hb : 0 < 1 - a := by linarith
  simp only [bestGrowth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
  rw [log_div ha.ne' (by norm_num), log_div hb.ne' (by norm_num), one_div, log_inv]
  ring

end MathFinLib.ScenarioCost
