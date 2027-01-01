/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The price of exercise notice over many dates, without a dominating law

The state is a stock move in `{-1,0,1}` together with a signal in `[0,1]`. The stock stays put for
`m ≥ 1` dates and then makes one move, about which every law of the state is allowed. An American
claim pays `1/2` in cash if exercised before the last date, and otherwise the digital which pays one
if the stock did not move. That digital is quoted at `1/2`.

Nothing is learnt before the last date, and every exercise date is worth exactly `1/2` under every
pricing law calibrated to the quote. The least capital of a hedge, which learns of exercise only
when it happens, is `3/4`. By the American duality there are therefore calibrated pricing laws of
the exercise-time market worth more than `3/4 - ε`. No probability law dominates the priors.

## Main results

* `no_dominating_probability`: the priors over the whole horizon are not dominated.
* `american_capital`: the least capital of a notice-adapted semistatic hedge is `3/4`.
* `exercise_date_value`: each exercise date is worth `1/2` under each calibrated pricing law.
* `exists_notice_pricing_law`: calibrated laws with exercise notices approach `3/4`.

## References

* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], Theorem 2.2.

## Tags

American option, exercise notices, nondominated priors, digital option, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.NondominatedAmericanHorizon

open MeasureTheory ProbabilityTheory Set Nondominated
open scoped ENNReal InnerProductSpace

/-- The labels `0, 1, 2` are the down, flat and up moves; the interval is an untraded signal. -/
abbrev State := Fin 3 × unitInterval

/-- The state in which the stock does not move. -/
noncomputable def still : State := (1, 0)

/-- The stock increment of a state. -/
noncomputable def move (ω : State) : ℝ := if ω.1 = 0 then -1 else if ω.1 = 1 then 0 else 1

/-- The Dirac law of the still state. -/
noncomputable def stillLaw : ProbabilityMeasure State := ⟨Measure.dirac still, inferInstance⟩

/-- Before date `m` the state is still; from date `m` on every law is allowed. -/
def graph (m t : ℕ) : Set ((Fin t → State) × ProbabilityMeasure State) :=
  {p | t < m → p.2 = stillLaw}

/-- The traded increment at each date. -/
noncomputable def gains (t : ℕ) (p : (Fin t → State) × State) : ℝ := move p.2

/-- The payoff net of its quote `1/2` of the digital on the last move. -/
noncomputable def quote (m : ℕ) (_ : Fin 1) (ω : Fin (m + 1) → State) : ℝ :=
  if (ω (Fin.last m)).1 = 1 then 1 / 2 else -(1 / 2)

/-- Cash `1/2` before the last date, and the digital on the last move at the last date. -/
noncomputable def claim (m : ℕ) (d : Fin (m + 1)) (ω : Fin (m + 1) → State) : ℝ :=
  if d = Fin.last m then (if (ω (Fin.last m)).1 = 1 then 1 else 0) else 1 / 2

/-- The path which is still until date `m` and then moves to `w`. -/
noncomputable def path (m : ℕ) (w : State) : Fin (m + 1) → State := Fin.snoc (fun _ ↦ still) w

private theorem path_last (m : ℕ) (w : State) : path m w (Fin.last m) = w := Fin.snoc_last _ _

private theorem measurable_move : Measurable move :=
  (measurable_of_finite (fun s : Fin 3 ↦ if s = 0 then (-1 : ℝ) else if s = 1 then 0 else 1)).comp
    measurable_fst

private theorem analytic_graph (m t : ℕ) : IsMeasurableAnalytic (graph m t) := by
  refine MeasurableSet.isMeasurableAnalytic ?_
  by_cases h : t < m
  · have he : graph m t = Prod.snd ⁻¹' {stillLaw} := by
      ext p
      exact ⟨fun hp ↦ hp h, fun hp _ ↦ hp⟩
    rw [he]
    exact measurable_snd (measurableSet_singleton _)
  · have he : graph m t = univ := eq_univ_of_forall fun _ h' ↦ (h h').elim
    rw [he]
    exact MeasurableSet.univ

private theorem graph_nonempty (m t : ℕ) (a : Fin t → State) :
    ({R | (a, R) ∈ graph m t} : Set (ProbabilityMeasure State)).Nonempty :=
  ⟨stillLaw, fun _ ↦ rfl⟩

private theorem graph_directed (m t : ℕ) (a : Fin t → State) :
    DirectedOn (fun P R : ProbabilityMeasure State ↦ (P : Measure State) ≪ (R : Measure State))
      {R | (a, R) ∈ graph m t} := by
  by_cases h : t < m
  · intro P hP Q hQ
    refine ⟨P, hP, Measure.AbsolutelyContinuous.rfl, ?_⟩
    have h1 : P = stillLaw := hP h
    have h2 : Q = stillLaw := hQ h
    change (Q : Measure State) ≪ (P : Measure State)
    rw [h1, h2]
  · have he : {R : ProbabilityMeasure State | (a, R) ∈ graph m t} =
        {P : ProbabilityMeasure State |
          ∀ᵐ ω ∂(P : Measure State), ω ∈ (univ : Set State)} := by
      ext R
      exact ⟨fun _ ↦ ae_of_all _ fun _ ↦ mem_univ _, fun _ h' ↦ (h h').elim⟩
    rw [he]
    exact directedOn_carriedBy univ

private theorem ae_still {m n : ℕ} (hn : n ≤ m) {P : ProbabilityMeasure (Fin n → State)}
    (hP : P ∈ productPriors (graph m) n) :
    ∀ᵐ a ∂(P : Measure (Fin n → State)), a = fun _ ↦ still := by
  induction n with
  | zero => exact ae_of_all _ fun a ↦ Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨S, ⟨Q, hQ, κ, _, hκ, hS⟩, rfl⟩ := hP
    refine (snocEquiv State n).measurableEmbedding.ae_map_iff.2 ?_
    rw [hS]
    refine (Measure.ae_compProd_iff ((snocEquiv State n).measurable
      (measurableSet_singleton _))).2 ?_
    filter_upwards [ih (Nat.le_of_succ_le hn) hQ, hκ] with a ha hk
    have hk' : κ a = Measure.dirac still :=
      congrArg (fun r : ProbabilityMeasure State ↦ (r : Measure State)) (hk (Nat.lt_of_succ_le hn))
    rw [hk', ae_dirac_eq, Filter.eventually_pure, snocEquiv_apply, ha]
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

private theorem ae_path {m : ℕ} {P : ProbabilityMeasure (Fin (m + 1) → State)}
    (hP : P ∈ productPriors (graph m) (m + 1)) :
    ∀ᵐ ω ∂(P : Measure (Fin (m + 1) → State)), ∃ w, ω = path m w := by
  obtain ⟨S, ⟨Q, hQ, κ, _, -, hS⟩, rfl⟩ := hP
  refine (snocEquiv State m).measurableEmbedding.ae_map_iff.2 ?_
  rw [hS]
  have h : ∀ᵐ p ∂((Q : Measure (Fin m → State)) ⊗ₘ κ), p.1 = fun _ ↦ still := by
    refine (Measure.ae_compProd_iff (measurable_fst (measurableSet_singleton _))).2 ?_
    exact (ae_still le_rfl hQ).mono fun a ha ↦ ae_of_all _ fun _ ↦ ha
  exact h.mono fun p hp ↦ ⟨p.2, by rw [snocEquiv_apply, hp, path]⟩

private theorem dirac_still_mem {m n : ℕ} (hn : n ≤ m) :
    (⟨Measure.dirac fun _ ↦ still, inferInstance⟩ : ProbabilityMeasure (Fin n → State)) ∈
      productPriors (graph m) n := by
  induction n with
  | zero => exact mem_univ _
  | succ n ih =>
    let Q : ProbabilityMeasure (Fin n → State) := ⟨Measure.dirac fun _ ↦ still, inferInstance⟩
    let κ : Kernel (Fin n → State) State := Kernel.const _ (Measure.dirac still)
    refine ⟨⟨(Q : Measure (Fin n → State)) ⊗ₘ κ, inferInstance⟩,
      ⟨Q, ih (Nat.le_of_succ_le hn), κ, inferInstance, ae_of_all _ fun _ _ ↦ rfl, rfl⟩, ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.dirac (fun _ : Fin n ↦ still) ⊗ₘ κ).map (snocEquiv State n) =
      Measure.dirac fun _ ↦ still
    rw [Measure.compProd_const, Measure.dirac_prod_dirac,
      Measure.map_dirac' (snocEquiv State n).measurable]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

private theorem dirac_path_mem (m : ℕ) (w : State) :
    (⟨Measure.dirac (path m w), inferInstance⟩ : ProbabilityMeasure (Fin (m + 1) → State)) ∈
      productPriors (graph m) (m + 1) := by
  let Q : ProbabilityMeasure (Fin m → State) := ⟨Measure.dirac fun _ ↦ still, inferInstance⟩
  let κ : Kernel (Fin m → State) State := Kernel.const _ (Measure.dirac w)
  refine ⟨⟨(Q : Measure (Fin m → State)) ⊗ₘ κ, inferInstance⟩,
    ⟨Q, dirac_still_mem le_rfl, κ, inferInstance,
      ae_of_all _ fun _ h ↦ (lt_irrefl m h).elim, rfl⟩, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.dirac (fun _ : Fin m ↦ still) ⊗ₘ κ).map (snocEquiv State m) =
    Measure.dirac (path m w)
  rw [Measure.compProd_const, Measure.dirac_prod_dirac,
    Measure.map_dirac' (snocEquiv State m).measurable]
  rfl

/-- An event holds quasi-surely over the horizon exactly when it holds on every path. -/
private theorem qs_iff_paths (m : ℕ) {p : (Fin (m + 1) → State) → Prop} :
    (∀ P ∈ productPriors (graph m) (m + 1), ∀ᵐ ω ∂(P : Measure (Fin (m + 1) → State)), p ω) ↔
      ∀ w, p (path m w) := by
  refine ⟨fun h w ↦ ?_, fun h P hP ↦ (ae_path hP).mono fun ω ⟨w, hw⟩ ↦ hw ▸ h w⟩
  have h' := h _ (dirac_path_mem m w)
  change ∀ᵐ ω ∂Measure.dirac (path m w), p ω at h'
  simpa only [ae_dirac_eq, Filter.eventually_pure] using h'

/-- No probability law dominates the priors over the whole horizon. -/
theorem no_dominating_probability (m : ℕ) (R : ProbabilityMeasure (Fin (m + 1) → State)) :
    ¬ ∀ P ∈ productPriors (graph m) (m + 1),
      (P : Measure (Fin (m + 1) → State)) ≪ (R : Measure (Fin (m + 1) → State)) := by
  intro h
  let A : Set (Fin (m + 1) → State) :=
    {ω | (R : Measure (Fin (m + 1) → State)) {ω} ≠ 0}
  have hA : A.Countable := countable_setOf_measure_singleton_ne_zero _
  have hall (u : unitInterval) : path m (1, u) ∈ A := by
    intro hzero
    have hw := h _ (dirac_path_mem m (1, u)) hzero
    change Measure.dirac (path m (1, u)) {path m (1, u)} = 0 at hw
    rw [Measure.dirac_apply_of_mem (mem_singleton _)] at hw
    exact one_ne_zero hw
  have hc : (Set.Icc (0 : ℝ) 1).Countable := by
    apply (hA.image (fun ω : Fin (m + 1) → State ↦ ((ω (Fin.last m)).2 : ℝ))).mono
    intro u hu
    let v : unitInterval := ⟨u, hu⟩
    exact ⟨path m (1, v), hall v, by simp only [path_last, v]⟩
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real zero_lt_one] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

private theorem gain_path (m : ℕ) (H : ∀ t, (Fin t → State) → ℝ) (w : State) :
    gain gains H (m + 1) (path m w) = H m (fun _ ↦ still) * move w := by
  have h0 : gain gains H m (fun _ ↦ still) = 0 := by
    rw [gain_eq_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have : move still = 0 := by simp [move, still]
    simp only [gains, this, inner_zero_right]
  rw [path, gain_snoc, h0, zero_add]
  simp [gains, RCLike.inner_apply, mul_comm]

private theorem measurable_quote (m : ℕ) (i : Fin 1) : Measurable (quote m i) :=
  (measurable_of_finite (fun s : Fin 3 ↦ if s = 1 then (1 / 2 : ℝ) else -(1 / 2))).comp
    (measurable_pi_apply (Fin.last m)).fst

private theorem abs_quote_le (m : ℕ) (i : Fin 1) (ω : Fin (m + 1) → State) :
    |quote m i ω| ≤ 1 / 2 := by
  unfold quote
  split_ifs <;> norm_num

private theorem measurable_claim (m : ℕ) (d : Fin (m + 1)) : Measurable (claim m d) := by
  unfold claim
  split_ifs
  · exact (measurable_of_finite (fun s : Fin 3 ↦ if s = 1 then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (Fin.last m)).fst
  · exact measurable_const

private theorem abs_claim_le (m : ℕ) (d : Fin (m + 1)) (ω : Fin (m + 1) → State) :
    |claim m d ω| ≤ 1 := by
  unfold claim
  split_ifs <;> norm_num

private theorem noArbitrage (m : ℕ) :
    Nondominated.NoSemistaticArbitrage (graph m) gains (m + 1) (quote m) := by
  intro h H _ hq
  have hpos := (qs_iff_paths m).1 hq
  refine (qs_iff_paths m).2 ?_
  simp only [gain_path, Fin.sum_univ_one, quote, path_last] at hpos ⊢
  have h0 := hpos (0, 0)
  have h1 := hpos (1, 0)
  have h2 := hpos (2, 0)
  norm_num [move] at h0 h1 h2
  have hh : h 0 = 0 := by linarith only [h0, h1, h2]
  have hH : H m (fun _ ↦ still) = 0 := by linarith only [h0, h2, hh]
  intro w
  rw [hh, hH, zero_mul, zero_mul, add_zero]

/-- **The least capital of a notice-adapted hedge is `3/4`**, over any number `m + 1 ≥ 2` of
dates. Half a unit of the quoted digital and no stock trading attain it. -/
theorem american_capital (k : ℕ) :
    IsLeast {x | AmericanSuperhedges (graph (k + 1)) gains (k + 1) (quote (k + 1))
      (claim (k + 1)) x} (3 / 4) := by
  constructor
  · refine ⟨fun _ ↦ 1 / 2, fun _ _ _ ↦ 0, fun _ _ ↦ @measurable_const ℝ _ _
      (universalCompletion _) 0, fun _ _ _ _ _ ↦ rfl, fun d P _ ↦ ae_of_all _ fun ω ↦ ?_⟩
    have hg : gain gains (fun _ _ ↦ (0 : ℝ)) (k + 1 + 1) ω = 0 := by
      rw [gain_eq_sum]
      exact Finset.sum_eq_zero fun _ _ ↦ inner_zero_left _
    rw [hg, Fin.sum_univ_one]
    unfold claim quote
    split_ifs <;> norm_num
  · rintro x ⟨h, H, -, -, hhedge⟩
    have hd := (qs_iff_paths (k + 1)).1 (hhedge 0)
    have hl := (qs_iff_paths (k + 1)).1 (hhedge (Fin.last (k + 1)))
    have h0 : (0 : Fin (k + 1 + 1)) ≠ Fin.last (k + 1) := by
      rw [Ne, Fin.ext_iff]
      simp
    have hdown := hd (0, 0)
    have hup := hd (2, 0)
    have hflat := hl (1, 0)
    simp only [gain_path, claim, ite_eq_right h0, Fin.sum_univ_one, quote, path_last] at hdown hup
    simp only [gain_path, claim, ite_true, Fin.sum_univ_one, quote, path_last] at hflat
    norm_num [move] at hdown hup hflat
    linarith only [hdown, hup, hflat]

/-- Every exercise date is worth `1/2` under every pricing law calibrated to the quote. Nothing is
learnt before the last date, so an exercise rule without notice is a choice of date. -/
theorem exercise_date_value (m : ℕ) {S : ProbabilityMeasure (Fin (m + 1) → State)}
    (hS : S ∈ calibratedPricing (graph m) gains (m + 1) (quote m)) (d : Fin (m + 1)) :
    ∫ ω, claim m d ω ∂(S : Measure (Fin (m + 1) → State)) = 1 / 2 := by
  by_cases hd : d = Fin.last m
  · have he : claim m d = fun ω ↦ quote m 0 ω + 1 / 2 := by
      funext ω
      unfold claim quote
      rw [ite_eq_left hd]
      split_ifs <;> norm_num
    have hI : Integrable (quote m 0) (S : Measure (Fin (m + 1) → State)) :=
      .of_bound (measurable_quote m 0).aestronglyMeasurable (1 / 2)
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_quote_le m 0 ω)
    rw [he, integral_add hI (integrable_const _), hS.2 0, zero_add, integral_const,
      probReal_univ, one_smul]
  · have he : claim m d = fun _ ↦ (1 / 2 : ℝ) := funext fun ω ↦ ite_eq_right hd
    rw [he, integral_const, probReal_univ, one_smul]

/-- A pricing law calibrated to the quote exists, so the statement on exercise dates is not
vacuous. -/
theorem calibrated_nonempty (m : ℕ) :
    (calibratedPricing (graph m) gains (m + 1) (quote m)).Nonempty :=
  calibratedPricing_nonempty (analytic_graph m) (fun _ ↦ measurable_move.comp measurable_snd)
    (graph_nonempty m) (graph_directed m) (noArbitrage m) (measurable_quote m)
    (abs_quote_le m)

/-- The American duality gives calibrated pricing laws of the exercise-time market whose value of
the exercised payoff is within `ε` of `3/4`, above the value `1/2` of every exercise date. -/
theorem exists_notice_pricing_law (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ calibratedPricing (noticeGraph (graph (k + 1))) (noticeGain gains) (k + 1 + 1)
      (fun i ω ↦ quote (k + 1) i (marketPath ω)),
      3 / 4 - ε < ∫ ω, americanClaim (claim (k + 1)) ω
        ∂(S : Measure (Fin (k + 1 + 1) → State × Bool)) := by
  have hY (t : ℕ) : Measurable (gains t) := measurable_move.comp measurable_snd
  have hdual := isLeast_american_capital (analytic_graph (k + 1)) hY (graph_nonempty (k + 1))
    (graph_directed (k + 1)) (noArbitrage (k + 1)) (measurable_quote (k + 1))
    (abs_quote_le (k + 1)) (fun d ↦ (measurable_claim (k + 1) d).isUpperSemianalytic)
    (abs_claim_le (k + 1))
  have he := hdual.unique (american_capital k)
  have hne := calibratedPricing_nonempty
    (isMeasurableAnalytic_noticeGraph (analytic_graph (k + 1)))
    (Y := noticeGain gains)
    (fun t ↦ measurable_move.comp measurable_snd.fst)
    (noticeGraph_nonempty (graph_nonempty (k + 1)))
    (noticeGraph_directed (graph_directed (k + 1)))
    ((noArbitrage (k + 1)).notice (analytic_graph (k + 1)) (graph_nonempty (k + 1))
      (graph_directed (k + 1)))
    (fun i ↦ (measurable_quote (k + 1) i).comp (measurable_marketPath _))
    (fun i ω ↦ abs_quote_le (k + 1) i (marketPath ω))
  obtain ⟨_, ⟨S, hS, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _)
    (show 3 / 4 - ε < _ by rw [he]; exact sub_lt_self _ hε)
  exact ⟨S, hS, hlt⟩

end MathFinLib.Examples.NondominatedAmericanHorizon
