/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.StochasticIntegral.LocalMartingale
public import MathFinLib.Probability.Martingales.CompletedFiltration
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.StoppedProcessPaths

/-!
# Positive localization on finite horizons

With trivial initial information, a localizing sequence is eventually strictly positive
almost surely. Capping the remaining stops at a fixed positive horizon and making one null
modification gives positive, increasing stops reaching the horizon on every path. No
continuous-path or bounded-jump assumption is needed.

## Main results

* `ProbabilityTheory.IsLocalMartingale.exists_positive_stops_reaching_horizon`: each stopped
  process is a true martingale.

## Tags

local martingale, localization, càdlàg, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib Set Filter
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P]
  {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- Under trivial initial information, localizing a càdlàg local martingale on a positive
horizon can use positive bounded stops. The sequence is increasing and reaches the horizon
eventually on every path, after a null modification. Jumps need not be bounded. -/
theorem IsLocalMartingale.exists_positive_stops_reaching_horizon
    (h : IsLocalMartingale X 𝓕 P) (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hT : 0 < T)
    (h₀ : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 0] f → ∃ a : ℝ, f =ᵐ[P] fun _ ↦ a) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (τ n)) ∧
      (∀ n ω, 0 < τ n ω ∧ τ n ω ≤ T) ∧ (∀ ω, Monotone (τ · ω)) ∧
      (∀ ω, ∀ᶠ n in atTop, τ n ω = T) ∧
      ∀ n, Martingale (stoppedProcess X (τ n)) 𝓕 P := by
  classical
  obtain ⟨σ, hσ, hM⟩ := h
  have hpos : ∃ N, ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < σ N ω := by
    have hcase (n : ℕ) : (∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < σ n ω) ∨
        ∀ᵐ ω ∂P, σ n ω = 0 := by
      let A : Set Ω := {ω | σ n ω ≤ (0 : ℝ≥0)}
      have hA : MeasurableSet[𝓕 0] A := hσ.isStoppingTime n 0
      obtain ⟨a, he⟩ := h₀ (A.indicator fun _ ↦ 1) (stronglyMeasurable_const.indicator hA)
      by_cases hh : a = 0
      · left
        filter_upwards [he] with ω hω
        have hm : ω ∉ A := fun hm ↦ by simp [Set.indicator_of_mem hm, hh] at hω
        exact not_le.mp hm
      · right
        filter_upwards [he] with ω hω
        have hm : ω ∈ A := by
          by_contra hnot
          exact hh (by simpa [Set.indicator_of_notMem hnot, eq_comm] using hω)
        exact le_antisymm hm zero_le
    by_contra hnone
    have hz := ae_all_iff.2 fun n ↦ (hcase n).resolve_left (fun hn ↦ hnone ⟨n, hn⟩)
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hz, hσ.tendsto_top] with ω hω hlim
      have hev := hlim.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (0 : ℝ≥0)))
      obtain ⟨n, hn⟩ := hev.exists
      simp [hω n] at hn
    have hzero : P = 0 := by simpa using hfalse
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans (by simp [hzero]))
  obtain ⟨N, hN⟩ := hpos
  let E : Set Ω := {ω | (0 : WithTop ℝ≥0) < σ N ω ∧
    Monotone (σ · ω) ∧ Tendsto (σ · ω) atTop (𝓝 ⊤)}
  have hE : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [hN, hσ.mono, hσ.tendsto_top] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hEc : P Eᶜ = 0 := ae_iff.1 hE
  have hEm (t : ℝ≥0) : MeasurableSet[𝓕 t] E :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) hEc t).of_compl
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    if ω ∈ E then min (σ (N + n) ω) (T : WithTop ℝ≥0) else T
  have hτ (n : ℕ) : IsStoppingTime 𝓕 (τ n) := by
    intro t
    have hset : {ω | τ n ω ≤ t} =
        (E ∩ {ω | min (σ (N + n) ω) (T : WithTop ℝ≥0) ≤ t}) ∪
          (Eᶜ ∩ {ω : Ω | (T : WithTop ℝ≥0) ≤ t}) := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [τ, hω]
    rw [hset]
    exact ((hEm t).inter (((hσ.isStoppingTime (N + n)).min_const T) t)).union
      ((hEm t).compl.inter (MeasurableSet.const _))
  have hposτ (n : ℕ) (ω : Ω) : 0 < τ n ω ∧ τ n ω ≤ T := by
    by_cases hω : ω ∈ E
    · have hp := hω.1.trans_le (hω.2.1 (Nat.le_add_right N n))
      simp only [τ, ite_eq_left hω]
      exact ⟨lt_min hp (WithTop.coe_lt_coe.mpr hT), min_le_right _ _⟩
    · simp only [τ, ite_eq_right hω]
      exact ⟨WithTop.coe_lt_coe.mpr hT, le_rfl⟩
  have hmono (ω : Ω) : Monotone (τ · ω) := by
    intro i j hij
    by_cases hω : ω ∈ E
    · simp only [τ, ite_eq_left hω]
      exact min_le_min_right _ (hω.2.1 (Nat.add_le_add_left hij N))
    · simp only [τ, ite_eq_right hω]
      exact le_rfl
  have hreach (ω : Ω) : ∀ᶠ n in atTop, τ n ω = T := by
    by_cases hω : ω ∈ E
    · have hev := hω.2.2.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))
      filter_upwards [(tendsto_add_atTop_nat N).eventually hev] with n hn
      have hn' : (T : WithTop ℝ≥0) ≤ σ (N + n) ω := by
        simpa only [Nat.add_comm N n] using le_of_lt hn
      simp only [τ, ite_eq_left hω, min_eq_right hn']
    · exact .of_forall fun n ↦ ite_eq_right hω
  refine ⟨τ, hτ, hposτ, hmono, hreach, fun n ↦ ?_⟩
  refine Martingale.congr (martingale_min_of_martingale (hM (N + n)).1 T)
    (stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) (hτ n)) fun t ↦ ?_
  filter_upwards [hE] with ω hω
  have hp := hω.1.trans_le (hω.2.1 (Nat.le_add_right N n))
  change stoppedProcess (fun i ↦ {ω | ⊥ < σ (N + n) ω}.indicator (X i))
    (σ (N + n)) (min t T) ω = _
  simp only [stoppedProcess, WithTop.coe_min, Set.indicator_of_mem (s := {ω | ⊥ < σ (N + n) ω}) hp,
    τ, ite_eq_left hω, min_assoc]
  ac_rfl

end ProbabilityTheory
