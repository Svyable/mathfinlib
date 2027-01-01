/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.CriticalTransactionCost
public import MathFinLib.Probability.Analysis.FlatDecayFineGrid

/-!
# Trading often enough brings orders of the wrong sign at every transaction cost

In the market impact game without risk aversion (`impactGameMatrix`), an order of the wrong sign
trades against the direction of the position. For a kernel flat at zero,
`exists_equilibriumFractions_neg` finds such an order at every transaction cost on some grid, whose
dates are close together in groups. Here the grid is not chosen. Let the kernel have a continuous
derivative on `[0, T]`, zero at `0` and negative on `(0, T]`, like the Gaussian kernel. Then for
every horizon `T`, every weight `c > 0` and every cost `θ ≥ 0`, **all** grids of `[0, T]` that are
fine enough leave an order of the wrong sign, and a mesh of the order of `1 / (G 0 + θ)` is fine
enough (`exists_rate_forall_equilibriumFractions_neg`).

On `N + 1` evenly spaced dates this gives the order of the cost that is needed: up to constants that
depend only on the kernel, the horizon and `c`, a cost below a multiple of `N` leaves an order of
the wrong sign and a cost above a multiple of `N` leaves none
(`exists_equilibriumFractions_equidistant_bounds`). Deep and Rachev saw this numerically for two
traders and three such kernels (Remark 4.2: the grid size needed doubles when the cost doubles). For
convex kernels one cost serves all grids.

For two traders (`c = 2`) this is the case of Question 4.3 of Deep and Rachev where the dates are
evenly spaced, for kernels with such a derivative. For a single trader (`c = 1`) it concerns the
cheapest schedule (`isMinOn_impactCost_add_iff`).

## Main results

* `exists_rate_forall_equilibriumFractions_neg`: every fine grid, with the rate.
* `equilibriumFractions_nonneg_of_lt`: a cost that grows with the number of dates is enough.
* `exists_equilibriumFractions_equidistant_bounds`: both bounds on evenly spaced grids.
* `exists_forall_ge_equilibriumFractions_neg`: every evenly spaced grid with enough dates.
* `exists_forall_ge_equilibriumFractions_gaussian_neg`: the Gaussian kernel.

## What is not proved

The best constants in the two bounds. Kernels flat at zero whose slope vanishes again later. The
weight `c = 0`. That the fractions describe the Nash equilibrium is taken from Schied and Zhang,
except for a single trader. Traders are not risk averse.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Remark 4.2 and Question 4.3
* [Schied and Zhang, *A market impact game under transient price impact*][SchiedZhang2013]
* [Alfonsi, Schied and Slynko, *Order book resilience, price manipulation, and the positive
  portfolio problem*][AlfonsiSchiedSlynko2012], §2

## Tags

price impact, market impact game, transaction cost, trading frequency,
transaction-triggered price manipulation, JEL G14, JEL C72, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix FlatDecay

variable {G G' : ℝ → ℝ} {θ c T : ℝ}

private theorem kernel_zero_pos
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef) :
    0 < G 0 := by
  have h1 := (hΓ 1 (fun _ ↦ 0) (Function.injective_of_subsingleton _)).diag_pos (i := 0)
  simpa [propagatorMatrix] using h1

/-- **Every fine grid leaves an order of the wrong sign, and the mesh may shrink like the inverse of
the cost.** Let the kernel be strictly positive definite and nonnegative on `[0, T]`, with a
continuous derivative that is `0` at `0` and negative on `(0, T]`. For every weight `c > 0` there is
a `κ > 0` such that for every cost `θ ≥ 0`, on every grid of dates in `[0, T]` within
`κ / (G 0 + θ)` of each point of `[0, T]`, the equilibrium contains an order of the wrong sign. -/
theorem exists_rate_forall_equilibriumFractions_neg
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hG' : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0)
    (hc : 0 < c) :
    ∃ κ, 0 < κ ∧ ∀ θ, 0 ≤ θ → ∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t →
      (∀ i, t i ∈ Set.Icc 0 T) → (∀ s ∈ Set.Icc 0 T, ∃ i, |t i - s| ≤ κ / (G 0 + θ)) →
      ∃ i, equilibriumFractions G θ c t i < 0 := by
  have hG := kernel_zero_pos hΓ
  obtain ⟨κ, hκ, H⟩ :=
    exists_rate_forall_neg_of_hasDerivWithinAt hT hG₀ hd hG' h0 hneg hc one_pos
  refine ⟨κ / ((c + 1) / 2 + 2), by positivity, fun θ hθ n t ht htm hnet ↦ ?_⟩
  have hD : 0 < (c + 1) / 2 * G 0 + 2 * θ := by positivity
  have hκ' : κ / ((c + 1) / 2 + 2) / (G 0 + θ) ≤ κ / ((c + 1) / 2 * G 0 + 2 * θ) := by
    rw [div_div]
    refine div_le_div_of_nonneg_left hκ.le hD ?_
    have h1 : 0 ≤ (c + 1) / 2 * θ := by positivity
    linarith
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix (hΓ n t ht.injective) hθ hc.le
  have hsol := mulVec_inv_one hdet
  obtain ⟨i, hi⟩ := H _ (by linarith) n t _ ht htm
    (fun s hs ↦ (hnet s hs).imp fun _ h ↦ h.trans hκ')
    (by rw [← impactGameMatrix_eq_weightedMatrix]; exact hsol)
  exact ⟨i, div_neg_of_neg_of_pos hi (hsum _ (fun hz ↦ by simp [hz] at hi) hsol)⟩

/-- **A cost that grows with the number of dates removes every order of the wrong sign.** The kernel
only has to be strictly positive definite, nonnegative and at most `G 0` on `[0, T]`. -/
theorem equilibriumFractions_nonneg_of_lt {n : ℕ} {t : Fin n → ℝ}
    (hΓ : (propagatorMatrix G t).PosDef) (htm : ∀ i, t i ∈ Set.Icc 0 T)
    (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s) (hG₁ : ∀ s ∈ Set.Icc 0 T, G s ≤ G 0)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hlt : (n - 1) * (max c 1 * G 0) < (c + 1) / 2 * G 0 + 2 * θ) (i : Fin n) :
    0 ≤ equilibriumFractions G θ c t i := by
  have hsol := mulVec_inv_one (isUnit_det_impactGameMatrix hΓ hθ hc).1
  have hx := weightedMatrix_nonneg_of_lt htm hG₀ hG₁ hc zero_le_one hlt
    (by rw [← impactGameMatrix_eq_weightedMatrix]; exact hsol)
  exact div_nonneg (hx i) (sum_nonneg fun j _ ↦ hx j)

/-- **On evenly spaced dates the cost that removes the orders of the wrong sign grows in proportion
to the number of dates.** For a kernel as above and every weight `c > 0` there are `κ, K > 0` such
that on the dates `k T / N`, `k = 0, …, N`, every cost `θ ≥ 0` with `G 0 + θ ≤ κ N` leaves an order
of the wrong sign and every cost `θ ≥ 0` with `K N ≤ G 0 + θ` leaves none. -/
theorem exists_equilibriumFractions_equidistant_bounds
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hG' : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0)
    (hc : 0 < c) :
    ∃ κ K, 0 < κ ∧ 0 < K ∧ ∀ (N : ℕ) (θ : ℝ), 0 < N → 0 ≤ θ →
      (G 0 + θ ≤ κ * N →
        ∃ i, equilibriumFractions G θ c (fun k : Fin (N + 1) ↦ (k : ℕ) * (T / N)) i < 0) ∧
      (K * N ≤ G 0 + θ →
        ∀ i, 0 ≤ equilibriumFractions G θ c (fun k : Fin (N + 1) ↦ (k : ℕ) * (T / N)) i) := by
  have hG := kernel_zero_pos hΓ
  obtain ⟨κ, hκ, H⟩ := exists_rate_forall_equilibriumFractions_neg hΓ hT hG₀ hd hG' h0 hneg hc
  have hanti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hd s hs).continuousWithinAt) (f' := G') (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · exact (hd s (interior_subset hs)).mono interior_subset
    · rw [interior_Icc] at hs
      exact (hneg s ⟨hs.1, hs.2.le⟩).le
  have hm : 0 < max c 1 := hc.trans_le (le_max_left _ _)
  refine ⟨κ / T, 2 * (max c 1 * G 0), by positivity, by positivity, fun N θ hN hθ ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨ht, htm, hnet⟩ := equidistant_net hT hN
  constructor
  · intro h
    have h1 : T / N ≤ κ / (G 0 + θ) := by
      rw [div_le_div_iff₀ hN0 (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left h hT.le
      have h2 : T * (κ / T * N) = κ * N := by field_simp
      linarith
    exact H θ hθ _ _ ht htm fun s hs ↦ (hnet s hs).imp fun _ h2 ↦ h2.trans h1
  · intro h
    refine equilibriumFractions_nonneg_of_lt (hΓ _ _ ht.injective) htm hG₀
      (fun s hs ↦ hanti ⟨le_rfl, hT.le⟩ hs hs.1) hc.le hθ ?_
    have h1 := mul_pos hc hG
    push_cast
    linarith

/-- **Trading often enough brings orders of the wrong sign back.** Under the same hypotheses, for
every cost `θ ≥ 0` all evenly spaced grids of `[0, T]` with enough dates leave an order of the wrong
sign. -/
theorem exists_forall_ge_equilibriumFractions_neg
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hT : 0 < T) (hG₀ : ∀ s ∈ Set.Icc 0 T, 0 ≤ G s)
    (hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (G' s) (Set.Icc 0 T) s)
    (hG' : ContinuousOn G' (Set.Icc 0 T)) (h0 : G' 0 = 0) (hneg : ∀ s ∈ Set.Ioc 0 T, G' s < 0)
    (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ i,
      equilibriumFractions G θ c (fun k : Fin (N + 1) ↦ (k : ℕ) * (T / N)) i < 0 := by
  obtain ⟨κ, K, hκ, -, H⟩ :=
    exists_equilibriumFractions_equidistant_bounds hΓ hT hG₀ hd hG' h0 hneg hc
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((G 0 + θ) / κ)
  refine ⟨N₀ + 1, fun N hN ↦ (H N θ (by lia) hθ).1 ?_⟩
  have h1 : (N₀ : ℝ) ≤ N := by exact_mod_cast (Nat.le_succ N₀).trans hN
  have h2 := (div_le_iff₀ hκ).1 (hN₀.trans h1)
  linarith

/-- With the Gaussian kernel, at every horizon and every transaction cost, all evenly spaced grids
with enough dates leave an order of the wrong sign. -/
theorem exists_forall_ge_equilibriumFractions_gaussian_neg {ρ : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ i, equilibriumFractions (fun s ↦ Real.exp (-ρ * s ^ 2)) θ c
      (fun k : Fin (N + 1) ↦ (k : ℕ) * (T / N)) i < 0 := by
  refine exists_forall_ge_equilibriumFractions_neg
    (G' := fun s ↦ Real.exp (-ρ * s ^ 2) * (-ρ * (2 * s)))
    ((posDefKernel_iff_posDef _).1 (posDefKernel_gaussian hρ)) hT
    (fun _ _ ↦ (Real.exp_pos _).le) (fun s _ ↦ ?_) (by fun_prop) (by simp) (fun s hs ↦ ?_) hc hθ
  · have h1 : HasDerivAt (fun s : ℝ ↦ -ρ * s ^ 2) (-ρ * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (-ρ)
    exact h1.exp.hasDerivWithinAt
  · have h1 : 0 < ρ * (2 * s) := mul_pos hρ (by linarith [hs.1])
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

end MathFinLib.Propagator
