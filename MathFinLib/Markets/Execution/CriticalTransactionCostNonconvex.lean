/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Markets.Execution.CriticalTransactionCost
public import MathFinLib.Probability.Analysis.OscillatingKernel

/-!
# A critical transaction cost without a convex kernel

In the market impact game of `CriticalTransactionCost`, traders move the price by an impact that
decays with the kernel `G`, and an order `x` costs a further `θ x²`. Deep and Rachev proved that for
convex kernels the cost `|c - 1| / 4 · G 0` excludes orders against the direction of the trade on
every grid of dates, where `c` is the weight of the earlier orders: `c` traders with equal
positions, or `c = 0` for positions of total zero. Their Question 4.4 asks for which kernels this
holds. This module gives a class of kernels without convexity, and shows that their numerical
example is not one.

* For `c > 1` it holds for kernels `e^(-ρ s) g(s)` whose factor `g` changes slowly
  (`equilibriumFractions_pos_of_slow`).
* The kernel `e^(-s) (1 + cos (100 s) / 2000)` is positive definite and strictly decreasing but not
  convex (`OscillatingKernel`), and its critical cost is `(c - 1) / 4 · G 0` for every number
  `c ≥ 2` of traders at once (`oscillatingKernel_critical_iff`). For `c = 0` any nonincreasing
  kernel has the critical cost `G 0 / 4`, by Theorem 2.5 of Deep and Rachev
  (`equilibriumFractions_zero_nonneg`).
* For `e^(-s) (1 + 0.15 cos (10 s))` and two traders, Deep and Rachev found no negative order on
  evenly spaced dates, and noted that this proves nothing for other grids. At seven uneven dates one
  order is negative at the critical cost, and so at every cost some grid has a negative order
  (`exists_equilibriumFractions_oscillatingKernel_neg`).

## Main results

* `equilibriumFractions_pos_of_slow`: the critical cost is enough for kernels near an exponential.
* `oscillatingKernel_critical_iff`: a kernel that is not convex, with its exact critical cost.
* `exists_equilibriumFractions_oscillatingKernel_neg`: a kernel without a critical cost.

## What is not proved

The question is not settled in general: no condition on the kernel is given that is both necessary
and sufficient. For `1 < c < 2` and for risk-averse traders the second kernel is not treated. That
the fractions are the orders of the Nash equilibrium is proved in `MarketImpactGame`.

## References

* [Deep and Rachev, *The critical transaction cost in market impact games: a proof for convex decay
  kernels, and counterexamples*][DeepRachev2026], Theorems 2.1 and 2.5, Question 4.4
* [Schied and Zhang, *A market impact game under transient price impact*][SchiedZhang2013]

## Tags

price impact, market impact game, transaction cost, transaction-triggered price manipulation,
optimal execution, JEL G14, JEL C72, MSC 91G80
-/

@[expose] public section

namespace MathFinLib.Propagator

open Finset Matrix FlatDecay NearExponential

variable {n : ℕ} {G : ℝ → ℝ} {θ c a ω : ℝ}

private theorem equilibriumFractions_pos_of {t : Fin n → ℝ} (hΓ : (propagatorMatrix G t).PosDef)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (H : ∀ x : Fin n → ℝ, weightedMatrix G c 1 ((c + 1) / 2 * G 0 + 2 * θ) t *ᵥ x = 1 →
      ∀ i, 0 < x i) (i : Fin n) : 0 < equilibriumFractions G θ c t i := by
  obtain ⟨hdet, -⟩ := isUnit_det_impactGameMatrix hΓ hθ hc
  have h1 := mulVec_inv_one hdet
  rw [impactGameMatrix_eq_weightedMatrix] at h1
  have h2 := H _ h1
  rw [← impactGameMatrix_eq_weightedMatrix] at h2
  exact div_pos (h2 i) (sum_pos (fun j _ ↦ h2 j) ⟨i, mem_univ i⟩)

/-- **The critical cost is enough for kernels close to an exponential, convex or not.** -/
theorem equilibriumFractions_pos_of_slow {g : ℝ → ℝ} {ρ lam : ℝ}
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hρ : 0 < ρ) (hc : 1 < c) (hlam : 0 ≤ lam)
    (hlamc : 3 * lam * (c + 3) < (c - 1) * (1 - lam))
    (hG : ∀ s, 0 ≤ s → G s = Real.exp (-ρ * s) * g s)
    (hg : ∀ s h, 0 ≤ s → 0 ≤ h → |g (s + h) - g s| ≤ lam * g 0 * (1 - Real.exp (-ρ * h)))
    (hθ : (c - 1) / 4 * G 0 ≤ θ) {t : Fin n → ℝ} (ht : StrictMono t) (i : Fin n) :
    0 < equilibriumFractions G θ c t i := by
  have hΓ' := (posDefKernel_iff_posDef G).2 hΓ
  have h0 : 0 ≤ (c - 1) / 4 * G 0 := mul_nonneg (by linarith) hΓ'.apply_zero_pos.le
  exact equilibriumFractions_pos_of (hΓ n t ht.injective) (h0.trans hθ) (by linarith)
    (fun x hx ↦ weightedMatrix_pos hΓ' hρ hc hlam hlamc hG hg (by linarith) ht hx) i

/-- For two traders of opposite positions a nonincreasing kernel is enough (Deep and Rachev,
Theorem 2.5). -/
theorem equilibriumFractions_zero_nonneg
    (hΓ : ∀ (n : ℕ) (t : Fin n → ℝ), Function.Injective t → (propagatorMatrix G t).PosDef)
    (hanti : AntitoneOn G (Set.Ici 0)) (hθ : G 0 / 4 ≤ θ)
    {t : Fin n → ℝ} (ht : StrictMono t) (i : Fin n) : 0 ≤ equilibriumFractions G θ 0 t i := by
  have ha := ((posDefKernel_iff_posDef G).2 hΓ).apply_zero_pos
  obtain ⟨hdet, -⟩ := isUnit_det_impactGameMatrix (c := 0) (hΓ n t ht.injective)
    (by linarith : 0 ≤ θ) le_rfl
  have h1 := mulVec_inv_one hdet
  obtain ⟨x, hx⟩ : ∃ x, x = (impactGameMatrix G θ 0 t)⁻¹ *ᵥ (1 : Fin n → ℝ) := ⟨_, rfl⟩
  rw [← hx, impactGameMatrix_eq_weightedMatrix] at h1
  obtain ⟨D, hD⟩ : ∃ D, D = (0 + 1) / 2 * G 0 + 2 * θ := ⟨_, rfl⟩
  rw [← hD] at h1
  have hD0 : G 0 ≤ D := by rw [hD]; linarith
  have hrow (k : Fin n) : D * x k + ∑ j ∈ Ioi k, G (t j - t k) * x j = 1 := by
    have h2 := congrFun h1 k
    rw [weightedMatrix_mulVec_apply, Pi.one_apply, ← add_sum_erase _ _ (mem_univ k)] at h2
    rw [← h2, ite_eq_left (rfl : k = k)]
    congr 1
    refine sum_subset_zero_on_sdiff (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simp [(mem_Ioi.1 hj).ne']
    · simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_Ioi, not_lt] at hj
      simp [hj.1, lt_of_le_of_ne hj.2 hj.1]
    · have h3 := mem_Ioi.1 hj
      rw [ite_eq_right h3.ne', ite_eq_right h3.not_gt, one_mul, abs_sub_comm,
        abs_of_pos (sub_pos.2 (ht h3))]
  have hx0 (k : Fin n) : 0 ≤ x k := by
    induction k using WellFoundedGT.induction with
    | ind k IH =>
      have h4 : ∑ j ∈ Ioi k, G (t j - t k) * x j ≤ 1 := by
        rcases (Ioi k).eq_empty_or_nonempty with h5 | h5
        · simp [h5]
        · let l := (Ioi k).min' h5
          have hl : k < l := mem_Ioi.1 (min'_mem _ h5)
          have h6 : Ioi k = insert l (Ioi l) := by
            ext j
            simp only [mem_Ioi, mem_insert]
            constructor
            · intro hj
              exact (min'_le _ j (mem_Ioi.2 hj)).eq_or_lt.imp Eq.symm id
            · rintro (rfl | hj)
              exacts [hl, hl.trans hj]
          rw [h6, sum_insert (by simp), ← hrow l]
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ (IH l hl)) (sum_le_sum fun j hj ↦ ?_)
          · exact (hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (sub_nonneg.2 (ht hl).le))
              (sub_nonneg.2 (ht hl).le)).trans hD0
          · have h7 := mem_Ioi.1 hj
            refine mul_le_mul_of_nonneg_right ?_ (IH j (hl.trans h7))
            exact hanti (Set.mem_Ici.2 (sub_nonneg.2 (ht h7).le))
              (Set.mem_Ici.2 (sub_nonneg.2 (ht (hl.trans h7)).le)) (by linarith [ht hl])
      have h8 := hrow k
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ D * x k) (ha.trans_le hD0)
  rw [equilibriumFractions, ← hx]
  exact div_nonneg (hx0 i) (sum_nonneg fun j _ ↦ hx0 j)

/-- **Convexity is not necessary.** The kernel `e^(-s) (1 + cos (100 s) / 2000)` is positive
definite and strictly decreasing but not convex. Still, for every number `c ≥ 2` of traders with
equal positions, the cost `(c - 1) / 4 · G 0` is critical: from there on all orders, on every
grid, have the sign of the position, and below it some grid leaves an order of the wrong sign. -/
theorem oscillatingKernel_critical_iff (hc : 2 ≤ c) (hθ : 0 ≤ θ) :
    (∀ (n : ℕ) (t : Fin n → ℝ), StrictMono t → (∀ i, 0 ≤ t i) →
      ∀ i, 0 ≤ equilibriumFractions (oscillatingKernel (1 / 2000) 100) θ c t i) ↔
      (c - 1) / 4 * oscillatingKernel (1 / 2000) 100 0 ≤ θ := by
  have hΓ' := posDefKernel_oscillatingKernel (a := 1 / 2000) (by norm_num) 100
  have hΓ := (posDefKernel_iff_posDef _).1 hΓ'
  have ha := hΓ'.apply_zero_pos
  constructor
  · intro H
    by_contra hcon
    have hcon := not_le.1 hcon
    obtain ⟨n, t, ht, ht0, x, hx, i, hi⟩ := hasNegativeEntry_of_lt (p := c) (r := 1)
      (D := (c + 1) / 2 * oscillatingKernel (1 / 2000) 100 0 + 2 * θ)
      (continuous_oscillatingKernel _ _).continuousOn ha zero_le_one (by linarith) (by linarith)
      (by linarith)
    obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix (hΓ n t ht.injective) hθ
      (by linarith : 0 ≤ c)
    rw [← impactGameMatrix_eq_weightedMatrix] at hx
    have h1 := H n t ht ht0 i
    rw [equilibriumFractions, inv_mulVec_one_eq hdet hx] at h1
    exact (div_neg_of_neg_of_pos hi (hsum x (by rintro rfl; simp at hi) hx)).not_ge h1
  · intro hθ' n t ht _ i
    refine (equilibriumFractions_pos_of (hΓ n t ht.injective) hθ (by linarith)
      (fun x hx ↦ weightedMatrix_oscillatingKernel_pos (by norm_num) (by norm_num) (by linarith)
        (by linarith) (by linarith) ht hx) i).le

/-- **An oscillation of fifteen percent is too much.** For the kernel
`e^(-s) (1 + 0.15 cos (10 s))` and two traders with equal positions no transaction cost is enough:
at every cost some grid leaves an order of the wrong sign. -/
theorem exists_equilibriumFractions_oscillatingKernel_neg (hθ : 0 ≤ θ) :
    ∃ (n : ℕ) (t : Fin n → ℝ), StrictMono t ∧ (∀ i, 0 ≤ t i) ∧
      ∃ i, equilibriumFractions (oscillatingKernel (3 / 20) 10) θ 2 t i < 0 := by
  have hΓ' := posDefKernel_oscillatingKernel (a := 3 / 20) (by norm_num) 10
  have hΓ := (posDefKernel_iff_posDef _).1 hΓ'
  have ha := hΓ'.apply_zero_pos
  have hcont := (continuous_oscillatingKernel (3 / 20) 10).continuousOn (s := Set.Ici 0)
  have hneg : HasNegativeEntry (oscillatingKernel (3 / 20) 10) 2 1
      ((2 + 1) / 2 * oscillatingKernel (3 / 20) 10 0 + 2 * θ) := by
    rcases le_total (2 * oscillatingKernel (3 / 20) 10 0)
      ((2 + 1) / 2 * oscillatingKernel (3 / 20) 10 0 + 2 * θ) with h | h
    · exact hasNegativeEntry_oscillatingKernel.of_le hΓ' hcont zero_le_one one_le_two two_pos h
    · rcases h.eq_or_lt with h | h
      · rw [h]
        exact hasNegativeEntry_oscillatingKernel
      · exact hasNegativeEntry_of_lt hcont ha zero_le_one one_le_two (by linarith) h
  obtain ⟨n, t, ht, ht0, x, hx, i, hi⟩ := hneg
  obtain ⟨hdet, hsum⟩ := isUnit_det_impactGameMatrix (c := 2) (hΓ n t ht.injective) hθ two_pos.le
  rw [← impactGameMatrix_eq_weightedMatrix] at hx
  refine ⟨n, t, ht, ht0, i, ?_⟩
  rw [equilibriumFractions, inv_mulVec_one_eq hdet hx]
  exact div_neg_of_neg_of_pos hi (hsum x (by rintro rfl; simp at hi) hx)

end MathFinLib.Propagator
