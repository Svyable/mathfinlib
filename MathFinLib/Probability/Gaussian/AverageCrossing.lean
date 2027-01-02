/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathFinLib.Probability.Gaussian.GaussianCDFDeriv
public import MathFinLib.Probability.Gaussian.NormalQuantile

/-!
# An average of shifted normal CDFs crosses a single one once

For points `v j` and `a`, compare the average of `Φ(v j − t)` with `Φ(a − t)` as the shift `t`
grows. Once the average is at least the single value it stays so (`sum_Phi_sub_crossing`).

The reason is that the normal density, written as a function of the normal CDF, is concave. Its
tangent inequality (`gaussianPDFReal_le_tangent`) bounds the average density, and multiplying the
difference by `exp (t² / 2 − a t)` then makes it nondecreasing.

## Main results

* `gaussianPDFReal_le_tangent`: `φ(v) ≤ φ(u) − u (Φ(v) − Φ(u))`.
* `sum_Phi_sub_crossing`: the single crossing.

## References

* [S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*][Bobkov1997]: the function `φ ∘ Φ⁻¹`, whose concavity
  is the tangent inequality here.

## Tags

normal distribution, Gaussian isoperimetric profile, single crossing, mixture of normals,
MSC 60E15, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open ProbabilityTheory Set Finset

/-- **The normal density lies below its tangents as a function of the normal CDF**:
`φ(v) ≤ φ(u) − u (Φ(v) − Φ(u))`, since `φ(w) + u Φ(w)` is largest at `w = u`. -/
theorem gaussianPDFReal_le_tangent (u v : ℝ) :
    gaussianPDFReal 0 1 v ≤ gaussianPDFReal 0 1 u - u * (Phi v - Phi u) := by
  have hd (w : ℝ) : HasDerivAt (fun w ↦ gaussianPDFReal 0 1 w + u * Phi w)
      ((u - w) * gaussianPDFReal 0 1 w) w :=
    ((hasDerivAt_gaussianPDFReal_zero_one w).add ((hasDerivAt_Phi w).const_mul u)).congr_deriv
      (by ring)
  have hc : Continuous fun w ↦ gaussianPDFReal 0 1 w + u * Phi w :=
    continuous_iff_continuousAt.2 fun w ↦ (hd w).continuousAt
  have key : gaussianPDFReal 0 1 v + u * Phi v ≤ gaussianPDFReal 0 1 u + u * Phi u := by
    rcases le_total v u with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Iic u) hc.continuousOn
        (fun w _ ↦ (hd w).differentiableAt.differentiableWithinAt) (fun w hw ↦ ?_) h le_rfl h
      rw [(hd w).deriv]
      rw [interior_Iic] at hw
      exact mul_nonneg (sub_nonneg.2 (le_of_lt hw)) (gaussianPDFReal_nonneg _ _ _)
    · refine antitoneOn_of_deriv_nonpos (convex_Ici u) hc.continuousOn
        (fun w _ ↦ (hd w).differentiableAt.differentiableWithinAt) (fun w hw ↦ ?_) le_rfl h h
      rw [(hd w).deriv]
      rw [interior_Ici] at hw
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hw))
        (gaussianPDFReal_nonneg _ _ _)
  linarith

/-- **An average of shifted normal CDFs crosses a single one once.** If the average of
`Φ(v j − t)` over `s` is at least `Φ(a − t)`, this remains true at every larger shift. Both sides
are multiplied by the number of points. -/
theorem sum_Phi_sub_crossing {ι : Type*} (s : Finset ι) (v : ι → ℝ) {a t t' : ℝ} (htt : t ≤ t')
    (h : #s * Phi (a - t) ≤ ∑ j ∈ s, Phi (v j - t)) :
    #s * Phi (a - t') ≤ ∑ j ∈ s, Phi (v j - t') := by
  have hP (c r : ℝ) : HasDerivAt (fun r ↦ Phi (c - r)) (-gaussianPDFReal 0 1 (c - r)) r :=
    (hasDerivAt_Phi (c - r)).comp_const_sub c r
  have hE (r : ℝ) : HasDerivAt (fun r ↦ Real.exp (r ^ 2 / 2 - a * r))
      (Real.exp (r ^ 2 / 2 - a * r) * (r - a)) r := by
    refine HasDerivAt.exp ?_
    have := (((hasDerivAt_id r).pow 2).div_const 2).sub ((hasDerivAt_id r).const_mul a)
    exact this.congr_deriv (by simp)
  have hG (r : ℝ) : HasDerivAt (fun r ↦ ∑ j ∈ s, Phi (v j - r) - #s * Phi (a - r))
      (∑ j ∈ s, -gaussianPDFReal 0 1 (v j - r) - #s * -gaussianPDFReal 0 1 (a - r)) r :=
    (HasDerivAt.fun_sum fun j _ ↦ hP (v j) r).sub ((hP a r).const_mul _)
  have hmono : Monotone fun r ↦ Real.exp (r ^ 2 / 2 - a * r) *
      (∑ j ∈ s, Phi (v j - r) - #s * Phi (a - r)) := by
    refine monotone_of_hasDerivAt_nonneg (fun r ↦ (hE r).mul (hG r)) fun r ↦ ?_
    have h1 : ∑ j ∈ s, gaussianPDFReal 0 1 (v j - r) ≤ #s * gaussianPDFReal 0 1 (a - r) -
        (a - r) * (∑ j ∈ s, Phi (v j - r) - #s * Phi (a - r)) := by
      refine (sum_le_sum fun j _ ↦ gaussianPDFReal_le_tangent (a - r) (v j - r)).trans_eq ?_
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
    have h2 : 0 ≤ (r - a) * (∑ j ∈ s, Phi (v j - r) - #s * Phi (a - r)) +
        (∑ j ∈ s, -gaussianPDFReal 0 1 (v j - r) - #s * -gaussianPDFReal 0 1 (a - r)) := by
      rw [sum_neg_distrib]
      linarith
    have h3 := mul_nonneg (Real.exp_nonneg (r ^ 2 / 2 - a * r)) h2
    simp only [Pi.zero_apply]
    linarith
  have h1 := hmono htt
  have h2 := (mul_nonneg (Real.exp_nonneg (t ^ 2 / 2 - a * t)) (sub_nonneg.2 h)).trans h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 (Real.exp_pos _))

end MathFinLib
