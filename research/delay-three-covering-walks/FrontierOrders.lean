import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace DelayThree

theorem deadline_eq_of_squares {n t : ℕ} (positive : 0 < t)
    (lower : (t - 1)^2 < 3*n) (upper : 3*n ≤ t^2) :
    Nat.ceil (Real.sqrt ((n : ℝ) * 3)) = t := by
  apply (Nat.ceil_eq_iff (Nat.ne_of_gt positive)).2
  have low : ((t - 1 : ℕ) : ℝ)^2 < (n : ℝ) * 3 := by
    have bound : ((t - 1 : ℕ) : ℝ)^2 < 3 * (n : ℝ) := by exact_mod_cast lower
    linarith
  have high : (n : ℝ) * 3 ≤ (t : ℝ)^2 := by
    have bound : 3 * (n : ℝ) ≤ (t : ℝ)^2 := by exact_mod_cast upper
    linarith
  have square := Real.sq_sqrt (show 0 ≤ (n : ℝ) * 3 by positivity)
  have nonnegative := Real.sqrt_nonneg ((n : ℝ) * 3)
  constructor
  · by_contra! wrong
    have relation := mul_nonneg (sub_nonneg.mpr wrong)
      (show 0 ≤ ((t - 1 : ℕ) : ℝ) + Real.sqrt ((n : ℝ) * 3) by positivity)
    nlinarith only [relation, low, square]
  · by_contra! wrong
    have tReal : (0 : ℝ) < t := by exact_mod_cast positive
    have relation := mul_pos (sub_pos.mpr wrong) (add_pos_of_nonneg_of_pos nonnegative tReal)
    nlinarith only [relation, high, square]

theorem deadline_at_orders_22_through_27 (n : ℕ) (low : 22 ≤ n) (high : n ≤ 27) :
    Nat.ceil (Real.sqrt ((n : ℝ) * 3)) = 9 :=
  deadline_eq_of_squares (by decide) (by omega) (by omega)

theorem deadline_at_orders_28_through_33 (n : ℕ) (low : 28 ≤ n) (high : n ≤ 33) :
    Nat.ceil (Real.sqrt ((n : ℝ) * 3)) = 10 :=
  deadline_eq_of_squares (by decide) (by omega) (by omega)

end DelayThree
