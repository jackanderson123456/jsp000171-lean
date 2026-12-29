import Progressions.Pair
import Progressions.Weight
import Mathlib.Tactic.LinearCombination

open Finset
namespace Progressions

theorem pair_nonneg (f : ℕ → ℤ) (N k i j : ℕ) (hk : 1 ≤ k) (hij : i ≤ j) (hj : j ≤ k) :
    0 ≤ ∑ d ∈ range N, ∑ a ∈ range N,
      w N k a d * (mult d * (f (a+i*d) * f (a+j*d))) := by
  rw [pair_identity f N k i j hk hij hj]
  exact sum_nonneg fun d _ => sum_nonneg fun a _ =>
    mul_nonneg (mixed N k a d i j (le_trans hij hj) hj) (sq_nonneg _)

theorem on_support (N k a d : ℕ) (hw : w N k a d ≠ 0) :
    1 ≤ a ∧ a + k*d ≤ N := by
  have h₁ : a ≠ 0 := fun ha => hw (w_inside N k a d (.inl ha))
  have h₂ : ¬ N ≤ a + k*d := fun ha => hw (w_inside N k a d (.inr ha))
  omega

def moment (f : ℕ → ℤ) (N k h : ℕ) : ℤ :=
  ∑ d ∈ range N, ∑ a ∈ range N, w N k a d *
    (mult d * ((ap f a d h)^2 - (h : ℤ)))

theorem moment_step (f : ℕ → ℤ) (N k h : ℕ) (hf : signs f N) (ht : h < k) :
    moment f N k (h+1) = moment f N k h +
      2 * ∑ i ∈ range h, ∑ d ∈ range N, ∑ a ∈ range N,
        w N k a d * (mult d * (f (a+i*d) * f (a+h*d))) := by
  unfold moment
  rw [sum_comm (s := range h)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [sum_comm (s := range h)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hw : w N k a d = 0
  · simp [hw]
  have H := on_support N k a d hw
  have hs := hf (a+h*d) (by omega) (by have := Nat.mul_le_mul_right d ht.le; omega)
  have hs' : f (a+h*d)^2 = 1 := by rcases hs with h₁ | h₁ <;> rw [h₁] <;> decide
  rw [ap_succ, Nat.cast_succ, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul]
  change _ = _ + 2 * (w N k a d * (mult d * (ap f a d h * _)))
  linear_combination (w N k a d * mult d) * hs'

/-- The weighted second moment is at least the diagonal contribution. -/
theorem moment_nonneg (f : ℕ → ℤ) (N k h : ℕ) (hf : signs f N) (hh : h ≤ k) :
    0 ≤ moment f N k h := by
  induction h with
  | zero => simp [moment, ap]
  | succ h ih =>
    rw [moment_step f N k h hf hh]
    refine add_nonneg (ih (by omega)) (mul_nonneg (by decide) (sum_nonneg ?_))
    intro i hi
    exact pair_nonneg f N k i h (by omega) (mem_range.mp hi).le (by omega)

end Progressions
