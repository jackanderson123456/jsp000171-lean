import Progressions.Basic

open Finset
namespace Progressions

theorem diagonal (f : ℕ → ℤ) (N k : ℕ) (hf : signs f N) :
    (∑ a ∈ range N, w N k a 0 * ((ap f a 0 k)^2 - (k : ℤ))) ≤
      (N : ℤ)^3 * (k : ℤ)^2 := by
  calc
    _ ≤ ∑ _a ∈ range N, (N : ℤ)^2 * (k : ℤ)^2 := by
      apply sum_le_sum
      intro a ha
      have haN := mem_range.mp ha
      by_cases hz : a = 0
      · simp only [hz, w, mul_zero, Nat.sub_zero, Nat.cast_zero, zero_mul]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq : (ap f a 0 k)^2 = (k : ℤ)^2 := by
        rcases hf a (by omega) haN.le with h | h <;>
          simp [ap, h]
      have hw : w N k a 0 ≤ (N : ℤ)^2 := by
        rw [w, sq]
        exact mul_le_mul (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      rw [hsq]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Int.natCast_nonneg _))
        (w_nonneg N k a 0)).trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem weight_lower (N k a d L : ℕ) (hN : N = 6*L) (ha : 2*L ≤ a)
    (ha' : a ≤ 4*L) (hd : k*d ≤ L) : (L : ℤ)^2 ≤ w N k a d := by
  rw [w, sq]
  exact mul_le_mul (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)

end Progressions
