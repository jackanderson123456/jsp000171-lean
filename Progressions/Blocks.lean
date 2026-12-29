import Progressions.Basic

open Finset
namespace Progressions

/-- Each successive block of k terms at step k contributes at least k/2
to the sum of deficits relative to the sign at a. -/
theorem blocks (f : ℕ → ℤ) (N k a b : ℕ) (hf : signs f N) (h : small f N k)
    (hk : 2 ≤ k) (ha : 1 ≤ a) (he : a+k*(b*k) ≤ N) :
    (↑(b*k) : ℤ) ≤ 2 * ∑ t ∈ range (b*k), (1 - f a*f (a+k*(t+1))) := by
  have hs := hf a ha (by omega)
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Nat.mul_add] at he
    specialize ih (by omega)
    let x := a + k * (b*k + 1)
    have hx : x + (k-1)*k ≤ N := by
      have hsub : (k-1)*k + k = k*k := by
        rw [← Nat.succ_mul, show (k-1).succ = k by omega]
      unfold x
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hsq := h x k (by unfold x; omega) (by omega) hx
    have hbound : 2 * (f a * ap f x k k) ≤ (k : ℤ) := by
      rcases hs with hpos | hneg
      · rw [hpos, one_mul]
        nlinarith [sq_nonneg (ap f x k k - 1)]
      · rw [hneg, neg_one_mul]
        nlinarith [sq_nonneg (ap f x k k + 1)]
    have hsum : (∑ i ∈ range k, f (a + k * (b*k + i + 1))) = ap f x k k := by
      unfold ap x
      apply sum_congr rfl
      intro i _
      congr 1
      ring
    have hblock :
        (∑ i ∈ range k, (1 - f a * f (a + k * (b*k + i + 1)))) =
          (k : ℤ) - f a * ap f x k k := by
      rw [sum_sub_distrib, ← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [Nat.succ_mul, sum_range_add, hblock, Nat.cast_add]
    linarith only [ih, hbound]

end Progressions
