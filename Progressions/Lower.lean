import Progressions.Loss
import Progressions.Interior

open Finset
namespace Progressions

theorem loss_lower (f : ℕ → ℤ) (N k a d L : ℕ) (h : small f N k)
    (hN : N = 6*L) (ha : 2*L ≤ a) (ha' : a ≤ 4*L) (hd : k*d ≤ L) (hd' : 1 ≤ d) :
    (L : ℤ)^2 * ((k : ℤ) - (ap f a d k)^2) ≤ loss f N k a d := by
  by_cases hL : L = 0
  · rw [hL, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact loss_nonneg f N k a d h hd'
  have he : a+(k-1)*d ≤ N := by
    have := Nat.mul_le_mul_right d (Nat.sub_le k 1)
    omega
  exact mul_le_mul_of_nonneg_right (weight_lower N k a d L hN ha ha' hd)
    (sub_nonneg.mpr (h a d (by omega) hd' he).le)

/-- A positive fraction of the starts in the middle interval give a loss
of order the square root, after averaging over complete blocks of steps. -/
theorem deficit_lower (f : ℕ → ℤ) (N k r b L : ℕ) (hf : signs f N) (h : small f N k)
    (hk : 2 ≤ k) (hr2 : r^2 ≤ k) (hr : k < (r+1)^2)
    (hN : N = 6*L) (hL : L = k*(b*k)) :
    (r : ℤ)*↑(b*k)*(L : ℤ)^3 ≤ 8 * deficit f N k := by
  have hM : b*k ≤ L := by
    have := Nat.mul_le_mul_right (b*k) (show 1 ≤ k by omega)
    omega
  have hslice := slice_loss f N k (2*L) L (b*k) h (by omega)
  let A := fun x t => loss f N k (2*L+x) (t+1) + loss f N k (2*L+x+(t+1)) (t+1)
  have hsum : (∑ _x ∈ range L, (L : ℤ)^2 * ((r : ℤ)*↑(b*k))) ≤
      ∑ x ∈ range L, 4 * ∑ t ∈ range (b*k), A x t := by
    apply sum_le_sum
    intro x hx
    have hx' : x < L := mem_range.mp hx
    have hi := interior f N k r (2*L+x) b hf h hk hr2 hr (by omega) (by omega)
    apply le_trans (mul_le_mul_of_nonneg_left hi (sq_nonneg (L : ℤ)))
    rw [mul_left_comm, mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    apply sum_le_sum
    intro t ht
    have ht' : t+1 ≤ b*k := mem_range.mp ht
    have hd : k*(t+1) ≤ L := (Nat.mul_le_mul_left k ht').trans_eq hL.symm
    rw [mul_add]
    exact add_le_add (loss_lower f N k _ _ L h hN (by omega) (by omega) hd (by omega))
      (loss_lower f N k _ _ L h hN (by omega) (by omega) hd (by omega))
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  change (∑ x ∈ range L, ∑ t ∈ range (b*k), A x t) ≤ 2 * deficit f N k at hslice
  linarith only [hsum, hslice]

end Progressions
