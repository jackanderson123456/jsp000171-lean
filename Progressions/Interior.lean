import Progressions.Adjacent
import Progressions.Blocks

open Finset
namespace Progressions

/-- The endpoint discrepancies over complete blocks of steps force
a uniform loss in the two adjacent windows for each interior start. -/
theorem interior (f : ℕ → ℤ) (N k r a b : ℕ) (hf : signs f N) (h : small f N k)
    (hk : 2 ≤ k) (hr2 : r^2 ≤ k) (hr : k < (r+1)^2) (ha : 1 ≤ a)
    (he : a+k*(b*k) ≤ N) :
    (r : ℤ)*↑(b*k) ≤ 4 * ∑ t ∈ range (b*k),
      (((k : ℤ) - (ap f a (t+1) k)^2) + ((k : ℤ) - (ap f (a+(t+1)) (t+1) k)^2)) := by
  have hbase := mul_le_mul_of_nonneg_left (blocks f N k a b hf h hk ha he)
    (Int.natCast_nonneg r)
  have hsum : (∑ t ∈ range (b*k), (r : ℤ)*(1 - f a*f (a+k*(t+1)))) ≤
      ∑ t ∈ range (b*k), 2 * (((k : ℤ) - (ap f a (t+1) k)^2) +
        ((k : ℤ) - (ap f (a+(t+1)) (t+1) k)^2)) := by
    apply sum_le_sum
    intro t ht
    have ht' : t+1 ≤ b*k := mem_range.mp ht
    exact adjacent f N k r a (t+1) hf h hk hr2 hr ha (Nat.succ_pos _)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k ht') a) he)
  rw [← mul_sum, ← mul_sum] at hsum
  linarith only [hbase, hsum]

end Progressions
