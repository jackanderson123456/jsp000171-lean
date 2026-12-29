import Progressions.Shift

open Finset
namespace Progressions

def segment (f : ℕ → ℤ) (i j a d : ℕ) := ap f (a+i*d) (j-i) (d+1)

theorem segment_zero (f : ℕ → ℤ) (i j a : ℕ) : segment f i j a 0 = f a := by
  simp [segment, ap]

theorem segment_first (f : ℕ → ℤ) (i j a d : ℕ) (hij : i ≤ j) :
    segment f i j a (d+1) = f (a+i*(d+1)) + segment f i j (a+j) d := by
  unfold segment
  rw [ap_cons, show a+i*(d+1)+(j-i) = a+j+i*d by rw [Nat.mul_succ]; omega]

theorem segment_last (f : ℕ → ℤ) (i j a d : ℕ) (hij : i ≤ j) :
    segment f i j a (d+1) = segment f i j (a+i) d + f (a+j*(d+1)) := by
  unfold segment
  rw [ap_succ, show a+i*(d+1)+(d+1)*(j-i) = a+j*(d+1) by
    rw [Nat.mul_comm (d+1), Nat.add_assoc a, ← Nat.add_mul, Nat.add_sub_of_le hij]]
  rw [show a+i*(d+1) = a+i+i*d by rw [Nat.mul_succ]; omega]

def segsq (f : ℕ → ℤ) (i j a d : ℕ) := (segment f i j a d)^2

/-- Polarization by deleting first and last terms. At distance zero we count
the square once, while at every positive distance we count the product twice. -/
theorem polar (f : ℕ → ℤ) (i j a d : ℕ) (hij : i ≤ j) :
    mult d * (f (a+i*d) * f (a+j*d)) =
      segsq f i j a d - trim i (segsq f i j) a d - trim j (segsq f i j) a d +
      trim i (trim j (segsq f i j)) a d := by
  match d with
  | 0 => simp [mult, trim, segsq, segment_zero, sq]
  | 1 =>
    simp only [mult, trim, segsq, Nat.one_ne_zero, if_false, Nat.sub_self, if_true]
    rw [segment_first _ _ _ _ 0 hij, segment_zero, segment_zero]
    simp only [Nat.zero_add, Nat.mul_one]
    ring
  | d+2 =>
    simp only [mult, trim, segsq, show d+2-1 = d+1 by omega, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [segment_first _ _ _ _ (d+1) hij, segment_last _ _ _ (a+j) d hij,
      segment_first _ _ _ (a+i) d hij, show a+j+i = a+i+j by omega,
      show a+i+i*(d+1) = a+i*(d+2) by rw [Nat.mul_succ i (d+1)]; omega,
      show a+j+j*(d+1) = a+j*(d+2) by rw [Nat.mul_succ j (d+1)]; omega]
    ring

theorem pair_identity (f : ℕ → ℤ) (N k i j : ℕ) (hk : 1 ≤ k) (hij : i ≤ j) (hj : j ≤ k) :
    (∑ d ∈ range N, ∑ a ∈ range N,
      w N k a d * (mult d * (f (a+i*d) * f (a+j*d)))) =
    ∑ d ∈ range N, ∑ a ∈ range N,
      (w N k a d - w N k (a-i) (d+1) - w N k (a-j) (d+1) +
       w N k (a-i-j) (d+2)) * segsq f i j a d := by
  have hi : i ≤ k := le_trans hij hj
  have hw := w_inside N k
  simp only [polar f i j _ _ hij, mul_add, mul_sub, add_mul, sub_mul, sum_add_distrib,
    sum_sub_distrib]
  rw [shift_pair hw hk hi, shift_pair hw hk hj, shift_pair hw hk hi,
      shift_pair (extend_inside hw hi) hk hj]
  simp only [extend, show ∀ a : ℕ, a-j-i = a-i-j by intro; omega]

end Progressions
