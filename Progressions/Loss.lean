import Progressions.Moment
import Progressions.Diagonal

open Finset
namespace Progressions

def loss (f : ℕ → ℤ) (N k a d : ℕ) := w N k a d * ((k : ℤ) - (ap f a d k)^2)

def deficit (f : ℕ → ℤ) (N k : ℕ) :=
  ∑ t ∈ range N, ∑ a ∈ range N, loss f N k a (t+1)

theorem loss_nonneg (f : ℕ → ℤ) (N k a d : ℕ) (h : small f N k) (hd : 1 ≤ d) :
    0 ≤ loss f N k a d := by
  by_cases hw : w N k a d = 0
  · simp [loss, hw]
  have H := on_support N k a d hw
  have he : a+(k-1)*d ≤ N := by
    have := Nat.mul_le_mul_right d (Nat.sub_le k 1)
    omega
  exact mul_nonneg (w_nonneg N k a d) (sub_nonneg.mpr (h a d H.1 hd he).le)

theorem deficit_upper (f : ℕ → ℤ) (N k : ℕ) (hf : signs f N) (hk : 1 ≤ k) :
    2 * deficit f N k ≤ (N : ℤ)^3 * (k : ℤ)^2 := by
  let U := fun d => ∑ a ∈ range N, w N k a d * (mult d * ((ap f a d k)^2 - (k : ℤ)))
  have hN : U N = 0 := by
    apply sum_eq_zero
    intro a _
    have hb := Nat.mul_le_mul_right N hk
    rw [w_inside N k a N (.inr (by omega)), zero_mul]
  have pos := moment_nonneg f N k k hf le_rfl
  change 0 ≤ ∑ d ∈ range N, U d at pos
  have hex := sum_range_succ U N
  rw [hN, add_zero, sum_range_succ'] at hex
  have he : (∑ t ∈ range N, U (t+1)) = -(2 * deficit f N k) := by
    unfold deficit
    simp only [mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro a _
    simp only [loss, mult, Nat.succ_ne_zero, if_false]
    ring
  rw [← hex, he] at pos
  have h₀ : U 0 ≤ (N : ℤ)^3 * (k : ℤ)^2 := by
    simpa only [U, mult, if_true, one_mul] using diagonal f N k hf
  linarith only [pos, h₀]

theorem slice_le (F : ℕ → ℤ) (N a l : ℕ) (ha : a+l ≤ N)
    (h : ∀ x, 0 ≤ F x) :
    ∑ x ∈ range l, F (a+x) ≤ ∑ x ∈ range N, F x := by
  calc
    _ ≤ ∑ x ∈ range (a+l), F x := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => h i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono ha) (fun i _ _ => h i)

theorem slice_loss (f : ℕ → ℤ) (N k a l m : ℕ) (h : small f N k)
    (ha : a+m+l ≤ N) :
    (∑ x ∈ range l, ∑ t ∈ range m, (loss f N k (a+x) (t+1) +
      loss f N k (a+x+(t+1)) (t+1))) ≤ 2 * deficit f N k := by
  rw [sum_comm]
  let A := fun t => ∑ x ∈ range N, loss f N k x (t+1)
  have hm : (∑ t ∈ range m, A t) ≤ deficit f N k := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m ≤ N))
      fun t _ _ => sum_nonneg fun x _ => loss_nonneg f N k x (t+1) h (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by decide : (0:ℤ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have ht' : t < m := mem_range.mp ht
  rw [sum_add_distrib, two_mul]
  have hpos := fun x => loss_nonneg f N k x (t+1) h (Nat.succ_pos _)
  apply add_le_add (slice_le _ N a l (by omega) hpos)
  simp_rw [show ∀ x, a+x+(t+1) = a+(t+1)+x by intro; omega]
  exact slice_le _ N (a+(t+1)) l (by omega) hpos

end Progressions
