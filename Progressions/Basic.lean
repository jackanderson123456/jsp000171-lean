import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Progressions

def ap (f : ℕ → ℤ) (a d k : ℕ) : ℤ := ∑ i ∈ range k, f (a + i*d)

def w (N k a d : ℕ) : ℤ := (↑(a - k*d) : ℤ) * ↑(N - (a + k*d))

def mult (d : ℕ) : ℤ := if d = 0 then 1 else 2

def signs (f : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ N → f a = 1 ∨ f a = -1

def small (f : ℕ → ℤ) (N k : ℕ) : Prop :=
  ∀ a d, 1 ≤ a → 1 ≤ d → a + (k-1)*d ≤ N → (ap f a d k)^2 < (k : ℤ)

theorem w_nonneg (N k a d : ℕ) : 0 ≤ w N k a d :=
  mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem mult_pos (d : ℕ) : 0 < mult d := by unfold mult; split <;> decide

theorem ap_succ (f : ℕ → ℤ) (a d k : ℕ) :
    ap f a d (k+1) = ap f a d k + f (a+k*d) := sum_range_succ _ _

theorem ap_cons (f : ℕ → ℤ) (a d k : ℕ) :
    ap f a d (k+1) = f a + ap f (a+d) d k := by
  unfold ap
  rw [sum_range_succ', add_comm]
  simp only [zero_mul, add_zero, Nat.succ_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  omega

end Progressions
