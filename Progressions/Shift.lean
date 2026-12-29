import Progressions.Basic

open Finset
namespace Progressions

/-- Moving between the two ends of an interval when its length changes by one. -/
def trim (i : ℕ) (G : ℕ → ℕ → ℤ) (a d : ℕ) : ℤ :=
  if d = 0 then 0 else G (a+i) (d-1)

def extend (i : ℕ) (W : ℕ → ℕ → ℤ) (a d : ℕ) : ℤ := W (a-i) (d+1)

def inside (N k : ℕ) (W : ℕ → ℕ → ℤ) : Prop :=
  ∀ a d, a = 0 ∨ N ≤ a + k*d → W a d = 0

theorem w_inside (N k : ℕ) : inside N k (w N k) := by
  intro a d H
  rcases H with h | h
  · simp [w, h]
  · simp [w, Nat.sub_eq_zero_of_le h]

theorem extend_inside {N k i : ℕ} {W : ℕ → ℕ → ℤ} (h : inside N k W) (hi : i ≤ k) :
    inside N k (extend i W) := by
  intro a d H
  apply h
  rw [Nat.mul_succ]
  omega

theorem shift_sum (F : ℕ → ℤ) (N i : ℕ) (h : ∀ a, a < i ∨ N ≤ a → F a = 0) :
    ∑ a ∈ range N, F (a+i) = ∑ a ∈ range N, F a := by
  have h₁ : ∑ a ∈ range i, F a = 0 := sum_eq_zero fun a ha => h a (.inl (mem_range.mp ha))
  have h₂ : ∑ a ∈ range i, F (N+a) = 0 := sum_eq_zero fun a _ => h _ (.inr (by omega))
  have he := sum_range_add F i N
  rw [Nat.add_comm i N, sum_range_add, h₁, h₂, add_zero, zero_add] at he
  simpa only [Nat.add_comm i] using he.symm

/-- Finite summation by parts. The boundary terms vanish because the weight is supported
strictly inside the triangular region. -/
theorem shift_pair {N k i : ℕ} {W : ℕ → ℕ → ℤ} (h : inside N k W) (hk : 1 ≤ k)
    (hi : i ≤ k) (G : ℕ → ℕ → ℤ) :
    (∑ d ∈ range N, ∑ a ∈ range N, W a d * trim i G a d) =
      ∑ d ∈ range N, ∑ a ∈ range N, extend i W a d * G a d := by
  have H := extend_inside h hi
  let F := fun d => ∑ a ∈ range N, W a d * trim i G a d
  have hF : ∀ d, d < 1 ∨ N ≤ d → F d = 0 := by
    intro d hd
    apply sum_eq_zero
    intro a _
    rcases hd with h₀ | hd
    · simp [trim, show d = 0 by omega]
    · have hkd := Nat.mul_le_mul_right d hk
      rw [h a d (.inr (by omega)), zero_mul]
  change ∑ d ∈ range N, F d = _
  rw [← shift_sum F N 1 hF]
  apply sum_congr rfl
  intro d _
  let A := fun a => extend i W a d * G a d
  have hA : ∀ a, a < i ∨ N ≤ a → A a = 0 := by
    intro a ha
    dsimp [A]
    rcases ha with h₀ | ha
    · unfold extend
      rw [h _ _ (.inl (by omega)), zero_mul]
    · rw [H a d (.inr (by omega)), zero_mul]
  change F (d+1) = ∑ a ∈ range N, A a
  rw [← shift_sum A N i hA]
  apply sum_congr rfl
  intro a _
  simp [A, extend, trim]

end Progressions
