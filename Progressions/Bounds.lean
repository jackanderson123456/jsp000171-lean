import Progressions.SquareRoot

namespace Progressions

theorem enlarge {A B k T : ℕ} (h : forces A k T) (hle : A ≤ B) : forces B k T := by
  intro f hf
  obtain ⟨a, d, ha, hd, he, hs⟩ := h f (fun x hx hx' => hf x hx (hx'.trans hle))
  exact ⟨a, d, ha, hd, he.trans hle, hs⟩

theorem square_ge_four (x : ℤ) (hx : 2 ≤ x^2) : 4 ≤ x^2 := by
  by_cases hp : 2 ≤ x
  · nlinarith
  by_cases hn : x ≤ -2
  · nlinarith
  have ht : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases ht with h | h | h <;> subst x <;> norm_num at hx

/-- The same bound also covers the threshold two for every length at least two. -/
theorem threshold_two (k : ℕ) (hk : 2 ≤ k) :
    forces (49152 * k^2 * k.sqrt) k 4 := by
  intro f hf
  obtain ⟨a, d, ha, hd, he, hs⟩ := square_root k (by omega) f hf
  exact ⟨a, d, ha, hd, he, square_ge_four _ ((by omega : (2 : ℤ) ≤ k).trans hs)⟩

theorem length_bound (k : ℕ) (hk : 1 ≤ k) :
    49152 * k^2 * k.sqrt ≤ 393216^k := by
  have h₁ : k ≤ 2^k := (Nat.lt_two_pow_self).le
  have h₂ : 49152 ≤ 49152^k := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 49152) hk)
  calc
    _ ≤ 49152^k * (2^k)^2 * 2^k :=
      Nat.mul_le_mul (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left h₁ 2))
        ((Nat.sqrt_le_self k).trans h₁)
    _ = (49152 * 2 * 2 * 2)^k := by simp only [mul_pow]; ring
    _ = _ := by rfl

theorem exponential :
    ∃ C : ℕ, 1 < C ∧ (∀ k : ℕ, 2 ≤ k → forces (C^k) k 4) ∧
      (∀ k : ℕ, 1 ≤ k → forces (C^k) k k) := by
  refine ⟨393216, by decide, ?_, ?_⟩
  · intro k hk
    exact enlarge (threshold_two k hk) (length_bound k (by omega))
  · intro k hk
    exact enlarge (square_root k hk) (length_bound k hk)

end Progressions
