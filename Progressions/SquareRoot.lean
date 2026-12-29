import Progressions.Lower

open Finset
namespace Progressions

/-- A progression in [1,N] with strictly positive step and squared discrepancy ≥ T. -/
def forces (N k T : ℕ) : Prop := ∀ f : ℕ → ℤ, signs f N →
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k-1)*d ≤ N ∧ (T : ℤ) ≤ (ap f a d k)^2

theorem no_small (f : ℕ → ℤ) (N k r b L : ℕ) (hf : signs f N)
    (hk : 2 ≤ k) (hr2 : r^2 ≤ k) (hr : k < (r+1)^2)
    (hN : N = 6*L) (hL : L = k*(b*k)) (hL' : 1 ≤ L)
    (hb : 864*k < r*b) : ¬small f N k := by
  intro h
  have lo := deficit_lower f N k r b L hf h hk hr2 hr hN hL
  have up := deficit_upper f N k hf (by omega)
  have hb' : 864*(k : ℤ) < (r : ℤ)*b := by exact_mod_cast hb
  have hpos : 0 < (k : ℤ)*(L : ℤ)^3 :=
    mul_pos (by omega) (pow_pos (by omega) _)
  have hlt := mul_lt_mul_of_pos_right hb' hpos
  rw [hN, Nat.cast_mul, Nat.cast_ofNat] at up
  rw [Nat.cast_mul, hN] at lo
  linarith only [lo, up, hlt]

theorem forces_of_no_small (N k : ℕ) (H : ∀ f, signs f N → ¬small f N k) :
    forces N k k := by
  intro f hf
  by_contra h
  apply H f hf
  intro a d ha hd he
  exact lt_of_not_ge fun hs => h ⟨a, d, ha, hd, he, hs⟩

/-- Exact square-root threshold for all lengths, with a polynomial bound of degree 5/2. -/
theorem square_root (k : ℕ) (hk : 1 ≤ k) :
    forces (49152 * k^2 * k.sqrt) k k := by
  by_cases h1 : k = 1
  · subst k
    intro f hf
    refine ⟨1, 1, le_rfl, le_rfl, by decide, ?_⟩
    rcases hf 1 le_rfl (by decide) with h | h <;> simp [ap, h]
  have hr : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₂ := Nat.lt_succ_sqrt' k
  have hb : 864*k < k.sqrt*(8192*k.sqrt) := by
    have hu := Nat.pow_le_pow_left (show k.sqrt+1 ≤ 2*k.sqrt by omega) 2
    nlinarith only [h₂, hu, hk]
  apply forces_of_no_small
  intro f hf
  exact no_small f _ k k.sqrt (8192*k.sqrt) (k*((8192*k.sqrt)*k)) hf (by omega)
    (Nat.sqrt_le' k) h₂ (by ring) rfl
    (Nat.mul_pos hk (Nat.mul_pos (Nat.mul_pos (by decide) hr) hk)) hb

end Progressions
