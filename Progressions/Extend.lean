import Progressions.Basic

open Finset
namespace Progressions

/-- Every signing of [1,B] has a monochromatic progression of length m. -/
def monoAP (B m : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, signs f B → ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a+(m-1)*d ≤ B ∧
    ∀ i : ℕ, i < m → f (a+i*d) = f a

/-- Extending a monochromatic prefix loses at most one unit per extra term. -/
theorem extension (B k m l : ℕ) (hB : monoAP B m)
    (hl : 1 ≤ l) (hk : m ≤ k) (h : k+l ≤ 2*m) :
    ∀ f : ℕ → ℤ, signs f (2*B) → ∃ a d : ℕ,
      1 ≤ a ∧ 1 ≤ d ∧ a+(k-1)*d ≤ 2*B ∧ (l : ℤ) ≤ |ap f a d k| := by
  intro f hf
  obtain ⟨a, d, ha, hd, he, hmono⟩ := hB f (fun x hx hxB => hf x hx (by omega))
  have hend : a+(k-1)*d ≤ 2*B := by
    have ht := Nat.mul_le_mul_right d (show k-1 ≤ 2*(m-1) by omega)
    rw [Nat.mul_assoc] at ht
    omega
  refine ⟨a, d, ha, hd, hend, ?_⟩
  have hs := hf a ha (by omega)
  have hprefix : ap f a d m = (m : ℤ)*f a := by
    unfold ap
    calc
      _ = ∑ _i ∈ range m, f a := sum_congr rfl fun i hi => hmono i (mem_range.mp hi)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have bound : ∀ n : ℕ, m ≤ n → n ≤ k → 2*(m : ℤ) - n ≤ f a * ap f a d n := by
    intro n hm
    induction n, hm using Nat.le_induction with
    | base =>
      intro _
      rw [hprefix]
      rcases hs with ha1 | ha1 <;> rw [ha1] <;> linarith
    | succ i _ ih =>
      intro hi
      specialize ih (by omega)
      have hx := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
      have ht : -1 ≤ f a * f (a+i*d) := by
        rcases hf (a+i*d) (by omega) (by omega) with hp | hp <;>
          rcases hs with hq | hq <;> rw [hp, hq] <;> decide
      rw [ap_succ, mul_add, Nat.cast_succ]
      linarith
  have hfinal : (l : ℤ) ≤ f a * ap f a d k := le_trans (by omega) (bound k hk le_rfl)
  rcases hs with hpos | hneg
  · rw [hpos, one_mul] at hfinal
    exact hfinal.trans (le_abs_self _)
  · rw [hneg, neg_one_mul] at hfinal
    exact hfinal.trans (neg_le_abs _)

end Progressions
