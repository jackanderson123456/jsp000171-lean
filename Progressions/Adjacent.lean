import Progressions.Basic

open Finset
namespace Progressions

private theorem in_bounds {x r : ℤ} (hr : 0 ≤ r) (hx : x^2 < (r+1)^2) :
    -r ≤ x ∧ x ≤ r := by
  constructor
  · by_contra h
    have h₁ : 0 ≤ -x - (r+1) := by omega
    have h₂ : 0 ≤ -x + (r+1) := by omega
    linarith only [hx, mul_nonneg h₁ h₂]
  · by_contra h
    have h₁ : 0 ≤ x - (r+1) := by omega
    have h₂ : 0 ≤ x + (r+1) := by omega
    linarith only [hx, mul_nonneg h₁ h₂]

private theorem two_deficits {x y k r : ℤ} (hx : x^2 < k) (hy : y^2 < k)
    (hr2 : r^2 ≤ k) (hr : k < (r+1)^2) (hd : x-y = 2 ∨ y-x = 2) :
    r ≤ k - x^2 + (k - y^2) := by
  by_cases hsmall : r ≤ 1
  · omega
  have hr0 : 0 ≤ r := by omega
  obtain ⟨hxl,hxu⟩ := in_bounds hr0 (lt_trans hx hr)
  obtain ⟨hyl,hyu⟩ := in_bounds hr0 (lt_trans hy hr)
  have hl : 0 ≤ 2*(r-1) + (x+y) := by omega
  have hu : 0 ≤ 2*(r-1) - (x+y) := by omega
  have hd2 : (x-y)^2 = 4 := by
    rcases hd with h | h
    · rw [h]
      decide
    · rw [show x-y = -2 by omega]
      decide
  have hr1 : 2 ≤ r := by omega
  linarith only [hr1, hr2, hd2, mul_nonneg hl hu]

/-- If the signs entering and leaving a window differ, the two adjacent
window sums lose at least r in total relative to the squared threshold. -/
theorem adjacent (f : ℕ → ℤ) (N k r a d : ℕ) (hf : signs f N) (h : small f N k)
    (hk : 2 ≤ k) (hr2 : r^2 ≤ k) (hr : k < (r+1)^2) (ha : 1 ≤ a)
    (hd : 1 ≤ d) (he : a+k*d ≤ N) :
    (r : ℤ)*(1 - f a*f (a+k*d)) ≤
      2*((k : ℤ) - (ap f a d k)^2 + ((k : ℤ) - (ap f (a+d) d k)^2)) := by
  have hstep : (k-1)*d + d = k*d := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  have hx := h a d ha hd (by omega)
  have hy := h (a+d) d (by omega) hd (by omega)
  have hslide := (ap_succ f a d k).symm.trans (ap_cons f a d k)
  have h2 : (r : ℤ)^2 ≤ k := by exact_mod_cast hr2
  have h3 : (k : ℤ) < ((r : ℤ)+1)^2 := by exact_mod_cast hr
  have hdiff := two_deficits hx hy h2 h3
  rcases hf a ha (by omega) with ha' | ha' <;>
    rcases hf (a+k*d) (by omega) he with he' | he' <;>
    rw [ha', he'] at hslide ⊢
  · simp only [one_mul, sub_self, mul_zero]
    omega
  · specialize hdiff (by omega)
    linarith only [hdiff]
  · specialize hdiff (by omega)
    linarith only [hdiff]
  · simp only [neg_mul_neg, one_mul, sub_self, mul_zero]
    omega

end Progressions
