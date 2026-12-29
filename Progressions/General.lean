import Progressions.RealForm
import Progressions.Ramsey

namespace Progressions

open Classical in
noncomputable def W (m : ℕ) := if h : 1 ≤ m then Nat.find (finite_mono m h) else 0

theorem W_spec (m : ℕ) (hm : 1 ≤ m) :
    monoAP (W m) m ∧ ∀ B, monoAP B m → W m ≤ B := by
  classical
  rw [W, dif_pos hm]
  exact ⟨Nat.find_spec (finite_mono m hm), fun B h => Nat.find_min' _ h⟩

/-- For every positive integral threshold up to k, the monochromatic
number for the shorter length ceil((k+l)/2) suffices after doubling. -/
theorem general_bound (k l : ℕ) (hl : 1 ≤ l) (hk : l ≤ k) :
    ForcesAbs (2*W ((k+l+1)/2)) k (l : ℝ) := by
  let m := (k+l+1)/2
  have hm : 1 ≤ m := by unfold m; omega
  have hr : forces (2*W m) k (l^2) := by
    intro f hf
    obtain ⟨a,d,ha,hd,he,hs⟩ := extension (W m) k m l (W_spec m hm).1 hl
      (by unfold m; omega) (by unfold m; omega) f hf
    refine ⟨a,d,ha,hd,he,?_⟩
    rw [Nat.cast_pow, ← sq_abs (ap f a d k)]
    exact pow_le_pow_left₀ (Int.natCast_nonneg _) hs 2
  have h := real_form hr
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at h
  exact h

theorem has_least (k : ℕ) (t : ℝ) (hk : 1 ≤ k) (ht : t ≤ k) :
    ∃ N, ForcesAbs N k t ∧ ∀ B, ForcesAbs B k t → N ≤ B := by
  classical
  have h : ∃ N, ForcesAbs N k t :=
    ⟨_, threshold_mono (general_bound k k hk le_rfl) ht⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun B hb => Nat.find_min' h hb⟩

end Progressions
