import Progressions.Answers
import Progressions.General

open Filter
namespace Progressions

/-- General comparison, exact square-root bound, and all three exponential questions.
The proportional part invokes Davis's upstream theorem via `proportional`. -/
theorem erdos176 :
    (∀ k l : ℕ, 1 ≤ l → l ≤ k → ForcesAbs (2*W ((k+l+1)/2)) k (l : ℝ)) ∧
    (∀ k : ℕ, 1 ≤ k → ForcesAbs (49152*k^2*k.sqrt) k (Real.sqrt k)) ∧
    (∀ ε C : ℝ, 0 < ε → 1 < C →
      ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, ForcesAbs N k (ε*k) → C^k < (N : ℝ)) ∧
    (∃ C : ℕ, 1 < C ∧ (∀ k : ℕ, 2 ≤ k → ForcesAbs (C^k) k 2) ∧
      (∀ k : ℕ, 1 ≤ k → ForcesAbs (C^k) k (Real.sqrt k))) :=
  ⟨general_bound, bounds.1, answers⟩

end Progressions
