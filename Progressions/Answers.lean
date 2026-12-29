import Progressions.RealForm
import Conjectures.Erdos176Proportional

open Filter
namespace Progressions

/-- The negative answer is a consequence of Cinna Davis's proportional
theorem, formalized upstream with OpenAI Codex. Restrict the threshold
to at most 1/2 before applying the result for interior proportions. -/
theorem proportional (ε C : ℝ) (he : 0 < ε) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, ForcesAbs N k (ε*k) → C^k < (N : ℝ) := by
  let δ : ℝ := min ε (1/2)
  have hp : 0 < δ := lt_min he (by norm_num)
  have hd : δ ≤ ε := min_le_left _ _
  have hu : δ < 1 := lt_of_le_of_lt (min_le_right _ (1/2 : ℝ)) (by norm_num)
  filter_upwards [E176.superexponential δ hp hu C (lt_trans zero_lt_one hC)] with k h
  intro N hN
  exact h N (threshold_mono hN (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg k)))

/-- The three exponential questions in Erdős problem 176, in a single
positive-step convention. The last two bounds follow from the weighted
second moment. The first uses the explicitly attributed upstream theorem. -/
theorem answers :
    (∀ ε C : ℝ, 0 < ε → 1 < C →
      ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, ForcesAbs N k (ε*k) → C^k < (N : ℝ)) ∧
    (∃ C : ℕ, 1 < C ∧ (∀ k : ℕ, 2 ≤ k → ForcesAbs (C^k) k 2) ∧
      (∀ k : ℕ, 1 ≤ k → ForcesAbs (C^k) k (Real.sqrt k))) :=
  ⟨proportional, positive_answers⟩

end Progressions
