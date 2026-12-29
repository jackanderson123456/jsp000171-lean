import Progressions.Gap
import Mathlib.Analysis.Real.Sqrt

open Finset
namespace Progressions

/-- Common formulation for the three thresholds. Only the signs on [1,N]
enter the conclusion. Each signing of that interval can be extended by +1. -/
def ForcesAbs (N k : ℕ) (t : ℝ) : Prop :=
  ∀ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + (k-1)*d ≤ N ∧
      t ≤ |∑ i : Fin k, X ((a : ℤ) + (i.val : ℤ)*d)|

theorem threshold_mono {N k : ℕ} {s t : ℝ} (h : ForcesAbs N k t) (hst : s ≤ t) :
    ForcesAbs N k s := by
  intro X hX
  obtain ⟨a,d,ha,hd,he,hv⟩ := h X hX
  exact ⟨a,d,ha,hd,he,hst.trans hv⟩

theorem real_form {N k T : ℕ} (h : forces N k T) : ForcesAbs N k (Real.sqrt T) := by
  intro X hX
  let f : ℕ → ℤ := fun n => if X (n : ℤ) = 1 then 1 else -1
  have hf : signs f N := by
    intro n _ _
    unfold f
    split <;> simp
  have hval (n : ℕ) : (f n : ℝ) = X (n : ℤ) := by
    rcases hX n with hn | hn <;> norm_num [f, hn]
  obtain ⟨a,d,ha,hd,he,hs⟩ := h f hf
  refine ⟨a,d,ha,hd,he,?_⟩
  have hv : (ap f a d k : ℝ) = ∑ i : Fin k, X ((a : ℤ) + (i.val : ℤ)*d) := by
    unfold ap
    rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [hval, Nat.cast_add, Nat.cast_mul]
  rw [← hv, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hs)

theorem bounds :
    (∀ k : ℕ, 1 ≤ k → ForcesAbs (49152*k^2*k.sqrt) k (Real.sqrt k)) ∧
    (∀ k : ℕ, 2 ≤ k → ForcesAbs (49152*k^2*k.sqrt) k 2) ∧
    (∀ k q T : ℕ, 1 ≤ k → T ≤ k → k ≤ q*(k+1-T) →
      ForcesAbs (654*q*k^2) k (Real.sqrt T)) := by
  refine ⟨fun k hk => real_form (square_root k hk), ?_,
    fun k q T hk ht hq => real_form (quadratic k q T hk ht hq)⟩
  intro k hk
  apply threshold_mono (real_form (threshold_two k hk))
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem positive_answers :
    ∃ C : ℕ, 1 < C ∧ (∀ k : ℕ, 2 ≤ k → ForcesAbs (C^k) k 2) ∧
      (∀ k : ℕ, 1 ≤ k → ForcesAbs (C^k) k (Real.sqrt k)) := by
  obtain ⟨C,hC,h₂,hr⟩ := exponential
  refine ⟨C,hC,?_,fun k hk => real_form (hr k hk)⟩
  intro k hk
  apply threshold_mono (real_form (h₂ k hk))
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

end Progressions
