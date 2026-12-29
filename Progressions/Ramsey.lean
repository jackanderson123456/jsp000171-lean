import Progressions.Basic
import Progressions.Extend
import Mathlib.Combinatorics.HalesJewett

open Finset
namespace Progressions

/-- Finitary van der Waerden for two colours. As in David Wärn's
`Combinatorics.exists_mono_homothetic_copy`, sum the coordinates of a
Hales–Jewett line. Here the size of the cube fixes the interval in advance. -/
theorem finite_mono (m : ℕ) (hm : 1 ≤ m) : ∃ B, monoAP B m := by
  classical
  obtain ⟨ι, _inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin m) Bool
  refine ⟨1 + Fintype.card ι * m, ?_⟩
  intro f hf
  let pos (v : ι → Fin m) := 1 + ∑ j, (v j).val
  have bounded (v : ι → Fin m) : pos v ≤ 1 + Fintype.card ι * m := by
    have h : (∑ j, (v j).val) ≤ ∑ _j : ι, m :=
      sum_le_sum fun j _ => (v j).isLt.le
    simpa [pos, sum_const, nsmul_eq_mul] using Nat.add_le_add_left h 1
  obtain ⟨l, c, hc⟩ := hι fun v => decide (f (pos v) = 1)
  let z : Fin m := ⟨0, hm⟩
  let s : Finset ι := {j | l.idxFun j = none}
  have hs : 1 ≤ s.card := by
    obtain ⟨j, hj⟩ := l.proper
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let a := 1 + ∑ j ∈ sᶜ, (l z j).val
  have line (x : Fin m) : pos (l x) = a + x.val * s.card := by
    have hv : ∑ j ∈ s, (l x j).val = x.val * s.card := by
      calc
        _ = ∑ _j ∈ s, x.val := sum_congr rfl fun j hj => by
          rw [l.apply_none x j (mem_filter.mp hj).2]
        _ = _ := by simp [sum_const, nsmul_eq_mul, Nat.mul_comm]
    have hcst : ∑ j ∈ sᶜ, (l x j).val = ∑ j ∈ sᶜ, (l z j).val := by
      refine sum_congr rfl ?_
      intro j hj
      have hn : l.idxFun j ≠ none := fun e =>
        (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ j, e⟩)
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hn
      simp [← hy]
    unfold pos a
    rw [← sum_add_sum_compl s, hv, hcst, Nat.add_comm (x.val * s.card), Nat.add_assoc]
  have color (x : Fin m) : f (a + x.val * s.card) = if c then 1 else -1 := by
    rw [← line x]
    have hx : decide (f (pos (l x)) = 1) = c := hc x
    rcases hf (pos (l x)) (Nat.le_add_right _ _) (bounded _) with e|e <;> simp [← hx, e]
  refine ⟨a, s.card, Nat.le_add_right _ _, hs, ?_, ?_⟩
  · let last : Fin m := ⟨m-1, by omega⟩
    exact (line last).symm.le.trans (bounded _)
  · intro i hi
    exact (color ⟨i, hi⟩).trans (by simpa [z] using (color z).symm)

end Progressions
