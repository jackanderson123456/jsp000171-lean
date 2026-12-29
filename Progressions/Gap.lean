import Progressions.Bounds

open Finset
namespace Progressions

theorem gap_loss (f : ℕ → ℤ) (N k m L T u : ℕ) (hk : 1 ≤ k)
    (hN : N = 6*L) (hL : L = k*m) (hp : 1 ≤ L) (hu : T+u ≤ k+1) (ht : T ≤ k)
    (hs : ∀ a d, 1 ≤ a → 1 ≤ d → a+(k-1)*d ≤ N → (ap f a d k)^2 < (T : ℤ)) :
    (u : ℤ) * m * (L : ℤ)^3 ≤ deficit f N k := by
  have h : small f N k := by
    intro a d ha hd he
    exact lt_of_lt_of_le (hs a d ha hd he) (by omega)
  have hM : m ≤ L := by have := Nat.mul_le_mul_right m hk; omega
  have hstep : ∀ t < m, (L : ℤ)*((L : ℤ)^2 * u) ≤
      ∑ a ∈ range N, loss f N k a (t+1) := by
    intro t ht'
    have hd : k*(t+1) ≤ L := (Nat.mul_le_mul_left k ht').trans_eq hL.symm
    have hpos := fun x => loss_nonneg f N k x (t+1) h (Nat.succ_pos _)
    apply le_trans _ (slice_le _ N (2*L) L (by omega) hpos)
    rw [show (L : ℤ)*((L : ℤ)^2*u) = ∑ _x ∈ range L, (L : ℤ)^2*u by
      rw [sum_const, card_range, nsmul_eq_mul]]
    apply sum_le_sum
    intro x hx
    have hx' : x < L := mem_range.mp hx
    have he : 2*L+x+(k-1)*(t+1) ≤ N := by
      have := Nat.mul_le_mul_right (t+1) (Nat.sub_le k 1)
      omega
    have hw := hs (2*L+x) (t+1) (by omega) (by omega) he
    apply le_trans _ (loss_lower f N k (2*L+x) (t+1) L h hN (by omega) (by omega) hd (by omega))
    exact mul_le_mul_of_nonneg_left (by omega) (sq_nonneg _)
  calc
    _ = ∑ _t ∈ range m, (L : ℤ)*((L : ℤ)^2 * u) := by
      rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ range m, ∑ a ∈ range N, loss f N k a (t+1) :=
      sum_le_sum fun t ht' => hstep t (mem_range.mp ht')
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m ≤ N))
      fun t _ _ => sum_nonneg fun a _ => loss_nonneg f N k a (t+1) h (by omega)

/-- A second bound that keeps track of the gap below the exact square-root threshold. -/
theorem gap_bound (k m T u : ℕ) (hk : 1 ≤ k) (ht : T ≤ k)
    (hu : T+u ≤ k+1) (hm : 108*k^2 < u*m) : forces (6*(k*m)) k T := by
  intro f hf
  by_contra h
  have hs : ∀ a d, 1 ≤ a → 1 ≤ d → a+(k-1)*d ≤ 6*(k*m) → (ap f a d k)^2 < (T : ℤ) :=
    fun a d ha hd he => lt_of_not_ge fun hw => h ⟨a, d, ha, hd, he, hw⟩
  have hmp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hm)
  have hp := Nat.mul_pos hk hmp
  have lo := gap_loss f _ k m (k*m) T u hk rfl rfl hp hu ht hs
  have up := deficit_upper f _ k hf hk
  have hm' : 108*(k : ℤ)^2 < (u : ℤ)*m := by exact_mod_cast hm
  let L : ℤ := ↑(k*m)
  have hlt := mul_lt_mul_of_pos_right hm' (pow_pos (by omega : 0 < L) 3)
  rw [Nat.cast_mul 6, Nat.cast_ofNat] at up
  unfold L at hlt
  linarith only [lo, up, hlt]

/-- An explicit quadratic interval length for each fixed fraction below one
of the squared threshold. The parameter q is an inverse relative gap. -/
theorem quadratic (k q T : ℕ) (hk : 1 ≤ k) (ht : T ≤ k)
    (hq : k ≤ q*(k+1-T)) : forces (654*q*k^2) k T := by
  rw [show 654*q*k^2 = 6*(k*(109*q*k)) by ring]
  apply gap_bound k (109*q*k) T (k+1-T) hk ht (by omega)
  have H := Nat.mul_le_mul_right k hq
  nlinarith only [H, Nat.mul_pos hk hk]

end Progressions
