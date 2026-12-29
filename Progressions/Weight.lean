import Progressions.Basic

namespace Progressions

/-- Allow the left endpoint to cross zero. In this case the left factor vanishes. -/
private theorem shift_prod (N a b u t : ℕ) (ht : t ≤ u) :
    (↑(a - t - (b + u)) : ℤ) * ↑(N - (a - t + (b + u))) =
      (↑(a - b - (u + t)) : ℤ) * ↑(N - (a + b) - (u - t)) := by
  rw [show a - t - (b + u) = a - b - (u + t) by omega]
  by_cases h : t ≤ a
  · rw [show N - (a - t + (b + u)) = N - (a + b) - (u - t) by omega]
  · simp [show a - b - (u + t) = 0 by omega]

/-- Each truncated factor drops less after the other shift. -/
private theorem mixed_prod (x y p q r s : ℕ) :
    0 ≤ (x : ℤ) * y - ↑(x - p) * ↑(y - q) - ↑(x - r) * ↑(y - s) +
      ↑(x - p - r) * ↑(y - q - s) := by
  have hx : ((↑(x - r) : ℤ) - ↑(x - p - r)) * ↑(y - s) ≤
      ((x : ℤ) - ↑(x - p)) * y :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hy : (↑(x - p - r) : ℤ) * (↑(y - s) - (↑(y - q - s) : ℤ)) ≤
      ↑(x - p) * ((y : ℤ) - ↑(y - q)) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  linarith only [hx, hy]

theorem mixed (N k a d i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    0 ≤ w N k a d - w N k (a-i) (d+1) - w N k (a-j) (d+1) +
      w N k (a-i-j) (d+2) := by
  unfold w
  rw [Nat.mul_succ, show k * (d+2) = k*d + (k+k) by ring, Nat.sub_sub a i j,
    shift_prod N a (k*d) k i hi, shift_prod N a (k*d) k j hj,
    shift_prod N a (k*d) (k+k) (i+j) (by omega),
    show k+k+(i+j) = (k+i)+(k+j) by omega,
    show k+k-(i+j) = (k-i)+(k-j) by omega,
    ← Nat.sub_sub (a - k*d) (k+i) (k+j),
    ← Nat.sub_sub (N - (a + k*d)) (k-i) (k-j)]
  exact mixed_prod (a - k*d) (N - (a + k*d)) (k+i) (k-i) (k+j) (k-j)

end Progressions
