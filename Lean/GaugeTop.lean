module
public import Gauge

@[expose] public section
noncomputable section
namespace Direct
open Polynomial Finset HeunBand

/-- The negative bandwidth of T^j is at most j. -/
theorem below_bottom (k : ℝ) (j : ℕ) (d : ℤ) (hd : d < -(j:ℤ)) :
    twalk k 1 j d = 0 := by
  induction j generalizing d with
  | zero => simp [twalk, show d ≠ 0 by omega]
  | succ j ih =>
    rw [twalk]
    simp only [ih (d-1) (by omega), ih d (by omega), ih (d+1) (by omega),
      mul_zero, add_zero, sub_zero]

theorem times_top (k : ℝ) (p : ℕ) (a : Row) (r : ℕ) :
    times p a (top k) (r+2) =
      a r * sh ((r:ℤ)-p) (C (-k)*(X+1)^2) +
      a (r+1) * sh ((r:ℤ)+1-p) (C (1-k)*X*(X+1)) +
      a (r+2) * sh ((r:ℤ)+2-p) (X^2) := by
  have hz : (∑ i ∈ range r, a i * sh ((i:ℤ)-p) (top k (r+2-i))) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [show r+2-i = (r-1-i)+3 by omega]
    simp [top]
  rw [times, sum_range_succ, sum_range_succ, sum_range_succ, hz, zero_add]
  simp [show r+2-r = 2 by omega, show r+2-(r+1) = 1 by omega, top]

set_option maxHeartbeats 1000000 in
/-- The conjugation x ↦ -x changes only the off-diagonal signs. The
row index r counts degrees above the lowest possible exponent, n-j. -/
theorem top_band (k : ℝ) (j r : ℕ) :
    rowPow (top k) j r = (-1:ℝ[X])^(r+j) * twalk k 1 j ((r:ℤ)-j) := by
  induction j generalizing r with
  | zero =>
    by_cases h : r = 0 <;> simp [rowPow, twalk, h]
  | succ j ih =>
    rw [rowPow]
    match r with
    | 0 =>
      rw [times, sum_range_one, ih]
      conv_rhs => rw [twalk]
      simp only [top, Nat.sub_self, Nat.cast_zero, Nat.cast_succ, sh_X, sh_pow]
      rw [below_bottom k j (0-(↑j+1)-1) (by omega),
        below_bottom k j (0-(↑j+1)) (by omega), show (0:ℤ)-(↑j+1)+1 = 0-↑j by omega]
      simp [pow_add]
      ring
    | 1 =>
      rw [times, sum_range_succ, sum_range_one, ih, ih]
      conv_rhs => rw [twalk]
      simp only [top, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        sh_add, sh_one, sh_C, sh_X, sh_pow, sh_mul]
      rw [below_bottom k j (1-(↑j+1)-1) (by omega),
        show (1:ℤ)-(↑j+1)+1 = 1-↑j by omega, show (1:ℤ)-(↑j+1) = 0-↑j by omega]
      simp [pow_add]
      ring
    | r+2 =>
      rw [times_top, ih, ih, ih]
      conv_rhs => rw [twalk]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sh_add, sh_one, sh_C, sh_X,
        sh_pow, sh_mul]
      rw [show (r:ℤ)+2-(↑j+1)-1 = ↑r-↑j by omega,
        show (r:ℤ)+2-(↑j+1)+1 = ↑r+2-↑j by omega,
        show (r:ℤ)+2-(↑j+1) = ↑r+1-↑j by omega]
      simp [pow_add]
      ring

theorem top_eq (k : ℝ) (j : ℕ) :
    rowPow (top k) j j = twalk k 1 j 0 := by
  rw [top_band, sub_self, ← two_mul, pow_mul]
  simp

end Direct
