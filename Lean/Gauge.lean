module
public import Laurent

@[expose] public section
noncomputable section
namespace Direct
open Polynomial Finset HeunBand TraceAudit
set_option maxHeartbeats 1800000

abbrev Row := ℕ → ℝ[X]
def times (p : ℕ) (a b : Row) (n : ℕ) :=
  ∑ i ∈ range (n+1), a i * sh ((i:ℤ)-p) (b (n-i))
def top (k : ℝ) : Row
  | 0 => X^2
  | 1 => C (1-k)*X*(X+1)
  | 2 => C (-k)*(X+1)^2
  | _ => 0
def rowPow (b : Row) : ℕ → Row
  | 0 => fun r => if r=0 then 1 else 0
  | j+1 => times j (rowPow b j) b

def pot (v : ℕ → ℝ) : Row
  | 0 => X^2
  | l+1 => C (v l)

@[simp] lemma shift_zero (t : ℤ) : sh t 0 = 0 := by simp [sh]

theorem assoc (p q : ℕ) (a b c : Row) :
    times (p+q) (times p a b) c = times p a (times q b c) := by
  funext n
  simp only [times, sh_sum, sh_mul, sh_sh, sum_mul, mul_sum]
  let f (i l : ℕ) := a i * (sh ((i:ℤ)-p) (b l) *
      sh ((i:ℤ)-p+((l:ℤ)-q)) (c (n-i-l)))
  trans ∑ u ∈ range (n+1), ∑ i ∈ range (u+1), f i (u-i)
  · refine sum_congr rfl fun u hu => sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hu hi
    unfold f
    rw [show n-i-(u-i)=n-u by omega,
      show (i:ℤ)-↑p+((↑(u-i):ℤ)-↑q) = (u:ℤ)-↑(p+q) by omega,mul_assoc]
  rw [sum_range_diag_flip]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n+1-i = n-i+1 by omega]

theorem times_left (a : Row) (b : Row) :
    times 0 (rowPow a 0) b = b := by
  funext n
  simp [times,rowPow]

theorem times_right (p : ℕ) (b a : Row) :
    times p b (rowPow a 0) = b := by
  funext n
  rw [times,sum_range_succ]
  have hz : (∑ i ∈ range n, b i * sh ((i:ℤ)-p) (rowPow a 0 (n-i))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    simp [rowPow,show n-i≠0 by omega]
  rw [hz]
  simp [rowPow]

