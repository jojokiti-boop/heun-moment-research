module
public import Gauge

@[expose] public section
noncomputable section
namespace Direct
open Polynomial Finset HeunBand TraceAudit
set_option maxHeartbeats 2000000

lemma times_pot (p : ℕ) (a : Row) (v : ℕ → ℝ) (n : ℕ) :
    times p a (pot v) n = (X+(((n:ℤ)-p:ℤ):ℝ[X]))^2 * a n +
       ∑ l ∈ range n, C (v l) * a (n-1-l) := by
  rw [times,sum_range_succ, add_comm]
  congr 1
  · simp [pot,mul_comm]
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show n-(n-1-i) = i+1 by omega,pot,sh_C,mul_comm]

theorem radial_match (v : ℕ → ℝ) (m j r : ℕ) (hr : r ≤ m) :
    rowPow (pot v) j r = power v m j ((j:ℤ)-r) := by
  induction j generalizing r with
  | zero => simp [rowPow,power]
  | succ j ih =>
    rw [rowPow,times_pot,power,left,ih _ hr]
    congr 1
    · rw [show (↑(j+1):ℤ)-r-1=(j:ℤ)-r by omega]
      push_cast
      ring
    · trans ∑ l ∈ range r, C (v l)*power v m j (↑(j+1)-(r:ℤ)+l)
      · refine sum_congr rfl fun l hl => ?_
        rw [mem_range] at hl
        rw [ih _ (by omega), show (j:ℤ)-↑(r-1-l)=↑(j+1)-(r:ℤ)+l by omega]
      · refine sum_subset (range_mono (by omega)) fun l _ hl => ?_
        rw [mem_range] at hl
        rw [support v m j _ (by omega),mul_zero]

lemma assoc_zero (j : ℕ) (a b c : Row) :
    times j (times j a b) c = times j a (times 0 b c) := assoc j 0 a b c

theorem intertwine (a b U : Row) (h : times 0 U a = times 1 b U) (j : ℕ) :
    times 0 U (rowPow a j) = times j (rowPow b j) U := by
  induction j with
  | zero => rw [times_right,times_left]
  | succ j ih =>
    rw [rowPow,rowPow,←assoc,ih,zero_add,assoc_zero j, h,←assoc]

theorem rotate (U Q : Row) (j : ℕ)
    (hq : ∀ r i : ℕ, i+r<j → (X-(i:ℝ[X]))^2 ∣ Q r) :
    mean (times 0 U Q j) = mean (times j Q U j) := by
  rw [times,times,←sum_range_reflect (fun i => Q i * _) (j+1), map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only [Nat.add_sub_cancel,Int.natCast_zero,sub_zero]
  rw [show j-(j-i) = i by omega,show (↑(j-i):ℤ)-j= -(i:ℤ) by omega,
    ← slide i (Q (j-i) * sh (-(i:ℤ)) (U i))
      (fun l hl => dvd_mul_of_dvd_left (hq _ l (by omega)) _)]
  simp [mul_comm]

theorem conjugate_mean (v : ℕ → ℝ) (b U W : Row)
    (h : times 0 U (pot v) = times 1 b U)
    (hu : times 0 U W = rowPow b 0) (hw : times 0 W U = rowPow b 0)
    (j : ℕ) : mean (rowPow b j j) = mean (power v j j 0) := by
  have fac (r i : ℕ) (hi : i+r<j) :
      (X-(i:ℝ[X]))^2 ∣ times j (rowPow (pot v) j) W r := by
    refine dvd_sum fun t ht => dvd_mul_of_dvd_left ?_ _
    rw [mem_range] at ht
    rw [radial_match v j j t (by omega)]
    exact square_factor _ _ _ _ i (by omega)
  have eq := rotate U _ j fac
  rw [← assoc,Nat.zero_add,intertwine _ _ U h,assoc_zero j,hu,times_right,
     assoc_zero j,hw,times_right,radial_match v j j j le_rfl,sub_self] at eq
  exact eq

theorem to_top (k : ℝ) (U : Row) (r : ℕ) :
    times 1 (top k) U r = X^2 * sh (-1) (U r) +
      (if r=0 then 0 else C (1-k)*X*(X+1)*U (r-1)) +
      (if r<2 then 0 else C (-k)*(X+1)^2*sh 1 (U (r-2))) := by
  match r with
  | 0 => simp [times,top]
  | 1 => simp [times,top,sum_range_succ]
  | n+2 =>
    unfold times
    rw [← sum_subset (s₁ := range 3) (range_mono (by omega)) (by
        intro i _ hi
        rw [mem_range] at hi
        obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ i)
        rw [add_comm 3 u,top,zero_mul] <;> omega)]
    simp [sum_range_succ,top]

