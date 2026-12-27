module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! Coefficient arrays for (7.1) and (7.2). The d-exponent is implicit.
No hypotheses about positivity of a table or about the result of an external computation. -/
namespace TraceAudit
open Finset
def pot : ℕ → ℕ → ℚ
  | 0, h => if h = 0 then 1/3 else 0
  | 1, h => if h = 0 then 1/15 else if h = 1 then 1/5 else 0
  | 2, h => if h = 0 then 8/189 else if h = 1 then 4/21 else 0
  | n+3, h => (96 / (4*(n:ℚ)^2 + 22*n + 18)) *
      ∑ i : Fin (n+1), ∑ t ∈ range (h+1),
        pot (i.val+1) t * pot (n+1-i.val) (h-t)
termination_by l _ => l
decreasing_by all_goals omega

theorem pot_nn (l h : ℕ) : 0 ≤ pot l h := by
  induction l using Nat.strong_induction_on generalizing h with
  | ind l ih =>
    match l with
    | 0 | 1 | 2 => rw [pot]; split_ifs <;> norm_num
    | n+3 =>
      rw [pot]
      refine mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun t _ => ?_)
      exact mul_nonneg (ih _ (by omega) _) (ih _ (by omega) _)

theorem pot_support (l h : ℕ) (bad : l+1 < 2*h) : pot l h = 0 := by
  induction l using Nat.strong_induction_on generalizing h with
  | ind l ih =>
    match l with
    | 0 | 1 | 2 => rw [pot]; split_ifs <;> first | rfl | omega
    | n+3 =>
      rw [pot]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun t ht => ?_)
      by_cases left : i.val+1+1 < 2*t
      · exact mul_eq_zero_of_left (ih _ (by omega) _ left) _
      · exact mul_eq_zero_of_right _ (ih _ (by omega) _ (by omega))

def back (k : ℕ) : ℚ := k*(4*(k:ℚ)^2-1)/(8*(2*k+1))
def slope (k : ℕ) : ℚ := (k:ℚ)/(8*(2*k+1))
def scale (k l : ℕ) : ℚ := (2*(k:ℚ)+1+l)/(2*k+1)

lemma back_nn (k : ℕ) : 0 ≤ back k := by
  cases k with
  | zero => norm_num [back]
  | succ n =>
    unfold back
    push_cast
    have h : 0 ≤ 4*((n:ℚ)+1)^2-1 := by nlinarith [(Nat.cast_nonneg (α:=ℚ) n)]
    positivity

lemma slope_nn (k : ℕ) : 0 ≤ slope k := by unfold slope; positivity
lemma scale_pos (k l : ℕ) : 0 < scale k l := by unfold scale; positivity

/-- [d^(j-k-2h) e^h z^r] m_{k,j}. Indices outside the triangle are zero. -/
def row : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, k, h, r => if k = 0 ∧ h = 0 ∧ r = 0 then 1 else 0
  | j+1, k, h, r => back k * row j (k-1) h r +
      if r = 0 then 0 else
      slope k * row j (k-1) h (r-1) +
      ∑ l ∈ range (j+1), scale k l *
        ∑ t ∈ range (h+1), pot l t * row j (k+l) (h-t) (r-1)

theorem row_nn (j k h r : ℕ) : 0 ≤ row j k h r := by
  induction j generalizing k h r with
  | zero => rw [row]; split <;> norm_num
  | succ j ih =>
    rw [row]
    refine add_nonneg (mul_nonneg (back_nn k) (ih _ _ _)) ?_
    split
    · exact le_rfl
    · refine add_nonneg (mul_nonneg (slope_nn _) (ih _ _ _)) (sum_nonneg fun l _ => ?_)
      exact mul_nonneg (scale_pos _ _).le
        (sum_nonneg fun t _ => mul_nonneg (pot_nn _ _) (ih _ _ _))

theorem row_support (j k h r : ℕ) (bad : j < k+2*h ∨ j < r) : row j k h r = 0 := by
  induction j generalizing k h r with
  | zero => rw [row]; split <;> first | rfl | omega
  | succ j ih =>
    rw [row, ih (k-1) h r (by omega), mul_zero, zero_add]
    split
    · rfl
    · rw [ih (k-1) h (r-1) (by omega), mul_zero, zero_add]
      refine sum_eq_zero fun l _ => mul_eq_zero_of_right _ (sum_eq_zero fun t ht => ?_)
      by_cases ht' : l+1 < 2*t
      · exact mul_eq_zero_of_left (pot_support _ _ ht') _
      · exact mul_eq_zero_of_right _ (ih _ _ _ (by omega))

lemma up_pos (j k h l t : ℕ) (hl : l ≤ j) (ht : t ≤ h) (hv : 0 < pot l t)
    (prev : 0 < row j (k+l) (h-t) j) : 0 < row (j+1) k h (j+1) := by
  rw [row, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (back_nn _) (row_nn ..))
    (add_pos_of_nonneg_of_pos (mul_nonneg (slope_nn _) (row_nn ..)) ?_)
  refine sum_pos' (fun i _ => mul_nonneg (scale_pos _ _).le
    (sum_nonneg fun s _ => mul_nonneg (pot_nn _ _) (row_nn ..))) ?_
  refine ⟨l, mem_range.mpr (by omega), mul_pos (scale_pos _ _) ?_⟩
  exact sum_pos' (fun s _ => mul_nonneg (pot_nn _ _) (row_nn ..))
    ⟨t, mem_range.mpr (by omega), mul_pos hv prev⟩

lemma down_pos (j h : ℕ) (prev : 0 < row j 0 h j) : 0 < row (j+1) 1 h (j+1) := by
  rw [row, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (back_nn _) (row_nn ..))
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num [slope]) prev) ?_)
  exact sum_nonneg fun i _ => mul_nonneg (scale_pos _ _).le
    (sum_nonneg fun t _ => mul_nonneg (pot_nn _ _) (row_nn ..))

theorem leading_pos (j h : ℕ) (ok : 2*h ≤ j) : 0 < row j 0 h j := by
  induction j using Nat.strong_induction_on generalizing h with
  | ind j ih =>
    cases j with
    | zero =>
      have hz : h = 0 := by omega
      norm_num [hz, row]
    | succ j =>
      by_cases inner : 2*h ≤ j
      · exact up_pos j 0 h 0 0 (by omega) (by omega) (by norm_num [pot]) (ih j (by omega) h inner)
      · cases j with
        | zero => omega
        | succ m =>
          exact up_pos (m+1) 0 h 1 1 (by omega) (by omega) (by norm_num [pot])
            (down_pos m (h-1) (ih m (by omega) (h-1) (by omega)))

def mixed (j h : ℕ) : ℚ := ∑ r ∈ range (j+1), row j 0 h r

theorem mixed_pos (j h : ℕ) (ok : 2*h ≤ j) : 0 < mixed j h :=
  sum_pos' (fun r _ => row_nn ..) ⟨j, mem_range.mpr (by omega), leading_pos j h ok⟩
end TraceAudit
