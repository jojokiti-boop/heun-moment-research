module
public import Positive
public import Mathlib.NumberTheory.Bernoulli

@[expose] public section

namespace TraceAudit
open Polynomial Finset
noncomputable def P (j h : ℕ) : ℚ[X] :=
  ∑ r ∈ range (j+1), C (row j 0 h r) * X^r

theorem P_coeff (j h n : ℕ) : (P j h).coeff n = row j 0 h n := by
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ j
  · rw [sum_eq_single n]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn'
      exact False.elim (hn' (mem_range.mpr (by omega)))
  · rw [row_support j 0 h n (Or.inr (by omega))]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    simp [show n ≠ i by omega]

theorem P_nonneg (j h n : ℕ) : 0 ≤ (P j h).coeff n := by
  rw [P_coeff]
  exact row_nn ..

theorem P_degree (j h : ℕ) (ok : 2*h ≤ j) :
    (P j h).natDegree = j ∧ 0 < (P j h).coeff j := by
  have pos : 0 < (P j h).coeff j := by rw [P_coeff]; exact leading_pos j h ok
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ pos.ne', pos⟩
  exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
    (P_coeff j h n).trans (row_support _ _ _ _ (Or.inr hn))

theorem P_one (j h : ℕ) : (P j h).eval 1 = mixed j h := by
  simp [P, eval_finsetSum, mixed]

theorem P_positive (j h : ℕ) (ok : 2*h ≤ j) : 0 < (P j h).eval 1 := by
  rw [P_one]
  exact mixed_pos j h ok
end TraceAudit
