module
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Basic
public import Positive
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace TraceAudit
open Finset

noncomputable def logCoeff (j : ℕ) (k : ℝ) : ℝ :=
  ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h

theorem logCoeff_zero (j : ℕ) {k : ℝ} (hk : 0 < k) :
    logCoeff j k = 0 ↔ k = 1 ∧ Odd j := by
  by_cases he : k = 1
  · subst k
    simp only [logCoeff, sub_self, one_pow, mul_one, true_and]
    constructor
    · intro hz
      by_contra ho
      rw [Nat.odd_iff] at ho
      have hpos : 0 < ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (0:ℝ)^(j-2*h) := by
        refine sum_pos' ?_ ⟨j/2, mem_range.mpr (by omega), ?_⟩
        · intro i hi
          rw [mem_range] at hi
          have hh : 0 < (mixed j i : ℝ) := by exact_mod_cast mixed_pos j i (by omega)
          positivity
        · rw [show j-2*(j/2) = 0 by omega, pow_zero, mul_one]
          exact_mod_cast mixed_pos j (j/2) (by omega)
      exact hpos.ne' hz
    · intro ho
      rw [Nat.odd_iff] at ho
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      rw [zero_pow (by omega : j-2*i ≠ 0), mul_zero]
  · have ha := sub_ne_zero.mpr he
    have hp : 0 < ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k/(k-1)^2)^h := by
      refine sum_pos ?_ (nonempty_range_iff.mpr (by omega))
      intro i hi
      rw [mem_range] at hi
      have hh : 0 < (mixed j i : ℝ) := by exact_mod_cast mixed_pos j i (by omega)
      positivity
    have eq : logCoeff j k = (k-1)^j *
        ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k/(k-1)^2)^h := by
      rw [logCoeff, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [pow_sub₀ _ ha (by omega : 2*i ≤ j), div_pow, ← pow_mul, div_eq_mul_inv]
      ring
    rw [eq]
    exact iff_of_false (mul_ne_zero (pow_ne_zero _ ha) hp.ne') (fun h => he h.1)

lemma alg_sum {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isAlgebraic_zero
  | insert i s hi ih => rw [sum_insert hi]; exact (hf i).add ih

theorem logCoeff_alg (j : ℕ) {k : ℝ} (hk : IsAlgebraic ℚ k) :
    IsAlgebraic ℚ (logCoeff j k) := by
  unfold logCoeff
  apply alg_sum
  intro i
  exact ((isAlgebraic_ratCast (A:=ℝ) ℚ (mixed j i)).mul ((hk.sub isAlgebraic_one).pow (j-2*i))).mul (hk.pow i)
end TraceAudit
