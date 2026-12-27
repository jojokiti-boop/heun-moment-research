module
public import Expansion

@[expose] public section

/-! # Sign of the logarithmic coefficient in the recurrence model

Paper A, the sign assertion in Theorem 1.1 for real positive k. These
statements concern the explicit sum logCoeff defined in Expansion.
-/

namespace TraceAudit
open Finset

/-- Every even row is strictly positive, including j = 0 and k = 1. -/
theorem logCoeff_even_pos (j : ℕ) (hj : Even j) {k : ℝ} (hk : 0 < k) :
    0 < logCoeff j k := by
  apply lt_of_le_of_ne
  · unfold logCoeff
    refine sum_nonneg fun i hi => ?_
    rw [mem_range] at hi
    have hmix : 0 < (mixed j i : ℝ) := by
      exact_mod_cast mixed_pos j i (by omega)
    have he : Even (j - 2*i) := by
      rw [Nat.even_iff] at hj ⊢
      omega
    exact mul_nonneg (mul_nonneg hmix.le (he.pow_nonneg _)) (pow_pos hk i).le
  · intro hz
    exact (Nat.not_odd_iff_even.mpr hj) ((logCoeff_zero j hk).mp hz.symm).2

/-- All three sign alternatives of an odd row, without algebraicity of k. -/
theorem logCoeff_odd_sign (j : ℕ) (hj : Odd j) {k : ℝ} (hk : 0 < k) :
    (logCoeff j k < 0 ↔ k < 1) ∧ (logCoeff j k = 0 ↔ k = 1) ∧
    (0 < logCoeff j k ↔ 1 < k) := by
  have hz : logCoeff j k = 0 ↔ k = 1 := by
    simp only [logCoeff_zero j hk, hj, and_true]
  have neg : k < 1 → logCoeff j k < 0 := by
    intro hlt
    unfold logCoeff
    refine sum_neg ?_ (nonempty_range_iff.mpr (by omega))
    intro i hi
    rw [mem_range] at hi
    have hmix : 0 < (mixed j i : ℝ) := by
      exact_mod_cast mixed_pos j i (by omega)
    have ho : Odd (j - 2*i) := by
      rw [Nat.odd_iff] at hj ⊢
      omega
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hmix (ho.pow_neg (sub_neg.mpr hlt))) (pow_pos hk i)
  have pos : 1 < k → 0 < logCoeff j k := by
    intro hgt
    unfold logCoeff
    refine sum_pos ?_ (nonempty_range_iff.mpr (by omega))
    intro i hi
    rw [mem_range] at hi
    have hmix : 0 < (mixed j i : ℝ) := by
      exact_mod_cast mixed_pos j i (by omega)
    exact mul_pos (mul_pos hmix (pow_pos (sub_pos.mpr hgt) _)) (pow_pos hk i)
  refine ⟨⟨?_, neg⟩, hz, ⟨?_, pos⟩⟩
  · intro hn
    rcases lt_trichotomy k 1 with lt | eq | gt
    · exact lt
    · exact False.elim (hn.ne (hz.mpr eq))
    · exact False.elim (lt_asymm hn (pos gt))
  · intro hp
    rcases lt_trichotomy k 1 with lt | eq | gt
    · exact False.elim (lt_asymm hp (neg lt))
    · exact False.elim (hp.ne' (hz.mpr eq))
    · exact gt

end TraceAudit

