module
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

@[expose] public section

/-! # The final arithmetic deduction in Paper A

The variables A, B and M denote the values at one parameter k and degree j.
The integral identity and the characterization of zeros of B are explicit
hypotheses. No operator, kernel, or specific mixed polynomial is defined here.
-/

namespace TraceAudit

/-- Specialize the complex logarithm theorem to the real branch at 1 + k. -/
theorem logOneAdd_transcendental {k : ℝ} (hk : 0 < k) (hka : IsAlgebraic ℚ k) :
    Transcendental ℚ (Real.log (1 + k)) := by
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have h1 : 1 < 1 + k := lt_add_of_pos_right 1 hk
  have hp : 0 ≤ 1 + k := le_trans zero_le_one h1.le
  have hreal : IsAlgebraic ℤ (1 + k) := (isAlgebraic_one.add hka).restrictScalars ℤ
  have hc : IsAlgebraic ℤ ((1 + k : ℝ) : ℂ) := by
    simpa only [Complex.coe_algebraMap] using hreal.algebraMap (A := ℂ)
  have hn : Complex.log ((1 + k : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hp]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos h1).ne'
  intro halg
  apply Complex.transcendental_log hn hc
  rw [← Complex.ofReal_log hp]
  simpa only [Complex.coe_algebraMap] using
    (halg.restrictScalars ℤ).algebraMap (A := ℂ)

/-- A nonconstant affine change with algebraic coefficients preserves
transcendence of this logarithm. -/
theorem affineLog_transcendental {k A B : ℝ} (hk : 0 < k)
    (hka : IsAlgebraic ℚ k) (ha : IsAlgebraic ℚ A) (hb : IsAlgebraic ℚ B)
    (hn : B ≠ 0) : Transcendental ℚ (A + B * Real.log (1 + k)) := by
  intro h
  apply logOneAdd_transcendental hk hka
  have hdiv := (h.sub ha).mul hb.inv
  rw [add_sub_cancel_left, ← div_eq_mul_inv, mul_div_cancel_left₀ _ hn] at hdiv
  exact hdiv

/-- Conditional form of the rationality and transcendence classification.
The analytic trace formula, the algebraicity of its two coefficients, the
rational value of the first coefficient at one and the precise zero set
of the second must be supplied for the intended application. -/
theorem traceClassification {k A B M : ℝ} {j : ℕ} (hk : 0 < k)
    (hka : IsAlgebraic ℚ k) (ha : IsAlgebraic ℚ A) (hb : IsAlgebraic ℚ B)
    (hM : M = A + B * Real.log (1 + k))
    (hA1 : k = 1 → ∃ q : ℚ, A = (q : ℝ))
    (hB : B = 0 ↔ k = 1 ∧ Odd j) :
    ((∃ q : ℚ, M = (q : ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ M ↔ ¬(k = 1 ∧ Odd j)) := by
  have rat : k = 1 ∧ Odd j → ∃ q : ℚ, M = (q : ℝ) := by
    intro he
    rw [hM, hB.mpr he, zero_mul, add_zero]
    exact hA1 he.1
  have tr : ¬(k = 1 ∧ Odd j) → Transcendental ℚ M := by
    intro he
    rw [hM]
    exact affineLog_transcendental hk hka ha hb (mt hB.mp he)
  have excl : (∃ q : ℚ, M = (q : ℝ)) → ¬Transcendental ℚ M := by
    rintro ⟨q, hq⟩ ht
    apply ht
    rw [hq]
    exact isAlgebraic_ratCast ℚ q
  refine ⟨⟨?_, rat⟩, ⟨?_, tr⟩⟩
  · intro hr
    by_contra he
    exact excl hr (tr he)
  · exact fun ht he => excl (rat he) ht

end TraceAudit

