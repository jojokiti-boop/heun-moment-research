module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

/-! # The non-logarithmic summand of Paper A

The finite support S and the polynomial coefficients d are parameters.
The expressions below use field division and integer powers. For the
trace formula we separately record the nonvanishing conditions at k > 0.
-/

namespace TraceAudit

open Polynomial

variable (S : Finset (ℕ × ℕ)) (d : ℕ → ℕ → Polynomial ℚ)

/-- Normal-order formula for A, with p = (r,i). The exponent r - i
is an integer, so lower powers of v are retained for r < i. -/
noncomputable def normalA {K : Type*} [Field K] [Algebra ℚ K] (k : K) : K :=
  ∑ p ∈ S.filter (fun p => p.1 ≠ p.2),
    aeval k (d p.1 p.2) *
    ((-1 : K) ^ p.2 * (p.2.factorial : K) / ((p.2 : K) + 1)) *
    (((1 + k) ^ ((p.1 : ℤ) - (p.2 : ℤ)) - 1) / ((p.1 : K) - (p.2 : K)))

/-- The calculation commutes with an extension of the coefficient field. -/
theorem normalA_map {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L] (k : K) :
    normalA S d (algebraMap K L k) = algebraMap K L (normalA S d k) := by
  simp only [normalA, map_sum, map_mul, map_div₀, map_sub, map_add, map_pow,
    map_zpow₀, map_neg, map_one, map_natCast, aeval_algebraMap_apply]

/-- The value at an algebraic real parameter is algebraic. -/
theorem normalA_algebraic {k : ℝ} (hk : IsAlgebraic ℚ k) :
    IsAlgebraic ℚ (normalA S d k) := by
  let x : algebraicClosure ℚ ℝ := ⟨k, mem_algebraicClosure_iff.mpr hk⟩
  change IsAlgebraic ℚ (normalA S d (algebraMap (algebraicClosure ℚ ℝ) ℝ x))
  rw [normalA_map]
  exact mem_algebraicClosure_iff.mp (normalA S d x).property

/-- At the exceptional parameter one the value is rational. -/
theorem normalA_one : ∃ q : ℚ, normalA S d (1 : ℝ) = (q : ℝ) := by
  refine ⟨normalA S d (1 : ℚ), ?_⟩
  have h := normalA_map S d (L := ℝ) (1 : ℚ)
  rw [map_one] at h
  exact h

/-- Nonzero base and nonzero denominators for precisely the terms retained. -/
theorem normalA_defined {k : ℝ} (hk : 0 < k) {p : ℕ × ℕ}
    (hp : p ∈ S.filter (fun p => p.1 ≠ p.2)) :
    0 < 1 + k ∧ 0 < (p.2 : ℝ) + 1 ∧ (p.1 : ℝ) - (p.2 : ℝ) ≠ 0 := by
  refine ⟨add_pos zero_lt_one hk, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one,
    sub_ne_zero.mpr ?_⟩
  exact fun he => (Finset.mem_filter.mp hp).2 (Nat.cast_injective (R := ℝ) he)

end TraceAudit

