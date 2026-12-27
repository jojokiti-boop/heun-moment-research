module
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Polynomial Finset
namespace HeunMean

/-- The rational functional taking X^n to the Bernoulli number with B₁ = -1/2. -/
def mean : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun n => LinearMap.mul ℚ ℚ (bernoulli n))

@[simp] theorem mean_power (n : ℕ) : mean (X ^ n) = bernoulli n := by
  simp [mean, lsum_apply, ← monomial_one_right_eq_X_pow, sum_monomial_index]

theorem mean_diff_power (n : ℕ) :
    mean ((X + 1) ^ n - X ^ n) = (n : ℚ) * 0 ^ (n - 1) := by
  rw [add_pow, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right,
    ← nsmul_eq_mul', map_sum, map_nsmul, mean_power]
  simp only [nsmul_eq_mul, sum_bernoulli]
  cases n with
  | zero => simp
  | succ n => cases n <;> simp

/-- Paper A, the difference identity, for all rational polynomials. -/
theorem mean_diff (P : ℚ[X]) :
    mean (P.comp (X + 1) - P) = (derivative P).eval 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [add_comp, add_sub_add_comm, map_add, hP, hQ, map_add, eval_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      ← mul_sub, derivative_C_mul, derivative_X_pow, eval_mul, eval_C,
      eval_mul, eval_C, eval_pow, eval_X, C_mul', map_smul, mean_diff_power, smul_eq_mul]

theorem fall_diff (n : ℕ) :
    (descPochhammer ℚ (n+1)).comp (X+1) - descPochhammer ℚ (n+1) =
    (n+1) • descPochhammer ℚ n := by
  nth_rw 1 [descPochhammer_succ_left]
  rw [mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp,
    add_sub_cancel_right, comp_X, descPochhammer_succ_right, nsmul_eq_mul]
  push_cast
  ring

theorem fall_deriv (n : ℕ) :
    (derivative (descPochhammer ℚ (n+1))).eval 0 =
    (-1 : ℚ)^n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right ℚ (n+1), derivative_mul, eval_add, eval_mul,
      eval_mul, descPochhammer_ne_zero_eval_zero _ (Nat.succ_ne_zero n), ih,
      eval_sub, eval_X, eval_natCast, pow_succ, Nat.factorial_succ]
    push_cast
    ring

theorem mean_fall (n : ℕ) :
    mean (descPochhammer ℚ n) = (-1 : ℚ)^n * n.factorial / (n+1) := by
  have h := mean_diff (descPochhammer ℚ (n+1))
  rw [fall_diff, map_nsmul, nsmul_eq_mul, fall_deriv, Nat.cast_succ] at h
  rw [eq_div_iff (by positivity), mul_comm, h]


/-- The commutator rule needs a double zero of the flux. -/
theorem mean_diff_factor (P Q : ℚ[X]) (hP : P.eval 0 = 0) (hQ : Q.eval 0 = 0) :
    mean ((P * Q).comp (X + 1) - P * Q) = 0 := by
  rw [mean_diff, derivative_mul, eval_add, eval_mul, eval_mul, hP, hQ]
  ring

/-- Translation defect when the upward crossing at index -1 vanishes. -/
theorem mean_translation (A : ℚ[X]) (h : A.eval (-1) = 0) :
    mean ((X * A.comp (X - 1)).comp (X + 1) - X * A.comp (X - 1)) = 0 := by
  apply mean_diff_factor
  · simp
  · simpa [eval_comp] using h

/-- For T(a,b), define U(n)=A_(n,n-1), V(n)=A_(n-1,n).
This is the Bernoulli mean of the four off-diagonal terms in [T,A]_(n,n).
The two diagonal terms cancel. No global traciality is assumed. -/
theorem mean_T_commutator (a b : ℚ) (U V : ℚ[X]) :
    mean ((-C b * (X+1)^2 * U.comp (X+1) + C a * X^2 * V) -
      (-C b * X^2 * U + C a * (X+1)^2 * V.comp (X+1))) = 0 := by
  let Q : ℚ[X] := X * (-C b * U - C a * V)
  have h := mean_diff_factor X Q (by simp) (by simp [Q])
  rw [← h]
  congr 1
  simp only [Q, mul_comp, X_comp, sub_comp, neg_comp, C_comp]
  ring

end HeunMean

