module
public import Mean

@[expose] public section
/-! Polynomial bands for the exact change of origin in the Heun operator.
The two polynomial variables, from inner to outer, are the exponent n and
the change of origin t. No infinite Laurent matrix product is needed. -/
noncomputable section
namespace HeunBand
open Polynomial Finset
variable {K : Type*} [Field K]

/-- A power of L written in the variable y with v=y+t. The output
exponent is n+d, the input exponent is n. This is last-step multiplication. -/
def walk (k : K) : ℕ → ℤ → K[X][X]
  | 0, d => if d = 0 then 1 else 0
  | j+1, d =>
    let m : K[X][X] := C (X + (d : K[X]))
    let t : K[X][X] := X
    let b := C (C k)
    m^2 * walk k j (d-1) +
      ((3*t-b-2)*m*(m+1)+t-1) * walk k j d +
      (3*t^2-2*(b+2)*t+b+1)*(m+1)^2 * walk k j (d+1) +
      (t^3-(b+2)*t^2+(b+1)*t)*(m+1)*(m+2) * walk k j (d+2)

/-- A path from exponent −1 can never reach a nonnegative exponent. -/
theorem crossing (k : K) (j : ℕ) (d : ℤ) (hd : 0 < d) :
    (walk k j d).map (evalRingHom (-1)) = 0 := by
  induction j generalizing d with
  | zero => rw [walk, ite_eq_right (ne_of_gt hd), Polynomial.map_zero]
  | succ j ih =>
    rw [walk]
    simp only [Polynomial.map_add, Polynomial.map_mul, ih d hd,
      ih (d+1) (by omega), ih (d+2) (by omega), mul_zero, add_zero]
    by_cases he : d = 1
    · subst d
      simp [Polynomial.map_pow]
    · rw [ih (d-1) (by omega), mul_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
/-- The polynomial translation equation for every diagonal and every power. -/
theorem transport (k : K) (j : ℕ) (d : ℤ) :
    derivative (walk k j d) =
      C (X + (d : K[X]) + 1) * walk k j (d+1) -
        C X * (walk k j (d+1)).map (compRingHom (X-1)) := by
  induction j generalizing d with
  | zero =>
    by_cases hh : d + 1 = 0
    · rw [show d = -1 by omega]
      simp
      simp [walk]
    · simp [walk, hh]; split <;> simp
  | succ j ih =>
    simp only [walk]
    simp only [derivative_mul, map_add, map_sub, derivative_X, derivative_C, derivative_pow,
      derivative_one, derivative_ofNat, ih, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_ofNat, sub_add_cancel, show d+1+1 = d+2 by omega,
      show d+2+1 = d+1+2 by omega]
    have hx : compRingHom (X - 1) (X : K[X]) = X-1 := X_comp
    have hk : compRingHom (X - 1) (C k) = C k := C_comp
    simp only [map_sub, map_natCast, map_intCast, map_ofNat, map_one, hx, hk,
      add_sub_cancel_right, zero_mul, mul_zero, add_zero, zero_add, mul_one, sub_zero]
    norm_num
    ring
/-- Scalar extension of the rational Bernoulli functional. -/
def mean : K[X] →ₗ[K] K :=
  Polynomial.lsum (fun n => LinearMap.mul K K (bernoulli n : K))

@[simp] theorem mean_power (n : ℕ) : mean (X ^ n : K[X]) = (bernoulli n : K) := by
  simp [mean, lsum_apply, ← monomial_one_right_eq_X_pow, sum_monomial_index]

variable [CharZero K]

theorem mean_map (P : ℚ[X]) :
    mean (P.map (algebraMap ℚ K)) = (HeunMean.mean P : K) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [Polynomial.map_add, map_add, hP, hQ, map_add, Rat.cast_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, C_mul', C_mul', map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mean_power, HeunMean.mean_power, Rat.cast_mul]
    simp

theorem mean_diff_power (n : ℕ) :
    mean ((X + 1) ^ n - X ^ n : K[X]) = (n : K) * 0 ^ (n - 1) := by
  have e := mean_map (K := K) ((X + 1) ^ n - X ^ n)
  rw [HeunMean.mean_diff_power] at e
  simpa using e

theorem mean_fall (n : ℕ) :
    mean (descPochhammer K n) = (-1 : K)^n * n.factorial / (n+1) := by
  have e := mean_map (K := K) (descPochhammer ℚ n)
  rw [HeunMean.mean_fall, descPochhammer_map] at e
  simpa using e

theorem mean_diff (P : K[X]) :
    mean (P.comp (X + 1) - P) = (derivative P).eval 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [add_comp, add_sub_add_comm, map_add, hP, hQ, map_add, eval_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      ← mul_sub, derivative_C_mul, derivative_X_pow, eval_mul, eval_C,
      eval_mul, eval_C, eval_pow, eval_X, C_mul', map_smul, mean_diff_power, smul_eq_mul]

/-- The commutator rule needs a double zero of the flux. -/
theorem mean_diff_factor (P Q : K[X]) (hP : P.eval 0 = 0) (hQ : Q.eval 0 = 0) :
    mean ((P * Q).comp (X + 1) - P * Q) = 0 := by
  rw [mean_diff, derivative_mul, eval_add, eval_mul, eval_mul, hP, hQ]
  ring

/-- Translation defect when the upward crossing at index -1 vanishes. -/
theorem mean_translation (A : K[X]) (h : A.eval (-1) = 0) :
    mean ((X * A.comp (X - 1)).comp (X + 1) - X * A.comp (X - 1)) = 0 := by
  apply mean_diff_factor
  · simp
  · simpa [eval_comp] using h

/-- Every nonconstant coefficient of the diagonal in the origin parameter
has Bernoulli mean zero. The positive band supplies the second zero of the flux. -/
theorem mean_coeff_succ (k : K) (j i : ℕ) :
    mean ((walk k j 0).coeff (i+1)) = 0 := by
  let P := walk k j 0
  let Q := walk k j 1
  have hd : derivative P = C (X+1)*Q - C X* Q.map (compRingHom (X-1)) := by
    simpa [P, Q] using transport k j 0
  have h0 : Q.map (evalRingHom (-1)) = 0 := crossing k j 1 (by decide)
  have hh := congrArg (fun f : K[X][X] => f.coeff i) hd
  simp only [coeff_derivative, coeff_sub, coeff_C_mul, coeff_map] at hh
  change P.coeff (i+1) * ((i : K[X]) + 1) =
    (X + 1) * Q.coeff i - X * (Q.coeff i).comp (X-1) at hh
  have h1 := congrArg (fun f : K[X] => f.coeff i) h0
  simp only [coeff_map, coeff_zero] at h1
  have ht := mean_translation (Q.coeff i) h1
  rw [mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp,
    add_sub_cancel_right, comp_X, ← hh] at ht
  rw [mul_comm, show (↑i + 1 : K[X]) = C ((i : K)+1) by simp, C_mul',
    map_smul, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast Nat.succ_ne_zero i)

/-- Invariance under arbitrary translations, established coefficientwise. -/
theorem origin (k t : K) (j : ℕ) :
    mean ((walk k j 0).eval (C t)) = mean ((walk k j 0).eval 0) := by
  rw [← coeff_zero_eq_eval_zero, eval_eq_sum_range, sum_range_succ', map_add, map_sum]
  simp [← map_pow, mul_comm _ (C _), C_mul', mean_coeff_succ]
/-- Powers of T(a,b) under last-step multiplication on Laurent monomials.
Positive d means that the output exponent exceeds the input exponent by d. -/
def twalk (a b : K) : ℕ → ℤ → K[X]
  | 0, d => if d = 0 then 1 else 0
  | j+1, d =>
    let m : K[X] := X + (d : K[X])
    C a * m^2 * twalk a b j (d-1) +
      (C b - C a)*m*(m+1) * twalk a b j d -
      C b * (m+1)^2 * twalk a b j (d+1)

omit [CharZero K] in
/-- Scaling the variable u = k x. -/
theorem scale {k : K} (hk : k ≠ 0) (j : ℕ) (d : ℤ) :
    twalk k 1 j d = C (k ^ d) * (walk k j d).eval 1 := by
  induction j generalizing d with
  | zero =>
    by_cases hd : d = 0 <;> simp [walk, twalk, hd]
  | succ j ih =>
    have hp : k^(d+1) = k^d * k := by rw [zpow_add₀ hk, zpow_one]
    have hn : k^(d-1) * k = k^d := by rw [← zpow_add_one₀ hk, sub_add_cancel]
    simp only [twalk, walk, ih, hp, map_mul, map_one, eval_add, eval_mul,
      eval_pow, eval_sub, eval_ofNat, eval_X, eval_C, eval_one]
    have hm : C (k^(d-1)) * C k = C (k^d) := by rw [← map_mul, hn]
    rw [← hm]
    ring

theorem bridge {k : K} (hk : k ≠ 0) (j : ℕ) :
    mean ((walk k j 0).eval 0) = mean (twalk k 1 j 0) := by
  rw [scale hk]
  simpa using (origin k 1 j).symm

/-- Laurent band symbol of a finite normal ordering. Its coefficients are
read from the action of each v^r∂^i on the formal monomial v^X. -/
def symbol (S : Finset (ℕ × ℕ)) (e : ℕ → ℕ → K) (d : ℤ) : K[X] :=
  ∑ p ∈ S.filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d),
    C (e p.1 p.2) * descPochhammer K p.2

/-- Input is equality of the action on every band, before any averaging.
The sum on the left specializes definitionally to TraceAudit.normalB. -/
theorem normal_bridge {k : K} (hk : k ≠ 0) (j : ℕ)
    (S : Finset (ℕ × ℕ)) (e : ℕ → ℕ → K)
    (h : ∀ d, symbol S e d = (walk k j d).eval 0) :
    (∑ p ∈ S.filter (fun p => p.1 = p.2),
      e p.1 p.2 * ((-1 : K)^p.2 * p.2.factorial / ((p.2 : K)+1))) =
    mean (twalk k 1 j 0) := by
  rw [← bridge hk, ← h]
  simp only [symbol, map_sum, C_mul', map_smul, mean_fall, smul_eq_mul,
    sub_eq_zero, Nat.cast_inj]

end HeunBand
