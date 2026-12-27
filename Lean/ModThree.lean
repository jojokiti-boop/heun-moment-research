module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The three-site matrix in Paper A. The proof uses a cubic matrix identity
and a two-step recursion, so repeated and zero eigenvalues cause no issue.
-/

namespace HeunModThree
open Matrix

/-- The same tridiagonal matrix over a general commutative ring, with variable center. -/
def tridiagonal {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -b, 0; a, c, -b; 0, a, 0]

private theorem cubic {R : Type*} [CommRing R] (a b c : R) :
    tridiagonal a b c ^ 3 = c • (tridiagonal a b c ^ 2) + (-(2*a*b)) • tridiagonal a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, tridiagonal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem tr_one {R : Type*} [CommRing R] (a b c : R) :
    Matrix.trace (tridiagonal a b c) = c := by
  simp [tridiagonal, Matrix.trace, Fin.sum_univ_three]

private theorem tr_two {R : Type*} [CommRing R] (a b c : R) :
    Matrix.trace (tridiagonal a b c ^ 2) = c^2 - 4*a*b := by
  simp [pow_two, tridiagonal, Matrix.trace, Fin.sum_univ_three]
  ring

/-- The matrix T₃ of Section 4, with rows indexed from zero. -/
def T (a b : ZMod 3) := tridiagonal a b (2*(b-a))

theorem T_cubic (a b : ZMod 3) :
    T a b ^ 3 = (a-b) • (T a b ^ 2) + (a*b) • T a b := by
  have h : (2 : ZMod 3) = -1 := by decide
  unfold T
  rw [cubic, h]
  simp [neg_sub]

theorem T_rec (a b : ZMod 3) (n : ℕ) :
    Matrix.trace (T a b ^ (n + 3)) =
      (a-b) * Matrix.trace (T a b ^ (n+2)) + a*b * Matrix.trace (T a b ^ (n+1)) := by
  rw [pow_add, T_cubic, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, pow_add, pow_add, pow_one]

theorem trace_succ (a b : ZMod 3) (n : ℕ) :
    Matrix.trace (T a b ^ (n+1)) = a^(n+1) + (-b)^(n+1) := by
  have h : (2 : ZMod 3) = -1 := by decide
  have h4 : (4 : ZMod 3) = -2 := by decide
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [T, tr_one, h, sub_eq_add_neg]
  | one =>
    simp only [show 1+1=(2:ℕ) from rfl, T, tr_two, h4]
    rw [show 2*(b-a) = a-b from by rw [h]; ring]
    ring
  | more n ih ih' =>
    rw [T_rec, ih, ih']
    simp only [pow_succ]
    ring

/-- The power trace, valid at every positive exponent including repetitions. -/
theorem trace_T (a b : ZMod 3) (j : ℕ) (hj : 0 < j) :
    Matrix.trace (T a b ^ j) = a^j + (-b)^j := by
  cases j with
  | zero => exact False.elim ((Nat.lt_irrefl _) hj)
  | succ n => exact trace_succ a b n

/-- Reduction of integer parameters, written with a single cast on the right. -/
theorem trace_T_int (a b : ℤ) (j : ℕ) (hj : 0 < j) :
    Matrix.trace (T (a : ZMod 3) (b : ZMod 3) ^ j) =
      ((a^j + (-b)^j : ℤ) : ZMod 3) := by
  rw [trace_T _ _ _ hj, Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_neg]

end HeunModThree
