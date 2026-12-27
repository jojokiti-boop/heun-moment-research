module
public import Radial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Formal power series bridge, with no convergence or elliptic-function hypothesis.
Here X denotes the formal variable w of the paper. T stands for its cubic coordinate.
We clear the pole in the duplication formula by working with F = 4 w Y. -/

namespace TraceAudit
open Finset PowerSeries
noncomputable section

def uParam (d e : ℝ) := d^2/3 + e
def vParam (d e : ℝ) := 2*d^3/27 + d*e/3
def vSeries (d e : ℝ) : ℝ⟦X⟧ := mk (potential d e)

lemma ps_product (A B : ℝ⟦X⟧) (n : ℕ) :
    coeff n (A*B) = ∑ i ∈ range (n+1), coeff i A * coeff (n-i) B := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

/-- Initial value -d/3 and coefficient recursion of 2w T'' + T' = 3T²-u. -/
def coordCoeff (d e : ℝ) : ℕ → ℝ
  | 0 => -d/3
  | n+1 =>
    (3*(∑ i : Fin (n+1), coordCoeff d e i.val * coordCoeff d e (n-i.val)) -
      (if n=0 then uParam d e else 0)) / (((n:ℝ)+1)*(2*n+1))
termination_by n => n
decreasing_by all_goals omega

def coordinate (d e : ℝ) : ℝ⟦X⟧ := mk (coordCoeff d e)

theorem coordinate_origin (d e : ℝ) :
    constantCoeff (coordinate d e) = -d/3 := by
  rw [coordinate, constantCoeff_mk, coordCoeff]

theorem coordinate_initial (d e : ℝ) :
    constantCoeff (derivative (coordinate d e)) = -e := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative, coordinate, coeff_mk]
  norm_num [coordCoeff, uParam]
  ring

lemma euler_coeff (A : ℝ⟦X⟧) (n : ℕ) :
    coeff n (X * derivative A) = coeff n A * n := by
  cases n with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

theorem coordinate_ode (d e : ℝ) :
    let T := coordinate d e
    2*(X * derivative (derivative T)) + derivative T = 3*(T*T) - C (uParam d e) := by
  dsimp only
  ext n
  rw [map_add, coeff_ofNat_mul, euler_coeff, coeff_derivative, map_sub,
    coeff_ofNat_mul, ps_product, coeff_C]
  simp only [coordinate, coeff_mk]
  rw [coordCoeff, Fin.sum_univ_eq_sum_range (fun i => coordCoeff d e i * coordCoeff d e (n-i))]
  field_simp

theorem coordinate_first (d e : ℝ) :
    let T := coordinate d e
    X * (derivative T)^2 = T^3 - C (uParam d e)*T - C (vParam d e) := by
  dsimp only
  apply derivative.ext
  · simp only [map_sub, Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X, derivative_C]
    norm_num
    have ht := coordinate_ode d e
    dsimp only at ht
    linear_combination derivative (coordinate d e) * ht
  · simp [coordinate_origin, uParam, vParam]
    ring


namespace Regularized

def cubic (u v : ℝ) (T : ℝ⟦X⟧) := T^3 - C u*T - C v
def num (u v : ℝ) (T : ℝ⟦X⟧) := (3*T^2-C u)^2 - 8*T*cubic u v T
def jac (u v : ℝ) (T : ℝ⟦X⟧) :=
  -8*(cubic u v T)^2 + 12*T*cubic u v T*(3*T^2-C u) - (3*T^2-C u)^3

lemma cubic_deriv (u v : ℝ) (T : ℝ⟦X⟧) :
    derivative (cubic u v T) = (3*T^2-C u)*derivative T := by
  simp only [cubic, map_sub, derivative_pow, Derivation.leibniz, smul_eq_mul, derivative_C]
  norm_num
  ring

lemma num_deriv (u v : ℝ) (T : ℝ⟦X⟧) :
    cubic u v T * derivative (num u v T) - num u v T * derivative (cubic u v T) =
      jac u v T * derivative T := by
  simp only [num, jac, cubic_deriv, map_sub, Derivation.leibniz, smul_eq_mul, derivative_pow,
    derivative_C, show derivative (3:ℝ⟦X⟧) = 0 from derivative_C (r:=(3:ℝ)), show derivative (8:ℝ⟦X⟧) = 0 from derivative_C (r:=(8:ℝ))]
  norm_num
  ring

set_option maxHeartbeats 800000 in
lemma duplication (u v : ℝ) (T : ℝ⟦X⟧) :
    jac u v T ^ 2 = num u v T ^ 3 - 16*C u * cubic u v T ^ 2 * num u v T -
      64*C v * cubic u v T ^ 3 := by
  unfold jac num cubic
  ring

lemma quotient_deriv (P A F : ℝ⟦X⟧) (h : F*P=X*A) :
    P^2*(X*derivative F - F) =
      X^2*(P*derivative A - A*derivative P) := by
  have hh := congrArg derivative h
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X] at hh
  linear_combination (P*X) * hh - (P+X*derivative P) * h

lemma dup_first (u v : ℝ) (T F : ℝ⟦X⟧) (hd : derivative T ≠ 0)
    (ht : X*(derivative T)^2 = cubic u v T) (hf : F*(derivative T)^2 = num u v T) :
    (X*derivative F-F)^2 = F^3 - 16*C u * X^2 * F - 64*C v * X^3 := by
  have he : F*cubic u v T=X*num u v T := by rw [← ht, ← hf]; ring
  have hj := quotient_deriv _ _ _ he
  rw [num_deriv, ← ht] at hj
  have hq : (X*derivative F-F)*(derivative T)^3 = jac u v T := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hd)
    linear_combination hj
  apply mul_right_cancel₀ (pow_ne_zero 6 hd)
  have hy := duplication u v T
  rw [← ht, ← hf, ← hq] at hy
  linear_combination hy

lemma dup_zero (u v : ℝ) (T F : ℝ⟦X⟧) (hd : constantCoeff (derivative T) ≠ 0)
    (ht : X*(derivative T)^2 = cubic u v T) (hf : F*(derivative T)^2 = num u v T) :
    constantCoeff F = 1 := by
  have ha := congrArg derivative ht
  rw [cubic_deriv] at ha
  have hb := congrArg constantCoeff ha
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X, map_mul, map_add,
    constantCoeff_X, zero_mul, zero_add, mul_one] at hb
  have hc : constantCoeff (derivative T) = constantCoeff (3*T^2-C u) := by
    apply mul_right_cancel₀ hd
    simpa only [map_pow, sq, map_mul] using hb
  have hh := congrArg constantCoeff hf
  rw [num, ← ht] at hh
  simp only [map_mul, map_sub, map_pow, constantCoeff_X, zero_mul, mul_zero, sub_zero] at hh
  apply mul_right_cancel₀ (pow_ne_zero 2 hd)
  rw [one_mul, hh]
  congr 1
  simpa only [map_pow, map_sub, map_mul] using hc.symm


def eul (A : ℝ⟦X⟧) := X * derivative A

lemma second (u v : ℝ) (F : ℝ⟦X⟧) (h0 : constantCoeff F = 1)
    (h : (X*derivative F-F)^2 = F^3 - 16*C u * X^2 * F - 64*C v * X^3) :
    2*eul (eul F) - 5*eul F + 3*F = 3*(F*F) - C (16*u)*X^2 := by
  have hd : X*derivative F-F ≠ 0 := by
    intro he
    have ha := congrArg constantCoeff he
    simp [h0] at ha
  have h₁ := congrArg derivative h
  simp only [derivative_pow, map_sub, derivative_C, Derivation.leibniz, smul_eq_mul,
    derivative_X, show derivative (16:ℝ⟦X⟧) = 0 from derivative_C (r:=(16:ℝ)),
    show derivative (64:ℝ⟦X⟧) = 0 from derivative_C (r:=(64:ℝ))] at h₁
  norm_num at h₁
  apply mul_left_cancel₀ hd
  simp only [eul, Derivation.leibniz, derivative_X, smul_eq_mul, map_mul, map_ofNat]
  linear_combination X*h₁ - 3*h

lemma ode_coeff (u : ℝ) (F : ℝ⟦X⟧)
    (h : 2*eul (eul F) - 5*eul F + 3*F = 3*(F*F) - C (16*u)*X^2) (n : ℕ) :
    (2*(n:ℝ)^2 - 5*n + 3)*coeff n F =
      3*(∑ i ∈ range (n+1), coeff i F * coeff (n-i) F) -
      (if n = 2 then 16*u else 0) := by
  have he := congrArg (coeff n) h
  simp only [map_add, map_sub, coeff_ofNat_mul, eul, euler_coeff, ps_product F F,
    coeff_C_mul_X_pow] at he
  linear_combination he


lemma initials (u v : ℝ) (F : ℝ⟦X⟧) (h0 : constantCoeff F = 1)
    (h : (X*derivative F-F)^2 = F^3 - 16*C u * X^2 * F - 64*C v * X^3) :
    coeff 1 F = 0 ∧ coeff 2 F = 16*u/5 ∧ coeff 3 F = 64*v/7 := by
  have he := ode_coeff u F (second u v F h0 h)
  have h₁ : coeff 1 F = 0 := by
    have h₁' := he 1
    norm_num [sum_range_succ, h0] at h₁'
    linarith
  have h₂ : coeff 2 F = 16*u/5 := by
    have h₂' := he 2
    norm_num [sum_range_succ, h0, h₁] at h₂'
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [show 16 * C u * X^2 = C (16*u) * X^2 by rw [map_mul, map_ofNat],
    show 64 * C v * X^3 = C (64*v) * X^3 by rw [map_mul, map_ofNat],
    sq, pow_succ F 2, sq F] at h
  have hh := congrArg (coeff 3) h
  rw [map_sub, map_sub, ps_product, ps_product, ps_product] at hh
  simp only [sum_range_succ, coeff_C_mul_X_pow, ps_product F F, map_sub, euler_coeff] at hh
  norm_num [h₁, h0] at hh
  linarith

lemma interior_sum (F : ℝ⟦X⟧) (n : ℕ) (h0 : constantCoeff F = 1) (h₁ : coeff 1 F = 0) :
    (∑ i ∈ range (n+4+1), coeff i F * coeff (n+4-i) F) =
      (∑ i : Fin (n+1), coeff (i.val+2) F * coeff (n+2-i.val) F) + 2*coeff (n+4) F := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun i => coeff (i+2) F * coeff (n+2-i) F)]
  simp only [show ∀ i : ℕ, n+4-(i+1+1)=n+2-i from fun i => by omega,
    show n+2-(n+1)=1 by omega, Nat.sub_self, Nat.sub_zero, h₁, coeff_zero_eq_constantCoeff, h0]
  ring

lemma regular_step (u : ℝ) (F : ℝ⟦X⟧) (h0 : constantCoeff F = 1) (h₁ : coeff 1 F = 0)
    (h : 2*eul (eul F) - 5*eul F + 3*F = 3*(F*F) - C (16*u)*X^2) (n : ℕ) :
    (4*(n:ℝ)^2 + 22*n + 18)*coeff (n+4) F =
      6*∑ i : Fin (n+1), coeff (i.val+2) F * coeff (n+2-i.val) F := by
  have he := ode_coeff u F h (n+4)
  rw [interior_sum _ _ h0 h₁, ite_eq_right (by omega)] at he
  push_cast at he
  linear_combination 2*he


theorem identify (d e : ℝ) (F : ℝ⟦X⟧) (h0 : constantCoeff F = 1)
    (h : (X*derivative F-F)^2 =
      F^3 - 16*C (uParam d e) * X^2 * F - 64*C (vParam d e) * X^3) :
    F = 1 + 16*X*(vSeries d e - C (d/3)) := by
  obtain ⟨h₁,h₂,h₃⟩ := initials _ _ F h0 h
  have hp : ∀ l, 0 < l → coeff (l+1) F = 16*potential d e l := by
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro hl
      match l with
      | 0 => omega
      | 1 => norm_num [h₂, potential, wpCoef, uParam]; ring
      | 2 => norm_num [h₃, potential, wpCoef, vParam]; ring
      | n+3 =>
        have hs := regular_step _ F h0 h₁ (second _ _ F h0 h) n
        rw [potential_step]
        apply mul_left_cancel₀ (by positivity : 4*(n:ℝ)^2 + 22*n + 18 ≠ 0)
        rw [hs]
        let D : ℝ := 4*(n:ℝ)^2 + 22*n + 18
        rw [show D * (16 * (96/D * ∑ i : Fin (n+1), potential d e (i.val+1) *
            potential d e (n+1-i.val))) =
            1536 * ∑ i : Fin (n+1), potential d e (i.val+1) *
            potential d e (n+1-i.val) by
              have hh : D ≠ 0 := by unfold D; positivity
              field_simp
              ring, mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [show n+2-i.val = n+1-i.val+1 by omega, ih _ (by omega) (by omega),
          ih _ (by omega) (by omega)]
        ring
  rw [mul_assoc]
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [map_add, coeff_ofNat_mul, coeff_succ_X_mul, map_sub, vSeries, coeff_mk, coeff_C]
    by_cases h₀ : n = 0
    · simp [h₀,h₁,potential]
    simp [h₀, hp n (by omega)]

end Regularized


open Regularized

/-- A regular local coordinate satisfying the cubic first integral produces exactly
the scalar potential of the radial recurrence. No coefficient of F is assumed. -/
theorem regularization_of_first (d e : ℝ) (T : ℝ⟦X⟧) (hd : constantCoeff (derivative T) ≠ 0)
    (ht : X*(derivative T)^2 = T^3 - C (uParam d e)*T - C (vParam d e)) :
    (1+16*X*(vSeries d e-C (d/3)))*(derivative T)^2 =
      (3*T^2-C (uParam d e))^2 - 8*T*(X*(derivative T)^2) := by
  let F := num (uParam d e) (vParam d e) T * ((derivative T)^2)⁻¹
  have hf : F*(derivative T)^2 = num (uParam d e) (vParam d e) T := by
    unfold F
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [map_pow]; exact pow_ne_zero _ hd), mul_one]
  have hz : derivative T ≠ 0 := by
    intro h
    exact hd (by rw [h, map_zero])
  have hid := identify d e F (dup_zero _ _ T F hd ht hf) (dup_first _ _ T F hz ht hf)
  rw [← hid, hf, num, ht]
  rfl

/-- Specialization to the power series constructed at the root -d/3. -/
theorem regularization (d e : ℝ) (he : e ≠ 0) :
    let T := coordinate d e
    (1+16*X*(vSeries d e-C (d/3)))*(derivative T)^2 =
      (3*T^2-C (d^2/3+e))^2 - 8*T*(X*(derivative T)^2) :=
  regularization_of_first d e (coordinate d e)
    (by rw [coordinate_initial]; exact neg_ne_zero.mpr he) (coordinate_first d e)
end
end TraceAudit
