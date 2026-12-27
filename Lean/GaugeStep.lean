module
public import GaugeODE
public import Laurent

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset

section
open PowerSeries

/-- Shift a power-series monomial. Saturating subtraction only occurs
inside a branch with the required lower bound. -/
lemma gauge_monomial_coeff (H y : ℝ⟦X⟧) (m a : ℕ) :
    coeff m (H*(X*y)^a) =
      if a ≤ m then coeff (m-a) (H*y^a) else 0 := by
  rw [mul_pow, mul_comm (X^a), ← mul_assoc, coeff_mul_X_pow']

lemma gauge_potential_coeff (k : ℝ) (H y : ℝ⟦X⟧) (n r : ℕ) :
    coeff (n+r) (vSeries (k-1) k * (H*(X*y)^(n+1))) =
      ∑ l ∈ range r, potential (k-1) k l * coeff (r-1-l) (H*y^(n+1)) := by
  rw [← mul_assoc, gauge_monomial_coeff]
  cases r with
  | zero => simp
  | succ r =>
    rw [ite_eq_left (by omega), show n+r.succ-(n+1) = r by omega,
      Nat.succ_sub_one, mul_assoc, ps_product]
    simp only [vSeries, coeff_mk]

lemma gauge_lhs_coeff (k : ℝ) (H y : ℝ⟦X⟧) (n r : ℕ) :
    coeff (n+r) (gaugeOp k (H*(X*y)^(n+1))) =
      ((n:ℝ)+1+r)^2 * coeff r (H*y^(n+1)) +
        ∑ l ∈ range r, potential (k-1) k l * coeff (r-1-l) (H*y^(n+1)) := by
  unfold gaugeOp
  rw [map_add, map_add, gauge_potential_coeff, euler_coeff, coeff_derivative,
    gauge_monomial_coeff, ite_eq_left (by omega), show n+r+1-(n+1) = r by omega]
  push_cast
  ring

lemma gauge_rhs_coeff (k : ℝ) (H y : ℝ⟦X⟧) (n r : ℕ) :
    coeff (n+r)
      (C (-k*((↑(n+1:ℕ):ℝ)+1)^2) * (H*(X*y)^(n+1+1)) +
        C ((1-k)*(↑(n+1:ℕ):ℝ)*((↑(n+1:ℕ):ℝ)+1)) * (H*(X*y)^(n+1)) +
        C ((↑(n+1:ℕ):ℝ)^2) * (H*(X*y)^(n+1-1))) =
      ((n:ℝ)+1)^2 * coeff r (H*y^n) +
        (if r=0 then 0 else (1-k)*((n:ℝ)+1)*(n+1+1)*coeff (r-1) (H*y^(n+1))) +
        (if r<2 then 0 else (-k)*((n:ℝ)+1+1)^2*coeff (r-2) (H*y^(n+1+1))) := by
  simp only [map_add, coeff_C_mul, gauge_monomial_coeff, Nat.cast_succ,
    Nat.add_sub_cancel, show n+r-(n+1+1) = r-2 by omega, show n+r-(n+1) = r-1 by omega,
    show n+r-n = r by omega]
  split_ifs <;> first | omega | ring
end

open Polynomial

/-- A polynomial identity at all arguments follows from equality
at the positive integers. -/
lemma eq_of_eval_succ (p q : ℝ[X]) (h : ∀ n : ℕ, p.eval (↑(n+1:ℕ)) = q.eval (↑(n+1:ℕ))) :
    p = q := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => (↑(n+1:ℕ) : ℝ)) :=
    fun _ _ he => Nat.succ.inj (Nat.cast_injective he)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  exact h n

/-- In the formal intertwining equality, use input exponent n+1 and
extract coefficient n+r. Both lower-band boundary cases are retained. -/
theorem gauge_step (k : ℝ) (U : ℕ → ℝ[X]) (H y : PowerSeries ℝ)
    (hU : ∀ l n : ℕ, (U l).eval (n : ℝ) = PowerSeries.coeff l (H*y^n))
    (hG : ∀ n : ℕ, gaugeOp k (H*(PowerSeries.X*y)^n) =
      PowerSeries.C (-k*((n:ℝ)+1)^2) * (H*(PowerSeries.X*y)^(n+1)) +
      PowerSeries.C ((1-k)*(n:ℝ)*(n+1)) * (H*(PowerSeries.X*y)^n) +
      PowerSeries.C ((n:ℝ)^2) * (H*(PowerSeries.X*y)^(n-1)))
    (r : ℕ) :
    (X+(r:ℝ[X]))^2 * U r +
      ∑ l ∈ range r, C (potential (k-1) k l) * U (r-1-l) =
    X^2 * Direct.sh (-1) (U r) +
      (if r=0 then 0 else C (1-k)*X*(X+1)*U (r-1)) +
      (if r<2 then 0 else C (-k)*(X+1)^2*Direct.sh 1 (U (r-2))) := by
  apply eq_of_eval_succ
  intro n
  have h := congrArg (PowerSeries.coeff (n+r)) (hG (n+1))
  rw [gauge_lhs_coeff, gauge_rhs_coeff] at h
  have h₁ : (↑(n+1:ℕ):ℝ) + (↑(-1:ℤ):ℝ) = n := by push_cast; ring
  have h₂ : (↑(n+1:ℕ):ℝ) + (↑(1:ℤ):ℝ) = ↑(n+1+1:ℕ) := by push_cast; ring
  simp only [eval_add, eval_mul, eval_pow, eval_finsetSum, eval_C, eval_X, eval_one,
    eval_natCast, Direct.sh, eval_comp, eval_intCast, apply_ite (eval _),
    eval_zero, h₁, h₂, hU]
  simpa only [Nat.cast_succ] using h

end TraceAudit

