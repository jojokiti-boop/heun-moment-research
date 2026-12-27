module
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace HeunPrecision
/-! Arithmetic tail of the dimension congruences for p ≥ 5.
Write N = p^v u. D denotes the unnormalized trace difference multiplied
by a common integer denominator prime to p. This file proves implications
from explicit denominator-cleared expansions. No trace, prime-local
Bernoulli bound, or identification with the cubic coefficient is assumed
to be formalized here. -/

/-- A common prime-to-p multiplier can be discarded for integer divisibility. -/
theorem cancel_unit {p d x : ℤ} {r : ℕ} (hd : IsCoprime p d)
    (h : p^r ∣ d*x) : p^r ∣ x :=
  hd.pow_left.dvd_of_dvd_mul_left h

/-- In the low-degree range the ordinary coefficients are p-integral and
start at q=2. The top coefficient at q=p-1 may have one p in its
denominator. At N=p^v u, the top term then contains p^(pv-1). -/
theorem low_precision {p v : ℕ} (hp : 5 ≤ p) (hv : 1 ≤ v)
    (S : Finset ℕ) (hs : ∀ q ∈ S, 2 ≤ q) (c : ℕ → ℤ) (top u D : ℤ)
    (hexp : D = (∑ q ∈ S, c q * ((p:ℤ)^v * u)^(q+1)) +
      top * (p:ℤ)^(p*v-1) * u^p) :
    (p:ℤ)^(3*v) ∣ D := by
  rw [hexp]
  apply dvd_add
  · apply dvd_sum
    intro q hq
    apply dvd_mul_of_dvd_right
    rw [mul_pow, ← pow_mul]
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left v (by have := hs q hq; omega)
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    have := Nat.mul_le_mul_right v hp
    omega

/-- Specialization for N=p as in the dimension-p congruence. -/
theorem cube {p : ℕ} (hp : 5 ≤ p)
    (S : Finset ℕ) (hs : ∀ q ∈ S, 2 ≤ q) (c : ℕ → ℤ) (top D : ℤ)
    (hexp : D = (∑ q ∈ S, c q * (p:ℤ)^(q+1)) + top * (p:ℤ)^(p-1)) :
    (p:ℤ)^3 ∣ D := by
  apply low_precision hp (v := 1) le_rfl S hs c top 1 D
  simpa using hexp

/-- The floor logarithm loss is absorbed in degrees q ≥ 4. -/
theorem log_bound {p q : ℕ} (hp : 5 ≤ p) (hq : 4 ≤ q) :
    Nat.log p (q+1) < q-2 := by
  apply Nat.log_lt_of_lt_pow (by omega)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp (q-2))
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [show q+1-2 = (q-2)+1 by omega, Nat.pow_succ]
    omega

/-- For the larger range, assume q ≥ 4 terms have coefficients of
valuation at least -1-floor(log_p(q+1)). Let Q be the cleared numerator
of p times the quadratic coefficient, with the same common unit as D.
This isolates q=2 modulo p^(3v). -/
theorem isolate_quadratic {p v : ℕ} (hp : 5 ≤ p) (hv : 1 ≤ v)
    (S : Finset ℕ) (hs : ∀ q ∈ S, 4 ≤ q) (c : ℕ → ℤ) (Q u D : ℤ)
    (hexp : D = (p:ℤ)^(3*v-1) * Q * u^3 +
        ∑ q ∈ S, c q * (p:ℤ)^((q+1)*v - (1 + Nat.log p (q+1))) * u^(q+1)) :
    (p:ℤ)^(3*v) ∣ D - (p:ℤ)^(3*v-1) * Q * u^3 := by
  rw [hexp, add_sub_cancel_left]
  apply dvd_sum
  intro q hq
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  apply pow_dvd_pow
  have hlog := log_bound hp (hs q hq)
  have hvq := Nat.le_mul_of_pos_right (q-2) hv
  rw [Nat.sub_mul] at hvq
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- For N=p the discrepancy divided by p² has residue Q. -/
theorem obstruction {p : ℕ} (hp : 5 ≤ p)
    (S : Finset ℕ) (hs : ∀ q ∈ S, 4 ≤ q) (c : ℕ → ℤ) (Q D : ℤ)
    (hexp : D = (p:ℤ)^2 * Q +
        ∑ q ∈ S, c q * (p:ℤ)^((q+1) - (1 + Nat.log p (q+1)))) :
    ∃ R : ℤ, D = (p:ℤ)^2 * R ∧ (p:ℤ) ∣ R - Q := by
  have h := isolate_quadratic hp (v := 1) le_rfl S hs c Q 1 D (by simpa using hexp)
  simp only [one_pow, mul_one] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨Q + (p:ℤ)*t, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mp ht]
    ring
  · rw [add_sub_cancel_left]
    exact dvd_mul_right _ _



/-- Exact criterion once the quadratic residue has been isolated.
For D and Q as above, V = Q * u^3. -/
theorem sharp {p v : ℕ} (hp : 5 ≤ p) (hv : 1 ≤ v)
    {D V : ℤ} (h : (p:ℤ)^(3*v) ∣ D - (p:ℤ)^(3*v-1) * V) :
    (p:ℤ)^(3*v-1) ∣ D ∧ ((p:ℤ)^(3*v) ∣ D ↔ (p:ℤ) ∣ V) := by
  have p0 : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hpw : (p:ℤ)^(3*v) = (p:ℤ)^(3*v-1) * (p:ℤ) := by
    rw [← pow_succ, show 3*v-1+1=3*v by omega]
  rw [hpw] at h
  obtain ⟨t, ht⟩ := h
  have hd : D = (p:ℤ)^(3*v-1) * ((p:ℤ)*t + V) := by
    rw [mul_add, ← mul_assoc, ← ht, sub_add_cancel]
  constructor
  · exact ⟨_, hd⟩
  · rw [hd, hpw, Int.mul_dvd_mul_iff_left (pow_ne_zero _ p0)]
    exact dvd_add_right (dvd_mul_right (p:ℤ) t)

/-- Cleared constant-term simplification in the first obstruction.
Assume C = CT(R^(j-2) S²), L = L_(j-1), H = L_j and
D = b-a. The hypothesis is the differentiated constant-term identity.
The left side is eight times the negated top coefficient. -/
theorem ct_simplify (C D L H j : ℤ) (h : 4*(j-1)*C = D*L-H) :
    -2*j*D*L - 4*j*(j-1)*C = j*(H-3*D*L) := by
  calc
    _ = -2*j*D*L - j*(4*(j-1)*C) := by ring
    _ = _ := by rw [h]; ring

end HeunPrecision

