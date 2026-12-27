module
public import Jet
public import Sign
public import Precision
public import Mean
public import ModThree
public import Mixed
public import Normal
public import Lift
public import Expansion

@[expose] public section

namespace TraceAudit
open Polynomial
/-- Formal scalar model for the normal-order expression in (2.3) and the
z=1 evaluation of (7.2). The finite set can include zero coefficients. -/
noncomputable def scalarTrace (j : ℕ) (S : Finset (ℕ × ℕ)) (d : ℕ → ℕ → ℚ[X]) (k : ℝ) :=
  normalA S d k + logCoeff j k * Real.log (1+k)

theorem scalarClassification (j : ℕ) (S : Finset (ℕ × ℕ)) (d : ℕ → ℕ → ℚ[X])
    {k : ℝ} (hk : 0 < k) (hka : IsAlgebraic ℚ k) :
    ((∃ q : ℚ, scalarTrace j S d k = (q : ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ (scalarTrace j S d k) ↔ ¬(k = 1 ∧ Odd j)) := by
  exact traceClassification hk hka (normalA_algebraic S d hka) (logCoeff_alg j hka)
    rfl (by intro h1; rw [h1]; exact normalA_one S d) (logCoeff_zero j hk)

/-- The only nontrivial bridge left as a hypothesis here is the equality
between M (intended to be the analytic trace) and the explicit scalar model. -/
theorem classificationViaBridge (j : ℕ) (S : Finset (ℕ × ℕ)) (d : ℕ → ℕ → ℚ[X])
    {k M : ℝ} (hk : 0 < k) (hka : IsAlgebraic ℚ k)
    (bridge : M = normalA S d k + logCoeff j k * Real.log (1+k)) :
    ((∃ q : ℚ, M = (q : ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ M ↔ ¬(k = 1 ∧ Odd j)) := by
  rw [bridge]
  exact scalarClassification j S d hk hka
end TraceAudit
