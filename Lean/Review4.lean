module
public import IdealMain
public import NormLaws
public import Ordering
public import SpinMatrix

@[expose] public section
noncomputable section
namespace TraceAudit
open InnerProductSpace Polynomial HeunBand
open scoped InnerProductSpace
set_option maxHeartbeats 1500000
variable {k : ℝ}

/-- A single ordered basis works for every power. The trace-norm equality
and the spectral series are independent checks of the trace convention. -/
theorem ordered_trace (hk : 0 < k) :
    ∃ e : HilbertBasis ℕ ℝ Space, ∃ a z : ℕ → ℝ, StrictMono z ∧
      (∀ n, 0 < z n ∧ (n:ℝ)*((n:ℝ)+1) < z n ∧ a n ≠ 0 ∧
        kernelOp 0 hk (e n) = a n • e n ∧ (e n,z n • e n) ∈ (heun hk).graph) ∧
      ∀ j : ℕ, Summable (fun n => ‖z n ^ j * a n ^ 2‖) ∧
        normS1 (actualProduct j hk) = (∑' n, ‖z n ^ j * a n ^ 2‖) ∧
        M j hk = k * ∑' n, z n ^ j * a n ^ 2 := by
  obtain ⟨e,a,z,hs,he⟩ := heun_ordered_basis hk
  refine ⟨e,a,z,hs,he,fun j => ?_⟩
  have h := fun n => (he n).2.2
  obtain ⟨hd,ht⟩ := eigen_trace hk e a z h j
  exact ⟨hd,normS1_diagonal e _ (fun n => product_on_eigen hk j (h n).2.1 (h n).2.2) hd,
    (M_eq e j hk).trans ht⟩

open SpinMatrix in
theorem ideal_spin_derivative (j : ℕ) (hk : 0 < k) :
    ∃ q : ℝ[X],
      (∀ N : ℕ, 0 < N → q.eval (spin N) = Matrix.trace ((spinOperator k 1 N)^j)) ∧
      (∀ t : ℝ[X], (∀ N : ℕ, 0 < N →
        t.eval (spin N) = Matrix.trace ((spinOperator k 1 N)^j)) → t = q) ∧
      (derivative q).eval (-1/2) / 2 = logCoeff j k ∧
      M j hk = normalA (supportBox j) (normalCoeff j) k +
        ((derivative q).eval (-1/2) / 2) * Real.log (1+k) := by
  obtain ⟨_,_,⟨e⟩⟩ := basis_exists
  rw [M_eq e]
  exact actual_spin_derivative e j hk

end TraceAudit
