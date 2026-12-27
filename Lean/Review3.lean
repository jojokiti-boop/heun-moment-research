module
public import Spectral3
public import DiagDomain

@[expose] public section
noncomputable section
namespace TraceAudit
open HeunBand Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000

/-- The spectral statement is downstream of the direct trace theorem.
One basis, constructed here for each k, works for every order. -/
theorem spectral_main {k : ℝ} (hk : 0 < k) :
    ∃ w : Set Space, ∃ e : HilbertBasis w ℝ Space, ∃ a z : w → ℝ,
      Countable w ∧
      (∀ n, a n ≠ 0 ∧ kernelOp 0 hk (e n) = a n • e n ∧
        (e n,z n • e n) ∈ (heun hk).graph) ∧
      (∀ f, f ∈ (heun hk).domain ↔ Summable (fun n => ‖z n * ⟪e n,f⟫‖ ^ 2)) ∧
      (∀ f g, (f,g) ∈ (heun hk).graph ↔ ∀ n, ⟪e n,g⟫ = z n * ⟪e n,f⟫) ∧
      (∀ f g, (f,g) ∈ (heun hk).graph →
        HasSum (fun n => (z n * ⟪e n,f⟫) • e n) g) ∧
      ∀ j : ℕ, Summable (fun n => ‖z n ^ j * a n ^ 2‖) ∧
        actualTrace e j hk = k * ∑' n, z n ^ j * a n ^ 2 ∧
        (∀ h : ℕ, 2*h ≤ j → 0 < mixed j h) ∧
        actualTrace e j hk = normalA (supportBox j) (normalCoeff j) k +
          (∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h) * Real.log (1+k) ∧
        (IsAlgebraic ℚ k → Classification j k (actualTrace e j hk)) := by
  obtain ⟨w,e,a,z,h⟩ := heun_basis hk
  have he := fun n => (h n).2.2
  refine ⟨w,e,a,z,index_countable e,h,diag_domain hk e z he,diag_graph hk e z he,
    fun _ _ hfg => diag_sum hk e z he hfg,fun j => ?_⟩
  obtain ⟨hs,ht⟩ := eigen_trace hk e a z h j
  obtain ⟨hp,hb,hv⟩ := actual_trace_mixed e j hk
  rw [hb] at hv
  exact ⟨hs,ht,hp,hv,actual_classification e j hk⟩

end TraceAudit
