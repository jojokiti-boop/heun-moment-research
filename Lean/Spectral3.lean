module
public import Actual
public import KernelInjective
public import KernelCompact
public import SpectralBasis

@[expose] public section
noncomputable section
namespace TraceAudit
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000
variable {k : ℝ} (hk : 0 < k)

theorem bounded_commute (x : Space) :
    kernelOp 0 hk (kernelOp 1 hk x) = kernelOp 1 hk (kernelOp 0 hk x) :=
  domain_action hk (regular_heun hk (kernel_graph_step 0 hk x))

theorem heun_basis :
    ∃ w : Set Space, ∃ e : HilbertBasis w ℝ Space, ∃ a z : w → ℝ,
    ∀ n, a n ≠ 0 ∧ kernelOp 0 hk (e n) = a n • e n ∧
      (e n,z n • e n) ∈ (heun hk).graph := by
  obtain ⟨w,e,a,b,h⟩ := joint_basis _ _ (kernel_compact hk) (kernel_injective hk)
    (kernel_selfadjoint hk) (kernel_first_selfadjoint hk) (bounded_commute hk)
  refine ⟨w,e,a,fun n => b n / a n,fun n => ⟨(h n).1,(h n).2.1,?_⟩⟩
  have H := regular_heun hk (kernel_graph_step 0 hk (e n))
  rw [(h n).2.1,show 0+1=1 from rfl,(h n).2.2] at H
  have T := (heun hk).graph.smul_mem (a n)⁻¹ H
  change ((a n)⁻¹ • a n • e n,(a n)⁻¹ • b n • e n) ∈ (heun hk).graph at T
  simpa only [smul_smul,inv_mul_cancel₀ (h n).1,one_smul,div_eq_mul_inv,
    mul_comm (b n)] using T

theorem power_on_eigen (j : ℕ) {x : Space} {z : ℝ}
    (hh : (x,z • x) ∈ (heun hk).graph) :
    (x,z^j • x) ∈ (opPow (heun hk) j).graph := by
  rw [power_iff]
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    refine ⟨_,ih,?_⟩
    rw [pow_succ, mul_smul]
    exact (heun hk).graph.smul_mem (z^j) hh

theorem product_on_eigen (j : ℕ) {x : Space} {a z : ℝ}
    (ha : kernelOp 0 hk x = a • x) (hh : (x,z • x) ∈ (heun hk).graph) :
    actualProduct j hk x = (z^j * a^2) • x := by
  refine (opPow (heun hk) j).mem_graph_snd_inj (weighted_graph j hk x) (y:=a^2 • x) ?_ ?_
  · rw [mul_comm,mul_smul]
    exact (opPow (heun hk) j).graph.smul_mem (a^2) (power_on_eigen hk j hh)
  · change kernelOp 0 hk (kernelOp 0 hk x) = _
    rw [ha,map_smul,ha,smul_smul,sq]

theorem eigen_trace {ι : Type*} (e : HilbertBasis ι ℝ Space)
    (a z : ι → ℝ) (he : ∀ n, a n ≠ 0 ∧ kernelOp 0 hk (e n) = a n • e n ∧
      (e n,z n • e n) ∈ (heun hk).graph) (j : ℕ) :
    Summable (fun n => ‖z n ^ j * a n ^ 2‖) ∧
    actualTrace e j hk = k * ∑' n, z n ^ j * a n ^ 2 := by
  have H (n : ι) : ⟪actualProduct j hk (e n),e n⟫ = z n ^ j * a n ^ 2 := by
    rw [product_on_eigen hk j (he n).2.1 (he n).2.2,real_inner_smul_left,
        real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one]
    ring
  constructor
  · simpa only [H] using (actual_absolute e j hk)
  · simp only [actualTrace,H]

end TraceAudit
