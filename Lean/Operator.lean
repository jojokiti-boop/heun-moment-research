module
public import RegularCore
public import Representatives
public import TraceCyclic
public import SymmetricKernel
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000

lemma pos_affine {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 < 1+k*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le hx.1)

theorem kernel_graph_step (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) :
    RegularGraph k (kernelOp j hk f) (kernelOp (j+1) hk f) := by
  refine ⟨repD j k f,fun x hx =>
    ⟨repD_diff j k f (pos_affine hk hx),repD_flux_diff j k f (pos_affine hk hx)⟩,
      ?_,kernelOp_repD j hk f,?_⟩
  · have h (n : ℕ) : ContinuousOn (repD n k f) (Icc (0:ℝ) 1) :=
      fun _ hx => (repD_diff n k f (pos_affine hk hx)).continuousAt.continuousWithinAt
    refine (((continuousOn_const (c:=k) |>.mul continuousOn_id).mul (h j)).sub
      (h (j+1))).congr ?_
    intro x hx
    simp only [Pi.sub_apply,Pi.mul_apply,id_eq]
    rw [← repD_step j hk f (pos_affine hk hx),heunX]
    ring
  · filter_upwards [kernelOp_repD (j+1) hk f] with x h
    rw [h, repD_step j hk f (pos_affine hk x.property)]

theorem kernel_graph (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) :
    IterGraph k j (kernelOp 0 hk f) (kernelOp j hk f) := by
  induction j with
  | zero => rw [IterGraph]
  | succ j ih =>
    rw [IterGraph]
    exact ⟨_,ih,kernel_graph_step j hk f⟩

def composed (j : ℕ) {k : ℝ} (hk : 0 < k) : Space →L[ℝ] Space :=
  (kernelOp j hk).comp (kernelOp 0 hk)

/-- The bounded map is characterized by the graph of the differential
expression on the image of the squared integral transform. -/
theorem composed_iff (j : ℕ) {k : ℝ} (hk : 0 < k) (f g : Space) :
    IterGraph k j (kernelOp 0 hk (kernelOp 0 hk f)) g ↔ g = composed j hk f := by
  exact ⟨fun h => iter_unique h (kernel_graph j hk _), fun h => h.symm ▸ kernel_graph j hk _⟩

variable {ι : Type*} [Countable ι]

theorem hs (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n => ‖kernelOp j hk (e n)‖^2) :=
  (trace_hs e (kernelOp j hk) _ (sections j hk).continuous (kernelOp_inner j j hk)).summable

theorem nuclear (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n => ‖kernelOp j hk (e n)‖ * ‖kernelOp 0 hk (e n)‖) ∧
    HasSum (fun n => rankOne ℝ (kernelOp j hk (e n)) (kernelOp 0 hk (e n)))
      (composed j hk) := by
  simpa only [kernel_selfadjoint,composed] using
    trace_nuclear e (kernelOp j hk) (kernelOp 0 hk) (hs e j hk) (hs e 0 hk)

def moment (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :=
  k * ∑' n, ⟪composed j hk (e n),e n⟫

theorem diagonal_sum (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    HasSum (fun n => ⟪composed j hk (e n),e n⟫)
      (∫ x : I, ⟪sections j hk x,sections 0 hk x⟫) := by
  have h := trace_adjoint e _ _ _ _ (sections j hk).continuous
    (sections 0 hk).continuous (kernelOp_inner j 0 hk)
  simpa only [kernel_selfadjoint,composed] using
    trace_cyclic e e _ _ (hs e j hk) (hs e 0 hk) h

theorem trace_integral (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    moment e j hk = heunIntegral j k := by
  rw [moment,(diagonal_sum e j hk).tsum_eq,sections_integral]
open TopologicalSpace

theorem index_countable {κ : Type*} (e : HilbertBasis κ ℝ Space) : Countable κ := by
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology Space := Lp.SecondCountableTopology
  let d := denseSeq Space
  let S (n : ℕ) := Function.support (fun i => ‖⟪e i,d n⟫‖^2)
  have hc : (⋃ n, S n).Countable :=
    countable_iUnion fun n => (e.hasSum_norm_inner_sq (d n)).summable.countable_support
  apply countable_univ_iff.mp
  apply hc.mono
  intro i _
  have hi : IsOpen {x : Space | ⟪e i,x⟫ ≠ 0} :=
    isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
  obtain ⟨n,hn⟩ := (denseRange_denseSeq Space).exists_mem_open hi
    ⟨e i,by simp [e.orthonormal.norm_eq_one]⟩
  exact mem_iUnion.mpr ⟨n,pow_ne_zero _ (norm_ne_zero_iff.mpr hn)⟩

theorem basis_exists : ∃ w : Set Space, Countable w ∧ Nonempty (HilbertBasis w ℝ Space) := by
  obtain ⟨w,e,_⟩ := exists_hilbertBasis ℝ Space
  exact ⟨w,index_countable e,⟨e⟩⟩

end TraceAudit
