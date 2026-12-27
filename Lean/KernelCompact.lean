module
public import Kernels
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section
noncomputable section
namespace TraceAudit
open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace

/-- The rows of the actual kernel form a continuous family of L² vectors.
Their pairings with the unit ball are uniformly bounded and equicontinuous,
hence relatively compact in the continuous functions, then in L². -/
theorem kernel_compact {k : ℝ} (hk : 0 < k) : IsCompactOperator (kernelOp 0 hk) := by
  let a := sections 0 hk
  let F : Space → BoundedContinuousFunction I ℝ :=
    fun f => BoundedContinuousFunction.mkOfCompact (applySection a f)
  let A := F '' closedBall 0 1
  let J : BoundedContinuousFunction I ℝ →L[ℝ] Space :=
    BoundedContinuousFunction.toLp 2 volume ℝ
  have hb (g : BoundedContinuousFunction I ℝ) (x : I) (hg : g ∈ A) :
      g x ∈ closedBall (0:ℝ) ‖a‖ := by
    obtain ⟨f,hf,rfl⟩ := hg
    rw [mem_closedBall_zero_iff] at hf ⊢
    change ‖⟪a x, f⟫‖ ≤ ‖a‖
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hf).trans (a.norm_coe_le_norm _))
  have he : Equicontinuous (fun g : A => (g.val : I → ℝ)) := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (a.continuous.continuousAt (x:=x)) ε hε] with y hy
    rintro ⟨g,hg⟩
    obtain ⟨f,hf,rfl⟩ := hg
    rw [mem_closedBall_zero_iff] at hf
    change dist ⟪a x,f⟫ ⟪a y,f⟫ < ε
    rw [dist_eq_norm, ← inner_sub_left]
    rw [dist_comm,dist_eq_norm] at hy
    exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf)) hy
  have hc := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) A hb he
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
  refine ⟨closedBall 0 1, closedBall_mem_nhds _ zero_lt_one, _, hc.image J.continuous, ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨F f, subset_closure (mem_image_of_mem F hf),rfl⟩

end TraceAudit
