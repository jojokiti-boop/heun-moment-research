module
public import TracePair

@[expose] public section
noncomputable section
namespace TraceAudit
open InnerProductSpace
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

variable {ι κ : Type*}

/-- A nuclear representation. The rank-one series converges in
operator norm and the products of the vector norms are summable. -/
theorem trace_nuclear (e : HilbertBasis ι ℝ E) (A B : E →L[ℝ] F)
    (hA : Summable fun n => ‖A (e n)‖^2)
    (hB : Summable fun n => ‖B (e n)‖^2) :
    Summable (fun n => ‖A (e n)‖ * ‖B (e n)‖) ∧
      HasSum (fun n => rankOne ℝ (A (e n)) (B (e n)))
        (A.comp (ContinuousLinearMap.adjoint B)) := by
  have hs : Summable (fun n => ‖A (e n)‖ * ‖B (e n)‖) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ?_ (hA.add hB)
    intro i
    nlinarith [sq_nonneg (‖A (e i)‖ - ‖B (e i)‖),
      sq_nonneg ‖A (e i)‖, sq_nonneg ‖B (e i)‖]
  have hr : Summable (fun n => rankOne ℝ (A (e n)) (B (e n))) := by
    apply Summable.of_norm
    simpa only [norm_rankOne] using hs
  refine ⟨hs, ?_⟩
  convert hr.hasSum using 1
  ext x
  have hx := (e.hasSum_repr (ContinuousLinearMap.adjoint B x)).mapL A
  have hy := hr.hasSum.mapL (ContinuousLinearMap.apply ℝ F x)
  exact hx.unique (hy.congr_fun (by
    intro i
    change A (e.repr (ContinuousLinearMap.adjoint B x) i • e i) =
      (rankOne ℝ (A (e i)) (B (e i))) x
    rw [rankOne_apply, map_smul, HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.adjoint_inner_right]))

omit [CompleteSpace E] [CompleteSpace F] in
lemma summable_hs_entries (e : HilbertBasis ι ℝ E) (d : HilbertBasis κ ℝ F)
    (A : E →L[ℝ] F) (hA : Summable fun n => ‖A (e n)‖^2) :
    Summable (fun p : ι × κ => ‖⟪d p.2,A (e p.1)⟫‖^2) := by
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨?_,?_⟩
  · exact fun i => d.summable_norm_inner_sq (A (e i))
  · exact hA.congr fun i => (d.tsum_norm_inner_sq (A (e i))).symm

/-- Cyclicity from square-summability in just one basis of the source.
The target basis is free. Absolute convergence of the two-index
series is established before reversing the sums. -/
theorem trace_cyclic (e : HilbertBasis ι ℝ E) (d : HilbertBasis κ ℝ F)
    (A B : E →L[ℝ] F)
    (hA : Summable fun n => ‖A (e n)‖^2)
    (hB : Summable fun n => ‖B (e n)‖^2) {t : ℝ}
    (h : HasSum (fun n => ⟪((ContinuousLinearMap.adjoint B).comp A) (e n),e n⟫) t) :
    HasSum (fun n => ⟪(A.comp (ContinuousLinearMap.adjoint B)) (d n),d n⟫) t := by
  let W := fun i j => ⟪d j,A (e i)⟫ * ⟪d j,B (e i)⟫
  have hw : Summable (Function.uncurry W) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_hs_entries e d A hA).add (summable_hs_entries e d B hB))
    intro p
    dsimp only [Function.uncurry, W]
    rw [norm_mul]
    nlinarith [sq_nonneg (‖⟪d p.2,A (e p.1)⟫‖-‖⟪d p.2,B (e p.1)⟫‖),
      sq_nonneg ‖⟪d p.2,A (e p.1)⟫‖,sq_nonneg ‖⟪d p.2,B (e p.1)⟫‖]
  have h₁ (i : ι) : ∑' j, W i j = ⟪((ContinuousLinearMap.adjoint B).comp A) (e i),e i⟫ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ← d.tsum_inner_mul_inner]
    exact tsum_congr (fun j => by unfold W; rw [real_inner_comm (A (e i)) (d j)])
  have h₂ (j : κ) : ∑' i, W i j = ⟪(A.comp (ContinuousLinearMap.adjoint B)) (d j),d j⟫ := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ← e.tsum_inner_mul_inner]
    apply tsum_congr
    intro i
    unfold W
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (d j) (A (e i)), mul_comm]
  have he := hw.tsum_comm
  simp_rw [h₁,h₂,h.tsum_eq] at he
  exact he ▸ (hw.prod_symm.prod.congr h₂).hasSum

end TraceAudit

