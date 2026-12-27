module
public import Nuclear
public import Review3

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset InnerProductSpace Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1500000
variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {T S : E →L[𝕜] E} {t s : 𝕜}

/-- Finite factorization T = X Y, with trace taken on the finite matrix Y X. -/
def MatrixPair (T : E →L[𝕜] E) (t : 𝕜) : Prop :=
  ∃ n : ℕ, ∃ x y : Fin n → E,
    T = ∑ i, rankOne 𝕜 (x i) (y i) ∧
    t = Matrix.trace (Matrix.of fun i j => ⟪y i,x j⟫_𝕜)

/-- Simultaneous approximation by finite matrix traces in the trace norm.
No infinite diagonal and no basis enters this definition. -/
def IsTrace (T : E →L[𝕜] E) (t : 𝕜) : Prop :=
  IsS1 T ∧ ∀ ε : ℝ, 0 < ε → ∃ S s, MatrixPair S s ∧ IsS1 (T-S) ∧
    normS1 (T-S) < ε ∧ ‖t-s‖ < ε

def idealTrace (T : E →L[𝕜] E) : 𝕜 := by
  classical
  exact if h : ∃ t, IsTrace T t then h.choose else 0

theorem finite_pair (s : Finset ι) (x y : ι → E) :
    MatrixPair (∑ i ∈ s, rankOne 𝕜 (x i) (y i)) (∑ i ∈ s, ⟪y i,x i⟫_𝕜) := by
  classical
  let a := (Fintype.equivFin s).symm
  refine ⟨_,fun i => x (a i),fun i => y (a i),?_,?_⟩
  · rw [← s.sum_attach (fun i => rankOne 𝕜 (x i) (y i))]
    exact (a.sum_comp (fun i : s => rankOne 𝕜 (x i.val) (y i.val))).symm
  · rw [← s.sum_attach (fun i => ⟪y i,x i⟫_𝕜)]
    exact (a.sum_comp (fun i : s => ⟪y i.val,x i.val⟫_𝕜)).symm

theorem MatrixPair.s1 (h : MatrixPair T t) : IsS1 T := by
  obtain ⟨n,x,y,rfl,rfl⟩ := h
  exact (nuclear_bound (hasSum_fintype (fun i => rankOne 𝕜 (x i) (y i)))
    (hasSum_fintype (fun i => ‖x i‖ * ‖y i‖))).1

theorem MatrixPair.diag (h : MatrixPair T t) (e : HilbertBasis ι 𝕜 E) :
    diagTr e T = t := by
  obtain ⟨n,x,y,rfl,rfl⟩ := h
  have hap (z : E) : (∑ i, rankOne 𝕜 (x i) (y i)) z = ∑ i, rankOne 𝕜 (x i) (y i) z :=
    map_sum (ContinuousLinearMap.apply 𝕜 E z) (fun i => rankOne 𝕜 (x i) (y i)) univ
  have hr : HasSum (fun m => ∑ i, ⟪y i,e m⟫_𝕜 * ⟪e m,x i⟫_𝕜)
      (∑ i, ⟪y i,x i⟫_𝕜) := hasSum_sum (f:=fun i m => ⟪y i,e m⟫_𝕜 * ⟪e m,x i⟫_𝕜)
        (fun i _ => e.hasSum_inner_mul_inner _ _)
  unfold diagTr
  simp only [hap,inner_sum,rankOne_apply,inner_smul_right]
  exact hr.tsum_eq

theorem IsTrace.diag (h : IsTrace T t) (e : HilbertBasis ι 𝕜 E) :
    diagTr e T = t := by
  by_contra he
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨S,s,hp',_,hd,hc⟩ := h.2 _ (half_pos hp)
  have hle := h.1.diag_lipschitz hp'.s1 e
  rw [hp'.diag e] at hle
  have hn := norm_sub_le_norm_sub_add_norm_sub (diagTr e T) s t
  rw [norm_sub_rev s t] at hn
  linarith

variable [CompleteSpace E]

theorem IsTrace.unique (h : IsTrace T t) (g : IsTrace T s) : t=s := by
  obtain ⟨w,e,_⟩ := exists_hilbertBasis 𝕜 E
  exact (h.diag e).symm.trans (g.diag e)

theorem IsTrace.value (h : IsTrace T t) : idealTrace T = t := by
  unfold idealTrace
  rw [dite_eq_left (show ∃ t, IsTrace T t from ⟨t,h⟩)]
  exact IsTrace.unique (Classical.choose_spec _) h

theorem IsTrace.lipschitz (h : IsTrace T t) (g : IsTrace S s) :
    ‖t-s‖ ≤ normS1 (T-S) := by
  obtain ⟨w,e,_⟩ := exists_hilbertBasis 𝕜 E
  rw [← h.diag e,← g.diag e]
  exact h.1.diag_lipschitz g.1 e


omit [CompleteSpace E] in
theorem ideal_nuclear {x y : ι → E} {b : ℝ}
    (h : HasSum (fun i => rankOne 𝕜 (x i) (y i)) T)
    (c : HasSum (fun i => ‖x i‖ * ‖y i‖) b) :
    IsTrace T (∑' i, ⟪y i,x i⟫_𝕜) ∧ Summable (fun i => ‖⟪y i,x i⟫_𝕜‖) := by
  have hm : Summable (fun i => ‖⟪y i,x i⟫_𝕜‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i =>
      (norm_inner_le_norm (y i) (x i)).trans_eq (mul_comm _ _)) c.summable
  refine ⟨⟨(nuclear_bound h c).1,?_⟩,hm⟩
  intro ε hε
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, ⟪y i,x i⟫_𝕜) atTop
      (𝓝 (∑' i, ⟪y i,x i⟫_𝕜)) := hm.of_norm.hasSum
  obtain ⟨s,a,d⟩ := (( (nuclear_tendsto h c).eventually (gt_mem_nhds hε)).and
    ((tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (gt_mem_nhds hε))).exists
  exact ⟨_,_,finite_pair s x y,(nuclear_tail h c s).1,a,by rw [norm_sub_rev]; exact d⟩

theorem trace_bridge {x y : ι → E} {b : ℝ}
    (h : HasSum (fun i => rankOne 𝕜 (x i) (y i)) T)
    (c : HasSum (fun i => ‖x i‖ * ‖y i‖) b) (e : HilbertBasis κ 𝕜 E) :
    IsTrace T (idealTrace T) ∧ idealTrace T = (∑' i, ⟪y i,x i⟫_𝕜) ∧
    Summable (fun i => ‖⟪e i,T (e i)⟫_𝕜‖) ∧
    HasSum (fun i => ⟪e i,T (e i)⟫_𝕜) (idealTrace T) := by
  have ht := (ideal_nuclear h c).1
  have ha := ht.1.diag_summable e
  rw [ht.value]
  exact ⟨ht,rfl,ha,(ht.diag e) ▸ ha.of_norm.hasSum⟩

variable {k : ℝ}

theorem real_ideal (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    IsTrace (actualProduct j hk) (idealTrace (actualProduct j hk)) ∧
    actualTrace e j hk = k * idealTrace (actualProduct j hk) ∧
    Tendsto (fun s : Finset ι => normS1 (actualProduct j hk -
      ∑ i ∈ s, rankOne ℝ (kernelOp j hk (e i)) (kernelOp 0 hk (e i)))) atTop (𝓝 0) := by
  obtain ⟨hc,hr⟩ := actual_nuclear e j hk
  have hm := trace_bridge hr hc.hasSum e
  refine ⟨hm.1,?_,nuclear_tendsto hr hc.hasSum⟩
  rw [actualTrace,← hm.2.2.2.tsum_eq]
  exact congrArg (k * ·) (tsum_congr fun i => real_inner_comm _ _)

end TraceAudit
