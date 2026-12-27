module
public import STrace

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset InnerProductSpace Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1400000
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {T : E →L[𝕜] E} {t : 𝕜}

theorem MatrixPair.isTrace (h : MatrixPair T t) : IsTrace T t := by
  refine ⟨h.s1,fun ε hε => ?_⟩
  have b : IsS1 (T-T) ∧ normS1 (T-T) ≤ 0 := by
    apply normS1_bound
    intro n u v _ _
    simp [score]
  exact ⟨T,t,h,b.1,b.2.trans_lt hε,by simpa using hε⟩

theorem matrix_trace_extension [CompleteSpace E] (h : MatrixPair T t) :
    idealTrace T = t := h.isTrace.value

theorem rank_one_trace [CompleteSpace E] (x y : E) :
    idealTrace (rankOne 𝕜 x y) = ⟪y,x⟫_𝕜 := by
  simpa using matrix_trace_extension (finite_pair (univ : Finset (Fin 1))
    (𝕜:=𝕜) (fun _ => x) (fun _ => y))

theorem trace_continuous [CompleteSpace E] {γ : Type*} {l : Filter γ}
    {F : γ → E →L[𝕜] E} (h : IsTrace T t)
    (hf : ∀ s, IsTrace (F s) (idealTrace (F s)))
    (hc : Tendsto (fun s => normS1 (F s-T)) l (𝓝 0)) :
    Tendsto (fun s => idealTrace (F s)) l (𝓝 t) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun i => norm_nonneg _) (fun i => (hf i).lipschitz h)

/-- For maps diagonal in a Hilbert basis this is the exact sum of the
absolute eigenvalues, including multiplicities. -/
theorem normS1_diagonal [CompleteSpace E] (e : HilbertBasis ι 𝕜 E) (d : ι → 𝕜)
    (he : ∀ i, T (e i) = d i • e i) (hd : Summable fun i => ‖d i‖) :
    normS1 T = ∑' i, ‖d i‖ := by
  have hn (i : ι) : ‖T (e i)‖ * ‖e i‖ = ‖d i‖ := by
    rw [he, norm_smul, e.orthonormal.norm_eq_one, mul_one, mul_one]
  have hc : HasSum (fun i => ‖T (e i)‖ * ‖e i‖) (∑' i, ‖d i‖) := hd.hasSum.congr_fun hn
  have hr : Summable (fun i => rankOne 𝕜 (T (e i)) (e i)) := by
    apply Summable.of_norm
    simpa only [norm_rankOne, hn] using hd
  have hs : HasSum (fun i => rankOne 𝕜 (T (e i)) (e i)) T := by
    convert hr.hasSum using 1
    ext x
    exact ((e.hasSum_repr x).mapL T).unique
      ((hr.hasSum.mapL (ContinuousLinearMap.apply 𝕜 E x)).congr_fun (by
        intro i
        change T (e.repr x i • e i) = rankOne 𝕜 (T (e i)) (e i) x
        rw [rankOne_apply, map_smul,HilbertBasis.repr_apply_apply]))
  have ht := nuclear_bound hs hc
  refine le_antisymm ht.2 (hd.tsum_le_of_sum_le fun s => ?_)
  have eq (i : ι) : ⟪e i,T (e i)⟫_𝕜 = d i := by
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one]
    simp
  simpa only [eq] using ht.1.diag_bound e s

open scoped RealInnerProductSpace

theorem exact_norm {k : ℝ} (hk : 0 < k) :
    ∃ w : Set Space, ∃ e : HilbertBasis w ℝ Space, ∃ a z : w → ℝ,
      (∀ n, a n ≠ 0 ∧ kernelOp 0 hk (e n) = a n • e n ∧
        (e n,z n • e n) ∈ (heun hk).graph) ∧
      ∀ j : ℕ, Summable (fun n => ‖z n ^ j * a n ^ 2‖) ∧
        normS1 (actualProduct j hk) = ∑' n, ‖z n ^ j * a n ^ 2‖ := by
  obtain ⟨w,e,a,z,he⟩ := heun_basis hk
  refine ⟨w,e,a,z,he,fun j => ?_⟩
  have hd := (eigen_trace hk e a z he j).1
  exact ⟨hd,normS1_diagonal e _ (fun n => product_on_eigen hk j (he n).2.1 (he n).2.2) hd⟩
end TraceAudit
