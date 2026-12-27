module
public import Nuclear

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset InnerProductSpace Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {T S : E →L[𝕜] E}

lemma unit_frame {x : E} (h : x ≠ 0) :
    Orthonormal 𝕜 (fun _ : Fin 1 => ((‖x‖ : 𝕜)⁻¹) • x) := by
  refine ⟨fun _ => ?_,fun i j hne => (hne (Subsingleton.elim i j)).elim⟩
  rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem IsS1.op_norm_le (h : IsS1 T) : ‖T‖ ≤ normS1 T := by
  apply T.opNorm_le_bound h.nonneg
  intro x
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : T x = 0
  · rw [hy,norm_zero]
    exact mul_nonneg h.nonneg (norm_nonneg _)
  have ht := h.test (unit_frame hx) (unit_frame hy)
  simp only [score,Fin.sum_univ_one,map_smul,inner_smul_right,inner_smul_left,
    inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,norm_inv,RCLike.norm_conj,
    RCLike.norm_ofReal,abs_norm] at ht
  have hp := norm_pos_iff.mpr hy
  have hn := norm_pos_iff.mpr hx
  rw [sq,← mul_assoc ‖T x‖⁻¹,inv_mul_cancel₀ hp.ne',one_mul,inv_mul_le_iff₀ hn] at ht
  exact ht.trans_eq (mul_comm _ _)

theorem IsS1.zero_iff (h : IsS1 T) : normS1 T = 0 ↔ T = 0 := by
  refine ⟨fun hz => norm_eq_zero.mp (le_antisymm (h.op_norm_le.trans_eq hz)
    (norm_nonneg _)),fun hz => ?_⟩
  subst T
  exact le_antisymm (normS1_bound (T:=(0:E →L[𝕜] E)) (c:=0)
    (fun _ _ => by simp [score])).2 h.nonneg

theorem IsS1.mul_bound (ht : IsS1 T) (a : 𝕜) :
    IsS1 (a • T) ∧ normS1 (a • T) ≤ ‖a‖ * normS1 T := by
  apply normS1_bound
  intro n u v hu hv
  have h : score (a • T) u v = ‖a‖ * score T u v := by
    rw [score,score,mul_sum]
    apply sum_congr rfl
    intro i _
    change ‖⟪v i,a • T (u i)⟫_𝕜‖ = _
    rw [inner_smul_right,norm_mul]
  rw [h]
  exact mul_le_mul_of_nonneg_left (ht.test hu hv) (norm_nonneg _)

theorem IsS1.homogeneous (ht : IsS1 T) (a : 𝕜) :
    normS1 (a • T) = ‖a‖ * normS1 T := by
  refine le_antisymm (ht.mul_bound a).2 ?_
  by_cases ha : a = 0
  · rw [ha,norm_zero,zero_mul]
    exact (ht.mul_bound _).1.nonneg
  have h := ((ht.mul_bound a).1.mul_bound a⁻¹).2
  rw [inv_smul_smul₀ ha,norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr ha)).mp h

theorem IsS1.triangle (ht : IsS1 T) (hs : IsS1 S) :
    IsS1 (T+S) ∧ normS1 (T+S) ≤ normS1 T + normS1 S := by
  have h := ht.sub_bound (hs.mul_bound (-1)).1
  rw [hs.homogeneous] at h
  simpa using h

theorem normS1_one (x y : E) :
    IsS1 (rankOne 𝕜 x y) ∧ normS1 (rankOne 𝕜 x y) = ‖x‖ * ‖y‖ := by
  have h := normS1_bound (T:=rankOne 𝕜 x y) (fun hu hv => score_one hu hv x y)
  exact ⟨h.1,le_antisymm h.2 (by simpa only [norm_rankOne] using h.1.op_norm_le)⟩
end TraceAudit
