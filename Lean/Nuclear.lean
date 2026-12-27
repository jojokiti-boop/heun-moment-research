module
public import TraceCyclic
public import SpectralBasis

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset InnerProductSpace Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1500000
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Finite orthonormal tests for the Schatten one-norm. -/
def score (T : E →L[𝕜] E) {n : ℕ} (u v : Fin n → E) :=
  ∑ i, ‖⟪v i,T (u i)⟫_𝕜‖

def scores (T : E →L[𝕜] E) : Set ℝ :=
  {r | ∃ n : ℕ, ∃ u v : Fin n → E, Orthonormal 𝕜 u ∧ Orthonormal 𝕜 v ∧ score T u v = r}

def IsS1 (T : E →L[𝕜] E) := BddAbove (scores T)

/-- Used only on IsS1 maps. -/
def normS1 (T : E →L[𝕜] E) := sSup (scores T)

variable {T S : E →L[𝕜] E} {n : ℕ} {u v : Fin n → E}

lemma scores_zero (T : E →L[𝕜] E) : 0 ∈ scores T := by
  have h : Orthonormal 𝕜 (fun _ : Fin 0 => (0:E)) :=
    ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  exact ⟨0,_,_,h,h,by simp [score]⟩

theorem IsS1.test (h : IsS1 T) (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) :
    score T u v ≤ normS1 T :=
  le_csSup h ⟨n,u,v,hu,hv,rfl⟩

theorem IsS1.nonneg (h : IsS1 T) : 0 ≤ normS1 T := le_csSup h (scores_zero T)

theorem normS1_bound {c : ℝ} (h : ∀ {n : ℕ} {u v : Fin n → E},
    Orthonormal 𝕜 u → Orthonormal 𝕜 v → score T u v ≤ c) :
    IsS1 T ∧ normS1 T ≤ c := by
  have ub : ∀ r ∈ scores T, r ≤ c := by
    rintro r ⟨m,a,b,ha,hb,rfl⟩
    exact h ha hb
  exact ⟨⟨c,fun r hr => ub r hr⟩,csSup_le ⟨0,scores_zero T⟩ ub⟩

theorem score_sub (T S : E →L[𝕜] E) (u v : Fin n → E) :
    score (T-S) u v ≤ score T u v + score S u v := by
  rw [score,score,score,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change ‖⟪v i,T (u i) - S (u i)⟫_𝕜‖ ≤ _
  rw [inner_sub_right]
  exact norm_sub_le _ _

theorem IsS1.sub_bound (ht : IsS1 T) (hs : IsS1 S) :
    IsS1 (T-S) ∧ normS1 (T-S) ≤ normS1 T + normS1 S :=
  normS1_bound fun hu hv =>
    (score_sub _ _ _ _).trans (add_le_add (ht.test hu hv) (hs.test hu hv))

theorem score_one (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (x y : E) :
    score (rankOne 𝕜 x y) u v ≤ ‖x‖ * ‖y‖ := by
  have hx := hv.sum_inner_products_le (s:=univ) x
  have hy := hu.sum_inner_products_le (s:=univ) y
  have h := (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖⟪v i,x⟫_𝕜‖)
    (fun i => ‖⟪u i,y⟫_𝕜‖)).trans (mul_le_mul hx hy (by positivity) (by positivity))
  have e : score (rankOne 𝕜 x y) u v = ∑ i, ‖⟪v i,x⟫_𝕜‖ * ‖⟪u i,y⟫_𝕜‖ := by
    apply sum_congr rfl
    intro i _
    rw [rankOne_apply, inner_smul_right, norm_mul, norm_inner_symm y, mul_comm]
  rw [e]
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

theorem score_sum (s : Finset ι) (F : ι → E →L[𝕜] E) (u v : Fin n → E) :
    score (∑ i ∈ s, F i) u v ≤ ∑ i ∈ s, score (F i) u v := by
  have hap (x : E) : (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x :=
    map_sum (ContinuousLinearMap.apply 𝕜 E x) F s
  simp only [score, hap, inner_sum]
  rw [sum_comm (s:=s)]
  exact sum_le_sum fun i _ => norm_sum_le _ _

theorem score_cont (u v : Fin n → E) :
    Continuous (fun T : E →L[𝕜] E => score T u v) := by
  unfold score
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm


theorem nuclear_bound {x y : ι → E} {b : ℝ}
    (h : HasSum (fun i => rankOne 𝕜 (x i) (y i)) T)
    (c : HasSum (fun i => ‖x i‖ * ‖y i‖) b) :
    IsS1 T ∧ normS1 T ≤ b := by
  apply normS1_bound
  intro n u v hu hv
  apply le_of_tendsto_of_tendsto' ((score_cont u v).continuousAt.tendsto.comp h) c
  intro s
  exact (score_sum s _ _ _).trans (sum_le_sum fun i _ => score_one hu hv _ _)

theorem nuclear_tail {x y : ι → E} {b : ℝ}
    (h : HasSum (fun i => rankOne 𝕜 (x i) (y i)) T)
    (c : HasSum (fun i => ‖x i‖ * ‖y i‖) b) (s : Finset ι) :
    IsS1 (T - ∑ i ∈ s, rankOne 𝕜 (x i) (y i)) ∧
    normS1 (T - ∑ i ∈ s, rankOne 𝕜 (x i) (y i)) ≤ b - ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by
  classical
  apply normS1_bound
  intro n u v hu hv
  let F := fun i => rankOne 𝕜 (x i) (y i)
  have ha : Tendsto (fun t : Finset ι => (∑ i ∈ t, F i) - ∑ i ∈ s, F i)
      atTop (𝓝 (T - ∑ i ∈ s, F i)) := Tendsto.sub_const h _
  have hb : Tendsto (fun t : Finset ι => (∑ i ∈ t, ‖x i‖ * ‖y i‖) - ∑ i ∈ s, ‖x i‖ * ‖y i‖)
      atTop (𝓝 (b - ∑ i ∈ s, ‖x i‖ * ‖y i‖)) := Tendsto.sub_const c _
  apply le_of_tendsto_of_tendsto ((score_cont u v).continuousAt.tendsto.comp ha) hb
  filter_upwards [eventually_ge_atTop s] with t ht
  dsimp only [Function.comp_apply]
  rw [← sum_sdiff_eq_sub ht,← sum_sdiff_eq_sub ht]
  exact (score_sum _ _ _ _).trans (sum_le_sum fun i _ => score_one hu hv _ _)


theorem nuclear_tendsto {x y : ι → E} {b : ℝ}
    (h : HasSum (fun i => rankOne 𝕜 (x i) (y i)) T)
    (c : HasSum (fun i => ‖x i‖ * ‖y i‖) b) :
    Tendsto (fun s : Finset ι => normS1 (T - ∑ i ∈ s, rankOne 𝕜 (x i) (y i)))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : Finset ι => b - ∑ i ∈ s, ‖x i‖ * ‖y i‖) atTop (𝓝 0) := by
    have d := Tendsto.const_sub b c
    rw [sub_self] at d
    exact d
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun s => (nuclear_tail h c s).1.nonneg) (fun s => (nuclear_tail h c s).2)

theorem IsS1.diag_bound (h : IsS1 T) (e : HilbertBasis ι 𝕜 E) (s : Finset ι) :
    ∑ i ∈ s, ‖⟪e i,T (e i)⟫_𝕜‖ ≤ normS1 T := by
  classical
  let a := (Fintype.equivFin s).symm
  let f := fun i => ‖⟪e i,T (e i)⟫_𝕜‖
  have hv := e.orthonormal.comp (fun i => (a i).val) (Subtype.val_injective.comp a.injective)
  rw [← s.sum_attach f]
  change (∑ i : s, f i.val) ≤ _
  rw [← a.sum_comp (fun i : s => f i.val)]
  exact h.test hv hv

theorem IsS1.diag_summable (h : IsS1 T) (e : HilbertBasis ι 𝕜 E) :
    Summable fun i => ‖⟪e i,T (e i)⟫_𝕜‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (h.diag_bound e)

def diagTr (e : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] E) :=
  ∑' i, ⟪e i,T (e i)⟫_𝕜

theorem IsS1.diag_le (h : IsS1 T) (e : HilbertBasis ι 𝕜 E) :
    ‖diagTr e T‖ ≤ normS1 T :=
  (norm_tsum_le_tsum_norm (h.diag_summable e)).trans
    ((h.diag_summable e).tsum_le_of_sum_le (h.diag_bound e))

theorem IsS1.diag_lipschitz (h : IsS1 T) (g : IsS1 S) (e : HilbertBasis ι 𝕜 E) :
    ‖diagTr e T - diagTr e S‖ ≤ normS1 (T-S) := by
  have hsub : diagTr e T - diagTr e S = diagTr e (T-S) := by
    unfold diagTr
    rw [← ((h.diag_summable e).of_norm).tsum_sub (g.diag_summable e).of_norm]
    apply tsum_congr
    intro i
    exact (inner_sub_right _ _ _).symm
  rw [hsub]
  exact (h.sub_bound g).1.diag_le e

end TraceAudit
