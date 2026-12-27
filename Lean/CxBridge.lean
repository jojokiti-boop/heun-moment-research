module
public import STrace

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory InnerProductSpace Submodule
open scoped InnerProductSpace
set_option maxHeartbeats 1400000

/-- Complex L² on the same interval and with the same measure as `Space`. -/
abbrev CxSpace : Type := Lp ℂ 2 (volume : Measure I)

def cxLift : Space →L[ℝ] CxSpace := Complex.ofRealCLM.compLpL 2 volume
def cxRe : CxSpace →L[ℝ] Space := Complex.reCLM.compLpL 2 volume
def cxIm : CxSpace →L[ℝ] Space := Complex.imCLM.compLpL 2 volume
def cxJoin (x y : Space) : CxSpace := cxLift x + Complex.I • cxLift y

theorem cxLift_ae (x : Space) : ∀ᵐ t : I, cxLift x t = (x t : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL x

theorem cxRe_ae (z : CxSpace) : ∀ᵐ t : I, cxRe z t = (z t).re :=
  Complex.reCLM.coeFn_compLpL z

theorem cxIm_ae (z : CxSpace) : ∀ᵐ t : I, cxIm z t = (z t).im :=
  Complex.imCLM.coeFn_compLpL z

theorem cxJoin_ae (x y : Space) :
    ∀ᵐ t : I, cxJoin x y t = (x t : ℂ) + (y t : ℂ) * Complex.I := by
  unfold cxJoin
  filter_upwards [Lp.coeFn_add (cxLift x) (Complex.I • cxLift y),
    Lp.coeFn_smul Complex.I (cxLift y),cxLift_ae x,cxLift_ae y] with t ha hb hc hd
  simp only [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc,hd,mul_comm Complex.I]

@[simp] theorem cxRe_join (x y : Space) : cxRe (cxJoin x y) = x := by
  apply Lp.ext
  filter_upwards [cxRe_ae (cxJoin x y),cxJoin_ae x y] with t ha hb
  simp [ha,hb]

@[simp] theorem cxIm_join (x y : Space) : cxIm (cxJoin x y) = y := by
  apply Lp.ext
  filter_upwards [cxIm_ae (cxJoin x y),cxJoin_ae x y] with t ha hb
  simp [ha,hb]

@[simp] theorem cxJoin_parts (z : CxSpace) : cxJoin (cxRe z) (cxIm z) = z := by
  apply Lp.ext
  filter_upwards [cxJoin_ae (cxRe z) (cxIm z),cxRe_ae z,cxIm_ae z] with t ha hb hc
  rw [ha,hb,hc,Complex.re_add_im]

theorem cx_ext {z w : CxSpace} (hr : cxRe z = cxRe w) (hi : cxIm z = cxIm w) : z = w :=
  (cxJoin_parts z).symm.trans ((congrArg₂ cxJoin hr hi).trans (cxJoin_parts w))

@[simp] theorem cxJoin_zero (x : Space) : cxJoin x 0 = cxLift x := by simp [cxJoin]
@[simp] theorem cxRe_lift (x : Space) : cxRe (cxLift x) = x := by
  rw [← cxJoin_zero,cxRe_join]
@[simp] theorem cxIm_lift (x : Space) : cxIm (cxLift x) = 0 := by
  rw [← cxJoin_zero,cxIm_join]

theorem cxRe_smul (a : ℂ) (z : CxSpace) :
    cxRe (a • z) = a.re • cxRe z - a.im • cxIm z := by
  apply Lp.ext
  filter_upwards [cxRe_ae (a • z),Lp.coeFn_smul a z,cxRe_ae z,cxIm_ae z,
    Lp.coeFn_sub (a.re • cxRe z) (a.im • cxIm z),Lp.coeFn_smul a.re (cxRe z),
    Lp.coeFn_smul a.im (cxIm z)] with t ha hb hc hd he hf hg
  simp only [ha,hb,he,Pi.sub_apply,hf,hg,Pi.smul_apply,smul_eq_mul,hc,hd,Complex.mul_re]

theorem cxIm_smul (a : ℂ) (z : CxSpace) :
    cxIm (a • z) = a.re • cxIm z + a.im • cxRe z := by
  apply Lp.ext
  filter_upwards [cxIm_ae (a • z),Lp.coeFn_smul a z,cxRe_ae z,cxIm_ae z,
    Lp.coeFn_add (a.re • cxIm z) (a.im • cxRe z),Lp.coeFn_smul a.re (cxIm z),
    Lp.coeFn_smul a.im (cxRe z)] with t ha hb hc hd he hf hg
  simp only [ha,hb,he,Pi.add_apply,hf,hg,Pi.smul_apply,smul_eq_mul,hc,hd,Complex.mul_im]

@[simp] theorem cxLift_norm (x : Space) : ‖cxLift x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_compLp_of_isometry (L := Complex.ofRealCLM) Complex.isometry_ofReal x

@[simp] theorem cxLift_inner (x y : Space) :
    ⟪cxLift x,cxLift y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [cxLift_ae x,cxLift_ae y] with t hx hy
  simp [hx,hy,RCLike.inner_apply,mul_comm]

theorem cxLift_inner_parts (x : Space) (z : CxSpace) :
    ⟪cxLift x,z⟫_ℂ = (⟪x,cxRe z⟫_ℝ : ℂ) + Complex.I * (⟪x,cxIm z⟫_ℝ : ℂ) := by
  calc
    _ = ⟪cxLift x,cxJoin (cxRe z) (cxIm z)⟫_ℂ := by rw [cxJoin_parts]
    _ = _ := by rw [cxJoin,inner_add_right,inner_smul_right,cxLift_inner,cxLift_inner]

theorem cxLift_inner_eq {x : Space} {z : CxSpace} {a b : ℝ} :
    ⟪cxLift x,z⟫_ℂ = (a : ℂ) + Complex.I * b ↔
    ⟪x,cxRe z⟫_ℝ = a ∧ ⟪x,cxIm z⟫_ℝ = b := by
  rw [cxLift_inner_parts,Complex.ext_iff]
  simp

variable {ι : Type*} (e : HilbertBasis ι ℝ Space)

theorem cx_orthonormal : Orthonormal ℂ (fun n => cxLift (e n)) := by
  classical
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [cxLift_inner,orthonormal_iff_ite.mp e.orthonormal]
  split <;> simp

theorem cx_complete : (span ℂ (Set.range (fun n => cxLift (e n))))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have h (n : ι) : ⟪e n,cxRe z⟫_ℝ = 0 ∧ ⟪e n,cxIm z⟫_ℝ = 0 := by
    apply cxLift_inner_eq.mp
    simpa using (mem_orthogonal _ _).mp hz _ (subset_span (Set.mem_range_self n))
  change z = 0
  apply cx_ext <;> rw [map_zero] <;> apply e.repr.injective <;> apply lp.ext <;> funext n
  · simp [HilbertBasis.repr_apply_apply,(h n).1]
  · simp [HilbertBasis.repr_apply_apply,(h n).2]

def cxBasis : HilbertBasis ι ℂ CxSpace :=
  HilbertBasis.mkOfOrthogonalEqBot (cx_orthonormal e) (cx_complete e)

@[simp] theorem cxBasis_apply (n : ι) : cxBasis e n = cxLift (e n) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (cx_orthonormal e) (cx_complete e)) n

/-- Complex-linear extension of an arbitrary bounded real operator. -/
def cxMap (A : Space →L[ℝ] Space) : CxSpace →L[ℂ] CxSpace where
  toFun z := cxJoin (A (cxRe z)) (A (cxIm z))
  map_add' z w := by
    apply cx_ext <;> simp only [cxRe_join,cxIm_join,map_add]
  map_smul' a z := by
    change cxJoin (A (cxRe (a • z))) (A (cxIm (a • z))) =
      a • cxJoin (A (cxRe z)) (A (cxIm z))
    apply cx_ext <;> simp only [cxRe_smul,cxIm_smul,cxRe_join,cxIm_join,map_smul,map_sub,map_add]
  cont := by unfold cxJoin; fun_prop

@[simp] theorem cxMap_re (A : Space →L[ℝ] Space) (z : CxSpace) :
    cxRe (cxMap A z) = A (cxRe z) := cxRe_join _ _

@[simp] theorem cxMap_im (A : Space →L[ℝ] Space) (z : CxSpace) :
    cxIm (cxMap A z) = A (cxIm z) := cxIm_join _ _

@[simp] theorem cxMap_lift (A : Space →L[ℝ] Space) (x : Space) :
    cxMap A (cxLift x) = cxLift (A x) := by apply cx_ext <;> simp

theorem cxMap_ext {A B : CxSpace →L[ℂ] CxSpace}
    (h : ∀ x, A (cxLift x) = B (cxLift x)) : A = B := by
  apply ContinuousLinearMap.ext
  intro z
  rw [← cxJoin_parts z,cxJoin,map_add,map_add,map_smul,map_smul,h,h]

theorem cxMap_comp (A B : Space →L[ℝ] Space) :
    cxMap (A.comp B) = (cxMap A).comp (cxMap B) := by
  apply cxMap_ext
  intro x
  simp

theorem cxLift_rankOne (u v x : Space) :
    rankOne ℂ (cxLift u) (cxLift v) (cxLift x) = cxLift (rankOne ℝ u v x) := by
  rw [rankOne_apply,rankOne_apply,cxLift_inner,map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

/-- The operator-norm sum is identified by evaluation on the real subspace.
The convergence itself follows from the norm-product majorant. -/
theorem cxMap_nuclear (A : Space →L[ℝ] Space) (u v : ι → Space)
    (hs : Summable (fun n => ‖u n‖ * ‖v n‖))
    (h : HasSum (fun n => rankOne ℝ (u n) (v n)) A) :
    Summable (fun n => ‖cxLift (u n)‖ * ‖cxLift (v n)‖) ∧
    HasSum (fun n => rankOne ℂ (cxLift (u n)) (cxLift (v n))) (cxMap A) := by
  have hsum : Summable (fun n => rankOne ℂ (cxLift (u n)) (cxLift (v n))) := by
    apply Summable.of_norm
    simpa only [norm_rankOne,cxLift_norm]
  refine ⟨by simpa only [cxLift_norm],?_⟩
  convert hsum.hasSum using 1
  apply cxMap_ext
  intro x
  rw [cxMap_lift]
  have h₁ := (h.mapL (ContinuousLinearMap.apply ℝ Space x)).mapL cxLift
  have h₂ := hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ CxSpace (cxLift x))
  exact h₁.unique (h₂.congr_fun fun n => (cxLift_rankOne (u n) (v n) x).symm)

variable {k : ℝ}

theorem cx_actual_nuclear (j : ℕ) (hk : 0 < k) :
    Summable (fun n => ‖cxLift (kernelOp j hk (e n))‖ * ‖cxLift (kernelOp 0 hk (e n))‖) ∧
    HasSum (fun n => rankOne ℂ (cxLift (kernelOp j hk (e n))) (cxLift (kernelOp 0 hk (e n))))
      (cxMap (actualProduct j hk)) :=
  cxMap_nuclear _ _ _ (actual_nuclear e j hk).1 (actual_nuclear e j hk).2

/-- Conjugate linearity is in the first slot. The complex diagonal thus
uses the basis vector first. The real diagonal in RC3 has the opposite order. -/
theorem cx_actual_diagonal (j : ℕ) (hk : 0 < k) (n : ι) :
    ⟪cxBasis e n,cxMap (actualProduct j hk) (cxBasis e n)⟫_ℂ =
      (⟪actualProduct j hk (e n),e n⟫_ℝ : ℂ) := by
  rw [cxBasis_apply,cxMap_lift,cxLift_inner,real_inner_comm]

theorem cx_actual_trace (j : ℕ) (hk : 0 < k) :
    Summable (fun n => ‖⟪cxBasis e n,cxMap (actualProduct j hk) (cxBasis e n)⟫_ℂ‖) ∧
    (k : ℂ) * ∑' n, ⟪cxBasis e n,cxMap (actualProduct j hk) (cxBasis e n)⟫_ℂ =
      (actualTrace e j hk : ℂ) := by
  simp only [cx_actual_diagonal,Complex.norm_real,actualTrace,Complex.ofReal_mul,
    Complex.ofReal_tsum]
  exact ⟨actual_absolute e j hk,trivial⟩

/-- A partially defined real operator complexifies on exactly the pairs
whose real and imaginary parts both belong to its original domain. -/
def cxGraph (A : Space →ₗ.[ℝ] Space) : Submodule ℂ (CxSpace × CxSpace) where
  carrier := {p | (cxRe p.1,cxRe p.2) ∈ A.graph ∧ (cxIm p.1,cxIm p.2) ∈ A.graph}
  zero_mem' := by
    change (cxRe 0,cxRe 0) ∈ A.graph ∧ (cxIm 0,cxIm 0) ∈ A.graph
    rw [map_zero,map_zero]
    exact ⟨A.graph.zero_mem,A.graph.zero_mem⟩
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,map_add]
    exact ⟨A.graph.add_mem h₁ h₃,A.graph.add_mem h₂ h₄⟩
  smul_mem' := by
    rintro a ⟨x,y⟩ ⟨h₁,h₂⟩
    simp only [Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,cxRe_smul,cxIm_smul]
    exact ⟨A.graph.sub_mem (A.graph.smul_mem a.re h₁) (A.graph.smul_mem a.im h₂),
      A.graph.add_mem (A.graph.smul_mem a.re h₂) (A.graph.smul_mem a.im h₁)⟩

def cxPMap (A : Space →ₗ.[ℝ] Space) : CxSpace →ₗ.[ℂ] CxSpace :=
  (cxGraph A).toLinearPMap

theorem cxPMap_graph (A : Space →ₗ.[ℝ] Space) : (cxPMap A).graph = cxGraph A := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ ⟨h₁,h₂⟩ h
  change x = 0 at h
  change y = 0
  apply cx_ext <;> rw [map_zero]
  · exact A.graph_fst_eq_zero_snd h₁ (show cxRe x = 0 by rw [h,map_zero])
  · exact A.graph_fst_eq_zero_snd h₂ (show cxIm x = 0 by rw [h,map_zero])

theorem cxPMap_iff (A : Space →ₗ.[ℝ] Space) (x y : CxSpace) :
    (x,y) ∈ (cxPMap A).graph ↔
      (cxRe x,cxRe y) ∈ A.graph ∧ (cxIm x,cxIm y) ∈ A.graph := by
  rw [cxPMap_graph]
  rfl

theorem cxPMap_lift (A : Space →ₗ.[ℝ] Space) {x y : Space} (h : (x,y) ∈ A.graph) :
    (cxLift x,cxLift y) ∈ (cxPMap A).graph := by
  rw [cxPMap_iff,cxRe_lift,cxRe_lift,cxIm_lift,cxIm_lift]
  exact ⟨h,A.graph.zero_mem⟩

theorem cx_classical_graph (hk : 0 < k) (x y : CxSpace) :
    (x,y) ∈ (cxPMap (heun hk)).graph ↔
      MaximalZero k (cxRe x) (cxRe y) ∧ MaximalZero k (cxIm x) (cxIm y) := by
  rw [cxPMap_iff,classical_graph,classical_graph]

theorem cx_inner_parts (x y : CxSpace) :
    ⟪x,y⟫_ℂ = ((⟪cxRe x,cxRe y⟫_ℝ : ℂ) + Complex.I * (⟪cxRe x,cxIm y⟫_ℝ : ℂ)) +
      (starRingEnd ℂ) Complex.I *
        ((⟪cxIm x,cxRe y⟫_ℝ : ℂ) + Complex.I * (⟪cxIm x,cxIm y⟫_ℝ : ℂ)) := by
  calc
    _ = ⟪cxJoin (cxRe x) (cxIm x),y⟫_ℂ := by rw [cxJoin_parts]
    _ = _ := by
      rw [cxJoin,inner_add_left,inner_smul_left,cxLift_inner_parts,cxLift_inner_parts]

/-- Testing against lifted real graph pairs suffices for the reverse inclusion. -/
theorem cx_adjoint_criterion (hk : 0 < k) (x y : CxSpace) :
    (x,y) ∈ (cxPMap (heun hk)).graph ↔
      ∀ a b, (a,b) ∈ (cxPMap (heun hk)).graph → ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ := by
  rw [cxPMap_iff,heun_iff,heun_iff]
  constructor
  · rintro ⟨hx,hy⟩ a b h
    rw [cxPMap_iff,heun_iff,heun_iff] at h
    rw [cx_inner_parts,cx_inner_parts,flux_symmetric hk h.1 hx,flux_symmetric hk h.1 hy,
      flux_symmetric hk h.2 hx,flux_symmetric hk h.2 hy]
  · intro h
    have ht (a b : Space) (ha : FluxGraph k a b) :
        ⟪b,cxRe x⟫_ℝ = ⟪a,cxRe y⟫_ℝ ∧ ⟪b,cxIm x⟫_ℝ = ⟪a,cxIm y⟫_ℝ := by
      have h' := h _ _ (cxPMap_lift (heun hk) ((heun_iff hk a b).mpr ha))
      rw [cxLift_inner_parts a,cxLift_inner_eq] at h'
      exact h'
    rw [adjoint_criterion hk,adjoint_criterion hk]
    exact ⟨fun a b ha => (ht a b ha).1,fun a b ha => (ht a b ha).2⟩

theorem cx_heun_dense (hk : 0 < k) :
    Dense ((cxPMap (heun hk)).domain : Set CxSpace) := by
  have h : (cxPMap (heun hk)).domainᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have E : (0,g) ∈ (cxPMap (heun hk)).graph := by
      apply (cx_adjoint_criterion hk _ _).mpr
      intro a b hab
      have ha := LinearPMap.mem_domain_of_mem_graph hab
      rw [inner_zero_right,(mem_orthogonal _ _).mp hg a ha]
    exact (cxPMap (heun hk)).graph_fst_eq_zero_snd E rfl
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← orthogonal_orthogonal_eq_closure,
    h,bot_orthogonal_eq_top]

theorem cx_heun_selfadjoint (hk : 0 < k) : IsSelfAdjoint (cxPMap (heun hk)) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (cx_heun_dense hk)]
  ext p
  rcases p with ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff,cx_adjoint_criterion hk x y]
  simp only [sub_eq_zero]

/-- Complex graph composition, with all intermediate domains retained. -/
def cxChain (B : CxSpace →ₗ.[ℂ] CxSpace) : ℕ → CxSpace → CxSpace → Prop
  | 0, x, y => x = y
  | j+1, x, y => ∃ w, cxChain B j x w ∧ (w,y) ∈ B.graph

theorem cx_power_iff (A : Space →ₗ.[ℝ] Space) (j : ℕ) (x y : CxSpace) :
    (x,y) ∈ (cxPMap (opPow A j)).graph ↔ cxChain (cxPMap A) j x y := by
  rw [cxPMap_iff,power_iff,power_iff]
  induction j generalizing y with
  | zero =>
    simp only [chain,cxChain]
    exact ⟨fun h => cx_ext h.1 h.2,fun h => ⟨congrArg cxRe h,congrArg cxIm h⟩⟩
  | succ j ih =>
    simp only [chain,cxChain]
    constructor
    · rintro ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩
      refine ⟨cxJoin u v,(ih _).mp ?_,(cxPMap_iff _ _ _).mpr ?_⟩
      · rw [cxRe_join,cxIm_join]
        exact ⟨hu,hv⟩
      · rw [cxRe_join,cxIm_join]
        exact ⟨hu',hv'⟩
    · rintro ⟨w,hw,hw'⟩
      obtain ⟨hu,hv⟩ := (ih w).mpr hw
      obtain ⟨hu',hv'⟩ := (cxPMap_iff _ _ _).mp hw'
      exact ⟨⟨_,hu,hu'⟩,⟨_,hv,hv'⟩⟩

theorem cx_power_kernel (hk : 0 < k) (j : ℕ) (z : CxSpace) :
    cxChain (cxPMap (heun hk)) j (cxMap (kernelOp 0 hk) z) (cxMap (kernelOp j hk) z) := by
  rw [← cx_power_iff,cxPMap_iff,cxMap_re,cxMap_re,cxMap_im,cxMap_im]
  exact ⟨power_kernel hk j _,power_kernel hk j _⟩

theorem cx_weighted_graph (j : ℕ) (hk : 0 < k) (z : CxSpace) :
    cxChain (cxPMap (heun hk)) j (cxMap (kernelOp 0 hk) (cxMap (kernelOp 0 hk) z))
      (cxMap (actualProduct j hk) z) := by
  rw [actual_eq,composed,cxMap_comp,ContinuousLinearMap.comp_apply]
  exact cx_power_kernel hk j _

/-- The complex extension acts by the same integral kernel on complex inputs. -/
theorem cx_kernel_integral (j : ℕ) (hk : 0 < k) (z : CxSpace) :
    ∀ᵐ x : I, cxMap (kernelOp j hk) z x = ∫ t : I, (kernelD j k (x,t) : ℂ) * z t := by
  filter_upwards [cxJoin_ae (kernelOp j hk (cxRe z)) (kernelOp j hk (cxIm z)),
    kernelOp_repD j hk (cxRe z),kernelOp_repD j hk (cxIm z)] with x hx hr hi
  refine hx.trans ?_
  rw [hr,hi,← section_repD j hk,← section_repD j hk,mul_comm _ Complex.I,
    ← cxLift_inner_parts,L2.inner_def]
  apply integral_congr_ae
  let a : C(I,ℝ) := (⟨kernelD j k,continuous_kernelD j hk⟩ : C(I × I,ℝ)).curry x
  have ha : ∀ᵐ t : I, sections j hk x t = kernelD j k (x,t) :=
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume a
  filter_upwards [cxLift_ae (sections j hk x),ha] with t ht ht'
  simp [ht,ht',RCLike.inner_apply,mul_comm]

open Set Filter Topology

/-- The ordinary complex-valued local absolute continuity condition. -/
def CxInteriorAC (u : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 → AbsolutelyContinuousOnInterval u a b

def cxRep (z : CxSpace) (t : ℝ) : ℂ :=
  if h : t ∈ Icc (0:ℝ) 1 then z ⟨t,h⟩ else 0

@[simp] theorem cxRep_subtype (z : CxSpace) (t : I) : cxRep z t = z t := by
  simp [cxRep,t.property]

/-- A direct differential description, with complex representatives,
real-variable derivatives and the two one-sided limits of the complex flux. -/
def CxMaximalZero (k : ℝ) (z w : CxSpace) : Prop :=
  ∃ u F : ℝ → ℂ, (∀ᵐ t : I, z t = u t) ∧ CxInteriorAC u ∧ CxInteriorAC F ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      F t = (wt k t : ℂ) * deriv u t ∧
      deriv F t = ((k*t : ℝ) : ℂ) * cxRep z t - cxRep w t) ∧
    Tendsto F (𝓝[>] 0) (𝓝 0) ∧ Tendsto F (𝓝[<] 1) (𝓝 0)

theorem InteriorAC.ae_diff {u : ℝ → ℝ} (hu : InteriorAC u) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), DifferentiableAt ℝ u t := by
  have h : ∀ᵐ t : ℝ, ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < b → (b:ℝ) < 1 →
      t ∈ uIcc (a:ℝ) b → DifferentiableAt ℝ u t := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    refine ae_all_iff.mpr fun ha => ae_all_iff.mpr fun hab => ae_all_iff.mpr fun hb => ?_
    exact (hu a b ha hab hb).ae_differentiableAt
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [h] with t ht hm
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn hm.1
  obtain ⟨b,hxb,hb⟩ := exists_rat_btwn hm.2
  have hab := hax.trans hxb
  exact ht a b ha hab hb (by rw [uIcc_of_le hab.le]; exact ⟨hax.le,hxb.le⟩)

def cxPair (u v : ℝ → ℝ) (t : ℝ) : ℂ := (u t : ℂ) + (v t : ℂ) * Complex.I

@[simp] theorem cxPair_re (u v : ℝ → ℝ) (t : ℝ) : (cxPair u v t).re = u t := by
  simp [cxPair]
@[simp] theorem cxPair_im (u v : ℝ → ℝ) (t : ℝ) : (cxPair u v t).im = v t := by
  simp [cxPair]

theorem cxPair_ac {u v : ℝ → ℝ} (hu : InteriorAC u) (hv : InteriorAC v) :
    CxInteriorAC (cxPair u v) := by
  intro a b ha hab hb
  have h₁ := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hu a b ha hab hb)
  have h₂ := (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).lipschitzWith
    |>.comp_absolutelyContinuousOnInterval (hv a b ha hab hb)
  change AbsolutelyContinuousOnInterval
    ((fun t => (u t : ℂ)) + (fun t => (v t : ℂ) * Complex.I)) a b
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul] using h₁.add h₂

theorem CxInteriorAC.re {u : ℝ → ℂ} (hu : CxInteriorAC u) :
    InteriorAC (fun t => (u t).re) := fun a b ha hab hb =>
  Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (hu a b ha hab hb)

theorem CxInteriorAC.im {u : ℝ → ℂ} (hu : CxInteriorAC u) :
    InteriorAC (fun t => (u t).im) := fun a b ha hab hb =>
  Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (hu a b ha hab hb)

theorem CxInteriorAC.deriv_parts {u : ℝ → ℂ} (hu : CxInteriorAC u) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      (deriv u t).re = deriv (fun s => (u s).re) t ∧
      (deriv u t).im = deriv (fun s => (u s).im) t := by
  filter_upwards [hu.re.ae_diff,hu.im.ae_diff] with t hr hi
  have hd := hr.hasDerivAt.ofReal_comp.add (hi.hasDerivAt.ofReal_comp.mul_const Complex.I)
  have he : ((fun s => ((u s).re : ℂ)) + (fun s => ((u s).im : ℂ) * Complex.I)) = u :=
    funext fun s => Complex.re_add_im _
  rw [he] at hd
  rw [hd.deriv]
  simp

theorem cxPair_limit {u v : ℝ → ℝ} {l : Filter ℝ}
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (cxPair u v) l (𝓝 0) := by
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp hu
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp hv
  unfold cxPair
  simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using
    h₁.add (h₂.mul_const Complex.I)

theorem cx_limit_parts {F : ℝ → ℂ} {l : Filter ℝ} (h : Tendsto F l (𝓝 0)) :
    Tendsto (fun t => (F t).re) l (𝓝 0) ∧ Tendsto (fun t => (F t).im) l (𝓝 0) :=
  ⟨(Complex.continuous_re.tendsto _).comp h,(Complex.continuous_im.tendsto _).comp h⟩

theorem cx_source_ae (k : ℝ) (z w : CxSpace) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      (((k*t : ℝ) : ℂ) * cxRep z t - cxRep w t).re =
        rep (potentialOp k (cxRe z) - cxRe w) t ∧
      (((k*t : ℝ) : ℂ) * cxRep z t - cxRep w t).im =
        rep (potentialOp k (cxIm z) - cxIm w) t := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
  filter_upwards [cxRe_ae z,cxIm_ae z,cxRe_ae w,cxIm_ae w,
    Lp.coeFn_sub (potentialOp k (cxRe z)) (cxRe w),Lp.coeFn_sub (potentialOp k (cxIm z)) (cxIm w),
    potentialOp_ae k (cxRe z),potentialOp_ae k (cxIm z)] with t ha hb hc hd he hf hg hh
  simp only [cxRep_subtype,rep_subtype,he,hf,Pi.sub_apply,hg,hh,ha,hb,hc,hd,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,and_self]

/-- Equivalence with the complex-valued differential expression itself. -/
theorem cx_direct_graph (hk : 0 < k) (z w : CxSpace) :
    (z,w) ∈ (cxPMap (heun hk)).graph ↔ CxMaximalZero k z w := by
  rw [cx_classical_graph]
  constructor
  · rintro ⟨⟨u,P,hu,ua,pa,hp,p₀,p₁⟩,⟨v,Q,hv,va,qa,hq,q₀,q₁⟩⟩
    have ha := cxPair_ac ua va
    have hb := cxPair_ac pa qa
    refine ⟨cxPair u v,cxPair P Q,?_,ha,hb,?_,cxPair_limit p₀ q₀,cxPair_limit p₁ q₁⟩
    · filter_upwards [hu,hv,cxRe_ae z,cxIm_ae z] with t ht hs hr hi
      exact Complex.ext (by rw [cxPair_re,← ht,hr]) (by rw [cxPair_im,← hs,hi])
    · filter_upwards [hp,hq,ha.deriv_parts,hb.deriv_parts,cx_source_ae k z w] with
        t ht hs hr hi he
      constructor
      · apply Complex.ext <;>
          simp [Complex.mul_re,Complex.mul_im,hr.1,hr.2,ht.1,hs.1]
      · apply Complex.ext
        · simpa only [hi.1,cxPair_re,he.1] using ht.2
        · simpa only [hi.2,cxPair_im,he.2] using hs.2
  · rintro ⟨u,F,hu,ua,fa,hf,h₀,h₁⟩
    refine ⟨⟨_,_,?_,ua.re,fa.re,?_,(cx_limit_parts h₀).1,(cx_limit_parts h₁).1⟩,
      ⟨_,_,?_,ua.im,fa.im,?_,(cx_limit_parts h₀).2,(cx_limit_parts h₁).2⟩⟩
    · filter_upwards [hu,cxRe_ae z] with t ht hr using hr.trans (congrArg Complex.re ht)
    · filter_upwards [hf,ua.deriv_parts,fa.deriv_parts,cx_source_ae k z w] with t ht hr hi he
      exact ⟨by rw [ht.1,Complex.mul_re,hr.1]; simp,by rw [← hi.1,ht.2,he.1]⟩
    · filter_upwards [hu,cxIm_ae z] with t ht hr using hr.trans (congrArg Complex.im ht)
    · filter_upwards [hf,ua.deriv_parts,fa.deriv_parts,cx_source_ae k z w] with t ht hr hi he
      exact ⟨by rw [ht.1,Complex.mul_im,hr.2]; simp,by rw [← hi.2,ht.2,he.2]⟩

section Spectral

variable (hk : 0 < k) (z : ι → ℝ)
  (he : ∀ n, (e n,z n • e n) ∈ (heun hk).graph)

include he in
theorem cx_diag_graph (f g : CxSpace) :
    (f,g) ∈ (cxPMap (heun hk)).graph ↔
      ∀ n, ⟪cxBasis e n,g⟫_ℂ = (z n : ℂ) * ⟪cxBasis e n,f⟫_ℂ := by
  rw [cxPMap_iff,diag_graph hk e z he,diag_graph hk e z he,← forall_and]
  refine forall_congr' fun n => ?_
  rw [cxBasis_apply,cxLift_inner_parts _ f,mul_add,mul_left_comm (z n : ℂ) Complex.I,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,cxLift_inner_eq]

include he in
theorem cx_diag_domain (f : CxSpace) :
    f ∈ (cxPMap (heun hk)).domain ↔
      Summable (fun n => ‖(z n : ℂ) * ⟪cxBasis e n,f⟫_ℂ‖ ^ 2) := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g,hg⟩
    simpa only [(cx_diag_graph e hk z he f g).mp hg] using (cxBasis e).summable_norm_inner_sq g
  · intro h
    let c : lp (fun _ : ι => ℂ) 2 :=
      ⟨fun n => (z n : ℂ) * ⟪cxBasis e n,f⟫_ℂ,memℓp_gen (by simpa using h)⟩
    refine ⟨(cxBasis e).repr.symm c,(cx_diag_graph e hk z he f _).mpr ?_⟩
    intro n
    rw [← (cxBasis e).repr_apply_apply,(cxBasis e).repr.apply_symm_apply]
    rfl

include he in
theorem cx_diag_sum {f g : CxSpace} (h : (f,g) ∈ (cxPMap (heun hk)).graph) :
    HasSum (fun n => ((z n : ℂ) * ⟪cxBasis e n,f⟫_ℂ) • cxBasis e n) g := by
  simpa only [HilbertBasis.repr_apply_apply,(cx_diag_graph e hk z he f g).mp h]
    using (cxBasis e).hasSum_repr g

/-- One simultaneous complex Hilbert basis works for the whole family of
orders. The eigenvalues and the weighted traces are real under the canonical embedding. -/
theorem cx_spectral_main (hk : 0 < k) :
    ∃ w : Set Space, ∃ d : HilbertBasis w ℂ CxSpace, ∃ a z : w → ℝ,
      Countable w ∧
      (∀ n, a n ≠ 0 ∧ cxMap (kernelOp 0 hk) (d n) = (a n : ℂ) • d n ∧
        (d n,(z n : ℂ) • d n) ∈ (cxPMap (heun hk)).graph) ∧
      (∀ f, f ∈ (cxPMap (heun hk)).domain ↔
        Summable (fun n => ‖(z n : ℂ) * ⟪d n,f⟫_ℂ‖ ^ 2)) ∧
      (∀ f g, (f,g) ∈ (cxPMap (heun hk)).graph ↔ ∀ n, ⟪d n,g⟫_ℂ = (z n : ℂ) * ⟪d n,f⟫_ℂ) ∧
      (∀ f g, (f,g) ∈ (cxPMap (heun hk)).graph →
        HasSum (fun n => ((z n : ℂ) * ⟪d n,f⟫_ℂ) • d n) g) ∧
      ∀ j : ℕ, Summable (fun n => ‖z n ^ j * a n ^ 2‖) ∧
        (∀ n, cxMap (actualProduct j hk) (d n) = ((z n ^ j * a n ^ 2 : ℝ) : ℂ) • d n) ∧
        (k : ℂ) * ∑' n, ⟪d n,cxMap (actualProduct j hk) (d n)⟫_ℂ =
          ((k * ∑' n, z n ^ j * a n ^ 2 : ℝ) : ℂ) := by
  obtain ⟨w,b,a,v,h⟩ := heun_basis hk
  have hb := fun n => (h n).2.2
  have hsmul (r : ℝ) (x : Space) : cxLift (r • x) = (r : ℂ) • cxLift x := by
    rw [map_smul]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  refine ⟨w,cxBasis b,a,v,index_countable b,?_,cx_diag_domain b hk v hb,cx_diag_graph b hk v hb,
    fun _ _ hfg => cx_diag_sum b hk v hb hfg,?_⟩
  · intro n
    rw [cxBasis_apply,cxMap_lift,(h n).2.1,hsmul,← hsmul (v n)]
    exact ⟨(h n).1,rfl,cxPMap_lift _ (hb n)⟩
  · intro j
    obtain ⟨hs,ht⟩ := eigen_trace hk b a v h j
    refine ⟨hs,?_,?_⟩
    · intro n
      rw [cxBasis_apply,cxMap_lift,product_on_eigen hk j (h n).2.1 (hb n),hsmul]
    · rw [(cx_actual_trace b j hk).2,ht]

end Spectral

/-- No real-structure assumption on d. The trace itself is the limit
of finite matrix traces in the sense of `IsTrace`. -/
theorem cx_actual_trace_all {κ : Type*} (d : HilbertBasis κ ℂ CxSpace) (j : ℕ) (hk : 0 < k) :
    IsTrace (cxMap (actualProduct j hk)) ((idealTrace (actualProduct j hk) : ℝ) : ℂ) ∧
    idealTrace (cxMap (actualProduct j hk)) = ((idealTrace (actualProduct j hk) : ℝ) : ℂ) ∧
    Summable (fun i => ‖⟪d i,cxMap (actualProduct j hk) (d i)⟫_ℂ‖) ∧
    (k : ℂ) * ∑' i, ⟪d i,cxMap (actualProduct j hk) (d i)⟫_ℂ = (actualTrace e j hk : ℂ) ∧
    Tendsto (fun s : Finset ι => normS1 (cxMap (actualProduct j hk) -
      ∑ i ∈ s, rankOne ℂ (cxLift (kernelOp j hk (e i))) (cxLift (kernelOp 0 hk (e i)))))
        atTop (𝓝 0) := by
  obtain ⟨hs,hr⟩ := cx_actual_nuclear e j hk
  have h := trace_bridge hr hs.hasSum d
  have hv : idealTrace (cxMap (actualProduct j hk)) = ((idealTrace (actualProduct j hk) : ℝ) : ℂ) := by
    obtain ⟨hs',hr'⟩ := actual_nuclear e j hk
    rw [h.2.1,(trace_bridge hr' hs'.hasSum e).2.1,Complex.ofReal_tsum]
    exact tsum_congr fun i => cxLift_inner _ _
  refine ⟨hv ▸ h.1,hv,h.2.2.1,?_,nuclear_tendsto hr hs.hasSum⟩
  rw [h.2.2.2.tsum_eq,hv,(real_ideal e j hk).2.1,Complex.ofReal_mul]

end TraceAudit
