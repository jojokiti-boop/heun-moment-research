module
public import GreenFlux
public import Inclusion
public import BoundFlux

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

def unity : Space := toH 1

lemma unity_ae : ∀ᵐ x:I, unity x=1 :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume (1 : C(I,ℝ))

lemma prim_eq (f : Space) : prim f 1 = ⟪unity,f⟫ := by
  rw [prim,interval_as_unit,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [unity_ae] with x hx
  simp [hx]

lemma unity_norm : ⟪unity,unity⟫ = 1 := by
  rw [unity,inner_toH]
  simp

lemma potential_symm (k:ℝ) (a f:Space) :
    ⟪potentialOp k a,f⟫ = ⟪a,potentialOp k f⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialOp_ae k a,potentialOp_ae k f] with x h h'
  rw [Real.inner_apply,Real.inner_apply,h,h']
  ring

def lifted {k:ℝ} (hk:0<k) (f:Space) (hf : prim f 1=0) : Space :=
  toH ⟨fun x => anti k f x,continuousOn_iff_continuous_domRestrict.mp
    (anti_cont (flux_integrable hk f hf))⟩

lemma lifted_ae {k:ℝ} (hk:0<k) (f:Space) (hf : prim f 1=0) :
    ∀ᵐ x:I, lifted hk f hf x = anti k f x :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume
    (⟨fun x => anti k f x,continuousOn_iff_continuous_domRestrict.mp
      (anti_cont (flux_integrable hk f hf))⟩ : C(I,ℝ))

theorem lifted_symm {k : ℝ} (hk:0<k) (f g:Space) (hf:prim f 1=0) (hg:prim g 1=0) :
    ⟪f,lifted hk g hg⟫ = ⟪lifted hk f hf,g⟫ := by
  have E := green hk f g hf hg (flux_integrable hk f hf) (flux_integrable hk g hg)
  rw [interval_as_unit,interval_as_unit] at E
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (E.trans ?_)
  · apply integral_congr_ae
    filter_upwards [lifted_ae hk g hg] with x hx
    simp [hx,mul_comm]
  · apply integral_congr_ae
    filter_upwards [lifted_ae hk f hf] with x hx
    simp [hx,mul_comm]

lemma lift_decompose {k : ℝ} (hk:0<k) {a b:Space} (h:FluxGraph k a b) :
    ∃ c:ℝ, a = c • unity + lifted hk (potentialOp k a - b) h.1 := by
  obtain ⟨c,hc⟩ := h.2
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [hc, Lp.coeFn_add (c • unity) (lifted hk _ h.1),
    Lp.coeFn_smul c unity, unity_ae,lifted_ae hk _ h.1] with x h1 h2 h3 h4 h5
  simp only [h1,h2,Pi.add_apply,h3,Pi.smul_apply,h4,h5,smul_eq_mul,mul_one]

lemma constant_graph {k:ℝ} (hk:0<k) : FluxGraph k unity (potentialOp k unity) := by
  apply regular_inclusion hk
  refine ⟨fun _ => 1, ?_, ?_, unity_ae, ?_⟩
  · simp
  · simp; exact continuousOn_const
  · filter_upwards [potentialOp_ae k unity,unity_ae] with x ha hb
    simp [heunX,ha,hb]

lemma lift_graph {k:ℝ} (hk:0<k) (w:Space) (hw : prim w 1=0) :
    FluxGraph k (lifted hk w hw) (potentialOp k (lifted hk w hw)-w) := by
  rw [FluxGraph,sub_sub_cancel]
  exact ⟨hw,0,by simpa only [zero_add] using lifted_ae hk w hw⟩

theorem flux_unique {k:ℝ} (hk:0<k) {f g h:Space}
    (hg:FluxGraph k f g) (hh:FluxGraph k f h) : g=h := by
  obtain ⟨c,hc⟩ := hg.2
  obtain ⟨d,hd⟩ := hh.2
  apply (sub_right_inj (a := potentialOp k f)).mp
  apply anti_inj_mod_const hk (flux_integrable hk _ hg.1) (flux_integrable hk _ hh.1) (d-c)
  filter_upwards [hc,hd] with x h1 h2
  linarith

lemma test_iff (k:ℝ) (a b f g:Space) :
    ⟪b,f⟫ = ⟪a,g⟫ ↔ ⟪potentialOp k a-b,f⟫ = ⟪a,potentialOp k f-g⟫ := by
  rw [inner_sub_left,inner_sub_right,potential_symm,sub_right_inj]

theorem flux_symmetric {k:ℝ} (hk:0<k) {a b f g:Space}
    (ha:FluxGraph k a b) (hf:FluxGraph k f g) : ⟪b,f⟫ = ⟪a,g⟫ := by
  obtain ⟨c,hc⟩ := lift_decompose hk ha
  obtain ⟨d,hd⟩ := lift_decompose hk hf
  have hw := ha.1
  have hz := hf.1
  rw [prim_eq] at hw hz
  rw [test_iff k]
  conv_lhs => rhs; rw [hd]
  conv_rhs => lhs; rw [hc]
  rw [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_comm unity _, hw,hz,lifted_symm hk _ _ ha.1 hf.1]
  ring

lemma annihilator (u : Space)
    (hu : ∀ t, prim t 1=0 → ⟪t,u⟫ = 0) : u = ⟪unity,u⟫ • unity := by
  let t := u - ⟪unity,u⟫ • unity
  have ht : ⟪unity,t⟫=0 := by
    simp only [t,inner_sub_right,real_inner_smul_right,unity_norm,mul_one,sub_self]
  have he := hu t ((prim_eq t).trans ht)
  have hn : ⟪t,t⟫=0 := by
    conv_lhs => rhs; unfold t
    rw [inner_sub_right,he,real_inner_smul_right,real_inner_comm unity _,ht]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)

theorem adjoint_criterion {k:ℝ} (hk:0<k) (f g:Space) :
    FluxGraph k f g ↔ ∀ a b, FluxGraph k a b → ⟪b,f⟫ = ⟪a,g⟫ := by
  refine ⟨fun h _ _ ha => flux_symmetric hk ha h,?_⟩
  intro h
  let w := potentialOp k f - g
  have hw : prim w 1=0 := by
    unfold w
    rw [prim_eq,inner_sub_right,←potential_symm,h _ _ (constant_graph hk),sub_self]
  let z := lifted hk w hw
  have hz : ∀ t, prim t 1=0 → ⟪t,f-z⟫=0 := by
    intro t ht
    have he := (test_iff k _ _ _ _).mp (h _ _ (lift_graph hk t ht))
    rw [sub_sub_cancel] at he
    rw [inner_sub_right,he,lifted_symm hk t w ht hw,sub_self]
  have hv := eq_add_of_sub_eq (annihilator (f-z) hz)
  refine ⟨hw,⟪unity,f-z⟫,?_⟩
  filter_upwards [Lp.coeFn_add (⟪unity,f-z⟫ • unity) z,
    Lp.coeFn_smul ⟪unity,f-z⟫ unity,unity_ae,lifted_ae hk w hw] with x ha hb hc hd
  change f x=⟪unity,f-z⟫+anti k w x
  calc
    f x = (⟪unity,f-z⟫ • unity + z : Space) x := congrArg (fun u : Space => u x) hv
    _ = _ := by rw [ha,Pi.add_apply,hb,Pi.smul_apply,hc,smul_eq_mul,mul_one]; exact congrArg _ hd

end TraceAudit
