module
public import FullGraph
public import Commutation
public import DomainEquiv

@[expose] public section
noncomputable section
namespace TraceAudit
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

theorem classical_graph {k : ℝ} (hk : 0<k) (f g : Space) :
    (f,g) ∈ (heun hk).graph ↔ MaximalZero k f g :=
  (heun_iff hk f g).trans (domain_iff hk f g)

/-- Natural-domain powers. No membership condition on the input is dropped. -/
def chain (A : Space →ₗ.[ℝ] Space) : ℕ → Space → Space → Prop
  | 0, f, g => f = g
  | n+1, f, g => ∃ t, chain A n f t ∧ (t,g) ∈ A.graph

variable (A : Space →ₗ.[ℝ] Space)

theorem chain_unique (j : ℕ) {x y z : Space}
    (hy : chain A j x y) (hz : chain A j x z) : y=z := by
  induction j generalizing y z with
  | zero => exact Eq.trans (Eq.symm hy) hz
  | succ j ih =>
    obtain ⟨a,ha,hay⟩ := hy
    obtain ⟨b,hb,hbz⟩ := hz
    exact A.mem_graph_snd_inj hay hbz (ih ha hb)

def powerSub (j : ℕ) : Submodule ℝ (Space × Space) where
  carrier := {p | chain A j p.1 p.2}
  zero_mem' := by
    change chain A j 0 0
    induction j with
    | zero => rfl
    | succ j ih => exact ⟨0,ih,A.graph.zero_mem⟩
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ hx hu
    change chain A j x y at hx
    change chain A j u v at hu
    change chain A j (x+u) (y+v)
    induction j generalizing y v with
    | zero => exact congrArg₂ (· + ·) (show x=y from hx) (show u=v from hu)
    | succ j ih =>
      obtain ⟨a,ha,hay⟩ := hx
      obtain ⟨b,hb,hbv⟩ := hu
      exact ⟨a+b,ih a b ha hb,A.graph.add_mem hay hbv⟩
  smul_mem' := by
    rintro c ⟨x,y⟩ h
    change chain A j x y at h
    change chain A j (c • x) (c • y)
    induction j generalizing y with
    | zero => exact congrArg (c • ·) (show x=y from h)
    | succ j ih =>
      obtain ⟨a,ha,hay⟩ := h
      exact ⟨c • a,ih a ha,A.graph.smul_mem c hay⟩

def opPow (j : ℕ) : Space →ₗ.[ℝ] Space := (powerSub A j).toLinearPMap

theorem power_graph (j : ℕ) : (opPow A j).graph = powerSub A j := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨f,g⟩ h h0
  change f = 0 at h0
  subst f
  exact chain_unique A j (x:=0) (y:=g) (z:=0) h (powerSub A j).zero_mem

theorem power_iff (j : ℕ) (f g : Space) :
    (f,g) ∈ (opPow A j).graph ↔ chain A j f g := by
  rw [power_graph]
  rfl

variable {k : ℝ} (hk : 0<k)

theorem power_kernel (j : ℕ) (f : Space) :
    (kernelOp 0 hk f,kernelOp j hk f) ∈ (opPow (heun hk) j).graph := by
  rw [power_iff]
  induction j with
  | zero => rfl
  | succ j ih => exact ⟨_,ih,regular_heun hk (kernel_graph_step j hk f)⟩

theorem kernel_in_power_domain (j : ℕ) (f : Space) :
    kernelOp 0 hk f ∈ (opPow (heun hk) j).domain :=
  LinearPMap.mem_domain_of_mem_graph (power_kernel hk j f)

theorem domain_action {f g : Space} (h : (f,g) ∈ (heun hk).graph) :
    kernelOp 0 hk g = kernelOp 1 hk f := by
  apply ext_inner_left ℝ
  intro x
  have E := flux_symmetric hk (regular_inclusion hk (kernel_graph_step 0 hk x))
    ((heun_iff hk f g).mp h)
  rw [← ContinuousLinearMap.adjoint_inner_left, kernel_selfadjoint hk,
    ← E, ← ContinuousLinearMap.adjoint_inner_left (kernelOp 1 hk), kernel_first_selfadjoint hk]

theorem commutes_full {f g : Space} (h : (f,g) ∈ (heun hk).graph) :
    (kernelOp 0 hk f,kernelOp 0 hk g) ∈ (heun hk).graph := by
  rw [domain_action hk h]
  exact regular_heun hk (kernel_graph_step 0 hk f)

theorem commutes_powers (j : ℕ) {f g : Space}
    (h : (f,g) ∈ (opPow (heun hk) j).graph) :
    (kernelOp 0 hk f,kernelOp 0 hk g) ∈ (opPow (heun hk) j).graph := by
  rw [power_iff] at h ⊢
  induction j generalizing g with
  | zero => exact congrArg (kernelOp 0 hk) (show f=g from h)
  | succ j ih =>
    obtain ⟨a,ha,hag⟩ := h
    exact ⟨_,ih ha,commutes_full hk hag⟩

end TraceAudit
