module
public import GraphCriterion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

/-- The graph is specified by the two primitives, with both endpoint
conditions. Its linearity follows from the proved adjoint criterion. -/
def fluxSpace {k:ℝ} (hk:0<k) : Submodule ℝ (Space × Space) where
  carrier := {p | FluxGraph k p.1 p.2}
  zero_mem' := by
    change FluxGraph k 0 0
    rw [adjoint_criterion hk]
    simp
  add_mem' := by
    intro p q hp hq
    change FluxGraph k p.1 p.2 at hp
    change FluxGraph k q.1 q.2 at hq
    apply (adjoint_criterion hk _ _).mpr
    intro a b hab
    change ⟪b,p.1+q.1⟫ = ⟪a,p.2+q.2⟫
    rw [inner_add_right,inner_add_right,flux_symmetric hk hab hp,flux_symmetric hk hab hq]
  smul_mem' := by
    intro c p hp
    change FluxGraph k p.1 p.2 at hp
    apply (adjoint_criterion hk _ _).mpr
    intro a b hab
    change ⟪b,c • p.1⟫ = ⟪a,c • p.2⟫
    rw [real_inner_smul_right,real_inner_smul_right,flux_symmetric hk hab hp]

/-- Heun operator as a partially defined linear map on real L². -/
def heun {k:ℝ} (hk:0<k) : Space →ₗ.[ℝ] Space :=
  (fluxSpace hk).toLinearPMap

theorem heun_graph {k:ℝ} (hk:0<k) : (heun hk).graph = fluxSpace hk := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨f,g⟩ h h0
  change f=0 at h0
  subst f
  exact flux_unique hk (f:=0) (g:=g) (h:=0) h (fluxSpace hk).zero_mem

theorem heun_iff {k:ℝ} (hk:0<k) (f g:Space) :
    (f,g) ∈ (heun hk).graph ↔ FluxGraph k f g := by
  rw [heun_graph]
  rfl

theorem regular_heun {k:ℝ} (hk:0<k) {f g:Space} (h:RegularGraph k f g) :
    (f,g) ∈ (heun hk).graph :=
  (heun_iff hk _ _).mpr (regular_inclusion hk h)

theorem heun_dense {k:ℝ} (hk:0<k) : Dense ((heun hk).domain : Set Space) := by
  have h : (heun hk).domainᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have E : FluxGraph k 0 g := by
      apply (adjoint_criterion hk _ _).mpr
      intro a b hab
      have ha := LinearPMap.mem_domain_iff.mpr ⟨b,(heun_iff hk a b).mpr hab⟩
      rw [inner_zero_right,Submodule.mem_orthogonal _ _ |>.mp hg a ha]
    exact (heun hk).graph_fst_eq_zero_snd ((heun_iff hk 0 g).mpr E) rfl
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure,h,Submodule.bot_orthogonal_eq_top]

theorem heun_selfadjoint {k:ℝ} (hk:0<k) : IsSelfAdjoint (heun hk) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (heun_dense hk)]
  ext p
  rcases p with ⟨f,g⟩
  rw [Submodule.mem_adjoint_iff,heun_iff hk,adjoint_criterion hk]
  simp only [heun_iff hk,sub_eq_zero]

theorem heun_closed {k:ℝ} (hk:0<k) : (heun hk).IsClosed :=
  (heun_selfadjoint hk).isClosed

end TraceAudit
