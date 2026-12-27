module
public import PowerGraph
public import Main

@[expose] public section
noncomputable section
namespace TraceAudit
open scoped RealInnerProductSpace
variable {k : ℝ} (hk : 0 < k) {ι : Type*} (e : HilbertBasis ι ℝ Space) (z : ι → ℝ)
    (he : ∀ n, (e n,z n • e n) ∈ (heun hk).graph)
include he

/-- The Fourier multiplier graph is exactly the maximal zero-flux graph. -/
theorem diag_graph (f g : Space) :
    (f,g) ∈ (heun hk).graph ↔ ∀ n, ⟪e n,g⟫ = z n * ⟪e n,f⟫ := by
  have hc {a b : Space} (h : FluxGraph k a b) (n : ι) : ⟪e n,b⟫ = z n * ⟪e n,a⟫ := by
    have E := flux_symmetric hk ((heun_iff hk _ _).mp (he n)) h
    rw [real_inner_smul_left] at E
    exact E.symm
  rw [heun_iff]
  refine ⟨fun h => hc h, fun h => (adjoint_criterion hk _ _).mpr ?_⟩
  intro a b ha
  rw [← e.tsum_inner_mul_inner b f, ← e.tsum_inner_mul_inner a g]
  apply tsum_congr
  intro n
  rw [real_inner_comm (e n) b, real_inner_comm (e n) a, hc ha n, h n]
  ring

/-- Unconditional vector expansion on the full domain. -/
theorem diag_sum {f g : Space} (h : (f,g) ∈ (heun hk).graph) :
    HasSum (fun n => (z n * ⟪e n,f⟫) • e n) g := by
  simpa only [HilbertBasis.repr_apply_apply, (diag_graph hk e z he f g).mp h] using e.hasSum_repr g

/-- Square summability of the weighted coordinates tests domain membership. -/
theorem diag_domain (f : Space) :
    f ∈ (heun hk).domain ↔ Summable (fun n => ‖z n * ⟪e n,f⟫‖ ^ 2) := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨g,hg⟩
    simpa only [(diag_graph hk e z he f g).mp hg] using e.summable_norm_inner_sq g
  · intro h
    let c : lp (fun _ : ι => ℝ) 2 :=
      ⟨fun n => z n * ⟪e n,f⟫, memℓp_gen (by simpa using h)⟩
    refine ⟨e.repr.symm c, (diag_graph hk e z he f _).mpr ?_⟩
    intro n
    rw [← e.repr_apply_apply, e.repr.apply_symm_apply]
    rfl

end TraceAudit
