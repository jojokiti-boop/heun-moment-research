module
public import DiagonalNorm
public import Unique
public import CxBridge

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset InnerProductSpace Polynomial HeunBand Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1500000
variable {k : ℝ} {ι : Type*}

/-- Basis-free weighted trace via finite matrix approximation. -/
def M (j : ℕ) (hk : 0 < k) := k * idealTrace (actualProduct j hk)

theorem M_eq (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    M j hk = actualTrace e j hk := (real_ideal e j hk).2.1.symm

theorem complex_ideal (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    IsTrace (cxMap (actualProduct j hk)) (idealTrace (cxMap (actualProduct j hk))) ∧
    (k : ℂ) * idealTrace (cxMap (actualProduct j hk)) = (M j hk : ℂ) ∧
    Tendsto (fun s : Finset ι => normS1 (cxMap (actualProduct j hk) -
      ∑ i ∈ s, rankOne ℂ (cxLift (kernelOp j hk (e i)))
        (cxLift (kernelOp 0 hk (e i))))) atTop (𝓝 0) := by
  obtain ⟨hc,hr⟩ := cx_actual_nuclear e j hk
  have hm := trace_bridge hr hc.hasSum (cxBasis e)
  refine ⟨hm.1,?_,nuclear_tendsto hr hc.hasSum⟩
  rw [← hm.2.2.2.tsum_eq,M_eq e]
  exact (cx_actual_trace e j hk).2

theorem complex_all_bases (d : HilbertBasis ι ℂ CxSpace) (j : ℕ) (hk : 0 < k) :
    Summable (fun i => ‖⟪d i,cxMap (actualProduct j hk) (d i)⟫_ℂ‖) ∧
    (k : ℂ) * ∑' i, ⟪d i,cxMap (actualProduct j hk) (d i)⟫_ℂ = (M j hk : ℂ) := by
  obtain ⟨_,_,⟨e⟩⟩ := basis_exists
  obtain ⟨ht,he,_⟩ := complex_ideal e j hk
  exact ⟨ht.1.diag_summable d, (congrArg ((k:ℂ) * ·) (ht.diag d)).trans he⟩

theorem ideal_unique (j : ℕ) :
    ∃! pair : onePoleRing × ℚ[X], ∀ k : PositiveParam,
      M j k.property = pair.1.val k + aeval k.val pair.2 * Real.log (1+k.val) := by
  obtain ⟨_,_,⟨e⟩⟩ := basis_exists
  simp_rw [M_eq e]
  exact actual_decomposition_unique e j

theorem ideal_mixed_unique (j : ℕ) (A : onePoleRing) (b : ℕ → ℚ)
    (h : ∀ k : PositiveParam, M j k.property = A.val k +
      (∑ i ∈ range (j/2+1), (b i : ℝ) * (k.val-1)^(j-2*i) * k.val^i) *
        Real.log (1+k.val)) :
    A = rationalPart j ∧ ∀ i, 2*i ≤ j → b i = mixed j i ∧ 0 < b i := by
  obtain ⟨_,_,⟨e⟩⟩ := basis_exists
  exact actual_mixed_unique e j A b (fun k => (M_eq e j k.property).symm.trans (h k))

/-- No basis, rank decomposition, coefficient array or spectral condition
is assumed. The real and complex weighted products are both traced. -/
theorem ideal_main (j : ℕ) (hk : 0 < k) :
    IsSelfAdjoint (heun hk) ∧
    (∀ f g, (f,g) ∈ (heun hk).graph ↔ MaximalZero k f g) ∧
    (∀ f, (kernelOp 0 hk (kernelOp 0 hk f),actualProduct j hk f) ∈
      (opPow (heun hk) j).graph) ∧
    IsTrace (actualProduct j hk) (idealTrace (actualProduct j hk)) ∧
    IsSelfAdjoint (cxPMap (heun hk)) ∧
    (∀ f g, (f,g) ∈ (cxPMap (heun hk)).graph ↔ CxMaximalZero k f g) ∧
    (∀ f, cxChain (cxPMap (heun hk)) j (cxMap (kernelOp 0 hk)
      (cxMap (kernelOp 0 hk) f)) (cxMap (actualProduct j hk) f)) ∧
    IsTrace (cxMap (actualProduct j hk)) (idealTrace (cxMap (actualProduct j hk))) ∧
    (k : ℂ) * idealTrace (cxMap (actualProduct j hk)) = (M j hk : ℂ) ∧
    (∀ h : ℕ, 2*h ≤ j → 0 < mixed j h) ∧
    M j hk = (rationalPart j).val ⟨k,hk⟩ +
      (∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h) * Real.log (1+k) ∧
    (IsAlgebraic ℚ k → Classification j k (M j hk)) := by
  obtain ⟨_,_,⟨e⟩⟩ := basis_exists
  have hc := complex_ideal e j hk
  obtain ⟨hp,hb,ht⟩ := actual_trace_mixed e j hk
  rw [hb] at ht
  refine ⟨heun_selfadjoint hk,classical_graph hk,weighted_graph j hk,(real_ideal e j hk).1,
    cx_heun_selfadjoint hk,cx_direct_graph hk,cx_weighted_graph j hk,hc.1,hc.2.1,hp,
    (M_eq e j hk).trans ht,?_⟩
  rw [M_eq e]
  exact actual_classification e j hk

theorem ideal_classification (j : ℕ) (hk : 0 < k) (halg : IsAlgebraic ℚ k) :
    ((∃ q : ℚ, M j hk = (q:ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ (M j hk) ↔ ¬(k = 1 ∧ Odd j)) := by
  obtain ⟨_,_,⟨e⟩⟩ := basis_exists
  rw [M_eq e]
  exact actual_classification e j hk halg

end TraceAudit
