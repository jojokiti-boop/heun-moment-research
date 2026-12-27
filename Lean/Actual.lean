module
public import PowerGraph
public import Main

@[expose] public section
noncomputable section
namespace TraceAudit
open InnerProductSpace HeunBand Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
variable {k : ℝ} {ι : Type*}

def squareK (hk : 0 < k) : Space →ₗ[ℝ] Space :=
  ((kernelOp 0 hk).comp (kernelOp 0 hk)).toLinearMap

theorem square_range (j : ℕ) (hk : 0 < k) :
    LinearMap.range (squareK hk) ≤ (opPow (heun hk) j).domain := by
  rintro x ⟨f,rfl⟩
  exact kernel_in_power_domain hk j (kernelOp 0 hk f)

/-- The actual composition. The domain condition for compLinearMap
is proved by square_range and used explicitly below. -/
def weightedMap (j : ℕ) (hk : 0 < k) : Space →ₗ[ℝ] Space :=
  (opPow (heun hk) j).compLinearMap (squareK hk)

theorem weighted_graph (j : ℕ) (hk : 0 < k) (f : Space) :
    (squareK hk f,weightedMap j hk f) ∈ (opPow (heun hk) j).graph := by
  rw [weightedMap,LinearPMap.compLinearMap_apply (square_range j hk)]
  exact (opPow (heun hk) j).mem_graph ⟨squareK hk f,square_range j hk (LinearMap.mem_range_self _ f)⟩

theorem weighted_eq (j : ℕ) (hk : 0 < k) :
    weightedMap j hk = (composed j hk).toLinearMap := by
  apply LinearMap.ext
  intro f
  exact (opPow (heun hk) j).mem_graph_snd_inj
    (weighted_graph j hk f) (power_kernel hk j (kernelOp 0 hk f)) rfl

def actualProduct (j : ℕ) (hk : 0 < k) : Space →L[ℝ] Space where
  toLinearMap := weightedMap j hk
  cont := by rw [weighted_eq]; exact (composed j hk).continuous

theorem actual_eq (j : ℕ) (hk : 0 < k) : actualProduct j hk = composed j hk := by
  apply ContinuousLinearMap.ext
  intro f
  exact DFunLike.congr_fun (weighted_eq j hk) f

def actualTrace (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :=
  k * ∑' n, ⟪actualProduct j hk (e n),e n⟫

theorem actualTrace_eq (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    actualTrace e j hk = moment e j hk := by rw [actualTrace,moment,actual_eq]

theorem actual_nuclear (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    Summable (fun n => ‖kernelOp j hk (e n)‖ * ‖kernelOp 0 hk (e n)‖) ∧
    HasSum (fun n => rankOne ℝ (kernelOp j hk (e n)) (kernelOp 0 hk (e n)))
      (actualProduct j hk) := by
  rw [actual_eq]
  let : Countable ι := index_countable e
  exact nuclear e j hk

theorem actual_absolute (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    Summable (fun n => ‖⟪actualProduct j hk (e n),e n⟫‖) := by
  rw [actual_eq]
  exact absolute_trace e j hk

theorem actual_basis_independent {ι' : Type*} (e : HilbertBasis ι ℝ Space)
    (d : HilbertBasis ι' ℝ Space) (j : ℕ) (hk : 0 < k) :
    actualTrace e j hk = actualTrace d j hk := by
  rw [actualTrace_eq, actualTrace_eq, trace_exact, trace_exact]

theorem actual_trace_mixed (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    (∀ h : ℕ, 2*h ≤ j → 0 < mixed j h) ∧
    normalB (supportBox j) (normalCoeff j) k =
      ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h ∧
    actualTrace e j hk = normalA (supportBox j) (normalCoeff j) k +
      normalB (supportBox j) (normalCoeff j) k * Real.log (1+k) := by
  rw [actualTrace_eq]
  exact trace_mixed e j hk

theorem actual_classification (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k)
    (halg : IsAlgebraic ℚ k) :
    ((∃ q : ℚ, actualTrace e j hk = (q:ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ (actualTrace e j hk) ↔ ¬(k = 1 ∧ Odd j)) := by
  rw [actualTrace_eq]
  exact trace_classification e j hk halg

/-- No domain, differential identity, commutation, nuclearity,
diagonalization or bridge hypotheses are passed to this theorem. -/
theorem actual_main (e : HilbertBasis ι ℝ Space) (j : ℕ) (hk : 0 < k) :
    IsSelfAdjoint (heun hk) ∧
    (∀ f g, (f,g) ∈ (heun hk).graph ↔ MaximalZero k f g) ∧
    (∀ f, (kernelOp 0 hk f,kernelOp j hk f) ∈ (opPow (heun hk) j).graph) ∧
    (∀ f, (kernelOp 0 hk (kernelOp 0 hk f),actualProduct j hk f) ∈
      (opPow (heun hk) j).graph) ∧
    Summable (fun n => ‖⟪actualProduct j hk (e n),e n⟫‖) ∧
    (∀ h : ℕ, 2*h ≤ j → 0 < mixed j h) ∧
    actualTrace e j hk = normalA (supportBox j) (normalCoeff j) k +
      (∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h) * Real.log (1+k) ∧
    (IsAlgebraic ℚ k → Classification j k (actualTrace e j hk)) := by
  obtain ⟨hp,hb,ht⟩ := actual_trace_mixed e j hk
  rw [hb] at ht
  exact ⟨heun_selfadjoint hk, classical_graph hk, power_kernel hk j,
    weighted_graph j hk, actual_absolute e j hk,hp,ht,actual_classification e j hk⟩

end TraceAudit
