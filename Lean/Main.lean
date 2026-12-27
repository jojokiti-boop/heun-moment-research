module
public import Bridge
public import Operator

@[expose] public section
noncomputable section
namespace TraceAudit
open Finset HeunBand
open scoped RealInnerProductSpace

variable {ι : Type*}

/-- The countability needed for the integrated Parseval step is a theorem.
The diagonal series is absolutely convergent in every Hilbert basis. -/
theorem absolute_trace (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    Summable (fun n => ‖⟪composed j hk (e n), e n⟫‖) := by
  let : Countable ι := index_countable e
  exact (diagonal_sum e j hk).summable.norm

theorem trace_exact (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    moment e j hk = scalarTrace j (supportBox j) (normalCoeff j) k := by
  let : Countable ι := index_countable e
  exact (trace_integral e j hk).trans (integral_scalar j hk)

theorem trace_mixed (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ} (hk : 0 < k) :
    (∀ h : ℕ, 2*h ≤ j → 0 < mixed j h) ∧
    normalB (supportBox j) (normalCoeff j) k =
      ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h ∧
    moment e j hk = normalA (supportBox j) (normalCoeff j) k +
      normalB (supportBox j) (normalCoeff j) k * Real.log (1+k) := by
  refine ⟨mixed_pos j, actual_logCoeff j hk, ?_⟩
  rw [trace_exact,scalarTrace,actual_logCoeff j hk,logCoeff]

theorem trace_classification (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ}
    (hk : 0 < k) (halg : IsAlgebraic ℚ k) :
    ((∃ q : ℚ, moment e j hk = (q:ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ (moment e j hk) ↔ ¬(k = 1 ∧ Odd j)) := by
  rw [trace_exact]
  exact scalarClassification _ _ _ hk halg

/-- Starting solely from the graph equation G = H^j K^2 and an
arbitrary Hilbert basis. Existence of exactly one such G is proved here. -/
theorem graph_main (e : HilbertBasis ι ℝ Space) (j : ℕ) {k : ℝ}
    (hk : 0 < k) :
    ∃! G : Space →L[ℝ] Space,
      (∀ f, IterGraph k j (kernelOp 0 hk (kernelOp 0 hk f)) (G f)) ∧
      Summable (fun i => ‖⟪G (e i),e i⟫‖) ∧
      (∀ h : ℕ, 2*h ≤ j → 0 < mixed j h) ∧
      k * (∑' i, ⟪G (e i),e i⟫) = normalA (supportBox j) (normalCoeff j) k +
        (∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h) * Real.log (1+k) ∧
      (IsAlgebraic ℚ k → Classification j k (k * ∑' i, ⟪G (e i),e i⟫)) := by
  refine ⟨composed j hk, ⟨fun f => (composed_iff j hk f _).mpr rfl,
    absolute_trace e j hk,mixed_pos j,trace_exact e j hk,trace_classification e j hk⟩, ?_⟩
  intro G h
  exact ContinuousLinearMap.ext fun f => (composed_iff j hk f _).mp (h.1 f)

end TraceAudit
