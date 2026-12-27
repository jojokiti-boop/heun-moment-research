module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section
noncomputable section
namespace TraceAudit
open Set Filter MeasureTheory
open scoped RealInnerProductSpace unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integrated Parseval for continuous rows on a compact finite
measure space. The majorant is a sum of two Parseval series. -/
theorem trace_pair {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [CompactSpace α] [Countable ι]
    (μ : Measure α) [IsFiniteMeasure μ]
    (e : HilbertBasis ι ℝ E) (a b : α → E) (ha : Continuous a) (hb : Continuous b) :
    HasSum (fun n => ∫ x, ⟪a x,e n⟫ * ⟪b x,e n⟫ ∂μ)
      (∫ x, ⟪a x,b x⟫ ∂μ) := by
  let B := fun n x => ‖⟪e n,a x⟫‖^2 + ‖⟪e n,b x⟫‖^2
  have hs (x : α) : HasSum (fun n => B n x) (‖a x‖^2 + ‖b x‖^2) :=
    (e.hasSum_norm_inner_sq (a x)).add (e.hasSum_norm_inner_sq (b x))
  apply hasSum_integral_of_dominated_convergence
    (F := fun n x => ⟪a x,e n⟫ * ⟪b x,e n⟫) (f := fun x => ⟪a x,b x⟫) B
  · intro n
    exact ((ha.inner continuous_const).mul (hb.inner continuous_const)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    unfold B
    rw [norm_mul, real_inner_comm (e n) (a x), real_inner_comm (e n) (b x)]
    nlinarith [sq_nonneg (‖⟪e n,a x⟫‖-‖⟪e n,b x⟫‖),
      sq_nonneg ‖⟪e n,a x⟫‖, sq_nonneg ‖⟪e n,b x⟫‖]
  · exact ae_of_all _ fun x => (hs x).summable
  · simp_rw [fun x => (hs x).tsum_eq]
    exact ((ha.norm.pow 2).add (hb.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · filter_upwards with x
    apply (e.hasSum_inner_mul_inner (a x) (b x)).congr_fun
    intro n
    rw [real_inner_comm (e n) (b x)]

theorem trace_unit {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ E) (a b : I → E)
    (ha : Continuous a) (hb : Continuous b) :
    HasSum (fun n => ∫ x : I, ⟪a x,e n⟫ * ⟪b x,e n⟫)
      (∫ x : I, ⟪a x,b x⟫) :=
  trace_pair volume e a b ha hb

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The bare Hilbert–Schmidt condition, with its exact squared norm,
for any orthonormal basis. -/
theorem trace_hs {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ E) (A : E →L[ℝ] F)
    (a : I → E) (ha : Continuous a)
    (hA : ∀ f g : E, ⟪A f,A g⟫ = ∫ x : I, ⟪a x,f⟫ * ⟪a x,g⟫) :
    HasSum (fun n => ‖A (e n)‖^2) (∫ x : I, ‖a x‖^2) := by
  have hs := trace_unit e a a ha ha
  simp_rw [real_inner_self_eq_norm_sq] at hs
  exact hs.congr_fun (fun n => (real_inner_self_eq_norm_sq _).symm.trans (hA _ _))

variable [CompleteSpace E] [CompleteSpace F]

/-- Diagonal series of B* A, with convergence and a value independent
of the supplied Hilbert basis. -/
theorem trace_adjoint {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ E) (A B : E →L[ℝ] F)
    (a b : I → E) (ha : Continuous a) (hb : Continuous b)
    (hAB : ∀ f g : E, ⟪A f,B g⟫ = ∫ x : I, ⟪a x,f⟫ * ⟪b x,g⟫) :
    HasSum (fun n => ⟪((ContinuousLinearMap.adjoint B).comp A) (e n),e n⟫)
      (∫ x : I, ⟪a x,b x⟫) := by
  apply (trace_unit e a b ha hb).congr_fun
  intro n
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hAB]

end TraceAudit

