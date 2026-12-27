module
public import Kernels
public import TraceCyclic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace TraceAudit
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The continuous representative of the output of the bounded
kernel operator agrees a.e. with its actual integral on every L² input. -/
theorem kernelOp_ae (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) :
    (fun x => kernelOp j hk f x) =ᵐ[volume] fun x : I =>
      ∫ t : I, kernelD j k (x,t) * f t := by
  let a := applySection (sections j hk) f
  change (fun x => toH a x) =ᵐ[volume] _
  refine (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume a).trans ?_
  filter_upwards with x
  let K : C(I × I,ℝ) := ⟨kernelD j k,continuous_kernelD j hk⟩
  change ⟪toH (K.curry x),f⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume (K.curry x)] with t ht
  rw [Real.inner_apply, toH, ht]
  rfl

theorem kernelOp_pairing (j : ℕ) {k : ℝ} (hk : 0 < k) (f g : Space) :
    ⟪kernelOp j hk f,g⟫ =
      ∫ x : I, ∫ t : I, kernelD j k (x,t) * (g x * f t) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelOp_ae j hk f] with x hx
  rw [Real.inner_apply, hx, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  ring

/-- Fubini applies because the product of the separate L¹ norms
is finite and the continuous kernel on the square is bounded. -/
theorem kernel_symmetric (j : ℕ) {k : ℝ} (hk : 0 < k)
    (hs : ∀ x t : I, kernelD j k (x,t) = kernelD j k (t,x)) :
    ContinuousLinearMap.adjoint (kernelOp j hk) = kernelOp j hk := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (kernelOp j hk g) f,
    kernelOp_pairing, kernelOp_pairing]
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hg := (Lp.memLp g).integrable (by norm_num)
  let K : C(I × I,ℝ) := ⟨kernelD j k,continuous_kernelD j hk⟩
  have hi := (hf.mul_prod hg).bdd_mul (continuous_kernelD j hk).aestronglyMeasurable
    (c := ‖K‖) (ae_of_all _ fun z => K.norm_coe_le_norm z)
  rw [integral_integral_swap (f := fun x t => kernelD j k (x,t) * (f x * g t)) hi]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  rw [hs x t, mul_comm (f x) (g t)]

theorem kernel_selfadjoint {k : ℝ} (hk : 0 < k) :
    ContinuousLinearMap.adjoint (kernelOp 0 hk) = kernelOp 0 hk := by
  apply kernel_symmetric 0 hk
  intro x t
  simp only [kernelD, Function.iterate_zero_apply, kernelX]
  ring_nf

end TraceAudit

