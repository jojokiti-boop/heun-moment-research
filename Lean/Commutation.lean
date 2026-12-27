module
public import Operator

@[expose] public section
noncomputable section
namespace TraceAudit
open Set MeasureTheory Filter Topology

/-- Ordinary derivative of the original kernel, used in a whole neighborhood
of a point before differentiating the flux. -/
theorem kernelX_deriv {k t x : ℝ} (h : 1+k*x*t ≠ 0) :
    HasDerivAt (kernelX k t) (-(k*t)/(1+k*x*t)^2) x := by
  simpa only [mul_one,neg_div] using!
    (((((hasDerivAt_id' x).const_mul k).mul_const t).const_add 1).inv h)

/-- Applying the differential expression to the first kernel slot
gives a symmetric rational function on the unit square. -/
theorem kernelD_one {k : ℝ} (hk : 0 < k) (x t : I) :
    kernelD 1 k (x,t) =
    k * (((x:ℝ) + t)*(1-k*x*t) + 2*(k-1)*x*t)/(1+k*x*t)^3 := by
  have hn : 1+k*x*t ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg hk.le x.property.1) t.property.1)).ne'
  have hd : HasDerivAt (fun z : ℝ => 1+k*z*t) (k*t) (x:ℝ) :=
    by simpa only [mul_one] using (((hasDerivAt_id' (x:ℝ)).const_mul k).mul_const (t:ℝ)).const_add 1
  have hx := hasDerivAt_id' (x:ℝ)
  have hw := (hx.mul (hx.const_sub 1)).mul ((hx.const_mul k).const_add 1)
  have hr := (hasDerivAt_const (x:ℝ) (-(k*t))).div (hd.pow 2) (pow_ne_zero 2 hn)
  have he : (fun z : ℝ => z * (1-z) * (1+k*z) * deriv (kernelX k t) z) =ᶠ[𝓝 (x:ℝ)]
      fun z => z * (1-z) * (1+k*z) * (-(k*t)/(1+k*z*t)^2) := by
    filter_upwards [hd.continuousAt.eventually_ne hn] with z hz
    exact congrArg (fun a => z * (1-z) * (1+k*z) * a) (kernelX_deriv hz).deriv
  change -deriv _ (x:ℝ) + k*x*kernelX k t x = _
  rw [((hw.mul hr).congr_of_eventuallyEq he).deriv,kernelX]
  norm_num [Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem kernel_first_selfadjoint {k : ℝ} (hk : 0 < k) :
    ContinuousLinearMap.adjoint (kernelOp 1 hk) = kernelOp 1 hk := by
  apply kernel_symmetric 1 hk
  intro x t
  rw [kernelD_one hk, kernelD_one hk]
  ring_nf

end TraceAudit
