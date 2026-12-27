module
public import BaseFlux
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

/-- L² bound for a restricted primitive.  The only quantitative constant
is the L² norm on the fixed ambient interval. -/
theorem primitive_icc_bound (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Icc (0:ℝ) 1)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ t in a..b, f t| ≤ √(b-a) * ‖hf.toLp f‖ := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let s := Icc a b
  have hsub : s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hmeas : MeasurableSet s := measurableSet_Icc
  have hfin : μ s ≠ ⊤ := by
    rw [show μ s = volume s by
      exact (Measure.restrict_apply hmeas).trans (congrArg volume (inter_eq_self_of_subset_left hsub))]
    exact measure_Icc_lt_top.ne
  let u := indicatorConstLp 2 hmeas hfin (1:ℝ)
  have hnorm : ‖u‖ ^ 2 = b-a := by
    rw [← real_inner_self_eq_norm_sq]
    unfold u
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ hfin hfin,
      inter_self, Measure.real, Measure.restrict_apply hmeas, inter_eq_self_of_subset_left hsub]
    exact Real.volume_real_Icc_of_le hab
  have hval : ⟪u,hf.toLp f⟫ = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    unfold u
    rw [L2.inner_indicatorConstLp_one]
    exact (integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp)).trans
      (by rw [Measure.restrict_restrict_of_subset hsub])
  rw [← hval, ← hnorm, Real.sqrt_sq (norm_nonneg u), ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

lemma primitive_div_bound {u t C : ℝ} (ht : 0 < t) (h : |u| ≤ √t * C) :
    |u| / t ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, div_le_iff₀ ht]
  convert h using 1
  have hs : 0 < √t := Real.sqrt_pos_of_pos ht
  field_simp
  rw [Real.sq_sqrt ht.le]

lemma two_end_bound {x k u C : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0:ℝ) 1)
    (hl : |u| ≤ √x*C) (hr : |u| ≤ √(1-x)*C) :
    |u/(x*(1-x)*(1+k*x))| ≤ C * (x ^ (-(1/2:ℝ)) + (1-x) ^ (-(1/2:ℝ))) := by
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1-x := sub_pos.mpr hx.2
  have h3 : 0 < x*(1-x)*(1+k*x) := by positivity
  rw [abs_div, abs_of_pos h3, mul_add C]
  refine le_trans ?_ (add_le_add (primitive_div_bound h1 hl) (primitive_div_bound h2 hr))
  have h4 : x*(1-x) ≤ x*(1-x)*(1+k*x) :=
    le_mul_of_one_le_right (by positivity) (by linarith [mul_pos hk h1])
  refine le_trans (div_le_div_of_nonneg_left (abs_nonneg u) (by positivity) h4) ?_
  apply le_of_eq
  field_simp
  ring

lemma invsqrt_dom (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * (x ^ (-(1/2:ℝ)) + (1-x) ^ (-(1/2:ℝ)))) (Ioo 0 1) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1/2:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' : IntervalIntegrable (fun x : ℝ => (1-x) ^ (-(1/2:ℝ))) volume 0 1 := by
    simpa using (h.comp_sub_left 1).symm
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
  exact (h.add h').const_mul C

/-- The two zero flux conditions give an integrable inverse-weighted
derivative. No boundedness of the input vector is used. -/
theorem flux_integrable {k : ℝ} (hk : 0 < k) (f : Space) (h : prim f 1 = 0) :
    IntegrableOn (slopeF k f) (Icc (0:ℝ) 1) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
  have hmeas : ContinuousOn (slopeF k f) (Ioo (0:ℝ) 1) :=
    ((prim_cont f).mono Ioo_subset_Icc_self).div
      (show ContinuousOn (wt k) (Ioo (0:ℝ) 1) by unfold wt; fun_prop)
      (fun _ hx => (wt_pos hk hx).ne')
  let C := ‖(rep_mem f).toLp (rep f)‖
  apply Integrable.mono' (invsqrt_dom C) (hmeas.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  have h0 : 0 ≤ x := hx.1.le
  have h1 : x ≤ 1 := hx.2.le
  rw [Real.norm_eq_abs]
  apply two_end_bound hk hx
  · simpa only [prim, sub_zero] using
      primitive_icc_bound (rep f) (rep_mem f) le_rfl h0 h1
  · have hsum : prim f x + (∫ t in x..1, rep f t) = 0 := by
      rw [← h,prim,prim]
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr
          ((rep_int f).mono_set (Icc_subset_Icc le_rfl h1))
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le h1).mpr
          ((rep_int f).mono_set (Icc_subset_Icc h0 le_rfl))
    rw [eq_neg_of_add_eq_zero_left hsum,abs_neg]
    exact primitive_icc_bound (rep f) (rep_mem f) h0 h1 le_rfl

end TraceAudit
