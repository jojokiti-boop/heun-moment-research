module
public import Operator
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
noncomputable section
namespace TraceAudit
open Filter Set MeasureTheory
open scoped RealInnerProductSpace Polynomial

/-- On the closed interval in the affine coordinate the vanishing
of K f forces the vanishing of all its derivative representatives. -/
theorem vanish_jets {k : ℝ} (hk : 0 < k) {f : Space} (hf : kernelOp 0 hk f = 0)
    (n : ℕ) : EqOn (sectionJet f n) (fun _ => 0) (Icc (1:ℝ) (1+k)) := by
  induction n with
  | zero =>
    have he : EqOn (repD 0 k f) (fun _ => 0) (Icc (0:ℝ) 1) := by
      refine regular_rep_eq (f := kernelOp 0 hk f)
        (fun x hx => repD_diff 0 k f (pos_affine hk hx))
        (fun _ _ => differentiableAt_const _) (kernelOp_repD 0 hk f) ?_
      rw [hf]
      exact Lp.coeFn_zero ℝ 2 volume
    intro v hv
    have hx : (v-1)/k ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hv.1) hk.le,
        (div_le_iff₀ hk).mpr (by linarith [hv.2])⟩
    have h := he hx
    simpa only [repD,orderedFun,HeunBand.ordered,atomV,pow_zero,one_mul,Function.iterate_zero_apply,
      mul_div_cancel₀ _ hk.ne', show (1:ℝ)+(v-1)=v by ring] using h
  | succ n ih =>
    have hx : EqOn (sectionJet f (n+1)) (fun _ => 0) (Ioo (1:ℝ) (1+k)) := by
      intro v hv
      have h := (ih.mono Ioo_subset_Icc_self).deriv isOpen_Ioo hv
      rw [(sectionJet_diff f n (zero_lt_one.trans hv.1)).deriv,deriv_const] at h
      exact h
    refine hx.of_subset_closure ?_ continuousOn_const Ioo_subset_Icc_self ?_
    · exact fun _ hv => (sectionJet_diff f (n+1)
        (zero_lt_one.trans_le hv.1)).continuousAt.continuousWithinAt
    · rw [closure_Ioo (show (1:ℝ) ≠ 1+k by linarith)]

theorem vanish_moments {k : ℝ} (hk : 0 < k) {f : Space} (hf : kernelOp 0 hk f = 0)
    (n : ℕ) : (∫ x : I, (x:ℝ)^n * f x) = 0 := by
  have h := vanish_jets hk hf n (show (1:ℝ) ∈ Icc 1 (1+k) from ⟨le_rfl,by linarith⟩)
  have hp : (-1:ℝ)^n * n.factorial ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  refine (mul_eq_zero.mp (show ((-1:ℝ)^n * n.factorial) * (∫ x : I, (x:ℝ)^n * f x) = 0 from ?_)).resolve_left hp
  rw [← integral_const_mul]
  simpa only [sectionJet,dk,den,sub_self,zero_mul,add_zero,one_pow,div_one,mul_assoc] using h

theorem poly_dense : DenseRange (fun p : ℝ[X] => p.toContinuousMapOn I) := by
  intro v
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p,h⟩ := exists_polynomial_near_continuousMap 0 1 v ε hε
  exact ⟨_,⟨p,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact h⟩

theorem poly_ortho {f : Space} (hh : ∀ n : ℕ, (∫ x : I, (x:ℝ)^n * f x) = 0)
    (p : ℝ[X]) : ⟪toH (p.toContinuousMapOn I),f⟫ = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (p+q).toContinuousMapOn I = p.toContinuousMapOn I + q.toContinuousMapOn I := by
      ext x
      simp
    rw [hadd,map_add,inner_add_left,hp,hq,add_zero]
  | monomial n a =>
    let v := (Polynomial.monomial n a).toContinuousMapOn I
    calc
      ⟪toH v,f⟫ = ∫ x : I, a * ((x:ℝ)^n * f x) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume v] with x hx
        rw [Real.inner_apply,toH,hx]
        simp [v,mul_assoc]
      _ = 0 := by rw [integral_const_mul,hh,mul_zero]

theorem moments_injective {f : Space} (hh : ∀ n : ℕ, (∫ x : I, (x:ℝ)^n * f x) = 0) :
    f = 0 := by
  have hd : DenseRange toH :=
    ContinuousMap.toLp_denseRange ℝ volume ℝ (by norm_num)
  have h := hd.comp poly_dense toH.continuous
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact h.induction_on (p:=fun g => ⟪g,f⟫ = 0) f
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    (poly_ortho hh)

theorem kernel_injective {k : ℝ} (hk : 0 < k) :
    Function.Injective (kernelOp 0 hk) := by
  intro f g h
  apply sub_eq_zero.mp
  apply moments_injective
  apply vanish_moments hk
  rw [map_sub,h,sub_self]

end TraceAudit
