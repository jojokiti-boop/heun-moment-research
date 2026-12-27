module
public import BaseFlux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter

lemma flux_pairing {u v : ℝ → ℝ}
    (hu : IntegrableOn u (Icc (0:ℝ) 1)) (hv : IntegrableOn v (Icc (0:ℝ) 1))
    (h0 : ∫ t in (0:ℝ)..1, u t = 0) :
    (∫ x in (0:ℝ)..1, u x * (∫ t in (0:ℝ)..x, v t)) =
      -(∫ x in (0:ℝ)..1, (∫ t in (0:ℝ)..x, u t) * v x) := by
  have U := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hu
  have V := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hv
  have hU := U.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have hV := V.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
  have h := hV.integral_mul_deriv_eq_deriv_mul hU
  simp only [h0, mul_zero, intervalIntegral.integral_same, sub_zero, zero_sub] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [U.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx') 0 (by simp)).deriv,mul_comm]
  · congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [V.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx') 0 (by simp)).deriv,mul_comm]


lemma anti_ac {k : ℝ} {f : Space}
    (fi : IntegrableOn (slopeF k f) (Icc (0:ℝ) 1)) :
    AbsolutelyContinuousOnInterval (anti k f) 0 1 := by
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 fi).absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)

lemma anti_cont {k : ℝ} {f : Space}
    (fi : IntegrableOn (slopeF k f) (Icc (0:ℝ) 1)) :
    ContinuousOn (anti k f) (Icc (0:ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using (anti_ac fi).continuousOn

/-- The two boundary terms are zero for the primitive of the source.
Positivity is needed to obtain integrability, but not for this identity. -/
theorem green {k : ℝ} (_hk : 0 < k) (f g : Space)
    (hf : prim f 1 = 0) (hg : prim g 1 = 0)
    (fi : IntegrableOn (slopeF k f) (Icc (0:ℝ) 1))
    (gi : IntegrableOn (slopeF k g) (Icc (0:ℝ) 1)) :
    (∫ x in (0:ℝ)..1, rep f x * anti k g x) =
      ∫ x in (0:ℝ)..1, anti k f x * rep g x := by
  have rhs : (∫ x in (0:ℝ)..1, anti k f x * rep g x) =
      ∫ x in (0:ℝ)..1, rep g x * anti k f x := by
    exact intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)
  rw [rhs]
  unfold anti
  rw [flux_pairing (rep_int f) gi hf, flux_pairing (rep_int g) fi hg]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  change prim f x * slopeF k g x = prim g x * slopeF k f x
  rw [slopeF, slopeF, ← mul_div_assoc, ← mul_div_assoc, mul_comm]

/-- Equality of absolutely continuous primitives determines the integrand
almost everywhere. Only the open interval is needed for the derivatives. -/
lemma primitive_unique {u v : ℝ → ℝ}
    (hu : IntegrableOn u (Icc (0:ℝ) 1)) (hv : IntegrableOn v (Icc (0:ℝ) 1))
    (h : EqOn (fun x => ∫ t in (0:ℝ)..x, u t)
      (fun x => ∫ t in (0:ℝ)..x, v t) (Icc (0:ℝ) 1)) :
    u =ᵐ[volume.restrict (Icc (0:ℝ) 1)] v := by
  have U := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hu
  have V := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hv
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [U.ae_hasDerivAt_integral,V.ae_hasDerivAt_integral] with x hx hy hx'
  have he := (h.mono Ioo_subset_Icc_self).deriv isOpen_Ioo hx'
  have ht : x ∈ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hx'
  exact (hx ht 0 (by simp)).deriv.symm.trans (he.trans (hy ht 0 (by simp)).deriv)

/-- A source is determined by its double primitive modulo constants.
No nonvanishing of the weight is imposed at either endpoint. -/
theorem anti_inj_mod_const {k : ℝ} (hk : 0 < k) {f g : Space}
    (fi : IntegrableOn (slopeF k f) (Icc (0:ℝ) 1))
    (gi : IntegrableOn (slopeF k g) (Icc (0:ℝ) 1))
    (c : ℝ) (h : ∀ᵐ x : I, anti k f x = c + anti k g x) : f = g := by
  have ha : EqOn (anti k f) (fun x => c + anti k g x) (Icc (0:ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
      ((ae_restrict_iff_subtype measurableSet_Icc).mpr h)
      (anti_cont fi) ((anti_cont gi).const_add c)
  have hc : c = 0 := by
    have hz := ha (left_mem_Icc.mpr zero_le_one)
    simpa [anti] using hz.symm
  have hd : EqOn (anti k f) (anti k g) (Icc (0:ℝ) 1) := by simpa [hc] using ha
  have hs := primitive_unique fi gi hd
  have hp : prim f =ᵐ[volume.restrict (Icc (0:ℝ) 1)] prim g := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hs ⊢
    filter_upwards [hs,ae_restrict_mem measurableSet_Ioo] with x he hx
    exact (div_left_inj₀ (wt_pos hk hx).ne').mp he
  have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hp (prim_cont f) (prim_cont g)
  have hm := primitive_unique (rep_int f) (rep_int g) he
  apply Lp.ext
  filter_upwards [(ae_restrict_iff_subtype measurableSet_Icc).mp hm] with x hx
  simpa only [rep_subtype] using hx

end TraceAudit
