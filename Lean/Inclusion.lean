module
public import BoundFlux

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology

/-- Integrate the equation for a regular representative from the
left endpoint. The right endpoint then expresses the second zero flux. -/
theorem regular_prim {k : ℝ} {f g : Space} {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun z => wt k z * deriv u z) x)
    (hc : ContinuousOn (deriv (fun z => wt k z * deriv u z)) (Icc (0:ℝ) 1))
    (hf : ∀ᵐ x : I, f x = u x) (hg : ∀ᵐ x : I, g x = heunX k u x)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    prim (potentialOp k f - g) x = wt k x * deriv u x := by
  let q (y : ℝ) := wt k y * deriv u y
  have he : rep (potentialOp k f - g) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] deriv q := by
    apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
    have h : ∀ᵐ y : I, rep (potentialOp k f - g) y = deriv q y := by
      filter_upwards [Lp.coeFn_sub (potentialOp k f) g,potentialOp_ae k f,hf,hg]
        with y h₁ h₂ h₃ h₄
      rw [rep_subtype,h₁,Pi.sub_apply,h₂,h₃,h₄,heunX]
      change k*(y:ℝ)*u y - (-deriv q y + k*(y:ℝ)*u y) = deriv q y
      ring
    exact h
  have hsub : uIcc (0:ℝ) x ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  calc
    prim (potentialOp k f - g) x = ∫ y in (0:ℝ)..x, deriv q y :=
      intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans hsub) he)
    _ = q x - q 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => (hu y (hsub hy)).hasDerivAt) ((hc.mono hsub).intervalIntegrable)
    _ = wt k x * deriv u x := by simp [q, wt]

/-- Every regular pair satisfies both integrated zero-flux equations. -/
theorem regular_inclusion {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : RegularGraph k f g) :
    FluxGraph k f g := by
  obtain ⟨u,hu,hc,hf,hg⟩ := h
  have hp := fun {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) =>
    regular_prim (fun y hy => (hu y hy).2) hc hf hg hx
  have hz : prim (potentialOp k f - g) 1 = 0 := by
    rw [hp (right_mem_Icc.mpr zero_le_one)]
    simp [wt]
  refine ⟨hz, u 0, ?_⟩
  filter_upwards [hf] with x hxf
  have hsub : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right x.property.2
  have hint : IntervalIntegrable (slopeF k (potentialOp k f - g)) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le x.property.1).mpr ((flux_integrable hk _ hz).mono_set hsub)
  have hderiv : ∀ y ∈ Ioo (0:ℝ) x,
      HasDerivAt u (slopeF k (potentialOp k f - g) y) y := by
    intro y hy
    have hyo : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le x.property.2⟩
    have hyc := Ioo_subset_Icc_self hyo
    rw [slopeF,hp hyc,mul_div_cancel_left₀ _ (wt_pos hk hyo).ne']
    exact (hu y hyc).1.hasDerivAt
  have hcont : ContinuousOn u (Icc (0:ℝ) x) :=
    fun y hy => (hu y (hsub hy)).1.continuousAt.continuousWithinAt
  rw [hxf,anti,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    x.property.1 hcont hderiv hint]
  ring

end TraceAudit
