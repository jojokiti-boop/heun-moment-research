module
public import FullGraph

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000

/-- The canonical source of an eigenfunction is represented by (kx-z)u. -/
lemma eigen_source {k z : ℝ} {f : Space} {u : ℝ → ℝ} (hf : ∀ᵐ x : I, f x = u x) :
    rep (potentialOp k f - z • f) =ᵐ[volume.restrict (Icc (0:ℝ) 1)]
      (fun x => (k*x-z)*u x) := by
  apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
  filter_upwards [hf,Lp.coeFn_sub (potentialOp k f) (z • f),
    potentialOp_ae k f,Lp.coeFn_smul z f] with x hx ha hb hc
  rw [rep_subtype,ha,Pi.sub_apply,hb,hc,Pi.smul_apply,smul_eq_mul,hx,sub_mul]

/-- Integrating the source contributes a factor x. This cancels the
singularity of 1/P at the left endpoint without a derivative bound there. -/
lemma eigen_slope_bound {k z b M C : ℝ} {q : Space} {u : ℝ → ℝ}
    (hk : 0 < k) (hb : b < 1) (hM : 0 ≤ M) (hC : C = (k+|z|)/(1-b))
    (hq : rep q =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun x => (k*x-z)*u x))
    (hu : ∀ x ∈ Icc (0:ℝ) b, |u x| ≤ M * Real.exp (C*x))
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) b) :
    ‖slopeF k q x‖ ≤ M * (Real.exp (C*x) * C) := by
  have hx0 := hx.1
  have hx1 := hx.2.trans_lt hb
  have hC0 : 0 ≤ C := hC.symm ▸ div_nonneg (by positivity) (sub_pos.mpr hb).le
  have hsub : uIoc (0:ℝ) x ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le hx0.le]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx1.le)
  have hprim : |prim q x| ≤ ((k+|z|)*(M*Real.exp (C*x)))*x := by
    unfold prim
    rw [intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset hsub hq),← Real.norm_eq_abs]
    have h : ∀ y ∈ uIoc (0:ℝ) x, ‖(k*y-z)*u y‖ ≤ (k+|z|)*(M*Real.exp (C*x)) := by
      intro y hy
      rw [uIoc_of_le hx0.le] at hy
      have hky : |k*y-z| ≤ k+|z| := by
        refine (abs_sub _ _).trans (add_le_add_left ?_ _)
        rw [abs_of_pos (mul_pos hk hy.1)]
        exact mul_le_of_le_one_right hk.le (hy.2.trans hx1.le)
      rw [Real.norm_eq_abs,abs_mul]
      refine mul_le_mul hky ?_ (abs_nonneg _) (by positivity)
      exact (hu y ⟨hy.1.le,hy.2.trans hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hy.2 hC0)) hM)
    simpa only [sub_zero, abs_of_pos hx0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => (k*y-z)*u y) h
  have hwt := wt_pos hk (x:=x) ⟨hx0,hx1⟩
  have hw : x * (1-b) ≤ wt k x := by
    unfold wt
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 1) hx0.le).trans
      (le_mul_of_one_le_right (mul_pos hx0 (sub_pos.mpr hx1)).le
        (le_add_of_nonneg_right (mul_pos hk hx0).le))
  rw [slopeF,Real.norm_eq_abs,abs_div,abs_of_pos hwt,div_le_iff₀ hwt]
  refine hprim.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity)))
  have hb0 := sub_pos.mpr hb
  rw [hC]
  field_simp
  exact le_of_eq (by ring)

/-- A weighted maximum on [0,b] controls a primitive by its own
exponential majorant, with a strictly smaller value unless it vanishes. -/
lemma eigen_zero_interior {k z : ℝ} {q : Space} {u : ℝ → ℝ}
    (hk : 0 < k) (hc : ContinuousOn u (Icc (0:ℝ) 1))
    (hq : rep q =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun x => (k*x-z)*u x))
    (hu : EqOn u (anti k q) (Icc (0:ℝ) 1)) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    u b = 0 := by
  let C := (k+|z|)/(1-b)
  have hb0 := hb.1.le
  have hsub : Icc (0:ℝ) b ⊆ Icc 0 1 := Icc_subset_Icc_right hb.2.le
  have H : ContinuousOn (fun x => |u x| / Real.exp (C*x)) (Icc (0:ℝ) b) :=
    (hc.mono hsub).abs.div (by fun_prop) (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb0) H
  let M := |u a| / Real.exp (C*a)
  have hM : 0 ≤ M := by unfold M; positivity
  have hmajor (x : ℝ) (hx : x ∈ Icc (0:ℝ) b) : |u x| ≤ M * Real.exp (C*x) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax hx)
  have hi : IntervalIntegrable (fun x => M * (Real.exp (C*x) * C)) volume 0 a :=
    (show Continuous (fun x : ℝ => M * (Real.exp (C*x) * C)) by fun_prop).intervalIntegrable _ _
  have hi' : (∫ x in (0:ℝ)..a, M * (Real.exp (C*x) * C)) = M * Real.exp (C*a) - M := by
    have hd (x : ℝ) (_ : x ∈ uIcc (0:ℝ) a) :
        HasDerivAt (fun t => M * Real.exp (C*t)) (M * (Real.exp (C*x) * C)) x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).const_mul C).exp.const_mul M)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hle : |u a| ≤ M * Real.exp (C*a) - M := by
    rw [hu (hsub ha),anti,← Real.norm_eq_abs,← hi']
    refine intervalIntegral.norm_integral_le_of_norm_le ha.1 ?_ hi
    filter_upwards with x hx
    exact eigen_slope_bound hk hb.2 hM rfl hq hmajor ⟨hx.1,hx.2.trans ha.2⟩
  have hm : M = 0 := by
    rw [show M * Real.exp (C*a) = |u a| from div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hle
    linarith
  have h := hmajor b (right_mem_Icc.mpr hb0)
  rw [hm,zero_mul] at h
  exact abs_nonpos_iff.mp h

/-- The graph determines the unique continuous representative, in
particular its left endpoint value. -/
lemma heun_rep_eq {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : (f,g) ∈ (heun hk).graph) {u : ℝ → ℝ}
    (hc : ContinuousOn u (Icc (0:ℝ) 1)) (hf : ∀ᵐ x : I, f x = u x) :
    EqOn u (fun x => u 0 + anti k (potentialOp k f - g) x) (Icc (0:ℝ) 1) := by
  obtain ⟨hz,c,hg⟩ := (heun_iff hk f g).mp h
  have he : EqOn u (fun x => c + anti k (potentialOp k f - g) x) (Icc (0:ℝ) 1) := by
    apply Measure.eqOn_Icc_of_ae_eq volume zero_ne_one _ hc
      ((anti_cont (flux_integrable hk _ hz)).const_add c)
    apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
    filter_upwards [hf,hg] with x hx hy using hx.symm.trans hy
  have hzero : u 0 = c := by
    simpa [anti] using he (left_mem_Icc.mpr zero_le_one)
  rw [hzero]
  exact he

/-- The zero left value forces a solution of the eigenvalue equation
in the actual graph to vanish. No endpoint differentiability is assumed. -/
theorem heun_eigen_zero {k z : ℝ} (hk : 0 < k) {f : Space}
    (h : (f,z • f) ∈ (heun hk).graph) {u : ℝ → ℝ}
    (hc : ContinuousOn u (Icc (0:ℝ) 1)) (hf : ∀ᵐ x : I, f x = u x)
    (h0 : u 0 = 0) : f = 0 := by
  have hu := heun_rep_eq hk h hc hf
  simp only [h0,zero_add] at hu
  have he : u =ᵐ[volume.restrict (Icc (0:ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    exact eigen_zero_interior hk hc (eigen_source hf) hu hb
  apply Lp.ext
  filter_upwards [hf,(ae_restrict_iff_subtype measurableSet_Icc).mp he,
    Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

lemma heun_cont_rep {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : (f,g) ∈ (heun hk).graph) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc (0:ℝ) 1) ∧ ∀ᵐ x : I, f x = u x := by
  obtain ⟨hz,c,hf⟩ := (heun_iff hk f g).mp h
  exact ⟨_,(anti_cont (flux_integrable hk _ hz)).const_add c,hf⟩

/-- Simplicity for every eigenvalue of the real zero-flux Heun operator.
The proportionality holds in L², for arbitrary members of its full graph. -/
theorem heun_simple {k z : ℝ} (hk : 0 < k) {f g : Space}
    (hf : (f,z • f) ∈ (heun hk).graph) (hg : (g,z • g) ∈ (heun hk).graph)
    (hf0 : f ≠ 0) : ∃ c : ℝ, g = c • f := by
  obtain ⟨u,hu,hfu⟩ := heun_cont_rep hk hf
  obtain ⟨v,hv,hgv⟩ := heun_cont_rep hk hg
  have h0 : u 0 ≠ 0 := fun h => hf0 (heun_eigen_zero hk hf hu hfu h)
  let c := v 0 / u 0
  have h : (g - c • f,z • (g - c • f)) ∈ (heun hk).graph := by
    rw [smul_sub,smul_comm z c f]
    exact (heun hk).graph.sub_mem hg ((heun hk).graph.smul_mem c hf)
  refine ⟨c, sub_eq_zero.mp (heun_eigen_zero hk h
    (u:=fun x => v x - c*u x) (hv.sub (hu.const_mul c)) ?_ ?_)⟩
  · filter_upwards [hfu,hgv,Lp.coeFn_sub g (c • f),Lp.coeFn_smul c f] with x hx hy ha hb
    rw [ha,Pi.sub_apply,hb,Pi.smul_apply,smul_eq_mul,hx,hy]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ h0).symm

/-- An orthonormal family of Heun eigenvectors has no repeated
eigenvalues. No completeness assumption is necessary. -/
theorem heun_injective {k : ℝ} (hk : 0 < k) {ι : Type*} {e : ι → Space} {z : ι → ℝ}
    (ho : Orthonormal ℝ e) (he : ∀ i, (e i,z i • e i) ∈ (heun hk).graph) :
    Function.Injective z := by
  intro i j hij
  by_contra hne
  have h := he j
  rw [← hij] at h
  obtain ⟨c,hc⟩ := heun_simple hk (he i) h (ho.ne_zero i)
  have horth := ho.inner_eq_zero hne
  rw [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,ho.norm_eq_one,
    one_pow,mul_one] at horth
  exact ho.ne_zero j (hc.trans (by rw [horth,zero_smul]))

end TraceAudit
