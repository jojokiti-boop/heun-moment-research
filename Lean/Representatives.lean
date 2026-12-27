module
public import Kernels

@[expose] public section

/-! Smooth real representatives of the integral operators. All derivatives
are ordinary two-sided derivatives on the open chart 1 + k x > 0. -/

noncomputable section
namespace TraceAudit
open HeunBand MeasureTheory Set Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

def sectionJet (f : Space) (i : ℕ) (v : ℝ) :=
  ∫ t : I, dk i v t * f t

def repD (j : ℕ) (k : ℝ) (f : Space) (x : ℝ) :=
  orderedFun k j (sectionJet f 0) (1+k*x)

lemma section_L1 (f : Space) : Integrable (fun t : I => f t) :=
  (Lp.memLp f).integrable (by norm_num)

lemma section_int (f : Space) (i : ℕ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun t : I => dk i v t * f t) := by
  have hc : Continuous (fun t : I => dk i v t) := by
    unfold dk
    apply Continuous.div
    · fun_prop
    · unfold den
      fun_prop
    · intro t
      exact pow_ne_zero _ (den_pos hv t.property).ne'
  obtain ⟨c,hc'⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (section_L1 f).bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ fun t => hc' t (mem_univ _))

lemma sectionJet_diff (f : Space) (i : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (sectionJet f i) (sectionJet f (i+1) v) v := by
  let s := Icc (v/2) (v+1)
  have hs : s ∈ 𝓝 v := Icc_mem_nhds (by linarith) (by linarith)
  have hp : ∀ x ∈ s, 0 < x := fun _ hx => lt_of_lt_of_le (half_pos hv) hx.1
  have hc : ContinuousOn (fun z : ℝ × I => dk (i+1) z.1 z.2) (s ×ˢ univ) := by
    unfold dk
    apply ContinuousOn.div
    · fun_prop
    · unfold den
      fun_prop
    · intro z hz
      exact pow_ne_zero _ (den_pos (hp z.1 hz.1) z.2.property).ne'
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x (t : I) => dk i x t * f t) (F' := fun x (t : I) => dk (i+1) x t * f t)
    (bound := fun t => C * ‖f t‖)
    hs ?_ (section_int f i hv) (section_int f (i+1) hv).aestronglyMeasurable ?_
    ((section_L1 f).norm.const_mul C) ?_).2
  · filter_upwards [hs] with x hx
    exact (section_int f i (hp x hx)).aestronglyMeasurable
  · filter_upwards with t
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (x,t) ⟨hx,mem_univ _⟩) (norm_nonneg _)
  · filter_upwards with t
    exact fun x hx => (dk_deriv i (hp x hx) t.property).mul_const (f t)

lemma sectionJet_iter (f : Space) (i : ℕ) {v : ℝ} (hv : 0 < v) :
    (deriv^[i]) (sectionJet f 0) v = sectionJet f i v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply HasDerivAt.deriv
    apply (sectionJet_diff f i hv).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact ih hx

lemma sectionJet_smooth (f : Space) : SmoothPos (sectionJet f 0) := by
  intro i v hv
  apply HasDerivAt.differentiableAt (f' := sectionJet f (i+1) v)
  apply (sectionJet_diff f i hv).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact sectionJet_iter f i hx

lemma sectionJet_contDiffOn (f : Space) (i : ℕ) :
    ContDiffOn ℝ ∞ (sectionJet f i) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing i with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hx => (sectionJet_diff f i hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun _ hx => (sectionJet_diff f i hx).differentiableAt.differentiableWithinAt,
      by simp, (ih (i+1)).congr fun _ hx => (sectionJet_diff f i hx).deriv⟩


theorem repD_contDiffOn (j : ℕ) (k : ℝ) (f : Space) :
    ContDiffOn ℝ ∞ (repD j k f) {x : ℝ | 0 < 1+k*x} := by
  have hm : ContDiffOn ℝ ∞ (orderedFun k j (sectionJet f 0)) (Ioi 0) := by
    have he : orderedFun k j (sectionJet f 0) =
        fun v => normalAct (supportBox j) (normalCoeff j) k (sectionJet f 0) v :=
      funext fun v => ordered_normalAct _ _ _ _
    rw [he]
    unfold normalAct
    apply ContDiffOn.sum
    intro p _
    refine ContDiffOn.mul (by fun_prop) ?_
    exact (sectionJet_contDiffOn f p.2).congr fun _ hv => sectionJet_iter f p.2 hv
  exact hm.comp (f := fun x => 1+k*x) (by fun_prop) (fun _ hx => hx)

theorem repD_diff (j : ℕ) (k : ℝ) (f : Space) {x : ℝ} (hx : 0 < 1+k*x) :
    DifferentiableAt ℝ (repD j k f) x := by
  have hs : IsOpen {t : ℝ | 0 < 1+k*t} := isOpen_lt continuous_const (by fun_prop)
  exact ((repD_contDiffOn j k f).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

def repFlux (j : ℕ) (k : ℝ) (f : Space) (x : ℝ) :=
  x*(1-x)*(1+k*x)*deriv (repD j k f) x

theorem repFlux_contDiffOn (j : ℕ) (k : ℝ) (f : Space) :
    ContDiffOn ℝ ∞ (repFlux j k f) {x : ℝ | 0 < 1+k*x} := by
  have hs : IsOpen {t : ℝ | 0 < 1+k*t} := isOpen_lt continuous_const (by fun_prop)
  exact ContDiffOn.mul (by fun_prop)
    ((repD_contDiffOn j k f).deriv_of_isOpen hs (by simp))

theorem repD_flux_diff (j : ℕ) (k : ℝ) (f : Space) {x : ℝ} (hx : 0 < 1+k*x) :
    DifferentiableAt ℝ (repFlux j k f) x := by
  have hs : IsOpen {t : ℝ | 0 < 1+k*t} := isOpen_lt continuous_const (by fun_prop)
  exact ((repFlux_contDiffOn j k f).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

theorem repD_boundary (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) :
    Tendsto (repFlux j k f) (𝓝 0) (𝓝 0) ∧ Tendsto (repFlux j k f) (𝓝 1) (𝓝 0) := by
  have h₀ := (repD_flux_diff j k f (x := 0) (by simp)).continuousAt.tendsto
  have h₁ := (repD_flux_diff j k f (x := 1) (by positivity)).continuousAt.tendsto
  simpa [repFlux] using And.intro h₀ h₁

theorem repD_step (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) {x : ℝ} (hx : 0 < 1+k*x) :
    heunX k (repD j k f) x = repD (j+1) k f x := by
  rw [heun_affine hk (f := repD j k f) (g := orderedFun k j (sectionJet f 0)) (fun _ _ => rfl)
    (fun _ hv => (orderedFun_diff k j (sectionJet_smooth f) hv).differentiableAt)
    (fun _ hv => (flux_ordered_diff k j (sectionJet_smooth f) hv).differentiableAt) hx]
  rw [heunV, (flux_ordered_diff k j (sectionJet_smooth f) hx).deriv]
  unfold repD
  ring


/-- The analytic representative coincides with integration of the differentiated
kernel against an arbitrary real L² input, throughout the open affine chart. -/
theorem repD_integral (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) {x : ℝ}
    (hx : 0 < 1+k*x) :
    repD j k f x = ∫ t : I, ((heunX k)^[j]) (kernelX k t) x * f t := by
  let v := 1+k*x
  let a (p : ℕ × ℕ) := Polynomial.aeval k (normalCoeff j p.1 p.2) * v^p.1
  have h (t : I) : ((heunX k)^[j]) (kernelX k t) x * f t =
      ∑ p ∈ supportBox j, a p * (dk p.2 v t * f t) := by
    rw [heunX_ordered j hk t.property x hx, orderedFun]
    unfold atomV
    rw [ordered_normalAct, normalAct, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [iterated_dk _ hx t.property, mul_assoc _ _ (f t)]
  rw [repD, orderedFun]
  unfold atomV
  rw [ordered_normalAct, normalAct]
  simp_rw [h]
  rw [integral_finsetSum _ (fun p _ => (section_int f p.2 hx).const_mul (a p))]
  refine sum_congr rfl fun p _ => ?_
  rw [sectionJet_iter _ _ hx, integral_const_mul]
  rfl

theorem section_repD (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) (x : I) :
    ⟪sections j hk x, f⟫ = repD j k f x := by
  have hv : 0 < 1+k*(x:ℝ) := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hk.le x.property.1)
  let a : C(I,ℝ) := (⟨kernelD j k,continuous_kernelD j hk⟩ : C(I × I,ℝ)).curry x
  change ⟪toH a, f⟫ = _
  rw [L2.inner_def, repD_integral j hk f hv]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume a] with t ha
  rw [Real.inner_apply, toH, ha]
  rfl

theorem kernelOp_repD (j : ℕ) {k : ℝ} (hk : 0 < k) (f : Space) :
    ∀ᵐ x : I, kernelOp j hk f x = repD j k f x := by
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume
    (applySection (sections j hk) f)] with x hx
  exact hx.trans (section_repD j hk f x)

end TraceAudit
