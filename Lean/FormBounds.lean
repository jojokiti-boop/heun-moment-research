module
public import Simple
public import DomainEquiv
public import Spectral3
public import DiagDomain

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000

/-- Test any vector in the graph against an arbitrary mean-zero source. -/
theorem heun_pairing {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : (f,g) ∈ (heun hk).graph) (t : Space) (ht : prim t 1 = 0) :
    ⟪t,f⟫ = -(∫ x in (0:ℝ)..1, prim t x * slopeF k (potentialOp k f - g) x) := by
  have hf := (heun_iff hk _ _).mp h
  obtain ⟨c,hc⟩ := lift_decompose hk hf
  conv_lhs => rhs; rw [hc]
  have ht' := ht
  rw [prim_eq,real_inner_comm] at ht'
  rw [inner_add_right,real_inner_smul_right,ht',mul_zero,zero_add]
  conv_rhs =>
    unfold prim
    rw [← flux_pairing (rep_int t) (flux_integrable hk _ hf.1) ht,interval_as_unit]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lifted_ae hk _ hf.1] with x hx
  simp [hx,anti,mul_comm]

/-- The kinetic term in primitive coordinates, including mixed terms. -/
def fluxEnergy (k : ℝ) (t q : Space) : ℝ :=
  ∫ x in (0:ℝ)..1, prim t x * slopeF k q x

lemma fluxEnergy_integrable {k : ℝ} (hk : 0 < k) (t : Space) {q : Space}
    (hq : prim q 1 = 0) :
    IntervalIntegrable (fun x => prim t x * slopeF k q x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    (IntegrableOn.continuousOn_mul (prim_cont t) (flux_integrable hk q hq) isCompact_Icc)

lemma fluxEnergy_nonneg {k : ℝ} (hk : 0 < k) (q : Space) : 0 ≤ fluxEnergy k q q := by
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
  have hw : 0 ≤ wt k x :=
    mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (pos_affine hk hx).le
  rw [slopeF,← mul_div_assoc]
  exact div_nonneg (mul_self_nonneg _) hw

/-- Exact bilinear energy identity on the full operator domain. -/
theorem heun_form {k : ℝ} (hk : 0 < k) {f g a b : Space}
    (h : (f,g) ∈ (heun hk).graph) (ha : (a,b) ∈ (heun hk).graph) :
    ⟪b,f⟫ = ⟪potentialOp k a,f⟫ +
      fluxEnergy k (potentialOp k a - b) (potentialOp k f - g) := by
  have he := heun_pairing hk h _ ((heun_iff hk _ _).mp ha).1
  rw [inner_sub_left] at he
  unfold fluxEnergy
  linarith

lemma potential_pos {k : ℝ} (hk : 0 < k) {f : Space} (hf : f ≠ 0) :
    0 < ⟪potentialOp k f,f⟫ := by
  let v := fun x : I => ⟪potentialOp k f x,f x⟫
  have he : ∀ᵐ x : I, v x = k * (x:ℝ) * (f x)^2 := by
    filter_upwards [potentialOp_ae k f] with x hx
    rw [show v x = potentialOp k f x * f x from Real.inner_apply _ _,hx]
    ring
  have hv : 0 ≤ᵐ[volume] v := by
    filter_upwards [he] with x hx
    rw [hx,Pi.zero_apply]
    exact mul_nonneg (mul_nonneg hk.le x.property.1) (sq_nonneg _)
  rw [L2.inner_def]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hv) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hv
    (L2.integrable_inner (𝕜:=ℝ) (potentialOp k f) f)).mp hz.symm
  have hi : ∀ᵐ x : I, (x:ℝ) ∈ Ioo (0:ℝ) 1 := by
    apply (ae_restrict_iff_subtype measurableSet_Icc).mp
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  apply hf
  apply Lp.ext
  filter_upwards [he,hzero,hi,Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx hy hmem hz'
  have hs : k * (x:ℝ) * (f x)^2 = 0 := hx.symm.trans hy
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left (mul_pos hk hmem.1).ne')).trans hz'.symm

theorem heun_pos {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : (f,g) ∈ (heun hk).graph) (hf : f ≠ 0) : 0 < ⟪g,f⟫ := by
  rw [heun_form hk h h]
  exact add_pos_of_pos_of_nonneg (potential_pos hk hf) (fluxEnergy_nonneg hk _)

theorem heun_eigen_pos {k z : ℝ} (hk : 0 < k) {f : Space}
    (hf : (f,z • f) ∈ (heun hk).graph) (hf0 : f ≠ 0) : 0 < z := by
  have h := heun_pos hk hf hf0
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)


/-- A continuous extension of Qv has zero trace at either endpoint.
Here |Q|² ≤ C times the distance to that endpoint. The estimate
integrates |v|² over a shrinking interval, without a trace for v. -/
lemma boundary_product {A Q v : ℝ → ℝ} {C a : ℝ} (ha : a = 0 ∨ a = 1)
    (hc : ContinuousOn A (Icc (0:ℝ) 1))
    (he : ∀ x ∈ Ioo (0:ℝ) 1, A x = Q x * v x)
    (hv : IntegrableOn (fun x => v x ^ 2) (Icc (0:ℝ) 1))
    (hC : 0 ≤ C) (hQ : ∀ x ∈ Ioo (0:ℝ) 1, (Q x)^2 ≤ C * |x-a|) :
    A a = 0 := by
  by_contra hn
  have ha' : a ∈ Icc (0:ℝ) 1 := by rcases ha with rfl|rfl <;> simp
  let c := (A a)^2/2
  have hc0 : 0 < c := half_pos (sq_pos_of_ne_zero hn)
  let U := fun x : ℝ => ∫ y in (0:ℝ)..x, v y ^ 2
  have hU : ContinuousOn U (Icc (0:ℝ) 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le zero_le_one]; exact hv)
  have hloc : ∀ᶠ x in 𝓝[Icc (0:ℝ) 1] a,
      c < (A x)^2 ∧ |C*U x - C*U a| < c/2 := by
    have hA : c < (A a)^2 := half_lt_self (sq_pos_of_ne_zero hn)
    have hB : |C*U a - C*U a| < c/2 := by simpa using half_pos hc0
    exact (((hc.pow 2) a ha').tendsto.eventually_const_lt hA).and
      (((((hU.const_mul C).sub continuousOn_const).abs) a ha').tendsto.eventually_lt_const hB)
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhdsWithin_iff.mp hloc
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ (show (0:ℝ)<1 by norm_num))
  have hr1 := (lt_min_iff.mp hr').2
  have hrδ := (lt_min_iff.mp hr').1
  obtain ⟨l,b,hl,hlb,hb,hd⟩ : ∃ l b : ℝ, 0 ≤ l ∧ l < b ∧ b ≤ 1 ∧
      ∀ x ∈ Icc l b, |x-a| ≤ b-l ∧ |x-a| < δ := by
    rcases ha with rfl|rfl
    · refine ⟨0,r,le_rfl,hr,hr1.le,?_⟩
      intro x hx
      rw [sub_zero,abs_of_nonneg hx.1,sub_zero]
      exact ⟨hx.2,hx.2.trans_lt hrδ⟩
    · refine ⟨1-r,1,by linarith,by linarith,le_rfl,?_⟩
      intro x hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      constructor <;> linarith [hx.1]
  have hnear (x : ℝ) (hx : x ∈ Icc l b) :
      c < (A x)^2 ∧ |C*U x - C*U a| < c/2 :=
    hgood ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact (hd x hx).2),
      Icc_subset_Icc hl hb hx⟩
  have hi (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable (fun x => v x ^ 2) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hv.mono_set (Icc_subset_Icc hs ht))
  have hv' : (∫ x in l..b, v x ^ 2) = U b - U l :=
    (intervalIntegral.integral_interval_sub_left (hi 0 b le_rfl (hl.trans hlb.le) hb)
      (hi 0 l le_rfl hl (hlb.le.trans hb))).symm
  have hle : (∫ _x in l..b, c) ≤ ∫ x in l..b, ((b-l)*C) * v x^2 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hlb.le intervalIntegrable_const
      ((hi l b hl hlb.le hb).const_mul _) ?_
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_lt hx.1,hx.2.trans_le hb⟩
    have hxm := Ioo_subset_Icc_self hx
    refine (hnear x hxm).1.le.trans ?_
    rw [he x hx',mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_comm (b-l)]
    exact (hQ x hx').trans (mul_le_mul_of_nonneg_left (hd x hxm).1 hC)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,hv',mul_assoc] at hle
  have hlim := le_of_mul_le_mul_left hle (sub_pos.mpr hlb)
  linarith [(abs_lt.mp (hnear b (right_mem_Icc.mpr hlb.le)).2).2,
    (abs_lt.mp (hnear l (left_mem_Icc.mpr hlb.le)).2).1]

/-- Square bound for a mean-zero source measured from either end. -/
lemma prim_end_sq (q : Space) (hq : prim q 1 = 0)
    {a : ℝ} (ha : a = 0 ∨ a = 1) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    (prim q x)^2 ≤ ‖(rep_mem q).toLp (rep q)‖^2 * |x-a| := by
  let C := ‖(rep_mem q).toLp (rep q)‖
  have h : |prim q x| ≤ √|x-a| * C := by
    rcases ha with rfl|rfl
    · rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      exact primitive_icc_bound (rep q) (rep_mem q) le_rfl hx.1.le hx.2.le
    · have hsum : prim q x + (∫ t in x..1, rep q t) = 0 := by
        rw [← hq,prim,prim]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le).mpr
            ((rep_int q).mono_set (Icc_subset_Icc_right hx.2.le)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le).mpr
            ((rep_int q).mono_set (Icc_subset_Icc_left hx.1.le)))
      rw [eq_neg_of_add_eq_zero_left hsum,abs_neg,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hx.2.le)]
      exact primitive_icc_bound (rep q) (rep_mem q) hx.1.le hx.2.le le_rfl
  have hh := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rw [mul_pow,Real.sq_sqrt (abs_nonneg _),mul_comm] at hh
  exact hh


/-- Form tests need only local absolute continuity, L² and finite
weighted energy. Integrability here is the square of the weighted
derivative norm. -/
def FormTest (k : ℝ) (a : Space) (v : ℝ → ℝ) : Prop :=
  (∀ᵐ x : I, a x = v x) ∧ InteriorAC v ∧
    IntegrableOn (fun x => wt k x * (deriv v x)^2) (Icc (0:ℝ) 1)

lemma form_mixed_integrable {k : ℝ} (hk : 0 < k) {q : Space} (hq : prim q 1 = 0)
    {a : Space} {v : ℝ → ℝ} (hv : FormTest k a v) :
    IntegrableOn (fun x => prim q x * deriv v x) (Icc (0:ℝ) 1) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (fluxEnergy_integrable hk q hq)
  apply Integrable.mono' (hi.add hv.2.2)
    (((prim_cont q).aestronglyMeasurable measurableSet_Icc).mul
      (measurable_deriv v).aestronglyMeasurable)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hp := wt_pos hk hx
  rw [Real.norm_eq_abs,Pi.mul_apply,Pi.add_apply,slopeF,← mul_div_assoc]
  apply abs_le.mpr
  constructor
  · rw [neg_le,← sub_le_iff_le_add,le_div_iff₀ hp]
    nlinarith [sq_nonneg (prim q x + wt k x * deriv v x),
      sq_nonneg (prim q x),sq_nonneg (wt k x * deriv v x)]
  · rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    nlinarith [sq_nonneg (prim q x - wt k x * deriv v x),
      sq_nonneg (prim q x),sq_nonneg (wt k x * deriv v x)]

lemma test_memLp {a : Space} {v : ℝ → ℝ} (hv : ∀ᵐ x : I, a x = v x) :
    MemLp v 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  apply (rep_mem a).ae_eq
  apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
  filter_upwards [hv] with x hx
  exact (rep_subtype a x).trans hx

/-- Integration by parts up to both singular endpoints, for arbitrary
form tests. The product extends continuously via its integrable derivative
and the endpoint estimate forces both traces to be zero. -/
theorem form_ibp {k : ℝ} (hk : 0 < k) {q : Space} (hq : prim q 1 = 0)
    {a : Space} {v : ℝ → ℝ} (hv : FormTest k a v) :
    (∫ x in (0:ℝ)..1, prim q x * deriv v x) = -⟪q,a⟫ := by
  let D := fun x => prim q x * deriv v x + rep q x * v x
  let U := fun x : ℝ => ∫ y in (0:ℝ)..x, D y
  have hi := form_mixed_integrable hk hq hv
  have hj : IntegrableOn (fun x => rep q x * v x) (Icc (0:ℝ) 1) :=
    (rep_mem q).integrable_mul (test_memLp hv.1)
  have hD : IntegrableOn D (Icc (0:ℝ) 1) := hi.add hj
  have hU : ContinuousOn U (Icc (0:ℝ) 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le zero_le_one]; exact hD)
  have hi' (w : ℝ → ℝ) (hw : IntegrableOn w (Icc (0:ℝ) 1))
      {l b : ℝ} (hl : 0 ≤ l) (hlb : l ≤ b) (hb : b ≤ 1) : IntervalIntegrable w volume l b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlb).mpr
      (hw.mono_set (Icc_subset_Icc hl hb))
  have hd (l b : ℝ) (hl : 0 < l) (hlb : l < b) (hb : b < 1) :
      U b - U l = prim q b * v b - prim q l * v l := by
    unfold U
    rw [intervalIntegral.integral_interval_sub_left
      (hi' _ hD le_rfl (hl.le.trans hlb.le) hb.le)
      (hi' _ hD le_rfl hl.le (hlb.le.trans hb.le))]
    unfold D
    rw [intervalIntegral.integral_add (hi' _ hi hl.le hlb.le hb.le)
      (hi' _ hj hl.le hlb.le hb.le)]
    have he := (interior_of_ac (prim_ac q) l b hl hlb hb).integral_mul_deriv_eq_deriv_mul
      (hv.2.1 l b hl hlb hb)
    rw [he,sub_add_eq_add_sub]
    have he' : (∫ x in l..b, rep q x * v x) = ∫ x in l..b, deriv (prim q) x * v x := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hsub : uIoc l b ⊆ Ioo (0:ℝ) 1 := by
        rw [uIoc_of_le hlb.le]
        exact fun _ hx => ⟨hl.trans hx.1,hx.2.trans_lt hb⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (deriv_primitive_ae (rep_int q))] with x hx
      exact congrArg (fun z => z * v x) hx.symm
    rw [he',add_sub_cancel_right]
  let c := prim q (1/2) * v (1/2) - U (1/2)
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : c + U x = prim q x * v x := by
    unfold c
    rcases lt_trichotomy x (1/2) with h|h|h
    · linarith only [hd x (1/2) hx.1 h (by norm_num)]
    · rw [h,sub_add_cancel]
    · linarith only [hd (1/2) x (by norm_num) h hx.2]
  have endval (y : ℝ) (hy : y = 0 ∨ y = 1) : c + U y = 0 :=
    boundary_product (a:=y) (A:=fun x => c + U x) hy (hU.const_add c) he (test_memLp hv.1).integrable_sq
      (sq_nonneg _) (prim_end_sq q hq hy)
  have h0 := endval 0 (Or.inl rfl)
  have h1 := endval 1 (Or.inr rfl)
  have hz : U 1 = 0 := by
    simp only [U,intervalIntegral.integral_same,add_zero] at h0
    linarith
  unfold U D at hz
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hj)] at hz
  have hinner : (∫ x in (0:ℝ)..1, rep q x * v x) = ⟪q,a⟫ := by
    rw [interval_as_unit,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.1] with x hx
    rw [rep_subtype,Real.inner_apply,hx]
  rw [hinner] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The full graph satisfies the weak form identity against every
form test, without any trace or boundedness assumption on the test. -/
theorem heun_form_test {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : (f,g) ∈ (heun hk).graph) {a : Space} {v : ℝ → ℝ} (hv : FormTest k a v) :
    ⟪g,a⟫ = ⟪potentialOp k f,a⟫ +
      ∫ x in (0:ℝ)..1, prim (potentialOp k f - g) x * deriv v x := by
  rw [form_ibp hk ((heun_iff hk _ _).mp h).1 hv,inner_sub_left]
  ring


/-- Graph representatives have finite weighted energy. -/
lemma heun_form_rep {k : ℝ} (hk : 0 < k) {f g : Space} (h : (f,g) ∈ (heun hk).graph) :
    ∃ u : ℝ → ℝ, FormTest k f u ∧
      ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1),
        prim (potentialOp k f - g) x = wt k x * deriv u x := by
  obtain ⟨hz,c,hf⟩ := (heun_iff hk _ _).mp h
  let q := potentialOp k f - g
  let u := fun x => c + anti k q x
  have hi := flux_integrable hk q hz
  have he : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1),
      deriv u x = slopeF k q x ∧ prim q x = wt k x * deriv u x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [deriv_primitive_ae hi,ae_restrict_mem measurableSet_Ioo] with x hx hmem
    unfold u
    rw [deriv_const_add,show deriv (anti k q) x = slopeF k q x from hx]
    exact ⟨rfl,(mul_div_cancel₀ _ (wt_pos hk hmem).ne').symm⟩
  refine ⟨u,⟨hf,?_,?_⟩,he.mono fun _ hx => hx.2⟩
  · have hconst : LipschitzWith 0 (fun _ : ℝ => c) := by intro x y; simp
    have hca : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 :=
      hconst.lipschitzOnWith.absolutelyContinuousOnInterval
    exact interior_of_ac (hca.add (anti_ac hi))
  · apply ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (fluxEnergy_integrable hk q hz)).congr_fun_ae
    filter_upwards [he] with x hx
    rw [hx.2,← hx.1,sq,mul_assoc]

/-- Characterization of the zero-flux operator as the operator
represented by the finite-energy form. In the reverse implication we
test against the original graph and use the proved adjoint criterion. -/
theorem heun_form_iff {k : ℝ} (hk : 0 < k) (f g : Space) :
    (f,g) ∈ (heun hk).graph ↔
    ∃ u : ℝ → ℝ, FormTest k f u ∧ ∀ (a : Space) (v : ℝ → ℝ), FormTest k a v →
      ⟪g,a⟫ = ⟪potentialOp k f,a⟫ +
        ∫ x in (0:ℝ)..1, wt k x * deriv u x * deriv v x := by
  constructor
  · intro h
    obtain ⟨u,hu,hflux⟩ := heun_form_rep hk h
    refine ⟨u,hu,fun a v hv => ?_⟩
    rw [heun_form_test hk h hv]
    congr 1
    rw [interval_as_unit,interval_as_unit]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff_subtype measurableSet_Icc).mp hflux] with x hx
    rw [hx]
  · rintro ⟨u,hu,h⟩
    rw [heun_iff hk,adjoint_criterion hk]
    intro a b hab
    have ha := (heun_iff hk a b).mpr hab
    obtain ⟨v,hv,hflux⟩ := heun_form_rep hk ha
    rw [heun_form_test hk ha hu,real_inner_comm g a,h a v hv,
      potential_symm,real_inner_comm (potentialOp k f) a]
    congr 1
    rw [interval_as_unit,interval_as_unit]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff_subtype measurableSet_Icc).mp hflux] with x hx
    rw [hx]
    ring

lemma wt_compare {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ wt 0 x ∧ wt 0 x ≤ wt k x ∧ wt k x ≤ (1+k)*wt 0 x := by
  have hx' := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  simp only [wt,zero_mul,add_zero,mul_one]
  refine ⟨hx',le_mul_of_one_le_right hx' (le_add_of_nonneg_right (mul_nonneg hk.le hx.1)),?_⟩
  rw [mul_comm (1+k)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_of_le_one_right hk.le hx.2) _) hx'

lemma form_energy_meas (k : ℝ) (v : ℝ → ℝ) :
    Measurable (fun x => wt k x * (deriv v x)^2) :=
  (show Continuous (wt k) by unfold wt; fun_prop).measurable.mul ((measurable_deriv v).pow_const 2)

/-- Exactly the same form tests as for the shifted Legendre weight. -/
theorem form_test_iff_legendre {k : ℝ} (hk : 0 < k) (a : Space) (v : ℝ → ℝ) :
    FormTest k a v ↔ FormTest 0 a v := by
  unfold FormTest
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · apply Integrable.mono' h (form_energy_meas 0 v).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    obtain ⟨h0,h1,_⟩ := wt_compare hk hx
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · apply Integrable.mono' (h.const_mul (1+k)) (form_energy_meas k v).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    obtain ⟨h0,h1,h2⟩ := wt_compare hk hx
    rw [Real.norm_of_nonneg (mul_nonneg (h0.trans h1) (sq_nonneg _)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- Rayleigh comparison on the actual operator graph. -/
theorem heun_legendre_bound {k : ℝ} (hk : 0 < k) {f g : Space}
    (h : (f,g) ∈ (heun hk).graph) :
    ∃ u : ℝ → ℝ, FormTest 0 f u ∧
      (∫ x in (0:ℝ)..1, x * (1-x) * (deriv u x)^2) ≤ ⟪g,f⟫ := by
  obtain ⟨u,hu,he⟩ := (heun_form_iff hk f g).mp h
  have hu0 := (form_test_iff_legendre hk f u).mp hu
  refine ⟨u,hu0,?_⟩
  rw [he f u hu]
  have hpot : 0 ≤ ⟪potentialOp k f,f⟫ := by
    by_cases hzero : f = 0
    · simp [hzero]
    exact (potential_pos hk hzero).le
  refine le_trans ?_ (le_add_of_nonneg_left hpot)
  have hcmp := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu0.2.2)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu.2.2)
    (fun x hx => mul_le_mul_of_nonneg_right (wt_compare hk hx).2.1 (sq_nonneg _))
  simpa only [wt,zero_mul,add_zero,mul_one,sq,mul_assoc] using hcmp


/-- Subtracting the mean lets us use the two-sided flux estimate. -/
def demean (f : Space) : Space := f - ⟪unity,f⟫ • unity

lemma demean_prim (f : Space) : prim (demean f) 1 = 0 := by
  rw [prim_eq,demean,inner_sub_right,real_inner_smul_right,unity_norm,mul_one,sub_self]

/-- Point evaluation of the centered primitive has squared norm x(1-x). -/
lemma centered_primitive_vector {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ b : Space, ‖b‖^2 = x*(1-x) ∧ ∀ f : Space, ⟪f,b⟫ = prim (demean f) x := by
  let S := Icc (0:ℝ) x
  let s := (fun t : I => (t:ℝ)) ⁻¹' S
  have hs : MeasurableSet s := measurable_subtypeVal measurableSet_Icc
  let w : Space := indicatorConstLp 2 hs (measure_ne_top volume s) (1:ℝ)
  have hw (f : Space) : ⟪w,f⟫ = prim f x := by
    unfold w
    rw [L2.inner_indicatorConstLp_one,← integral_indicator hs,prim,
      intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc]
    have hh : (∫ t in S, rep f t) = ∫ t in Icc (0:ℝ) 1, S.indicator (rep f) t := by
      rw [setIntegral_indicator (show MeasurableSet S from measurableSet_Icc),
        inter_eq_self_of_subset_right (show S ⊆ Icc (0:ℝ) 1 from Icc_subset_Icc_right hx.2)]
    rw [hh,← integral_subtype measurableSet_Icc]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp only [Set.indicator,s,mem_preimage,rep_subtype])
  have hw1 : ⟪w,unity⟫ = x := by
    rw [hw,prim]
    have h : rep unity =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun _ => 1) := by
      apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
      filter_upwards [unity_ae] with t ht using (rep_subtype unity t).trans ht
    have hsub : uIoc (0:ℝ) x ⊆ Icc 0 1 := by
      rw [uIoc_of_le hx.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub h)]
    simp
  have hww : ⟪w,w⟫ = x := by
    rw [← hw1,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    have h : (fun t : I => w t) =ᵐ[volume] s.indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [h,unity_ae] with t ht ht'
    rw [Real.inner_apply,Real.inner_apply,ht,ht']
    by_cases hm : t ∈ s <;> simp [hm]
  refine ⟨w-x • unity,?_,?_⟩
  · rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      hww,hw1,real_inner_comm w unity,hw1,unity_norm]
    ring
  · intro f
    rw [← hw,demean,inner_sub_right,inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,hw1,real_inner_comm w f,real_inner_comm unity f]
    ring

lemma centered_energy_sum {k : ℝ} (hk : 0 < k) {ι : Type*} {e : ι → Space}
    (ho : Orthonormal ℝ e) (s : Finset ι) :
    ∑ i ∈ s, fluxEnergy k (demean (e i)) (demean (e i)) ≤ 1 := by
  let d := fun i => demean (e i)
  let F := fun i x => prim (d i) x * slopeF k (d i) x
  have hi (i : ι) (_ : i ∈ s) : IntervalIntegrable (F i) volume 0 1 :=
    fluxEnergy_integrable hk _ (demean_prim _)
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ s, F i x) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s hi
  have hle : (∫ x in (0:ℝ)..1, ∑ i ∈ s, F i x) ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hsum intervalIntegrable_const
    intro x hx
    obtain ⟨b,hb,hb'⟩ := centered_primitive_vector (Ioo_subset_Icc_self hx)
    have hB := ho.sum_inner_products_le (s:=s) b
    simp only [hb',Real.norm_eq_abs,sq_abs,hb] at hB
    simp only [F,d,slopeF,← mul_div_assoc,← sq,← Finset.sum_div]
    rw [div_le_iff₀ (wt_pos hk hx),one_mul]
    exact hB.trans (by simpa [wt] using (wt_compare hk (Ioo_subset_Icc_self hx)).2.1)
  rw [intervalIntegral.integral_finsetSum hi] at hle
  simpa only [F,d,fluxEnergy,intervalIntegral.integral_const,sub_zero,one_smul] using hle


lemma flux_young {k : ℝ} (hk : 0 < k) (p q : Space)
    (hp : prim p 1 = 0) (hq : prim q 1 = 0) (t : ℝ) :
    (-2*t) * fluxEnergy k p q ≤ fluxEnergy k p p + t^2 * fluxEnergy k q q := by
  unfold fluxEnergy
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (fluxEnergy_integrable hk p hp)
      ((fluxEnergy_integrable hk q hq).const_mul _)]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((fluxEnergy_integrable hk p hq).const_mul _)
    ((fluxEnergy_integrable hk p hp).add ((fluxEnergy_integrable hk q hq).const_mul _))
  intro x hx
  simp only [slopeF,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (prim p x + t * prim q x)])
    (wt_pos hk hx).le

lemma resolvent_weight_bound {k z : ℝ} (hk : 0 < k) {f : Space}
    (hf : (f,z • f) ∈ (heun hk).graph) (hn : ‖f‖ = 1) :
    (1+z)⁻¹ ≤ ‖⟪f,unity⟫‖^2 + fluxEnergy k (demean f) (demean f) := by
  have hf0 : f ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hz := heun_eigen_pos hk hf hf0
  let p := demean f
  let q := potentialOp k f - z • f
  let t := (1+z)⁻¹
  let a := ⟪unity,f⟫
  have he : fluxEnergy k p q = -(1-a^2) := by
    have h : ⟪demean f,f⟫ = -fluxEnergy k p q := heun_pairing hk hf _ (demean_prim f)
    rw [demean,inner_sub_left,real_inner_self_eq_norm_sq,hn,real_inner_smul_left] at h
    unfold a
    linarith
  have hq : fluxEnergy k q q ≤ z := by
    have h := heun_form hk hf hf
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hn] at h
    unfold q
    linarith [potential_pos hk hf0]
  have hY := flux_young hk p q (demean_prim _) ((heun_iff hk _ _).mp hf).1 t
  rw [he] at hY
  have hB : a^2 ≤ 1 := by
    have ha := norm_inner_le_norm (𝕜:=ℝ) unity f
    rw [hn,mul_one,Real.norm_eq_abs] at ha
    rw [← unity_norm,real_inner_self_eq_norm_sq]
    exact sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have ht : (1+z) * t^2 = t := by
    rw [sq,← mul_assoc,show (1+z)*t = 1 from mul_inv_cancel₀ (by positivity),one_mul]
  have hm : 0 ≤ (1-t)^2*a^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_left hB (sq_nonneg t)
  rw [real_inner_comm unity f,Real.norm_eq_abs,sq_abs]
  change t ≤ a^2 + fluxEnergy k p p
  linarith only [hY,ht,hm,hs,mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

/-- Uniform bound on the reciprocal shifted eigenvalues, for an
arbitrary orthonormal family. Bessel's inequality applied at each
point controls the sum of the centered primitive energies by one. -/
theorem heun_resolvent_sum {k : ℝ} (hk : 0 < k) {ι : Type*} {e : ι → Space} {z : ι → ℝ}
    (ho : Orthonormal ℝ e) (he : ∀ i, (e i,z i • e i) ∈ (heun hk).graph) :
    Summable (fun i => (1+z i)⁻¹) ∧ (∑' i, (1+z i)⁻¹) ≤ 2 := by
  have hle (s : Finset ι) : ∑ i ∈ s, (1+z i)⁻¹ ≤ 2 := by
    refine (Finset.sum_le_sum (fun i (_ : i ∈ s) =>
      resolvent_weight_bound hk (he i) (ho.norm_eq_one i))).trans ?_
    rw [Finset.sum_add_distrib]
    have h := ho.sum_inner_products_le (s:=s) unity
    rw [← real_inner_self_eq_norm_sq,unity_norm] at h
    exact (add_le_add h (centered_energy_sum hk ho s)).trans (by norm_num)
  have hn : 0 ≤ (fun i => (1+z i)⁻¹) := by
    intro i
    have h := heun_eigen_pos hk (he i) (ho.ne_zero i)
    exact inv_nonneg.mpr (by positivity)
  have h := summable_of_sum_le hn hle
  exact ⟨h,h.tsum_le_of_sum_le hle⟩


/-- Each bounded eigenvalue interval contains only finitely many
members of an orthonormal family. -/
theorem heun_eigen_finite {k : ℝ} (hk : 0 < k) {ι : Type*} {e : ι → Space} {z : ι → ℝ}
    (ho : Orthonormal ℝ e) (he : ∀ i, (e i,z i • e i) ∈ (heun hk).graph) (R : ℝ) :
    {i | z i ≤ R}.Finite := by
  have h := (heun_resolvent_sum hk ho he).1.tendsto_cofinite_zero
  have hR : 0 < (1+|R|)⁻¹ := by positivity
  have ha : ∀ᶠ i in cofinite, R < z i := by
    filter_upwards [h.eventually_lt_const hR] with i hi
    have hz := heun_eigen_pos hk (he i) (ho.ne_zero i)
    by_contra! hi'
    apply (not_le_of_gt hi)
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
      (show 1+z i ≤ 1+|R| from add_le_add_right (hi'.trans (le_abs_self _)) _)
  simpa only [Filter.Eventually,mem_cofinite,Set.compl_ofPred,not_lt] using ha

open InnerProductSpace

/-- The inverse of 1 + H, with a norm-convergent sum of rank-one maps
of summable norms. The graph equality gives both inverse identities. -/
theorem heun_compact_resolvent {k : ℝ} (hk : 0 < k) :
    ∃ R : Space →L[ℝ] Space, IsCompactOperator R ∧
      ∀ f g : Space, R f = g ↔ (g,f-g) ∈ (heun hk).graph := by
  obtain ⟨w,e,a,z,he⟩ := heun_basis hk
  let t := fun i => (1+z i)⁻¹
  let T := fun i => rankOne ℝ (t i • e i) (e i)
  have hgraph := fun i => (he i).2.2
  have hz (i) := heun_eigen_pos hk (hgraph i) (e.orthonormal.ne_zero i)
  have hs : Summable T := by
    apply Summable.of_norm
    refine (heun_resolvent_sum hk e.orthonormal hgraph).1.congr fun i => ?_
    have ht : 0 ≤ t i := inv_nonneg.mpr (by linarith [hz i])
    rw [show T i = rankOne ℝ (t i • e i) (e i) from rfl,norm_rankOne,
      norm_smul,Real.norm_of_nonneg ht,e.orthonormal.norm_eq_one,mul_one,mul_one]
  let R := ∑' i, T i
  refine ⟨R,?_,?_⟩
  · apply isCompactOperator_of_tendsto hs.hasSum
    filter_upwards with s
    change (∑ i ∈ s, T i) ∈ compactOperator (RingHom.id ℝ) Space Space
    apply Submodule.sum_mem
    intro i _
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (e i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (t i • e i))
  · intro f g
    have hcoef (i : w) : ⟪e i,R f⟫ = t i * ⟪e i,f⟫ := by
      have hsum := (hs.hasSum.mapL (ContinuousLinearMap.apply ℝ Space f)).mapL
        (innerSL ℝ (e i))
      change HasSum (fun j => ⟪e i,T j f⟫) ⟪e i,R f⟫ at hsum
      have heq : ⟪e i,R f⟫ = ⟪e i,T i f⟫ := by
        refine hsum.unique (hasSum_single i fun j hj => ?_)
        unfold T
        rw [rankOne_apply,real_inner_smul_right,real_inner_smul_right,
          e.orthonormal.inner_eq_zero (Ne.symm hj),mul_zero,mul_zero]
      rw [heq]
      unfold T
      rw [rankOne_apply,real_inner_smul_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one]
      ring
    rw [diag_graph hk e z hgraph]
    constructor
    · rintro rfl i
      rw [inner_sub_right,hcoef]
      have hpos : 0 < 1+z i := by linarith [hz i]
      unfold t
      field_simp
      ring
    · intro h
      apply e.repr.injective
      apply lp.ext
      funext i
      rw [e.repr_apply_apply,e.repr_apply_apply,hcoef]
      have hh := h i
      rw [inner_sub_right] at hh
      have hpos : 0 < 1+z i := by linarith [hz i]
      unfold t
      field_simp
      linarith

end TraceAudit

