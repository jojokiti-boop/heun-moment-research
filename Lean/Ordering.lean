module
public import FormBounds
public import Mathlib.Order.OrderIsoNat

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem order_indices {ι : Type*} [Infinite ι] (z : ι → ℝ)
    (h : Function.Injective z) (hf : ∀ R, {i | z i ≤ R}.Finite) :
    ∃ σ : ℕ ≃ ι, StrictMono (fun n => z (σ n)) := by
  classical
  let r (i : ι) := {j | z j ≤ z i}.ncard
  have hr {i j : ι} (hij : z i < z j) : r i < r j := by
    apply Set.ncard_lt_ncard _ (hf (z j))
    exact ⟨fun _ hm => le_trans hm hij.le,fun h => hij.not_ge (h (show z j ≤ z j from le_rfl))⟩
  have hi : Function.Injective r := by
    intro i j he
    apply h
    rcases lt_trichotomy (z i) (z j) with h|h|h
    · exact False.elim ((hr h).ne he)
    · exact h
    · exact False.elim ((hr h).ne he.symm)
  let E := Equiv.ofInjective r hi
  let : Infinite (Set.range r) := Infinite.of_injective E E.injective
  let F := Nat.Subtype.orderIsoOfNat (Set.range r)
  let σ := F.toEquiv.trans E.symm
  have H (i : ℕ) : r (σ i) = (F i).val :=
    congrArg Subtype.val (E.apply_symm_apply (F i))
  refine ⟨σ,?_⟩
  intro i j hij
  have hx : r (σ i) < r (σ j) := by rw [H,H]; exact F.strictMono hij
  rcases lt_trichotomy (z (σ i)) (z (σ j)) with h'|h'|h'
  · exact h'
  · exact False.elim (hx.ne (congrArg r (h h')))
  · exact False.elim (hx.not_ge (hr h').le)

def legLevel (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)+1)

lemma legLevel_mono : StrictMono legLevel := by
  intro m n h
  have h' : (m:ℝ) < n := by exact_mod_cast h
  unfold legLevel
  nlinarith

/-- A monic polynomial solution is obtained by cancelling the single
lower coefficient of each monomial, working down in degree. -/
lemma leg_construct (N m : ℕ) (hm : m ≤ N) :
    ∃ u F : ℝ → ℝ, ContDiff ℝ 1 u ∧ u 0 ≠ 0 ∧
      (∀ x, F x = wt 0 x * deriv u x) ∧
      (∀ x, HasDerivAt F ((legLevel N - legLevel m)*x^m - legLevel N * u x) x) ∧
      ∀ f : Space, (∀ j < m, (∫ x : I, (x:ℝ)^j * f x) = 0) →
        (∫ x : I, u x * f x) = ∫ x : I, (x:ℝ)^m * f x := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1,fun _ => 0,contDiff_const,one_ne_zero,?_,?_,?_⟩
    · simp
    · intro x
      simpa [legLevel] using hasDerivAt_const x (0:ℝ)
    · simp
  | succ m ih =>
    obtain ⟨u,F,hu,h0,hF,hd,he⟩ := ih (by omega)
    let c := -((m:ℝ)+1)^2/(legLevel N - legLevel m)
    have hpos : 0 < legLevel N - legLevel m := sub_pos.mpr (legLevel_mono hm)
    have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) hpos.ne'
    have hmul : c * (legLevel N - legLevel m) = -((m:ℝ)+1)^2 := div_mul_cancel₀ _ hpos.ne'
    let G := fun x : ℝ => ((m:ℝ)+1)*(x^(m+1) - x^(m+2))
    refine ⟨fun x => x^(m+1) + c*u x,fun x => G x + c*F x,
      (contDiff_id.pow _).add (contDiff_const.mul hu),?_,?_,?_,?_⟩
    · simpa using mul_ne_zero hc h0
    · intro x
      have du := hu.differentiable_one x
      rw [deriv_fun_add (hasDerivAt_pow _ x).differentiableAt
        (du.const_mul c),deriv_const_mul c du,(hasDerivAt_pow _ x).deriv]
      simp only [hF,wt,G,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
    · intro x
      have hG := ((hasDerivAt_pow (m+1) x).sub (hasDerivAt_pow (m+2) x)).const_mul ((m:ℝ)+1)
      convert hG.add ((hd x).const_mul c) using 1
      simp only [Nat.add_sub_cancel,show m+2-1=m+1 by omega,legLevel,
        Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      unfold legLevel at hmul
      linear_combination -(x^m) * hmul
    · intro f hf
      have h1 : MemLp (fun x : I => (x:ℝ)^(m+1)) 2 volume :=
        ContinuousMap.memLp (p:=2) volume ℝ ⟨fun x : I => (x:ℝ)^(m+1),by fun_prop⟩
      have h2 : MemLp (fun x : I => u x) 2 volume :=
        ContinuousMap.memLp (p:=2) volume ℝ ⟨_,hu.continuous.comp continuous_subtypeVal⟩
      simp only [add_mul,mul_assoc]
      have hi1 : Integrable (fun x : I => (x:ℝ)^(m+1) * f x) volume :=
        h1.integrable_mul (Lp.memLp f)
      have hi2 : Integrable (fun x : I => c * (u x * f x)) volume :=
        (h2.integrable_mul (Lp.memLp f)).const_mul c
      rw [integral_add hi1 hi2,integral_const_mul,
        he f (fun j hj => hf j (by omega)),hf m (by omega),mul_zero,add_zero]


def legD (u : ℝ → ℝ) (x : I) := √(wt 0 x) * deriv u x

def LegPair (a d : Space) : Prop :=
  ∃ u : ℝ → ℝ, FormTest 0 a u ∧ ∀ᵐ x : I, d x = legD u x

lemma leg_pair {a : Space} {u : ℝ → ℝ} (hu : FormTest 0 a u) :
    ∃ d : Space, (∀ᵐ x : I, d x = legD u x) ∧
      ‖d‖^2 = ∫ x in (0:ℝ)..1, wt 0 x * (deriv u x)^2 := by
  have he (x : I) : legD u x ^ 2 = wt 0 x * (deriv u x)^2 := by
    rw [legD,mul_pow,Real.sq_sqrt (wt_compare zero_lt_one x.property).1]
  have hm : MemLp (legD u) 2 volume := by
    have hmeas : Measurable (legD u) :=
      (show Continuous (fun x : I => √(wt 0 x)) by unfold wt; fun_prop).measurable.mul
        ((measurable_deriv u).comp measurable_subtypeVal)
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
    simp only [he]
    have h := hu.2.2
    unfold IntegrableOn at h
    rw [← map_comap_subtypeVal measurableSet_Icc,
      (MeasurableEmbedding.subtypeVal measurableSet_Icc).integrable_map_iff] at h
    exact h
  refine ⟨_,hm.coeFn_toLp,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,interval_as_unit]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,←sq,he]

lemma leg_one (n : ℕ) : ∃ p d : Space, p ≠ 0 ∧ LegPair p d ∧
    (∀ a b, LegPair a b → ⟪d,b⟫ = legLevel n * ⟪p,a⟫) ∧
    ∀ f : Space, (∀ j < n, (∫ x : I, (x:ℝ)^j * f x) = 0) →
      ⟪p,f⟫ = ∫ x : I, (x:ℝ)^n * f x := by
  obtain ⟨u,F,hu,h0,hF,hd,he⟩ := leg_construct n n le_rfl
  let U : C(I,ℝ) := ⟨fun x => u x,hu.continuous.comp continuous_subtypeVal⟩
  let p := toH U
  have hp : ∀ᵐ x : I, p x = u x := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume U
  have hp0 : p ≠ 0 := by
    intro h
    have hzero : u =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun _ => 0) := by
      apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
      rw [h] at hp
      filter_upwards [hp,Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx hy using hx.symm.trans hy
    exact h0 (Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hzero
      hu.continuous.continuousOn continuousOn_const (by simp : (0:ℝ) ∈ Icc 0 1))
  have ht : FormTest 0 p u := by
    refine ⟨hp,interior_of_ac hu.contDiffOn.absolutelyContinuousOnInterval,?_⟩
    exact ((show Continuous (wt 0) by unfold wt; fun_prop).mul
      (hu.continuous_deriv (by norm_num) |>.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
  obtain ⟨d,hdu,_⟩ := leg_pair ht
  refine ⟨p,d,hp0,⟨u,ht,hdu⟩,?_,?_⟩
  · rintro a b ⟨v,hv,hb⟩
    let q := (-legLevel n) • p
    have hq : rep q =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun t => -legLevel n * u t) := by
      apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
      filter_upwards [hp,Lp.coeFn_smul (-legLevel n) p] with t h1 h2
      unfold q
      rw [rep_subtype,h2,Pi.smul_apply,smul_eq_mul,h1]
    have hprim (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : prim q x = F x := by
      have hsub : uIoc (0:ℝ) x ⊆ Icc 0 1 := by
        rw [uIoc_of_le hx.1]
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
      have hd' (t : ℝ) (_ : t ∈ uIcc (0:ℝ) x) : HasDerivAt F (-legLevel n * u t) t := by
        simpa using hd t
      rw [prim,intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset hsub hq),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
          ((hu.continuous.const_mul _).intervalIntegrable _ _),hF 0]
      simp [wt]
    have hz : prim q 1 = 0 := by rw [hprim 1 (by simp),hF]; simp [wt]
    have hi := form_ibp zero_lt_one hz ((form_test_iff_legendre zero_lt_one a v).mpr hv)
    rw [show q = (-legLevel n) • p from rfl,real_inner_smul_left,neg_mul,neg_neg] at hi
    rw [←hi,L2.inner_def,interval_as_unit]
    apply integral_congr_ae
    filter_upwards [hdu,hb] with x h1 h2
    rw [Real.inner_apply,h1,h2,legD,legD,hprim _ x.property,hF]
    have hs := Real.sq_sqrt (wt_compare zero_lt_one x.property).1
    linear_combination (deriv u x * deriv v x) * hs
  · intro f hf
    rw [← he f hf,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [Real.inner_apply,hx]


/-- A complete Legendre basis with a simultaneous family of weighted
derivative vectors. These derivatives are orthogonal with squared
norms n(n+1), including the zero derivative at index zero. -/
theorem leg_basis :
    ∃ e : HilbertBasis ℕ ℝ Space, ∃ D : ℕ → Space,
      (∀ i j, ⟪D i,D j⟫ = legLevel i * ⟪e i,e j⟫) ∧
      ∀ i a b, LegPair a b → ⟪D i,b⟫ = legLevel i * ⟪e i,a⟫ := by
  choose p d hn hp he hm using leg_one
  let t := fun i => ‖p i‖⁻¹
  let v := fun i => t i • p i
  let D := fun i => t i • d i
  have ht (i : ℕ) : t i ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hn i))
  have ho : Orthonormal ℝ v := by
    constructor
    · intro i
      simp only [v,t,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))]
    · intro i j hij
      have h := he i _ _ (hp j)
      rw [real_inner_comm (d j) (d i),he j _ _ (hp i),real_inner_comm (p i) (p j)] at h
      have hzero := (mul_eq_mul_right_iff.mp h).resolve_left
        (Ne.symm (legLevel_mono.injective.ne hij))
      simp only [v,real_inner_smul_left,real_inner_smul_right,hzero,mul_zero]
  have hspan : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    apply moments_injective
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h := (Submodule.mem_orthogonal _ _).mp hf (v n)
        (Submodule.subset_span (Set.mem_range_self n))
      unfold v at h
      rw [real_inner_smul_left,hm n f ih] at h
      exact (mul_eq_zero.mp h).resolve_left (ht n)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho hspan,D,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  constructor
  · intro i j
    simp only [D,v,real_inner_smul_left,real_inner_smul_right,he i _ _ (hp j)]
    ring
  · intro i a b hab
    simp only [D,v,real_inner_smul_left,he i a b hab]
    ring

/-- The spectral comparison on the orthogonal complement of the
first n Legendre vectors follows by testing finite projections. -/
lemma leg_gap (e : HilbertBasis ℕ ℝ Space) (D : ℕ → Space)
    (hD : ∀ i j, ⟪D i,D j⟫ = legLevel i * ⟪e i,e j⟫)
    {a b : Space} (he : ∀ i, ⟪D i,b⟫ = legLevel i * ⟪e i,a⟫)
    (n : ℕ) (h : ∀ i < n, ⟪e i,a⟫ = 0) :
    legLevel n * ‖a‖^2 ≤ ‖b‖^2 := by
  let c := fun i => ⟪e i,a⟫
  rw [← e.tsum_norm_inner_sq a,← tsum_mul_left]
  apply ((e.summable_norm_inner_sq a).mul_left (legLevel n)).tsum_le_of_sum_le
  intro s
  let u := ∑ i ∈ s, c i • D i
  have hu (i : ℕ) (hi : i ∈ s) : ⟪D i,u⟫ = legLevel i * c i := by
    unfold u
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [real_inner_smul_right,hD,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one]
      ring
    · intro j _ hji
      rw [real_inner_smul_right,hD,e.orthonormal.inner_eq_zero (Ne.symm hji)]
      ring
  have hu' : ⟪u,u⟫ = ⟪u,b⟫ := by
    change ⟪∑ i ∈ s, c i • D i,u⟫ = ⟪∑ i ∈ s, c i • D i,b⟫
    rw [sum_inner,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left,real_inner_smul_left,he,hu i hi]
  have hpos : 0 ≤ ⟪b-u,b-u⟫ := real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm u b,hu',
    real_inner_self_eq_norm_sq] at hpos
  have hub : ⟪u,b⟫ ≤ ‖b‖^2 := by linarith
  refine le_trans ?_ hub
  unfold u
  rw [sum_inner]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_left,he,Real.norm_eq_abs,sq_abs]
  unfold c
  rcases lt_or_ge i n with hi|hi
  · simp [h i hi]
  · nlinarith only [mul_le_mul_of_nonneg_right (legLevel_mono.monotone hi)
      (sq_nonneg ⟪e i,a⟫)]


/-- A combination of n+1 orthonormal vectors may be chosen nonzero
while its first n Legendre coefficients vanish. -/
lemma leg_kernel (e : HilbertBasis ℕ ℝ Space) (n : ℕ)
    (v : Fin (n+1) → Space) (hv : Orthonormal ℝ v) :
    ∃ c : Fin (n+1) → ℝ, (∑ i, c i • v i) ≠ 0 ∧
      ∀ j < n, ⟪e j,∑ i, c i • v i⟫ = 0 := by
  let M : Fin (n+1) → Fin n → ℝ := fun i j => ⟪e j.val,v i⟫
  have h : ¬ LinearIndependent ℝ M := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hh
    omega
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,i,hi⟩ := h
  refine ⟨c,fun hzero => hi ((Fintype.linearIndependent_iff.mp
    hv.linearIndependent) c hzero i),?_⟩
  intro j hj
  have hcoord := congrFun hc ⟨j,hj⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,M,Pi.zero_apply,
    inner_sum,real_inner_smul_right] using hcoord

/-- Strictness comes from the positive potential on every nonzero
input. No uniform positive lower bound on that potential is needed. -/
lemma leg_strict_comparison {k : ℝ} (hk : 0 < k) {a g : Space}
    (h : (a,g) ∈ (heun hk).graph) (ha : a ≠ 0) :
    ∃ b : Space, LegPair a b ∧ ‖b‖^2 < ⟪g,a⟫ := by
  obtain ⟨u,hu,he⟩ := (heun_form_iff hk _ _).mp h
  have hu0 := (form_test_iff_legendre hk a u).mp hu
  obtain ⟨b,hb,hbn⟩ := leg_pair hu0
  refine ⟨b,⟨u,hu0,hb⟩,?_⟩
  rw [hbn,he a u hu]
  refine lt_of_le_of_lt ?_ (lt_add_of_pos_left _ (potential_pos hk ha))
  have hcmp := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu0.2.2)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu.2.2)
    (fun x hx => mul_le_mul_of_nonneg_right (wt_compare hk hx).2.1 (sq_nonneg _))
  simpa only [sq,mul_assoc] using hcmp

/-- Min-max on a finite orthonormal family of Heun eigenvectors.
Only an upper bound on the n+1 eigenvalues is assumed. -/
theorem heun_minmax {k : ℝ} (hk : 0 < k) (n : ℕ) (v : Fin (n+1) → Space)
    (hv : Orthonormal ℝ v) (z : Fin (n+1) → ℝ) (R : ℝ)
    (he : ∀ i, (v i,z i • v i) ∈ (heun hk).graph) (hz : ∀ i, z i ≤ R) :
    (n:ℝ)*((n:ℝ)+1) < R := by
  obtain ⟨e,D,hD,hpair⟩ := leg_basis
  obtain ⟨c,hc,hzero⟩ := leg_kernel e n v hv
  let a := ∑ i, c i • v i
  let g := ∑ i, c i • (z i • v i)
  have hgraph : (a,g) ∈ (heun hk).graph := by
    have hs := (heun hk).graph.sum_mem (t:=Finset.univ)
      (f:=fun i => c i • (v i,z i • v i))
      (fun i _ => (heun hk).graph.smul_mem (c i) (he i))
    have hp : (∑ i, c i • (v i,z i • v i)) = (a,g) := by
      apply Prod.ext <;> simp [a,g,Prod.fst_sum,Prod.snd_sum]
    rw [hp] at hs
    exact hs
  have htop : ⟪g,a⟫ ≤ R * ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i, c i • (z i • v i),a⟫ ≤ R * ⟪∑ i, c i • v i,a⟫
    rw [sum_inner,sum_inner,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      show ⟪v i,a⟫ = c i from hv.inner_right_fintype c i]
    nlinarith only [mul_le_mul_of_nonneg_right (hz i) (sq_nonneg (c i))]
  obtain ⟨b,hb,hbound⟩ := leg_strict_comparison hk hgraph hc
  have hgap := leg_gap e D hD (a:=a) (b:=b) (fun i => hpair i a b hb) n hzero
  exact lt_of_mul_lt_mul_right ((hgap.trans_lt hbound).trans_le htop)
    (sq_nonneg _)

/-- The joint spectral basis can be enumerated without repetitions
in increasing order of the differential eigenvalue. -/
theorem heun_ordered_basis {k : ℝ} (hk : 0 < k) :
    ∃ e : HilbertBasis ℕ ℝ Space, ∃ a z : ℕ → ℝ, StrictMono z ∧
      ∀ n, 0 < z n ∧ (n:ℝ)*((n:ℝ)+1) < z n ∧ a n ≠ 0 ∧
        kernelOp 0 hk (e n) = a n • e n ∧ (e n,z n • e n) ∈ (heun hk).graph := by
  obtain ⟨w,e,a,z,h⟩ := heun_basis hk
  have hw : Infinite w := by
    constructor
    intro hf
    let : Fintype w := Fintype.ofFinite _
    let : Module.Finite ℝ Space := Module.Finite.of_basis e.toOrthonormalBasis.toBasis
    obtain ⟨E,_⟩ := leg_basis
    let : Finite ℕ := E.orthonormal.linearIndependent.finite
    exact _root_.not_finite ℕ
  have hh := fun i => (h i).2.2
  obtain ⟨σ,hσ⟩ := order_indices z (heun_injective hk e.orthonormal hh)
    (heun_eigen_finite hk e.orthonormal hh)
  refine ⟨e.reindex σ.symm,a ∘ σ,z ∘ σ,hσ,?_⟩
  intro n
  simp only [HilbertBasis.reindex_apply,Equiv.symm_symm,Function.comp_apply]
  refine ⟨heun_eigen_pos hk (hh _) (e.orthonormal.ne_zero _),?_,h _⟩
  let τ := fun i : Fin (n+1) => σ i.val
  have ht : Function.Injective τ := σ.injective.comp Fin.val_injective
  exact heun_minmax hk n (e ∘ τ) (e.orthonormal.comp τ ht) (z ∘ τ) _
    (fun i => hh (τ i)) (fun i => hσ.monotone (Nat.le_of_lt_succ i.isLt))


/-- An eigenbasis lists all graph eigenvalues, including eigenvalues
of vectors not chosen in constructing the basis. -/
theorem heun_eigen_iff {k : ℝ} (hk : 0 < k) {ι : Type*}
    (e : HilbertBasis ι ℝ Space) (z : ι → ℝ)
    (he : ∀ i, (e i,z i • e i) ∈ (heun hk).graph) (r : ℝ) :
    (∃ f : Space, f ≠ 0 ∧ (f,r • f) ∈ (heun hk).graph) ↔ r ∈ Set.range z := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨i,hi⟩ : ∃ i, ⟪e i,f⟫ ≠ 0 := by
      by_contra! hh
      have hnorm := e.tsum_norm_inner_sq f
      simp [hh] at hnorm
      exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm.symm))
    have hcoef := (diag_graph hk e z he f _).mp h i
    rw [real_inner_smul_right] at hcoef
    exact ⟨i,mul_right_cancel₀ hi hcoef.symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨e i,e.orthonormal.ne_zero i,he i⟩

/-- All real graph eigenvalues in increasing order, with the
paper's lower bound and exact coverage. -/
theorem heun_ordered_spectrum {k : ℝ} (hk : 0 < k) :
    ∃ z : ℕ → ℝ, StrictMono z ∧ (∀ n, 0 < z n ∧ (n:ℝ)*((n:ℝ)+1) ≤ z n) ∧
      ∀ r : ℝ, (∃ f : Space, f ≠ 0 ∧ (f,r • f) ∈ (heun hk).graph) ↔ r ∈ Set.range z := by
  obtain ⟨e,a,z,hz,h⟩ := heun_ordered_basis hk
  exact ⟨z,hz,fun n => ⟨(h n).1,(h n).2.1.le⟩,
    heun_eigen_iff hk e z (fun i => (h i).2.2.2.2)⟩

end TraceAudit

