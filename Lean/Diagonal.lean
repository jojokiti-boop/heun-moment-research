module
public import Normal
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TraceAudit
open Set Filter MeasureTheory Topology intervalIntegral Polynomial

/-! Exact real interval integrals for the kernel in the affine coordinate.
All differentiations use ordinary real derivatives. The second slot of
the product kernel is specialized only after differentiation. -/

def den (v t : ℝ) : ℝ := 1 + (v - 1) * t
def h0 (t v : ℝ) : ℝ := (den v t)⁻¹
def dk (i : ℕ) (v t : ℝ) : ℝ :=
  (-1 : ℝ)^i * i.factorial * t^i / (den v t)^(i+1)

lemma den_pos {v t : ℝ} (hv : 0 < v) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < den v t := by
  unfold den
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; simp
  nlinarith [mul_pos hv h, ht.2]

lemma dk_deriv (i : ℕ) {v t : ℝ} (hv : 0 < v) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x => dk i x t) (dk (i+1) v t) v := by
  have hd : HasDerivAt (fun x => den x t) t v := by
    simpa [den] using ((((hasDerivAt_id' v).sub_const 1).mul_const t).const_add 1)
  have hn := (den_pos hv ht).ne'
  have h := (hasDerivAt_const v ((-1 : ℝ)^i * i.factorial * t^i)).div
    (hd.pow (i+1)) (pow_ne_zero _ hn)
  convert h using 1
  · rfl
  simp only [Pi.pow_apply, dk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

lemma iterated_dk (i : ℕ) {v t : ℝ} (hv : 0 < v) (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv^[i]) (h0 t) v = dk i v t := by
  induction i generalizing v with
  | zero => simp [dk, h0]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply HasDerivAt.deriv
    apply (dk_deriv i hv ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact ih hx

def kernProd (i : ℕ) (w v t : ℝ) : ℝ := dk i v t * h0 t w

lemma kernProd_cts (i : ℕ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    ContinuousOn (kernProd i w v) (Icc 0 1) := by
  unfold kernProd dk h0
  apply ContinuousOn.mul
  · apply ContinuousOn.div
    · fun_prop
    · unfold den; fun_prop
    · intro t ht
      exact pow_ne_zero _ (den_pos hv ht).ne'
  · apply ContinuousOn.inv₀
    · unfold den; fun_prop
    · intro t ht
      exact (den_pos hw ht).ne'

lemma kernProd_int (i : ℕ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    IntervalIntegrable (kernProd i w v) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact kernProd_cts i hv hw

lemma den_t_deriv (v t : ℝ) : HasDerivAt (den v) (v-1) t := by
  unfold den
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (v-1)).const_add 1)

def dfactor (i : ℕ) : ℝ := (-1 : ℝ)^i * i.factorial / ((i : ℝ) + 1)

/-- The substitution t / den(v,t) is implemented as a derivative of an
explicit primitive. It also treats i = 0 without a limit argument. -/
theorem kernProd_diag (i : ℕ) {v : ℝ} (hv : 0 < v) :
    (∫ t in (0 : ℝ)..1, kernProd i v v t) = dfactor i / v^(i+1) := by
  let G := fun t => dfactor i * (t / den v t)^(i+1)
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G (kernProd i v v t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hn := (den_pos hv ht).ne'
    have ha : HasDerivAt (fun s => s / den v s) (1 / (den v t)^2) t := by
      convert (hasDerivAt_id' t).div (den_t_deriv v t) hn using 1
      unfold den
      ring
    convert (ha.pow (i+1)).const_mul (dfactor i) using 1
    simp only [kernProd, dk, h0, dfactor, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      div_pow, pow_succ]
    have hc : (i : ℝ) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'
    field_simp

  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (kernProd_int i hv hv)]
  simp [G, den, div_eq_mul_inv]

/-- The kernel of the square, evaluated in affine coordinates in the
outer slots. The integration measure remains the original dt. -/
def sqKernel (w v : ℝ) := ∫ t in (0 : ℝ)..1, h0 t v * h0 t w

theorem sqKernel_off {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) :
    sqKernel w v = (Real.log v - Real.log w) / (v-w) := by
  let G := fun t => (Real.log (den v t) - Real.log (den w t)) / (v-w)
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt G (kernProd 0 w v t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hn := (den_pos hv ht).ne'
    have hm := (den_pos hw ht).ne'
    have hvw := sub_ne_zero.mpr hne
    convert (((den_t_deriv v t).log hn).sub ((den_t_deriv w t).log hm)).div_const (v-w) using 1
    simp only [kernProd, dk, h0, pow_zero, zero_add, Nat.factorial_zero, Nat.cast_one, pow_one]
    field_simp
    unfold den
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt h (kernProd_int 0 hv hw)
  simpa [sqKernel, kernProd, dk, h0, G, den] using hi

lemma kernProd_exchange (i : ℕ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, kernProd i w x t)
      (∫ t in (0 : ℝ)..1, kernProd (i+1) w v t) v := by
  let s := Icc (v/2) (v+1)
  have hs : s ∈ 𝓝 v := Icc_mem_nhds (by linarith) (by linarith)
  have hp : ∀ x ∈ s, 0 < x := fun _ hx => lt_of_lt_of_le (half_pos hv) hx.1
  have hc : ContinuousOn (fun z : ℝ × ℝ => kernProd (i+1) w z.1 z.2)
      (s ×ˢ Icc 0 1) := by
    unfold kernProd dk h0
    apply ContinuousOn.mul
    · apply ContinuousOn.div
      · fun_prop
      · unfold den; fun_prop
      · intro z hz
        exact pow_ne_zero _ (den_pos (hp z.1 hz.1) hz.2).ne'
    · apply ContinuousOn.inv₀
      · unfold den; fun_prop
      · intro z hz
        exact (den_pos hw hz.2).ne'
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have ht : ∀ j x, 0 < x → IntegrableOn (kernProd j w x) (Ioc 0 1) volume :=
    fun j x hx => (kernProd_int j hx hw).1
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernProd i w) (F' := kernProd (i+1) w) (bound := fun _ => C)
    hs ?_ (ht i v hv) (ht (i+1) v hv).aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [hs] with x hx
    exact (ht i x (hp x hx)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact fun x hx => hC (x,t) ⟨hx,Ioc_subset_Icc_self ht'⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact fun x hx => (dk_deriv i (hp x hx) (Ioc_subset_Icc_self ht')).mul_const (h0 t w)

theorem sqKernel_deriv (i : ℕ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    (deriv^[i]) (sqKernel w) v = ∫ t in (0 : ℝ)..1, kernProd i w v t := by
  induction i generalizing v with
  | zero => simp [sqKernel, kernProd, dk, h0]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply HasDerivAt.deriv
    apply (kernProd_exchange i hv hw).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact ih hx

theorem sqKernel_diag (i : ℕ) {v : ℝ} (hv : 0 < v) :
    (deriv^[i]) (sqKernel v) v = dfactor i / v^(i+1) := by
  rw [sqKernel_deriv i hv hv, kernProd_diag i hv]

variable (S : Finset (ℕ × ℕ)) (d : ℕ → ℕ → Polynomial ℚ)

/-- Realization of a finite normal-ordered differential expression. -/
def normalAct (k : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, aeval k (d p.1 p.2) * v^p.1 * ((deriv^[p.2]) f v)

def normalB (k : ℝ) : ℝ :=
  ∑ p ∈ S.filter (fun p => p.1 = p.2),
    aeval k (d p.1 p.2) * ((-1 : ℝ)^p.2 * p.2.factorial / ((p.2 : ℝ)+1))

def diagonalIntegral (k : ℝ) : ℝ :=
  k * ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    normalAct S d k (h0 t) (1+k*x) * h0 t (1+k*x)

theorem normalAct_sq (k : ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    (∫ t in (0 : ℝ)..1, normalAct S d k (h0 t) v * h0 t w) =
      normalAct S d k (sqKernel w) v := by
  let f := fun (p : ℕ × ℕ) t => aeval k (d p.1 p.2) * v^p.1 * kernProd p.2 w v t
  have hi : ∀ p ∈ S, IntervalIntegrable (f p) volume 0 1 :=
    fun p _ => (kernProd_int p.2 hv hw).const_mul _
  trans (∫ t in (0 : ℝ)..1, ∑ p ∈ S, f p t)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [normalAct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [iterated_dk _ hv ht, mul_assoc]
    rfl
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul, sqKernel_deriv p.2 hv hw]

def laurentTerm (k : ℝ) (p : ℕ × ℕ) (v : ℝ) : ℝ :=
  aeval k (d p.1 p.2) * dfactor p.2 * v^((p.1 : ℤ) - p.2 - 1)

theorem normalAct_diag (k : ℝ) {v : ℝ} (hv : 0 < v) :
    normalAct S d k (sqKernel v) v = ∑ p ∈ S, laurentTerm d k p v := by
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold laurentTerm
  rw [sqKernel_diag p.2 hv, zpow_sub₀ hv.ne', zpow_sub₀ hv.ne',
    zpow_natCast, zpow_natCast, zpow_one, pow_succ]
  field_simp

theorem diagonal_subst {k : ℝ} (hk : 0 < k) :
    diagonalIntegral S d k = ∫ v in (1 : ℝ)..1+k, normalAct S d k (sqKernel v) v := by
  let f := fun v => ∫ t in (0 : ℝ)..1, normalAct S d k (h0 t) v * h0 t v
  change k * (∫ x in (0 : ℝ)..1, f (1+k*x)) = _
  rw [intervalIntegral.integral_comp_add_mul f hk.ne' 1, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hk.ne', one_mul, mul_one, mul_zero, add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (le_add_of_nonneg_right hk.le)]
  intro v hv
  have hp : 0 < v := zero_lt_one.trans_le hv.1
  exact normalAct_sq S d k hp hp

lemma laurent_int {k : ℝ} (hk : 0 < k) (p : ℕ × ℕ) :
    IntervalIntegrable (laurentTerm d k p) volume 1 (1+k) := by
  exact ((differentiableOn_zpow _ _ (Or.inl
    (notMem_uIcc_of_lt zero_lt_one (add_pos zero_lt_one hk)))).continuousOn.intervalIntegrable).const_mul _

/-- Equation (2.3) for any supplied normal-ordered expression, from its
kernel double integral. In particular negative integer exponents survive. -/
theorem integral_formula {k : ℝ} (hk : 0 < k) :
    diagonalIntegral S d k = normalA S d k + normalB S d k * Real.log (1+k) := by
  rw [diagonal_subst S d hk]
  trans (∫ v in (1 : ℝ)..1+k, ∑ p ∈ S, laurentTerm d k p v)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (le_add_of_nonneg_right hk.le)]
    exact fun v hv => normalAct_diag S d k (zero_lt_one.trans_le hv.1)
  rw [intervalIntegral.integral_finsetSum (f := laurentTerm d k)
    (fun p _ => laurent_int d hk p)]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2), add_comm]
  congr 1
  · unfold normalA
    refine Finset.sum_congr rfl fun p hp => ?_
    have hn : (p.1 : ℤ) - p.2 - 1 ≠ -1 := by
      have he := (Finset.mem_filter.mp hp).2
      omega
    unfold laurentTerm dfactor
    rw [intervalIntegral.integral_const_mul, integral_zpow
      (Or.inr ⟨hn,notMem_uIcc_of_lt zero_lt_one (add_pos zero_lt_one hk)⟩)]
    simp
  · rw [normalB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have he := (Finset.mem_filter.mp hp).2
    unfold laurentTerm dfactor
    rw [intervalIntegral.integral_const_mul]
    simp only [he, sub_self, zero_sub, zpow_neg, zpow_one]
    rw [integral_inv_of_pos zero_lt_one (add_pos zero_lt_one hk), div_one]

end TraceAudit

