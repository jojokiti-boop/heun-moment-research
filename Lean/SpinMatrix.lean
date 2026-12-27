module
public import Spin4

@[expose] public section
noncomputable section
namespace TraceAudit.SpinMatrix
open Polynomial Finset HeunBand
set_option maxHeartbeats 1600000

/-! Full tridiagonal spin matrices, including odd dimensions.
The two variables of a band polynomial are the starting index n (inner)
and the dimension N (outer). We continue the ordinary normalized trace. -/

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- Last-step coefficients indexed by the output exponent. -/
def rise (a N x : ℝ) := a * (x-N/2) * (x-N)
def stay (a b N x : ℝ) := (b-a) * (x*(x+1)-N*x+N/2*(N-1))
def fall (b N x : ℝ) := b * (x+1) * (x+1-N/2)

/-- The entry description of the full matrix G_N of the spin argument. -/
def G (a b : ℝ) (N : ℕ) : Mat N :=
  Matrix.of fun i n =>
    (if (n.val:ℤ) = (i.val:ℤ)-1 then rise a N i.val else 0) +
    (if (n.val:ℤ) = (i.val:ℤ) then stay a b N i.val else 0) -
    (if (n.val:ℤ) = (i.val:ℤ)+1 then fall b N i.val else 0)

/-- The three weights agree with the displayed spin anticommutator.
The column index is x and s denotes the spin. -/
theorem G_weights (a b N x : ℝ) :
    let s := (N-1)/2
    rise a N (x+1) = -a*(N-1-x)*((x+1-s)+(x-s))/2 ∧
    stay a b N x = (b-a)*((x-s)^2+s*(s+1)) ∧
    -fall b N (x-1) = -b*x*((x-1-s)+(x-s))/2 := by
  unfold rise stay fall
  dsimp only
  constructor
  · ring
  · constructor <;> ring

def band (a b : ℝ) : ℕ → ℤ → ℝ[X][X]
  | 0, d => if d=0 then 1 else 0
  | j+1, d =>
    let x : ℝ[X][X] := C (X + (d : ℝ[X]))
    let N : ℝ[X][X] := X
    let H := N * C (C ((1:ℝ)/2))
    C (C a) * (x-H) * (x-N) * band a b j (d-1) +
    (C (C b)-C (C a)) * (x*(x+1)-N*x+H*(N-1)) * band a b j d -
    C (C b) * (x+1) * (x+1-H) * band a b j (d+1)

theorem band_zero (a b : ℝ) (j : ℕ) (d : ℤ) :
    (band a b j d).eval 0 = twalk a b j d := by
  induction j generalizing d with
  | zero => simp only [band,twalk]; split <;> simp
  | succ j ih =>
    simp only [band,twalk,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_one,ih]
    ring

/-- Specialization of the band having a given integer output. -/
def entry (a b : ℝ) (N n j : ℕ) (m : ℤ) : ℝ :=
  ((band a b j (m-n)).eval (C (N:ℝ))).eval (n:ℝ)

theorem entry_succ (a b : ℝ) (N n j : ℕ) (m : ℤ) :
    entry a b N n (j+1) m =
      rise a N m * entry a b N n j (m-1) +
      stay a b N m * entry a b N n j m -
      fall b N m * entry a b N n j (m+1) := by
  simp only [entry,band,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_one,eval_intCast,
    show m-n-1=m-1-n by omega, show m-n+1=m+1-n by omega,rise,stay,fall]
  push_cast
  ring

/-- Zero extension of a finite matrix column to integer rows. -/
def col {N : ℕ} (B : Mat N) (n : Fin N) (m : ℤ) :=
  ∑ i : Fin N, if (i.val:ℤ) = m then B i n else 0

theorem col_in {N : ℕ} (B : Mat N) (n i : Fin N) :
    col B n i.val = B i n := by
  simp [col,Fin.ext_iff.symm]

theorem col_out {N : ℕ} (B : Mat N) (n : Fin N) (m : ℤ) (h : m < 0 ∨ (N:ℤ) ≤ m) :
    col B n m = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem col_step_in (a b : ℝ) {N : ℕ} (B : Mat N) (n i : Fin N) :
    col (G a b N * B) n i.val =
      rise a N i.val * col B n ((i.val:ℤ)-1) +
      stay a b N i.val * col B n i.val -
      fall b N i.val * col B n ((i.val:ℤ)+1) := by
  rw [col_in, Matrix.mul_apply]
  simp only [G,Matrix.of_apply,col,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  simp only [sub_mul,add_mul,ite_mul,mul_ite,zero_mul,mul_zero]

/-- No outgoing weight crosses the bottom or top edge of the block. -/
theorem col_step (a b : ℝ) {N : ℕ} (B : Mat N) (n : Fin N) (m : ℤ) :
    col (G a b N * B) n m =
      rise a N m * col B n (m-1) + stay a b N m * col B n m -
      fall b N m * col B n (m+1) := by
  by_cases h : m < 0 ∨ (N:ℤ) ≤ m
  · rw [col_out _ _ _ h,col_out B n m h,mul_zero,add_zero]
    have hu : rise a N m * col B n (m-1) = 0 := by
      by_cases he : m = N
      · subst m
        simp [rise]
      · rw [col_out _ _ _ (by omega),mul_zero]
    have hd : fall b N m * col B n (m+1) = 0 := by
      by_cases he : m = -1
      · subst m
        simp [fall]
      · rw [col_out _ _ _ (by omega),mul_zero]
    rw [hu,hd,sub_zero]
  · let i : Fin N := ⟨m.toNat, by omega⟩
    have hi : (i.val:ℤ) = m := by dsimp [i]; omega
    rw [← hi, Int.cast_natCast]
    exact col_step_in a b B n i

theorem entry_eq (a b : ℝ) (N : ℕ) (n : Fin N) (j : ℕ) (m : ℤ) :
    entry a b N n.val j m = col ((G a b N)^j) n m := by
  induction j generalizing m with
  | zero =>
    rw [pow_zero]
    by_cases h : m = n.val
    · subst m
      rw [col_in]
      simp [entry,band]
    · simp only [entry,band,ite_eq_right (sub_ne_zero.mpr h),eval_zero]
      symm
      apply sum_eq_zero
      intro i _
      by_cases hi : i = n
      · subst i
        simp [Ne.symm h]
      · simp [hi]
  | succ j ih =>
    rw [entry_succ,pow_succ',col_step,ih,ih,ih]

theorem trace_formula (a b : ℝ) (N j : ℕ) :
    Matrix.trace ((G a b N)^j) =
      ∑ i : Fin N, ((band a b j 0).eval (C (N:ℝ))).eval (i.val:ℝ) := by
  rw [Matrix.trace]
  apply sum_congr rfl
  intro i _
  have h := entry_eq a b N i j i.val
  rw [entry,sub_self,col_in] at h
  exact h.symm

/-- Faulhaber polynomial after removing the common factor N. -/
def powerAverage (p : ℕ) : ℝ[X] :=
  ∑ i ∈ range (p+1), C ((bernoulli i:ℝ) * ((p+1).choose i:ℝ) / ((p:ℝ)+1)) * X^(p-i)

theorem powerAverage_zero (p : ℕ) : (powerAverage p).eval 0 = (bernoulli p:ℝ) := by
  rw [powerAverage,eval_finsetSum,sum_eq_single p]
  · simp [Nat.choose_succ_self_right]
    field_simp
  · intro i hi hne
    rw [mem_range] at hi
    simp [zero_pow (show p-i ≠ 0 by omega)]
  · simp

theorem powerAverage_eq (p N : ℕ) :
    (N:ℝ) * (powerAverage p).eval (N:ℝ) = ∑ i : Fin N, (i.val:ℝ)^p := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (sum_range_pow N p)
  simp only [Rat.cast_sum,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_one] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^p), h,powerAverage,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [eval_mul,eval_C,eval_pow,eval_X,show p+1-i=p-i+1 by omega,pow_succ]
  ring

/-- Polynomial summation over the starting index. -/
theorem index_average (F : ℝ[X]) :
    ∃ p : ℝ[X], p.eval 0 = mean F ∧
      ∀ N : ℕ, (N:ℝ)*p.eval (N:ℝ) = ∑ i : Fin N, F.eval (i.val:ℝ) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨p,hp,h⟩ := hF
    obtain ⟨q,hq,g⟩ := hG
    refine ⟨p+q,by rw [eval_add,hp,hq,map_add],fun N => ?_⟩
    simp only [eval_add,mul_add,h,g,sum_add_distrib]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    refine ⟨C a * powerAverage n,?_,fun N => ?_⟩
    · rw [eval_mul,eval_C,powerAverage_zero,C_mul',map_smul,smul_eq_mul,mean_power]
    · simp only [eval_mul,eval_C,eval_pow,eval_X]
      rw [mul_left_comm, powerAverage_eq, mul_sum]

/-- Parameter-dependent polynomial summation. The continued value at
zero is the Bernoulli mean after setting the outer variable to zero. -/
theorem parameter_average (F : ℝ[X][X]) :
    ∃ p : ℝ[X], p.eval 0 = mean (F.eval 0) ∧
      ∀ N : ℕ, (N:ℝ)*p.eval (N:ℝ) =
        ∑ i : Fin N, (F.eval (C (N:ℝ))).eval (i.val:ℝ) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨p,hp,h⟩ := hF
    obtain ⟨q,hq,g⟩ := hG
    refine ⟨p+q,by rw [eval_add,hp,hq,eval_add,map_add],fun N => ?_⟩
    simp only [eval_add,mul_add,h,g,sum_add_distrib]
  | monomial n a =>
    obtain ⟨p,hp,h⟩ := index_average a
    rw [← C_mul_X_pow_eq_monomial]
    refine ⟨p * X^n,?_,fun N => ?_⟩
    · simp only [eval_mul,eval_C,eval_pow,eval_X,hp]
      cases n <;> simp
    · simp only [eval_mul,eval_C,eval_pow,eval_X]
      rw [← mul_assoc, h, sum_mul]

/-- Samples of the normalized full spin trace. No division at zero. -/
def Samples (a b : ℝ) (j : ℕ) (p : ℝ[X]) : Prop :=
  ∀ N : ℕ, 0 < N → p.eval (N:ℝ) = Matrix.trace ((G a b N)^j) / (N:ℝ)

theorem samples_unique {a b : ℝ} {j : ℕ} {p q : ℝ[X]}
    (hp : Samples a b j p) (hq : Samples a b j q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => ((n+1:ℕ):ℝ)) :=
    fun _ _ h => Nat.succ.inj (Nat.cast_injective h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  exact (hp _ (Nat.succ_pos n)).trans (hq _ (Nat.succ_pos n)).symm

/-- Existence, uniqueness and evaluation of the genuine finite spin
continuation. No path symmetry or gauge hypothesis is supplied. -/
theorem spin_interpolation (a b : ℝ) (j : ℕ) :
    (∃! p : ℝ[X], Samples a b j p) ∧
    ∀ p : ℝ[X], Samples a b j p → p.eval 0 = mean (twalk a b j 0) := by
  obtain ⟨p,hp,h⟩ := parameter_average (band a b j 0)
  rw [band_zero] at hp
  have hs : Samples a b j p := by
    intro N hN
    rw [trace_formula, ← h, mul_div_cancel_left₀ _ (by positivity)]
  exact ⟨⟨p, hs, fun _ hq => samples_unique hq hs⟩,fun q hq => by rw [samples_unique hq hs,hp]⟩

/-- The continued normalized trace of the full spin matrices at dimension
zero equals the logarithmic coefficient of the actual differential product. -/
theorem actual_spin {ι : Type*} (e : HilbertBasis ι ℝ Space) (j : ℕ)
    {k : ℝ} (hk : 0 < k) :
    (∃! p : ℝ[X], Samples k 1 j p) ∧
    ∀ p : ℝ[X], Samples k 1 j p → p.eval 0 = logCoeff j k ∧
      actualTrace e j hk = normalA (supportBox j) (normalCoeff j) k +
        p.eval 0 * Real.log (1+k) := by
  obtain ⟨he,h⟩ := spin_interpolation k 1 j
  refine ⟨he,fun p hp => ?_⟩
  rw [h p hp,bernoulli_radial j hk]
  obtain ⟨_,hb,ht⟩ := actual_trace_mixed e j hk
  rw [hb] at ht
  exact ⟨rfl,ht⟩

/-- Spin generators in the non-orthonormal monomial basis. -/
def spin (N : ℕ) : ℝ := ((N:ℝ)-1)/2

def Jz (N : ℕ) : Mat N := Matrix.diagonal fun i => (i.val:ℝ)-spin N

def Jplus (N : ℕ) : Mat N := Matrix.of fun i n =>
  if (n.val:ℤ)=(i.val:ℤ)-1 then (N:ℝ)-1-n.val else 0

def Jminus (N : ℕ) : Mat N := Matrix.of fun i n =>
  if (n.val:ℤ)=(i.val:ℤ)+1 then (n.val:ℝ) else 0

def spinOperator (a b : ℝ) (N : ℕ) : Mat N :=
  (b-a) • ((Jz N)^2 + (spin N * (spin N+1)) • (1 : Mat N)) -
  ((1:ℝ)/2) • (Jz N * (a • Jplus N + b • Jminus N) +
    (a • Jplus N + b • Jminus N) * Jz N)

/-- Identification with the anticommutator formula as an equality of
matrices, including both endpoint columns. -/
theorem G_spinOperator (a b : ℝ) (N : ℕ) :
    G a b N = spinOperator a b N := by
  ext i n
  simp only [G,spinOperator,pow_two,Jz,Jplus,Jminus,Matrix.of_apply,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply,
    spin,rise,stay,fall]
  by_cases hp : (n.val:ℤ)=(i.val:ℤ)-1
  · have hi : (i.val:ℝ) = n.val+1 := by exact_mod_cast (show i.val=n.val+1 by omega)
    have hne : i ≠ n := by intro h; subst i; omega
    simp only [ite_eq_left hp,ite_eq_right hne,
      ite_eq_right (show (n.val:ℤ) ≠ (i.val:ℤ) by omega),
      ite_eq_right (show (n.val:ℤ) ≠ (i.val:ℤ)+1 by omega)]
    rw [hi]
    ring
  · by_cases hm : (n.val:ℤ)=(i.val:ℤ)+1
    · have hn : (n.val:ℝ) = i.val+1 := by exact_mod_cast (show n.val=i.val+1 by omega)
      have hne : i ≠ n := by intro h; subst i; omega
      simp only [ite_eq_left hm,ite_eq_right hne,ite_eq_right hp,
        ite_eq_right (show (n.val:ℤ) ≠ (i.val:ℤ) by omega)]
      rw [hn]
      ring
    · by_cases h : i = n
      · subst i
        simp only [ite_eq_right hp,ite_eq_right hm,ite_true]
        ring
      · have hne : (n.val:ℤ) ≠ (i.val:ℤ) := by omega
        simp only [ite_eq_right hp,ite_eq_right hm,ite_eq_right h,ite_eq_right hne]
        ring

/-- The polynomial in spin for the unnormalized full trace. -/
def unnormalized (p : ℝ[X]) : ℝ[X] :=
  (C 2*X+1) * p.comp (C 2*X+1)

theorem unnormalized_eval {a b : ℝ} {j : ℕ} {p : ℝ[X]}
    (hp : Samples a b j p) (N : ℕ) (hN : 0 < N) :
    (unnormalized p).eval (spin N) = Matrix.trace ((spinOperator a b N)^j) := by
  simp only [unnormalized,eval_mul,eval_C,eval_add,eval_X,eval_one,eval_comp]
  rw [show 2*spin N+1=(N:ℝ) by unfold spin; ring, hp N hN,
    mul_div_cancel₀ _ (by positivity),G_spinOperator]

theorem half_derivative (p : ℝ[X]) :
    (derivative (unnormalized p)).eval (-1/2) / 2 = p.eval 0 := by
  rw [unnormalized,derivative_mul]
  simp only [map_add,derivative_C_mul_X,derivative_one,add_zero,eval_add,
    eval_mul,eval_C,eval_X,eval_one,eval_comp]
  rw [show (2:ℝ)*(-1/2)+1=0 by norm_num,zero_mul,add_zero]
  ring

theorem unnormalized_unique (a b : ℝ) (j : ℕ) :
    ∃! q : ℝ[X], ∀ N : ℕ, 0 < N →
      q.eval (spin N) = Matrix.trace ((spinOperator a b N)^j) := by
  obtain ⟨p,hp,_⟩ := (spin_interpolation a b j).1
  refine ⟨unnormalized p,unnormalized_eval hp,fun q hq => ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => spin (n+1)) := by
    intro m n h
    change ((↑(m+1:ℕ):ℝ)-1)/2 = ((↑(n+1:ℕ):ℝ)-1)/2 at h
    have he : (↑(m+1:ℕ):ℝ) = ↑(n+1:ℕ) := by linarith
    exact Nat.succ.inj (Nat.cast_injective he)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  exact (hq _ (Nat.succ_pos n)).trans (unnormalized_eval hp _ (Nat.succ_pos n)).symm

theorem twalk_scale (x b : ℝ) (j : ℕ) (d : ℤ) :
    twalk (b*x) b j d = C (b^j) * twalk x 1 j d := by
  induction j generalizing d with
  | zero => simp [twalk]
  | succ j ih =>
    simp only [twalk,ih,pow_succ b,map_mul,map_one]
    ring

/-- Homogeneous form of the continued value, for all positive parameters. -/
theorem spin_homogeneous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    mean (twalk a b j 0) =
      ∑ h ∈ range (j/2+1), (mixed j h : ℝ)*(a-b)^(j-2*h)*(a*b)^h := by
  have ht := twalk_scale (a/b) b j 0
  rw [mul_div_cancel₀ _ hb.ne'] at ht
  rw [ht,C_mul',map_smul,smul_eq_mul,bernoulli_radial j (div_pos ha hb),logCoeff,mul_sum]
  apply sum_congr rfl
  intro h hh
  rw [mem_range] at hh
  have hp : b^j = b^(j-2*h) * (b^2)^h := by
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [hp]
  calc
    _ = (mixed j h:ℝ) * (b * (a/b-1))^(j-2*h) * (b^2*(a/b))^h := by
      rw [mul_pow b (a/b-1), mul_pow (b^2)]
      ring
    _ = _ := by
      rw [show b*(a/b-1)=a-b by field_simp,show b^2*(a/b)=a*b by field_simp]

/-- Full spin theorem at the continuation point. The samples below are
powers of the anticommutator itself in every positive integer dimension. -/
theorem spin_main {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    ∃ p q : ℝ[X],
      (∀ N : ℕ, 0 < N →
        p.eval (N:ℝ) = Matrix.trace ((spinOperator a b N)^j) / (N:ℝ) ∧
        q.eval (spin N) = Matrix.trace ((spinOperator a b N)^j)) ∧
      (∀ t : ℝ[X], (∀ N : ℕ, 0 < N →
        t.eval (N:ℝ) = Matrix.trace ((spinOperator a b N)^j) / (N:ℝ)) → t = p) ∧
      (∀ t : ℝ[X], (∀ N : ℕ, 0 < N →
        t.eval (spin N) = Matrix.trace ((spinOperator a b N)^j)) → t = q) ∧
      (derivative q).eval (-1/2) / 2 = p.eval 0 ∧
      p.eval 0 = ∑ h ∈ range (j/2+1), (mixed j h : ℝ)*(a-b)^(j-2*h)*(a*b)^h := by
  obtain ⟨he,hv⟩ := spin_interpolation a b j
  obtain ⟨p,hp,_⟩ := he
  refine ⟨p,unnormalized p,fun N hN => ⟨?_,unnormalized_eval hp N hN⟩,
    fun t ht => samples_unique ?_ hp,
    fun t ht => (unnormalized_unique a b j).unique ht (unnormalized_eval hp),
    half_derivative p,(hv p hp).trans (spin_homogeneous ha hb j)⟩
  · rw [← G_spinOperator, hp N hN]
  · intro N hN
    rw [G_spinOperator, ht N hN]

/-- The full spin and finite quotient calculations give the same
continuation value at zero. This statement makes no identification of
their positive-dimensional matrices. -/
theorem spin_quotient_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {j : ℕ}
    {p : ℝ[X]} (hp : Samples a b j p) :
    p.eval 0 = (JetTrace.continuation (a-b) (a*b) j).eval 0 := by
  rw [(spin_interpolation a b j).2 p hp,spin_homogeneous ha hb,JetTrace.continuation_eval,
    radial_expansion]
  apply sum_congr rfl
  intro h _
  have he := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1 : ℚ) (P j h)
  rw [map_one,P_one] at he
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero, he]
  rfl

/-- Recovery of the trace via the derivative of the unnormalized full
spin trace. The spin variable runs over both integral and half-integral
samples and the interpolating polynomial is unique. -/
theorem actual_spin_derivative {ι : Type*} (e : HilbertBasis ι ℝ Space)
    (j : ℕ) {k : ℝ} (hk : 0 < k) :
    ∃ q : ℝ[X],
      (∀ N : ℕ, 0 < N → q.eval (spin N) = Matrix.trace ((spinOperator k 1 N)^j)) ∧
      (∀ t : ℝ[X], (∀ N : ℕ, 0 < N →
        t.eval (spin N) = Matrix.trace ((spinOperator k 1 N)^j)) → t = q) ∧
      (derivative q).eval (-1/2) / 2 = logCoeff j k ∧
      actualTrace e j hk = normalA (supportBox j) (normalCoeff j) k +
        ((derivative q).eval (-1/2) / 2) * Real.log (1+k) := by
  obtain ⟨hu,h⟩ := actual_spin e j hk
  obtain ⟨p,hp,_⟩ := hu
  refine ⟨unnormalized p,unnormalized_eval hp,
    fun t ht => (unnormalized_unique k 1 j).unique ht (unnormalized_eval hp),?_⟩
  rw [half_derivative]
  exact h p hp

end TraceAudit.SpinMatrix
