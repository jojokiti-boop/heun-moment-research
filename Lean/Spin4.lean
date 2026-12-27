module
public import Actual
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section

/-! Ordinary finite matrices on the monomial basis 1,w,...,w^(M-1).
The parameter of the radial recurrence is N=2M. -/
namespace TraceAudit.JetTrace
open Finset
set_option maxHeartbeats 1100000

abbrev Mat (M : ℕ) := Matrix (Fin M) (Fin M) ℝ

def up (M r : ℕ) (f : ℝ → ℝ) : Mat M :=
  Matrix.of fun i n => if i.val = n.val + r then f n.val else 0

/-- Multiplication by w^r on the finite quotient. -/
def W (M r : ℕ) := up M r (fun _ => 1)

/-- The free differential term, with the zero at M built into the coefficient. -/
def D (M : ℕ) : Mat M :=
  Matrix.of fun i n => if i.val + 1 = n.val then (n.val : ℝ) * (n.val - (M:ℝ)) else 0

def A (M r : ℕ) := up M r (fun x => x + ((r:ℝ)+1-M)/2)

theorem up_mul_up (M r s : ℕ) (f g : ℝ → ℝ) (i n : Fin M) :
    (up M r f * up M s g) i n =
      if i.val = n.val + s + r then f ((n.val:ℝ)+s) * g n.val else 0 := by
  rw [Matrix.mul_apply]
  simp only [up,Matrix.of_apply]
  by_cases h : n.val + s < M
  · rw [sum_eq_single (⟨n.val+s,h⟩ : Fin M)]
    · simp [ite_mul]
    · intro b _ hb
      have hne : b.val ≠ n.val+s := fun he => hb (Fin.ext he)
      simp [hne]
    · simp
  · rw [sum_eq_zero, ite_eq_right (by omega)]
    intro b _
    simp [show b.val ≠ n.val+s by omega]

/-- A lost upward step followed by a descent could only have reached
the top degree M. Its coefficient vanishes exactly there. -/
theorem D_mul_up (M r : ℕ) (f : ℝ → ℝ) (i n : Fin M) :
    (D M * up M r f) i n = if i.val+1 = n.val+r then
      ((n.val:ℝ)+r) * ((n.val:ℝ)+r-M) * f n.val else 0 := by
  rw [Matrix.mul_apply]
  simp only [D,up,Matrix.of_apply]
  by_cases h : n.val + r < M
  · rw [sum_eq_single (⟨n.val+r,h⟩ : Fin M)]
    · simp [ite_mul]
    · intro b _ hb
      have hne : b.val ≠ n.val+r := fun he => hb (Fin.ext he)
      simp [hne]
    · simp
  · rw [sum_eq_zero]
    · split
      · have he : (n.val:ℝ)+r = M := by exact_mod_cast (show n.val+r=M by omega)
        simp [he]
      · rfl
    · intro b _
      simp [show b.val ≠ n.val+r by omega]

theorem up_mul_D (M r : ℕ) (f : ℝ → ℝ) (i n : Fin M) :
    (up M r f * D M) i n = if i.val+1 = n.val+r then
      f ((n.val:ℝ)-1) * ((n.val:ℝ) * (n.val-M)) else 0 := by
  rw [Matrix.mul_apply]
  simp only [D,up,Matrix.of_apply]
  by_cases h : 0 < n.val
  · rw [sum_eq_single (⟨n.val-1,by omega⟩ : Fin M)]
    · simp [show n.val-1+1=n.val by omega, Nat.cast_sub h, ite_mul,
        show i.val = n.val-1+r ↔ i.val+1=n.val+r by omega]
    · intro b _ hb
      have hne : b.val+1 ≠ n.val := fun he => hb (Fin.ext (by dsimp; omega))
      simp [hne]
    · simp
  · have hn : n.val = 0 := by omega
    simp [hn]

theorem free_comm (M r : ℕ) :
    D M * A M r - A M r * D M =
      ((2*(r:ℝ)+1)/2) • (W M r * D M + D M * W M r) -
      ((r:ℝ)*((r:ℝ)^2-(M:ℝ)^2)/2) • W M (r-1) := by
  ext i n
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,A,W,
    D_mul_up,up_mul_D]
  simp only [up, Matrix.of_apply]
  by_cases hr : r = 0
  · subst r
    simp only [Nat.cast_zero]
    split_ifs <;> ring
  · simp only [show i.val = n.val+(r-1) ↔ i.val+1=n.val+r by omega]
    split_ifs <;> ring

theorem W_comm (M r l : ℕ) :
    W M l * A M r - A M r * W M l =
      ((2*(r:ℝ)+1)/2) • (W M r * W M l + W M l * W M r) -
      (2*(r:ℝ)+1+l) • W M (r+l) := by
  ext i n
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,A,W,up_mul_up]
  simp only [up,Matrix.of_apply, Nat.add_assoc, Nat.add_comm l r]
  split_ifs <;> ring

/-- Half the scaled anticommutator minus the commutator, as a linear map. -/
def balance (M r : ℕ) : Mat M →ₗ[ℝ] Mat M where
  toFun B := ((2*(r:ℝ)+1)/2) • (W M r * B + B * W M r) - (B * A M r - A M r * B)
  map_add' B C := by
    simp only [mul_add,add_mul,smul_add]
    abel
  map_smul' c B := by
    simp only [RingHom.id_apply, mul_smul_comm,smul_mul_assoc,smul_sub,smul_add]
    simp only [smul_comm ((2*(r:ℝ)+1)/2) c]

theorem balance_D (M r : ℕ) :
    balance M r (D M) = ((r:ℝ)*((r:ℝ)^2-(M:ℝ)^2)/2) • W M (r-1) := by
  simp only [balance,LinearMap.coe_mk,AddHom.coe_mk,free_comm, sub_sub_cancel]

theorem balance_W (M r l : ℕ) :
    balance M r (W M l) = (2*(r:ℝ)+1+l) • W M (r+l) := by
  simp only [balance,LinearMap.coe_mk,AddHom.coe_mk,W_comm,sub_sub_cancel]

/-- Truncating the potential at degree M-1 is exact on this quotient. -/
def L (M : ℕ) (v : ℕ → ℝ) : Mat M :=
  D M + (1-(2*(M:ℝ))^2) • ∑ l ∈ range M, v l • W M l

theorem W_vanish (M r : ℕ) (h : M ≤ r) : W M r = 0 := by
  ext i n
  simp [W,up,show i.val ≠ n.val+r by omega]

theorem W_zero (M : ℕ) : W M 0 = 1 := by
  ext i n
  simp [W,up,Matrix.one_apply,Fin.ext_iff]

theorem W_trace (M r : ℕ) : Matrix.trace (W M r) = if r = 0 then (M:ℝ) else 0 := by
  by_cases h : r = 0
  · simp [h,W_zero]
  · simp [Matrix.trace, Matrix.diag_apply, W, up, h]

theorem L_expand (M : ℕ) (v : ℕ → ℝ) (s : ℕ) (hs : M ≤ s) :
    L M v = D M + (1-(2*(M:ℝ))^2) • ∑ l ∈ range s, v l • W M l := by
  unfold L
  congr 2
  refine sum_subset (range_mono hs) ?_
  intro l _ h
  rw [W_vanish M l (by rw [mem_range] at h; omega),smul_zero]

theorem balance_L (M r : ℕ) (v : ℕ → ℝ) (s : ℕ) (hs : M ≤ s) :
    balance M r (L M v) =
      ((r:ℝ)*((r:ℝ)^2-(M:ℝ)^2)/2) • W M (r-1) +
      (1-(2*(M:ℝ))^2) • ∑ l ∈ range s, v l • (2*(r:ℝ)+1+l) • W M (r+l) := by
  rw [L_expand M v s hs]
  simp only [map_add,map_smul,map_sum,balance_D,balance_W]

/-- The cyclic trace cancels the commutator and identifies both terms
of the anticommutator. No boundary conditions on B are required. -/
theorem trace_balance (M r j : ℕ) (B : Mat M) :
    Matrix.trace (balance M r B * B^j) =
      (2*(r:ℝ)+1) * Matrix.trace (W M r * B^(j+1)) := by
  have rotate (C : Mat M) :
      Matrix.trace (B * C * B^j) = Matrix.trace (C * B^(j+1)) := by
    rw [mul_assoc, Matrix.trace_mul_comm B, mul_assoc, ← pow_succ]
  have right (C : Mat M) : C * B * B^j = C * B^(j+1) := by
    rw [mul_assoc, ← pow_succ']
  simp only [balance,LinearMap.coe_mk,AddHom.coe_mk,sub_mul,add_mul,smul_mul_assoc,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,rotate,right,smul_eq_mul]
  ring

/-- The unnormalized trace of the shifted power of the finite quotient
operator. This definition uses ordinary finite matrix powers and trace. -/
def shifted (M : ℕ) (v : ℕ → ℝ) (j r : ℕ) :=
  Matrix.trace (W M r * (L M v)^j)

theorem shifted_zero (M : ℕ) (v : ℕ → ℝ) (r : ℕ) :
    shifted M v 0 r = if r = 0 then (M:ℝ) else 0 := by
  rw [shifted,pow_zero,mul_one,W_trace]

/-- Finite trace recurrence for an arbitrary potential. Any cutoff s
at least M gives exactly the same answer. -/
theorem shifted_step (M : ℕ) (v : ℕ → ℝ) (j r s : ℕ) (hs : M ≤ s) :
    shifted M v (j+1) r =
      (r:ℝ)*((r:ℝ)^2-(2*(M:ℝ))^2/4)/(2*(2*(r:ℝ)+1))*shifted M v j (r-1)
      + (1-(2*(M:ℝ))^2) * ∑ l ∈ range s,
          (2*(r:ℝ)+1+l)/(2*(r:ℝ)+1)*v l*shifted M v j (r+l) := by
  have h := (trace_balance M r j (L M v)).symm
  rw [balance_L M r v s hs] at h
  simp only [Matrix.add_mul,smul_mul_assoc,Finset.sum_mul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul] at h
  have hn : 2*(r:ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  unfold shifted
  rw [h, mul_add]
  congr 1
  · field_simp
    ring
  · rw [mul_left_comm (2*(r:ℝ)+1)]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    field_simp

/-- Every shifted trace at the cubic potential realizes the scalar radial
recurrence, with no finite-matrix or trace identity as a hypothesis. -/
theorem shifted_radial (M : ℕ) (d e : ℝ) (j r : ℕ) :
    shifted M (potential d e) j r = (M:ℝ) * radial d e (2*(M:ℝ)) j r := by
  induction j generalizing r with
  | zero =>
    rw [shifted_zero,radial]
    split <;> simp
  | succ j ih =>
    rw [shifted_step M _ j r (max M (j+1)) (le_max_left _ _), radial]
    simp only [ih]
    have hh : ∀ l : ℕ, j < l → radial d e (2*(M:ℝ)) j (r+l) = 0 :=
      fun l hl => radial_support _ _ _ _ _ (by omega)
    rw [mul_add (M:ℝ)]
    congr 1
    · ring
    · rw [mul_left_comm (M:ℝ)]
      congr 1
      rw [Finset.mul_sum]
      rw [← sum_subset (range_mono (le_max_right M (j+1))) (by
        intro l _ hl
        rw [mem_range] at hl
        rw [hh l (by omega), mul_zero, mul_zero])]
      apply sum_congr rfl
      intro l _
      ring

/-- Explicit normalized quotient trace at every positive even dimension,
for all real d,e and all orders. -/
theorem quotient_trace (M : ℕ) (hM : 0 < M) (d e : ℝ) (j : ℕ) :
    Matrix.trace ((L M (potential d e))^j) / (M:ℝ) =
      ∑ h ∈ range (j/2+1),
        Polynomial.aeval (1-(2*(M:ℝ))^2) (P j h) * d^(j-2*h) * e^h := by
  have h := shifted_radial M d e j 0
  rw [shifted,W_zero,one_mul] at h
  rw [h,mul_div_cancel_left₀ _ (by positivity),radial_expansion]

open Polynomial

/-- The polynomial is in N, with one factor of 1-N² substituted for
each power of the variable in a row polynomial. -/
def continuation (d e : ℝ) (j : ℕ) : ℝ[X] :=
  ∑ h ∈ range (j/2+1),
    ((P j h).map (algebraMap ℚ ℝ)).comp (1-X^2) * C (d^(j-2*h)) * C (e^h)

theorem continuation_eval (d e N : ℝ) (j : ℕ) :
    (continuation d e j).eval N = radial d e N j 0 := by
  rw [radial_expansion]
  simp only [continuation,eval_finsetSum,eval_mul,eval_comp,eval_C,eval_sub,
    eval_one,eval_pow,eval_X,eval_map,aeval_def]

theorem continuation_even (d e N : ℝ) (j : ℕ) :
    (continuation d e j).eval (-N) = (continuation d e j).eval N := by
  rw [continuation_eval,continuation_eval,radial_expansion,radial_expansion,neg_sq]

/-- A continuation is required to match only positive even dimensions.
No trace quotient at dimension zero enters this definition. -/
def Interpolates (d e : ℝ) (j : ℕ) (p : ℝ[X]) : Prop :=
  ∀ M : ℕ, 0 < M → p.eval (2*(M:ℝ)) = Matrix.trace ((L M (potential d e))^j) / (M:ℝ)

theorem continuation_interpolates (d e : ℝ) (j : ℕ) :
    Interpolates d e j (continuation d e j) := by
  intro M hM
  rw [continuation_eval, quotient_trace M hM, radial_expansion]

theorem continuation_unique (d e : ℝ) (j : ℕ) :
    ∃! p : ℝ[X], Interpolates d e j p := by
  refine ⟨continuation d e j,continuation_interpolates d e j,?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => 2*((n+1 : ℕ):ℝ)) := by
    intro m n h
    have h' := mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num) h
    exact Nat.succ.inj (Nat.cast_injective h')
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨m,rfl⟩
  exact (hp (m+1) (by omega)).trans (continuation_interpolates d e j (m+1) (by omega)).symm

theorem continuation_zero (k : ℝ) (j : ℕ) :
    (continuation (k-1) k j).eval 0 = logCoeff j k := by
  rw [continuation_eval,radial_zero_logCoeff]

/-- The log coefficient of the actual trace is the value at zero of
the unique polynomial interpolating the finite quotient traces. -/
theorem actual_continuation {ι : Type*} (b : HilbertBasis ι ℝ Space)
    (j : ℕ) {k : ℝ} (hk : 0 < k) :
    (∃! p : ℝ[X], Interpolates (k-1) k j p) ∧
    ∀ p : ℝ[X], Interpolates (k-1) k j p →
      actualTrace b j hk = normalA (HeunBand.supportBox j) (HeunBand.normalCoeff j) k +
        p.eval 0 * Real.log (1+k) := by
  have hu := continuation_unique (k-1) k j
  refine ⟨hu,fun p hp => ?_⟩
  rw [hu.unique hp (continuation_interpolates _ _ _), continuation_zero]
  obtain ⟨_,hb,ht⟩ := actual_trace_mixed b j hk
  rw [hb] at ht
  exact ht

theorem continuation_degree (d e : ℝ) (j : ℕ) :
    (continuation d e j).natDegree ≤ 2*j := by
  unfold continuation
  apply natDegree_sum_le_of_forall_le
  intro h hh
  rw [mem_range] at hh
  refine (natDegree_mul_C_le _ _).trans ((natDegree_mul_C_le _ _).trans ?_)
  apply natDegree_comp_le.trans
  rw [Nat.mul_comm 2 j]
  apply Nat.mul_le_mul
  · exact natDegree_map_le.trans (P_degree j h (by omega)).1.le
  · exact (natDegree_sub_le _ _).trans (by simp)

/-- Undo the normalization and change from dimension N to spin s. -/
def spinPolynomial (d e : ℝ) (j : ℕ) : ℝ[X] :=
  (C 2*X+1) * (continuation d e j).comp (C 2*X+1)

theorem spinPolynomial_trace (M : ℕ) (hM : 0 < M) (d e : ℝ) (j : ℕ) :
    (spinPolynomial d e j).eval ((M:ℝ)-1/2) = 2 * Matrix.trace ((L M (potential d e))^j) := by
  simp only [spinPolynomial,eval_mul,eval_C,eval_add,eval_X,eval_one,eval_comp]
  rw [show 2*((M:ℝ)-1/2)+1=2*M by ring, continuation_interpolates d e j M hM]
  field_simp

theorem spinPolynomial_derivative (d e : ℝ) (j : ℕ) :
    (derivative (spinPolynomial d e j)).eval (-1/2) / 2 =
      (continuation d e j).eval 0 := by
  rw [spinPolynomial,derivative_mul]
  simp only [map_add,derivative_C_mul_X,derivative_one,add_zero,eval_add,
    eval_mul,eval_C,eval_X,eval_one,eval_comp]
  rw [show (2:ℝ)*(-1/2)+1=0 by norm_num,zero_mul,add_zero]
  ring

/-- The half-integral spin samples recover the log coefficient by
differentiating the interpolated unnormalized doubled quotient trace. -/
theorem spinPolynomial_logCoeff (k : ℝ) (j : ℕ) :
    (derivative (spinPolynomial (k-1) k j)).eval (-1/2) / 2 = logCoeff j k := by
  rw [spinPolynomial_derivative,continuation_zero]

section
variable {E : Type*} [Field E] [Algebra ℝ E]

/-- Interpolation over any real field extension, in particular ℂ.
Each sample is the scalar image of an ordinary finite real trace. -/
def InterpolatesOver (d e : ℝ) (j : ℕ) (p : E[X]) : Prop :=
  ∀ M : ℕ, 0 < M → p.eval (algebraMap ℝ E (2*(M:ℝ))) =
    algebraMap ℝ E (Matrix.trace ((L M (potential d e))^j) / (M:ℝ))

theorem interpolatesOver_iff (d e : ℝ) (j : ℕ) (p : E[X]) :
    InterpolatesOver d e j p ↔ p = (continuation d e j).map (algebraMap ℝ E) := by
  have hq : InterpolatesOver d e j ((continuation d e j).map (algebraMap ℝ E)) := by
    intro M hM
    rw [eval_map_apply, continuation_interpolates d e j M hM]
  refine ⟨fun hp => ?_,fun he => he.symm ▸ hq⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => algebraMap ℝ E (2*((n+1 : ℕ):ℝ))) := by
    intro m n h
    have h' := (algebraMap ℝ E).injective h
    exact Nat.succ.inj (Nat.cast_injective (mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num) h'))
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨m,rfl⟩
  exact (hp (m+1) (by omega)).trans (hq (m+1) (by omega)).symm

theorem continuation_over_eval [Algebra ℚ E] [IsScalarTower ℚ ℝ E]
    (d e : ℝ) (N : E) (j : ℕ) :
    ((continuation d e j).map (algebraMap ℝ E)).eval N =
      ∑ h ∈ range (j/2+1), aeval (1-N^2) (P j h) *
        (algebraMap ℝ E d)^(j-2*h) * (algebraMap ℝ E e)^h := by
  simp only [continuation, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_comp,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ ℝ E, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_pow,
    eval_finsetSum, eval_mul, eval_comp, eval_C, eval_sub, eval_one, eval_pow,
    eval_X, eval_map, aeval_def]

end

/-- Multiplication by powers of the quotient variable is an actual
nilpotent shift semigroup, including W 0 = I. -/
theorem W_mul (M r s : ℕ) : W M r * W M s = W M (r+s) := by
  ext i n
  unfold W
  rw [up_mul_up]
  simp [up,Nat.add_assoc,Nat.add_comm s r]

theorem W_pow (M r : ℕ) : (W M 1)^r = W M r := by
  induction r with
  | zero => rw [pow_zero, W_zero]
  | succ r ih => rw [pow_succ, ih, W_mul]

theorem W_nilpotent (M : ℕ) : (W M 1)^M = 0 := by
  rw [W_pow,W_vanish M M le_rfl]

/-- Each column is the free lowering term plus the truncated product
with the potential. The row and column labels are zero based. -/
theorem L_apply (M : ℕ) (v : ℕ → ℝ) (i n : Fin M) :
    L M v i n =
      (if i.val+1=n.val then (n.val:ℝ)*(n.val-M) else 0) +
      (1-(2*(M:ℝ))^2)*(if n.val ≤ i.val then v (i.val-n.val) else 0) := by
  simp only [L,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    D,W,up,Matrix.of_apply]
  congr 2
  by_cases hn : n.val ≤ i.val
  · rw [sum_eq_single (i.val-n.val)]
    · rw [ite_eq_left (show i.val=n.val+(i.val-n.val) by omega), ite_eq_left hn, mul_one]
    · intro l _ hl
      simp [show i.val ≠ n.val+l by omega]
    · intro h
      rw [mem_range] at h
      omega
  · rw [sum_eq_zero]
    · simp [hn]
    · intro l _
      simp [show i.val ≠ n.val+l by omega]

theorem shifted_support (M : ℕ) (v : ℕ → ℝ) (j r : ℕ) (hr : j < r) :
    shifted M v j r = 0 := by
  induction j generalizing r with
  | zero => simp [shifted_zero,show r ≠ 0 by omega]
  | succ j ih =>
    rw [shifted_step M v j r M le_rfl, ih _ (by omega), mul_zero, zero_add]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun l _ => mul_eq_zero_of_right _ (ih _ (by omega)))

/-- At positive integral M the finite dimension forces another cutoff,
including orders j greater than M. -/
theorem radial_dimension_cutoff (M : ℕ) (hM : 0 < M) (d e : ℝ) (j r : ℕ)
    (hr : M ≤ r) : radial d e (2*(M:ℝ)) j r = 0 := by
  have h := shifted_radial M d e j r
  rw [shifted,W_vanish M r hr,zero_mul,Matrix.trace_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

end TraceAudit.JetTrace
