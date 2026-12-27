module
public import Laurent
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
namespace Direct
open Polynomial Finset

def prod (U W : ℕ → ℝ[X]) (r : ℕ) : ℝ[X] :=
  ∑ l ∈ range (r+1), U l * sh l (W (r-l))

/-- Rearrange a triangular sum without passing to any infinite series. -/
theorem triangle {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) (r : ℕ) :
    ∑ i ∈ range (r+1), ∑ j ∈ range (i+1), g i j =
      ∑ j ∈ range (r+1), ∑ l ∈ range (r-j+1), g (j+l) j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun j => ∑ l ∈ range (r+1-j+1), g (j+l) j)]
    rw [sum_range_succ (f := fun j => g (r+1) j), ← add_assoc]
    simp only [Nat.sub_self, Nat.zero_add, sum_range_one, Nat.add_zero]
    rw [← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show r+1-j = r-j+1 by omega, sum_range_succ (fun l => g (j+l) j) (r-j+1),
      show j+(r-j+1) = r+1 by omega]

theorem prod_assoc (U V W : ℕ → ℝ[X]) : prod (prod U V) W = prod U (prod V W) := by
  funext r
  simp only [prod, sum_mul, sh_sum, mul_sum, sh_mul, sh_sh, triangle]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.sub_sub, mul_assoc]

def rightInv (U : ℕ → ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | r+1 => -∑ i : Fin (r+1), U (i.val+1) * sh ((i.val+1:ℕ):ℤ) (rightInv U (r-i.val))
termination_by n => n
decreasing_by omega

def leftInv (U : ℕ → ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | r+1 => -∑ i : Fin (r+1), leftInv U i.val * sh i.val (U (r+1-i.val))
termination_by n => n
decreasing_by omega

lemma leftInv_prod (U : ℕ → ℝ[X]) (hu : U 0 = 1) (r : ℕ) :
    prod (leftInv U) U r = if r=0 then 1 else 0 := by
  cases r with
  | zero => simp [prod,hu,leftInv]
  | succ r =>
    rw [prod, sum_range_succ, leftInv]
    simp only [Nat.sub_self, hu, sh_one, mul_one, Nat.succ_ne_zero, ite_false]
    rw [← Fin.sum_univ_eq_sum_range]
    simp

lemma prod_rightInv (U : ℕ → ℝ[X]) (hu : U 0 = 1) (r : ℕ) :
    prod U (rightInv U) r = if r=0 then 1 else 0 := by
  cases r with
  | zero => simp [prod,hu,rightInv]
  | succ r =>
    rw [prod, sum_range_succ']
    simp only [Nat.add_sub_add_right, hu, Nat.sub_zero, Int.natCast_zero, sh_zero,
      one_mul, Nat.succ_ne_zero, ite_false]
    rw [rightInv, ← Fin.sum_univ_eq_sum_range]
    simp

theorem prod_inverse (U : ℕ → ℝ[X]) (hu : U 0 = 1) :
    ∃ W : ℕ → ℝ[X], (∀ r : ℕ, prod U W r = if r=0 then 1 else 0) ∧
      (∀ r : ℕ, prod W U r = if r=0 then 1 else 0) := by
  have h : rightInv U = leftInv U := by
    have a := prod_assoc (leftInv U) U (rightInv U)
    funext r
    have eq := congrFun a r
    rw [show prod (leftInv U) U = _ from funext (leftInv_prod U hu),
      show prod U (rightInv U) = _ from funext (prod_rightInv U hu)] at eq
    simp only [prod, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, Nat.succ_pos,
      ite_true, Int.natCast_zero, sh_zero, Nat.sub_zero] at eq
    rw [eq, sum_eq_single_of_mem r (mem_range.mpr (by omega))]
    · simp
    · intro i hi h
      rw [mem_range] at hi
      simp [show r-i ≠ 0 by omega, sh]
  refine ⟨rightInv U, prod_rightInv U hu, ?_⟩
  rw [h]
  exact leftInv_prod U hu

open scoped PowerSeries

def gaugeTerm (H y : ℝ⟦X⟧) (l i : ℕ) :=
  PowerSeries.coeff l (H * (y-1)^i)

lemma gaugeTerm_zero (H y : ℝ⟦X⟧) (hy : PowerSeries.constantCoeff y = 1)
    {l i : ℕ} (hi : l < i) : gaugeTerm H y l i = 0 := by
  have hd : PowerSeries.X ∣ y-1 := PowerSeries.X_dvd_iff.mpr (by simp [hy])
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd i) H) l hi

lemma gauge_binomial (H y : ℝ⟦X⟧) (hy : PowerSeries.constantCoeff y = 1)
    (l n : ℕ) : PowerSeries.coeff l (H*y^n) =
      ∑ i ∈ range (l+1), (n.choose i : ℝ) * gaugeTerm H y l i := by
  have hp : y^n = ∑ i ∈ range (n+1), (n.choose i) • ((y-1)^i) := by
    simpa only [one_pow, mul_one, ← nsmul_eq_mul', sub_add_cancel] using add_pow (y-1) 1 n
  rw [hp, mul_sum, map_sum]
  simp only [mul_smul_comm, map_nsmul]
  simp only [nsmul_eq_mul, gaugeTerm]
  rcases le_total n l with h | h
  · refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · symm
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    exact mul_eq_zero_of_right _ (gaugeTerm_zero H y hy (by omega))

theorem gauge_exists (H y : ℝ⟦X⟧) (hh : PowerSeries.constantCoeff H = 1)
    (hy : PowerSeries.constantCoeff y = 1) :
    ∃ U : ℕ → ℝ[X], U 0 = 1 ∧ ∀ l n : ℕ, (U l).eval (n:ℝ) = PowerSeries.coeff l (H*y^n) := by
  refine ⟨fun l => ∑ i ∈ range (l+1),
    C (gaugeTerm H y l i / i.factorial) * descPochhammer ℝ i, ?_, ?_⟩
  · simp [gaugeTerm, PowerSeries.coeff_zero_eq_constantCoeff, hh]
  · intro l n
    rw [eval_finsetSum, gauge_binomial H y hy]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp

end Direct
