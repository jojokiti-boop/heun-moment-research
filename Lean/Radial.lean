module
public import Expansion
public import Mixed

@[expose] public section

namespace TraceAudit
open Finset
noncomputable section

/-- Direct scalar Weierstrass recurrence. Index zero is an unused sentinel. -/
def wpCoef (d e : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (d^2/3+e)/5
  | 2 => (2*d^3/27+d*e/3)/7
  | n+3 => 6*(∑ i : Fin (n+1), wpCoef d e (i.val+1)*wpCoef d e (n+1-i.val)) /
      ((2*((n:ℝ)+3))*(2*((n:ℝ)+3)-1)-12)
termination_by l => l
decreasing_by all_goals omega

def potential (d e : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then d/3 else 4^(l-1) * wpCoef d e l

/-- Real version of the radial recurrence, with its sum cut off at j.
The constant multiplying the preceding level is zero at k = 0. -/
def radial (d e N : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | j+1, k => (k:ℝ)*((k:ℝ)^2-N^2/4)/(2*(2*(k:ℝ)+1))*radial d e N j (k-1)
    + (1-N^2) * ∑ l ∈ range (j+1),
        (2*(k:ℝ)+1+l)/(2*(k:ℝ)+1)*potential d e l*radial d e N j (k+l)

theorem radial_support (d e N : ℝ) (j k : ℕ) (bad : j < k) :
    radial d e N j k = 0 := by
  induction j generalizing k with
  | zero => simp [radial, show k ≠ 0 by omega]
  | succ j ih =>
    rw [radial, ih _ (by omega), mul_zero, zero_add]
    exact mul_eq_zero_of_right _ (sum_eq_zero fun l _ => mul_eq_zero_of_right _ (ih _ (by omega)))


/-- Evaluation at (d,e) of a homogeneous coefficient family of weight n.
No division by either variable is used. -/
def hEval (d e : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n/2+1), f i * d^(n-2*i) * e^i

lemma hEval_add (d e : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    hEval d e n (fun i => f i + g i) = hEval d e n f + hEval d e n g := by
  simp only [hEval, add_mul, sum_add_distrib]

lemma hEval_scale (d e : ℝ) (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    hEval d e n (fun i => a * f i) = a * hEval d e n f := by
  simp only [hEval, mul_sum, mul_assoc]

lemma hEval_sum {α : Type} (d e : ℝ) (n : ℕ) (s : Finset α) (f : α → ℕ → ℝ) :
    hEval d e n (fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, hEval d e n (f i) := by
  simp only [hEval, sum_mul]
  rw [sum_comm]

lemma hEval_mul (d e : ℝ) (m n : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i, m < 2*i → f i = 0) (hg : ∀ i, n < 2*i → g i = 0) :
    hEval d e (m+n) (fun h => ∑ i ∈ range (h+1), f i * g (h-i)) =
      hEval d e m f * hEval d e n g := by
  let F (i j : ℕ) := f i * d^(m-2*i) * e^i * (g j * d^(n-2*j) * e^j)
  have hs : hEval d e (m+n) (fun h => ∑ i ∈ range (h+1), f i * g (h-i)) =
      ∑ h ∈ range ((m+n)/2+1), ∑ i ∈ range (h+1), F i (h-i) := by
    simp only [hEval, sum_mul]
    refine sum_congr rfl fun h _ => sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    by_cases h₁ : m < 2*i
    · simp [F, hf i h₁]
    by_cases h₂ : n < 2*(h-i)
    · simp [F, hg _ h₂]
    unfold F
    rw [show m+n-2*h = (m-2*i)+(n-2*(h-i)) by omega, pow_add,
      show e^h=e^i * e^(h-i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  rw [hs, sum_range_diag_flip, hEval, hEval, sum_mul]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (by omega : m/2+1 ≤ (m+n)/2+1)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [mul_sum]
    exact sum_subset (range_mono (by omega)) (by
      intro j _ hj
      rw [mem_range] at hj
      simp [hg j (by omega)])
  · intro i _ hi
    rw [mem_range] at hi
    simp [F, hf i (by omega)]

theorem potential_step (d e : ℝ) (n : ℕ) :
    potential d e (n+3) =
      96 / (4*(n:ℝ)^2 + 22*n + 18) *
      ∑ i : Fin (n+1), potential d e (i.val+1)*potential d e (n+1-i.val) := by
  rw [potential, ite_eq_right (by omega), wpCoef, show n+3-1=n+2 by omega,
    ← mul_div_assoc, ← mul_assoc, ← div_mul_eq_mul_div, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [potential, ite_eq_right (by omega), potential, ite_eq_right (by omega)]
  have hp : (4:ℝ)^(n+2) = 16 * (4^(i.val+1-1)*4^(n+1-i.val-1)) := by
    rw [← pow_add, show i.val+1-1 + (n+1-i.val-1) = n by omega, pow_add]
    ring
  rw [hp, show 2*((n:ℝ)+3)*(2*(n+3)-1)-12=4*(n:ℝ)^2+22*n+18 by ring]
  ring


theorem potential_eval (d e : ℝ) (l : ℕ) :
    potential d e l = hEval d e (l+1) (fun h => (pot l h:ℝ)) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 | 1 | 2 => norm_num [potential, wpCoef, hEval, pot, sum_range_succ]; ring
    | n+3 =>
      have hf : (fun h => (pot (n+3) h:ℝ)) =
          fun h => 96 / (4*(n:ℝ)^2 + 22*n + 18) * ∑ i : Fin (n+1),
            ∑ t ∈ range (h+1), (pot (i.val+1) t:ℝ)*(pot (n+1-i.val) (h-t):ℝ) := by
        funext h
        rw [pot]
        push_cast
        rfl
      rw [potential_step, hf, hEval_scale, hEval_sum _ _ _ _
        (fun (i : Fin (n+1)) (h : ℕ) =>
          ∑ t ∈ range (h+1), (pot (i.val+1) t:ℝ)*(pot (n+1-i.val) (h-t):ℝ))]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [ih _ (by omega), ih _ (by omega), ← hEval_mul]
      · rw [show i.val+1+1+(n+1-i.val+1) = n+3+1 by omega]
      · intro t ht
        simp [pot_support _ _ ht]
      · intro t ht
        simp [pot_support _ _ ht]

/-- Polynomial evaluation in z, with a prescribed degree bound. -/
def evalBound (z : ℝ) (j : ℕ) (f : ℕ → ℝ) := ∑ r ∈ range (j+1), f r * z^r

lemma evalBound_add (z : ℝ) (j : ℕ) (f g : ℕ → ℝ) :
    evalBound z j (fun i => f i + g i) = evalBound z j f + evalBound z j g := by
  simp only [evalBound, add_mul, sum_add_distrib]

lemma evalBound_scale (z : ℝ) (j : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    evalBound z j (fun i => a * f i) = a * evalBound z j f := by
  simp only [evalBound, mul_sum, mul_assoc]

lemma evalBound_sum {α : Type} (z : ℝ) (j : ℕ) (s : Finset α) (f : α → ℕ → ℝ) :
    evalBound z j (fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, evalBound z j (f i) := by
  simp only [evalBound, sum_mul]
  rw [sum_comm]

lemma evalBound_step (z : ℝ) (j : ℕ) (A B : ℕ → ℝ) (top : A (j+1) = 0) :
    evalBound z (j+1) (fun r => A r + if r=0 then 0 else B (r-1)) =
      evalBound z j A + z*evalBound z j B := by
  rw [evalBound_add]
  congr 1
  · rw [evalBound, sum_range_succ, top, zero_mul, add_zero]
    rfl
  · rw [evalBound, sum_range_succ', evalBound, mul_sum]
    simp only [zero_mul, add_zero, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, pow_succ]
    refine sum_congr rfl fun r _ => ?_
    ring

def rEval (z : ℝ) (j k h : ℕ) := evalBound z j (fun r => (row j k h r:ℝ))

lemma rEval_zero (z : ℝ) (j k h : ℕ) (bad : j < k + 2*h) : rEval z j k h = 0 := by
  unfold rEval evalBound
  exact sum_eq_zero fun r _ => by simp [row_support j k h r (.inl bad)]


lemma rEval_step (z : ℝ) (j k h : ℕ) :
    rEval z (j+1) k h =
      ((back k:ℝ)+z*(slope k:ℝ))*rEval z j (k-1) h +
      z * ∑ l ∈ range (j+1), (scale k l:ℝ) *
        ∑ t ∈ range (h+1), (pot l t:ℝ)*rEval z j (k+l) (h-t) := by
  let A (r : ℕ) := (back k:ℝ)*(row j (k-1) h r:ℝ)
  let B (r : ℕ) := (slope k:ℝ)*(row j (k-1) h r:ℝ) +
      ∑ l ∈ range (j+1), (scale k l:ℝ) *
        ∑ t ∈ range (h+1), (pot l t:ℝ)*(row j (k+l) (h-t) r:ℝ)
  have hf : (fun r => (row (j+1) k h r:ℝ)) =
      fun r => A r + if r=0 then 0 else B (r-1) := by
    funext r
    rw [row]
    split <;> push_cast <;> rfl
  have ha : A (j+1) = 0 := by
    simp [A, row_support j (k-1) h (j+1) (.inr (by omega))]
  have hb : evalBound z j B = (slope k:ℝ) * rEval z j (k-1) h +
      ∑ l ∈ range (j+1), (scale k l:ℝ) *
        ∑ t ∈ range (h+1), (pot l t:ℝ)*rEval z j (k+l) (h-t) := by
    unfold B
    rw [evalBound_add, evalBound_scale, evalBound_sum _ _ _ (fun l r =>
      (scale k l:ℝ) * ∑ t ∈ range (h+1), (pot l t:ℝ)*(row j (k+l) (h-t) r:ℝ))]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [evalBound_scale, evalBound_sum _ _ _ (fun t r =>
      (pot l t:ℝ)*(row j (k+l) (h-t) r:ℝ))]
    simp only [evalBound_scale, rEval]
  change evalBound z (j+1) (fun r => (row (j+1) k h r:ℝ)) = _
  rw [hf, evalBound_step _ _ _ _ ha, hb]
  unfold A rEval
  rw [evalBound_scale]
  ring

lemma hEval_up (d e z : ℝ) (j k l : ℕ) :
    hEval d e (j+1-k) (fun h => ∑ t ∈ range (h+1),
      (pot l t:ℝ)*rEval z j (k+l) (h-t)) =
    potential d e l * hEval d e (j-(k+l)) (rEval z j (k+l)) := by
  by_cases bad : j < k+l
  · have hz : rEval z j (k+l) = fun _ => 0 := by
      funext h
      exact rEval_zero _ _ _ _ (by omega)
    simp [hz, hEval]
  rw [potential_eval, ← hEval_mul]
  · rw [show l+1+(j-(k+l)) = j+1-k by omega]
  · intro i hi
    simp [pot_support _ _ hi]
  · intro i hi
    exact rEval_zero _ _ _ _ (by omega)

lemma back_slope (N : ℝ) (k : ℕ) :
    (back k:ℝ)+(1-N^2)*(slope k:ℝ) = (k:ℝ)*((k:ℝ)^2-N^2/4)/(2*(2*(k:ℝ)+1)) := by
  unfold back slope
  push_cast
  field_simp
  ring


/-- The scalar radial recurrence is evaluated by the rational array of RC1,
for arbitrary real d,e,N and all indices, including outside the triangle. -/
theorem radial_formula (d e N : ℝ) (j k : ℕ) :
    radial d e N j k = hEval d e (j-k) (rEval (1-N^2) j k) := by
  induction j generalizing k with
  | zero =>
    by_cases hk : k = 0 <;> simp [hk, radial, hEval, rEval, evalBound, row]
  | succ j ih =>
    rw [radial]
    conv_rhs =>
      arg 4
      ext h
      rw [rEval_step]
    rw [hEval_add, hEval_scale, hEval_scale, back_slope]
    congr 1
    · by_cases hk : k = 0
      · simp [hk]
      rw [ih, show j-(k-1) = j+1-k by omega]
    · rw [hEval_sum _ _ _ _ (fun l h => (scale k l:ℝ) *
            ∑ t ∈ range (h+1), (pot l t:ℝ)*rEval (1-N^2) j (k+l) (h-t))]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      rw [hEval_scale, hEval_up, ih, mul_assoc]
      unfold scale
      push_cast
      rfl

/-- Evaluation as a polynomial in z with rational homogeneous coefficients. -/
theorem radial_expansion (d e N : ℝ) (j : ℕ) :
    radial d e N j 0 = ∑ h ∈ range (j/2+1),
      Polynomial.aeval (1-N^2) (P j h) * d^(j-2*h) * e^h := by
  simp [radial_formula, hEval, rEval, evalBound, P]

/-- Identification of the original RC1 expansion at the continuation point. -/
theorem radial_zero_logCoeff (j : ℕ) (x : ℝ) :
    radial (x-1) x 0 j 0 = logCoeff j x := by
  simp [radial_formula, hEval, rEval, evalBound, logCoeff, mixed, Rat.cast_sum]

end
end TraceAudit
