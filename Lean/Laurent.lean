module
public import Band
public import Radial

@[expose] public section
noncomputable section
namespace Direct
open Polynomial Finset HeunBand TraceAudit
set_option maxHeartbeats 1600000
abbrev Table := ℤ → ℝ[X]

def sh (t : ℤ) (p : ℝ[X]) := p.comp (X+(t:ℝ[X]))

@[simp] lemma sh_add (t : ℤ) (p q : ℝ[X]) : sh t (p+q) = sh t p+sh t q := add_comp ..
@[simp] lemma sh_sub (t : ℤ) (p q : ℝ[X]) : sh t (p-q) = sh t p-sh t q := sub_comp ..
@[simp] lemma sh_mul (t : ℤ) (p q : ℝ[X]) : sh t (p*q) = sh t p*sh t q := mul_comp ..
@[simp] lemma sh_pow (t : ℤ) (p : ℝ[X]) (n : ℕ) : sh t (p^n) = (sh t p)^n := by simp [sh,pow_comp]
@[simp] lemma sh_X (t : ℤ) : sh t X = X+(t:ℝ[X]) := X_comp
@[simp] lemma sh_C (t : ℤ) (a : ℝ) : sh t (C a) = C a := C_comp
@[simp] lemma sh_one (t : ℤ) : sh t 1 = 1 := by simp [sh]
@[simp] lemma sh_nat (t : ℤ) (n : ℕ) : sh t n = n := by simp [sh]
@[simp] lemma sh_int (t : ℤ) (n : ℤ) : sh t n = n := by simp [sh]
@[simp] lemma sh_zero (p : ℝ[X]) : sh 0 p = p := by simp [sh]
@[simp] lemma sh_sh (t u : ℤ) (p : ℝ[X]) : sh t (sh u p) = sh (t+u) p := by
  simp [sh,comp_assoc,add_comp,add_assoc]
lemma sh_sum {ι : Type} (t : ℤ) (s : Finset ι) (p : ι → ℝ[X]) :
    sh t (∑ l ∈ s, p l) = ∑ l ∈ s, sh t (p l) := by simp [sh,Polynomial.sum_comp]

def left (v : ℕ → ℝ) (m : ℕ) (a : Table) (h : ℤ) : ℝ[X] :=
  (X-(h:ℝ[X])+1)^2*a (h-1) + ∑ l ∈ range (m+1), C (v l)*a (h+l)
def right (v : ℕ → ℝ) (m : ℕ) (a : Table) (h : ℤ) : ℝ[X] :=
  X^2*sh (-1) (a (h-1)) + ∑ l ∈ range (m+1), C (v l)*sh l (a (h+l))

def power (v : ℕ → ℝ) (m : ℕ) : ℕ → Table
  | 0 => fun h => if h = 0 then 1 else 0
  | j+1 => left v m (power v m j)

variable (v : ℕ → ℝ) (m : ℕ)
theorem left_right (a : Table) (h : ℤ) :
    left v m (right v m a) h = right v m (left v m a) h := by
  simp only [left,right,sh_sum,sh_add,sh_mul,sh_pow,sh_sub,sh_int,sh_one,sh_X,sh_C,
    mul_add,mul_sum,sum_add_distrib]
  conv_rhs => rw [add_add_add_comm]
  congr 1
  · congr 1
    · push_cast; ring
    · apply sum_congr rfl
      intro l _
      rw [show h - 1 + (l:ℤ) = h + l - 1 by omega]
      push_cast
      ring
  · congr 1
    · apply sum_congr rfl
      intro l _
      rw [show h - 1 + (l:ℤ) = h + l - 1 by omega]
      ring
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [add_right_comm h (l:ℤ) (i:ℤ)]
      ring

theorem power_right (j : ℕ) : power v m (j+1) = right v m (power v m j) := by
  induction j with
  | zero =>
    funext h
    simp only [power,left,right]
    congr 1
    · split
      · simp [show h=1 by omega]
      · simp [sh]
    · refine sum_congr rfl fun l _ => ?_
      split <;> simp [sh]
  | succ j ih =>
    rw [power]; conv_lhs => rw [ih]
    exact funext (left_right v m _)

theorem support (j : ℕ) (h : ℤ) (hh : (j:ℤ) < h) : power v m j h = 0 := by
  induction j generalizing h with
  | zero => simp [power,show h ≠ 0 by omega]
  | succ j ih =>
    rw [power,left,ih _ (by omega),mul_zero,zero_add]
    exact sum_eq_zero fun l _ => by rw [ih _ (by omega),mul_zero]

theorem square_factor (j : ℕ) (h : ℤ) (i : ℕ) (hi : (i:ℤ) < h) :
    (X-(i:ℝ[X]))^2 ∣ power v m j h := by
  induction j generalizing h with
  | zero => simp [power,show h ≠ 0 by omega]
  | succ j ih =>
    rw [power,left]
    apply dvd_add
    · by_cases h1 : (i:ℤ) < h-1
      · exact dvd_mul_of_dvd_right (ih _ h1) _
      rw [show h=(i:ℤ)+1 by omega,Int.cast_add,Int.cast_one,Int.cast_natCast,
        show X-((i:ℝ[X])+1)+1 = X-(i:ℝ[X]) by ring]
      exact dvd_mul_right _ _
    · exact dvd_sum fun l _ => dvd_mul_of_dvd_right (ih _ (by omega)) _

lemma one_shift (p : ℝ[X]) (hp : X^2 ∣ p) : mean (sh 1 p) = mean p := by
  obtain ⟨q,rfl⟩ := hp
  rw [sh, Int.cast_one, pow_two, mul_assoc, ← sub_eq_zero, ← map_sub]
  exact mean_diff_factor X (X*q) (by simp) (by simp)

theorem slide (t : ℕ) (q : ℝ[X]) (hq : ∀ i : ℕ, i<t → (X-(i:ℝ[X]))^2 ∣ q) :
    mean (sh t q) = mean q := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,add_comm,←sh_sh,one_shift,ih (fun i hi => hq i (by omega))]
    obtain ⟨p,rfl⟩ := hq t (by omega)
    simp

lemma mean_C (x : ℝ) (p : ℝ[X]) : mean (C x*p) = x * mean p := by
  rw [C_mul',map_smul,smul_eq_mul]

def F (h : ℕ) : ℝ[X] := C (2:ℝ)*X-C (3*(h:ℝ))
def G (h : ℕ) : ℝ[X] := F h+C (2*(2*(h:ℝ)+1))

lemma lower (h : ℕ) (p : ℝ[X]) :
    mean (F h * (X^2*sh (-1) p)) =
    mean (G h * ((X-(h:ℝ[X])+1)^2*p)) - (h:ℝ)^3*mean p := by
  rw [← one_shift _ (dvd_mul_of_dvd_right (dvd_mul_right (X^2) _) _),
    ← mean_C, ← map_sub]
  congr 1
  simp [G,F,map_ofNat,show ∀ t, sh t (3:ℝ[X]) = 3 by simp [sh],show ∀ t, sh t (2:ℝ[X]) = 2 by simp [sh]]
  ring

lemma upper (h l : ℕ) (x : ℝ) (p : ℝ[X])
    (hp : ∀ i : ℕ, i<l → (X-(i:ℝ[X]))^2 ∣ p) :
    mean (F h * (C x*sh l p)) =
      mean (G h * (C x*p)) - 2*(2*(h:ℝ)+1+l)*x*mean p := by
  have hh := slide l (sh (-(l:ℤ)) (F h) * (C x*p))
    (fun i hi => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hp i hi) _) _)
  simp only [sh_mul,sh_sh,add_neg_cancel,sh_zero,sh_C] at hh
  rw [hh,← mean_C, ← map_sub]
  congr 1
  simp [G,F,map_ofNat,show ∀ t, sh t (3:ℝ[X]) = 3 by simp [sh],show ∀ t, sh t (2:ℝ[X]) = 2 by simp [sh]]
  ring

theorem transport (j h : ℕ) :
    2*(2*(h:ℝ)+1) * mean (power v m (j+1) h) =
      (h:ℝ)^3 * mean (power v m j (h-1)) +
      ∑ l ∈ range (m+1), 2*(2*(h:ℝ)+1+l)*v l * mean (power v m j (h+l)) := by
  let a := power v m j
  have H : mean (F h * right v m a h) =
      mean (G h * left v m a h) - (h:ℝ)^3 * mean (a (h-1)) -
      ∑ l ∈ range (m+1), 2*(2*(h:ℝ)+1+l)*v l*mean (a (h+l)) := by
    have U (l : ℕ) := upper h l (v l) (a (h+l))
      (fun i hi => square_factor v m j _ i (by omega))
    simp only [left,right,mul_add,mul_sum,map_add,map_sum,lower,U,sum_sub_distrib,Int.cast_natCast]
    ring
  have eq : right v m a = left v m a := (power_right v m j).symm
  rw [eq,G,add_mul,map_add,mean_C] at H
  rw [power]
  unfold a at H
  linarith

theorem radial_mean (d e : ℝ) (j h : ℕ) (hj : j ≤ m) :
    mean (power (potential d e) m j h) = radial d e 0 j h := by
  induction j generalizing h with
  | zero =>
    have h1 : mean (1:ℝ[X]) = 1 := by simpa using HeunBand.mean_power (K:=ℝ) 0
    by_cases hh : h = 0 <;> simp [power,radial,h1,hh]
  | succ j ih =>
    let a := power (potential d e) m j
    have lower_eq : (h:ℝ)^3 * mean (a (h-1)) = (h:ℝ)^3 * radial d e 0 j (h-1) := by
      cases h with
      | zero => simp
      | succ h => simp [a,ih h (by omega)]
    have hs : (∑ l ∈ range (m+1), 2*(2*(h:ℝ)+1+l)*potential d e l*mean (a (h+l))) =
        ∑ l ∈ range (j+1), 2*(2*(h:ℝ)+1+l)*potential d e l*mean (a (h+l)) := by
      symm
      refine sum_subset (range_mono (by omega)) fun l _ hl => ?_
      rw [mem_range] at hl
      rw [show a (h+l)=0 from support _ _ _ _ (by omega),map_zero,mul_zero]
    apply mul_left_cancel₀ (show 2*(2*(h:ℝ)+1) ≠ 0 by positivity)
    rw [transport, lower_eq, hs,radial,mul_add]
    congr 1
    · field_simp
      ring
    · rw [← mul_assoc, mul_sum]
      apply sum_congr rfl
      intro l _
      rw [← Nat.cast_add,show mean (a ↑(h+l)) = _ from ih (h+l) (by omega)]
      field_simp
      ring

theorem direct_log (k : ℝ) (j : ℕ) :
    mean (power (potential (k-1) k) j j 0) = logCoeff j k := by
  simpa using (radial_mean j (k-1) k j 0 le_rfl).trans (radial_zero_logCoeff j k)

end Direct

