module
public import RadialSeries

@[expose] public section

/-! A formal conjugation at the continuation point. Throughout this module
X denotes w, p = -x = X*y, H² = p', K = C k and a = C ((k-1)/3). -/

namespace TraceAudit
open PowerSeries Finset
noncomputable section

def gaugeOp (k : ℝ) (f : ℝ⟦X⟧) :=
  X * derivative (derivative f) + derivative f + vSeries (k-1) k * f

namespace GaugeODE


/-- A square root of a formal series with constant coefficient one. -/
def rootCoeff (P : ℝ⟦X⟧) : ℕ → ℝ
  | 0 => 1
  | n+1 => (coeff (n+1) P -
      ∑ i : Fin n, rootCoeff P (i.val+1) * rootCoeff P (n-i.val)) / 2
termination_by n => n
decreasing_by all_goals omega

lemma root_exists (P : ℝ⟦X⟧) (hp : constantCoeff P = 1) :
    ∃ H : ℝ⟦X⟧, constantCoeff H = 1 ∧ H^2 = P := by
  refine ⟨mk (rootCoeff P), by rw [constantCoeff_mk, rootCoeff], ?_⟩
  rw [sq]
  ext n
  rw [ps_product]
  cases n with
  | zero => simp [hp, rootCoeff]
  | succ n =>
    rw [sum_range_succ, sum_range_succ']
    simp only [coeff_mk, Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right]
    rw [rootCoeff.eq_1 P, rootCoeff.eq_2 P n,
      Fin.sum_univ_eq_sum_range (fun i => rootCoeff P (i+1)*rootCoeff P (n-i))]
    ring

lemma constants (k : ℝ) :
    let K : ℝ⟦X⟧ := C k
    let a : ℝ⟦X⟧ := C ((k-1)/3)
    (3*a = K-1) ∧ (C (uParam (k-1) k) = 3*a^2+K) ∧ (C (vParam (k-1) k) = 2*a^3+a*K) := by
  dsimp only
  have h₁ : (3:ℝ)*((k-1)/3)=k-1 := by ring
  have h₂ : uParam (k-1) k=3*((k-1)/3)^2+k := by unfold uParam; ring
  have h₃ : vParam (k-1) k=2*((k-1)/3)^3+((k-1)/3)*k := by unfold vParam; ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, map_ofNat, map_sub, map_one] using congrArg (C (R:=ℝ)) h₁
  · rw [h₂, map_add, map_mul, map_pow, map_ofNat]
  · rw [h₃, map_add, map_mul, map_mul, map_pow, map_ofNat]

lemma param_exists (k : ℝ) (hk : 0 < k) :
    ∃ y : ℝ⟦X⟧, constantCoeff y = 1 ∧
      coordinate (k-1) k = -C k * (X*y) - C ((k-1)/3) := by
  let p := C (-k⁻¹) * (coordinate (k-1) k + C ((k-1)/3))
  have hp : constantCoeff p = 0 := by simp [p, coordinate_origin]; right; ring
  have hs : constantCoeff (derivative p) = 1 := by
    simp only [p, Derivation.leibniz, smul_eq_mul, map_add, derivative_C, add_zero, mul_zero,
      map_mul, constantCoeff_C, coordinate_initial]
    field_simp
  obtain ⟨y,hy⟩ := X_dvd_iff.mpr hp
  refine ⟨y, ?_, ?_⟩
  · rw [hy] at hs
    simpa [Derivation.leibniz] using hs
  · have hn : -C k * C (-k⁻¹) = (1:ℝ⟦X⟧) := by
      rw [← map_neg, ← map_mul, neg_mul_neg, mul_inv_cancel₀ hk.ne', map_one]
    rw [← hy]
    unfold p
    rw [← mul_assoc, hn]
    ring


lemma param_equations (k : ℝ) (hk : 0 < k) (p : ℝ⟦X⟧)
    (hp : coordinate (k-1) k = -C k * p - C ((k-1)/3)) :
    let D := derivative p
    let K : ℝ⟦X⟧ := C k
    let V := vSeries (k-1) k
    X * D^2 = p - (K-1)*p^2 - K*p^3 ∧
    D + 2*X*derivative D = 1 - 2*(K-1)*p - 3*K*p^2 ∧
    (4*V-2*(K-1)-2*K*p) * D^2 = derivative D * (D + X*derivative D) := by
  let K : ℝ⟦X⟧ := C k
  let D := derivative p
  let a : ℝ⟦X⟧ := C ((k-1)/3)
  have hn : K ≠ 0 := by
    intro hz
    exact hk.ne' (by simpa [K] using congrArg constantCoeff hz)
  have ha := coordinate_first (k-1) k
  have hb := coordinate_ode (k-1) k
  have hr := regularization (k-1) k hk.ne'
  obtain ⟨hd,hu,hv⟩ := constants k
  change 3*a = K-1 at hd
  change C (uParam (k-1) k) = 3*a^2+K at hu
  change C (vParam (k-1) k) = 2*a^3+a*K at hv
  dsimp only at ha hb hr
  rw [← show uParam (k-1) k = (k-1)^2/3+k from rfl] at hr
  simp only [hp, map_sub, Derivation.leibniz, smul_eq_mul, map_neg,
    derivative_C, neg_zero, mul_zero, add_zero, sub_zero, hu, hv] at ha hb hr
  have he : D + 2*X*derivative D = 1-2*(K-1)*p-3*K*p^2 := by
    rw [← hd]
    apply mul_left_cancel₀ hn
    unfold D K a at *
    linear_combination -hb
  refine ⟨?_, he, ?_⟩
  · change X * D^2 = p - (K-1)*p^2 - K*p^3
    rw [← hd]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    unfold D K a at *
    linear_combination ha
  · have hs : (3*(-K*p-a)^2-(3*a^2+K)) = -K * (D+2*X*derivative D) := by
      rw [he, ← hd]
      ring
    change (4*vSeries (k-1) k-2*(K-1)-2*K*p)*D^2 =
      derivative D * (D + X*derivative D)
    rw [← hd]
    rw [hs] at hr
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by intro hz; have hh := congrArg constantCoeff hz; norm_num [map_ofNat] at hh : (4:ℝ⟦X⟧) ≠ 0)
      X_ne_zero) (pow_ne_zero 2 hn))
    unfold K D a at *
    linear_combination hr


lemma derivative_two : derivative (2:ℝ⟦X⟧) = 0 := derivative_C (r:= (2:ℝ))
lemma derivative_three : derivative (3:ℝ⟦X⟧) = 0 := derivative_C (r:= (3:ℝ))

lemma zeroth (k : ℝ) (H p : ℝ⟦X⟧) (hz : constantCoeff H = 1) (hs : H^2 = derivative p)
    (hb : derivative p + 2*X*derivative (derivative p) =
        1 - 2*(C k-1)*p - 3*C k*p^2)
    (hr : (4*vSeries (k-1) k-2*(C k-1)-2*C k*p) * (derivative p)^2 =
      derivative (derivative p) * (derivative p + X*derivative (derivative p))) :
    gaugeOp k H = -(C k) * H * p := by
  have hc := congrArg derivative hb
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, derivative_pow,
    derivative_X, derivative_C, derivative_two, derivative_three, derivative_one] at hc
  norm_num at hc
  rw [← hs] at hc hr
  simp only [derivative_pow, Derivation.leibniz, smul_eq_mul] at hc hr
  norm_num at hc hr
  simp only [derivative_two] at hc
  have hn : (4:ℝ⟦X⟧) * H^3 ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    norm_num [hz,map_ofNat] at he
  apply mul_left_cancel₀ hn
  unfold gaugeOp
  linear_combination H^2 * hc + hr


lemma pow_first (p : ℝ⟦X⟧) (n : ℕ) :
    p * derivative (p^n) = n*p^n*derivative p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow, Nat.add_sub_cancel, pow_succ]
    ring

lemma pow_second (p : ℝ⟦X⟧) (n : ℕ) :
    p^2 * derivative (derivative (p^n)) =
      n*((n:ℝ⟦X⟧)-1)*p^n*(derivative p)^2+n*p*p^n*derivative (derivative p) := by
  have h := pow_first p n
  have hd := congrArg derivative h
  simp only [Derivation.leibniz, smul_eq_mul,
    show derivative (n:ℝ⟦X⟧) = 0 from derivative_C (r:=(n:ℝ))] at hd
  linear_combination p*hd + (((n:ℝ⟦X⟧)-1)*derivative p)*h

lemma gauge_shift (H p : ℝ⟦X⟧) (hs : H^2 = derivative p) :
    2*derivative H * derivative p = H*derivative (derivative p) := by
  rw [← hs, derivative_pow]
  norm_num
  ring

set_option maxHeartbeats 600000 in
lemma gauge_apply (k : ℝ) (H p : ℝ⟦X⟧) (hn : p ≠ 0) (hs : H^2 = derivative p)
    (ha : X * (derivative p)^2 = p - (C k-1)*p^2 - C k*p^3)
    (hb : derivative p + 2*X*derivative (derivative p) = 1-2*(C k-1)*p-3*C k*p^2)
    (hz : gaugeOp k H = -(C k)*H*p) (n : ℕ) :
    gaugeOp k (H*p^n) =
      C (-k*((n:ℝ)+1)^2) * (H*p^(n+1)) + C ((1-k)*(n:ℝ)*(n+1)) * (H*p^n) +
      C ((n:ℝ)^2) * (H*p^(n-1)) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  have he : (n:ℝ⟦X⟧)^2 * p^2 * p^(n-1) = n^2 * p * p^n := by
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
  simp only [map_mul, map_neg, map_add, map_pow, map_natCast, map_sub, map_one, pow_succ p n]
  unfold gaugeOp at *
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  linear_combination (p^2*p^n)*hz + (X*H)*pow_second p n +
    (2*X*p*derivative H + H*p)*pow_first p n + (X*n*p*p^n)*gauge_shift H p hs +
    (H*n*p*p^n)*hb + (H*n*((n:ℝ⟦X⟧)-1)*p^n)*ha - H*he


end GaugeODE
open GaugeODE

/-- A triangular basis of formal series, normalized on the diagonal,
intertwining the cubic monomial action with the radial differential operator. -/
theorem gauge_exists (k : ℝ) (hk : 0 < k) :
    ∃ H y : ℝ⟦X⟧, constantCoeff H = 1 ∧ constantCoeff y = 1 ∧ ∀ n : ℕ,
      gaugeOp k (H*(X*y)^n) =
        C (-k*((n:ℝ)+1)^2) * (H*(X*y)^(n+1)) +
        C ((1-k)*(n:ℝ)*(n+1)) * (H*(X*y)^n) +
        C ((n:ℝ)^2) * (H*(X*y)^(n-1)) := by
  obtain ⟨y,hy,hc⟩ := param_exists k hk
  have hs : constantCoeff (derivative (X*y)) = 1 := by simp [Derivation.leibniz, hy]
  obtain ⟨H,h0,hh⟩ := root_exists _ hs
  have hn : X*y ≠ 0 := by
    intro he
    rw [he, map_zero, map_zero] at hs
    exact zero_ne_one hs
  obtain ⟨ha,hb,hr⟩ := param_equations _ hk _ hc
  exact ⟨H,y,h0,hy,gauge_apply _ H (X*y) hn hh ha hb (zeroth _ _ _ h0 hh hb hr)⟩

end
end TraceAudit
