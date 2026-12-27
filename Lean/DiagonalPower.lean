module
public import Diagonal
public import BandOrder

@[expose] public section
noncomputable section
namespace TraceAudit
open Set Filter MeasureTheory Topology intervalIntegral Polynomial

/-! Analytic application of the normal ordering. Smoothness is stated
with iterated ordinary derivatives only on the open positive half-line. -/

def SmoothPos (f : ℝ → ℝ) : Prop :=
  ∀ (i : ℕ) (v : ℝ), 0 < v → DifferentiableAt ℝ ((deriv^[i]) f) v

lemma SmoothPos.jet {f : ℝ → ℝ} (hf : SmoothPos f) (i : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt ((deriv^[i]) f) ((deriv^[i+1]) f v) v := by
  rw [Function.iterate_succ_apply']
  exact (hf i v hv).hasDerivAt

lemma smooth_h0 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : SmoothPos (h0 t) := by
  intro i v hv
  apply (HasDerivAt.differentiableAt (f' := dk (i+1) v t))
  apply (dk_deriv i hv ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact iterated_dk i hx ht

def heunX (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -deriv (fun z => z * (1-z) * (1+k*z) * deriv f z) x + k*x*f x

def fluxV (k : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  v * (v-1) * (k+1-v) * deriv f v

def heunV (k : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  -deriv (fluxV k f) v + (v-1)*f v

def kernelX (k t x : ℝ) := (1+k*x*t)⁻¹

def heunIntegral (j : ℕ) (k : ℝ) :=
  k * ∫ x in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
    ((heunX k)^[j]) (kernelX k t) x * kernelX k x t

theorem heun_affine {k : ℝ} (hk : 0 < k) {f g : ℝ → ℝ}
    (hfg : ∀ x, 0 < 1+k*x → f x = g (1+k*x))
    (hd : ∀ v, 0 < v → DifferentiableAt ℝ g v)
    (hf : ∀ v, 0 < v → DifferentiableAt ℝ (fluxV k g) v)
    {x : ℝ} (hx : 0 < 1+k*x) :
    heunX k f x = heunV k g (1+k*x) := by
  have ha (y : ℝ) : HasDerivAt (fun z => 1+k*z) k y := by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul k).const_add 1)
  have hj (y : ℝ) (hy : 0 < 1+k*y) : deriv f y = deriv g (1+k*y) * k := by
    apply HasDerivAt.deriv
    apply ((hd _ hy).hasDerivAt.comp y (ha y)).congr_of_eventuallyEq
    filter_upwards [(ha y).continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact hfg z hz
  have hh : HasDerivAt (fun z => z*(1-z)*(1+k*z)*deriv f z)
      (deriv (fluxV k g) (1+k*x)) x := by
    have hd' := ((hf _ hx).hasDerivAt.comp x (ha x)).div_const k
    rw [mul_div_cancel_right₀ _ hk.ne'] at hd'
    apply hd'.congr_of_eventuallyEq
    filter_upwards [(ha x).continuousAt.eventually (lt_mem_nhds hx)] with z hz
    dsimp only [Function.comp_apply, fluxV]
    rw [hj z hz]
    field_simp
    ring
  unfold heunX heunV
  rw [hh.deriv,hfg x hx]
  ring

open HeunBand

lemma deriv_ordered (k : ℝ) (j : ℕ) {v : ℝ} (F : ℝ → ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (h : ∀ r i, HasDerivAt (fun x => F x r i) (G r i) v) :
    HasDerivAt (fun x => ordered k j (F x)) (ordered k j G) v := by
  induction j generalizing F G with
  | zero => exact h 0 0
  | succ j ih =>
    apply ih (fun x => HeunBand.expand k (F x)) (HeunBand.expand k G)
    intro r i
    have a := (((h (r+1) i).const_mul (((r : ℝ)+1)^2)).add
      ((h (r+2) (i+1)).const_mul (2*r+3:ℝ))).add (h (r+3) (i+2))
    have b := (((h r i).const_mul ((r:ℝ)*(r+1))).add
      ((h (r+1) (i+1)).const_mul (2*r+2:ℝ))).add (h (r+2) (i+2))
    have c := (((h (r-1) i).const_mul ((r:ℝ)^2)).add
      ((h r (i+1)).const_mul (2*r+1:ℝ))).add (h (r+1) (i+2))
    exact ((a.sub (b.const_mul (k+2))).sub (h r i)).add (c.const_mul (k+1))

def atomV (f : ℝ → ℝ) (v : ℝ) (r i : ℕ) := v^r * ((deriv^[i]) f v)

def atomVD (f : ℝ → ℝ) (v : ℝ) (r i : ℕ) :=
  r * v^(r-1) * ((deriv^[i]) f v) + v^r * ((deriv^[i+1]) f v)

lemma deriv_atomV {f : ℝ → ℝ} (hf : SmoothPos f) {v : ℝ} (hv : 0 < v) (r i : ℕ) :
    HasDerivAt (fun x => atomV f x r i) (atomVD f v r i) v := by
  convert ((hasDerivAt_id' v).pow r).mul (hf.jet i hv) using 1
  · rfl
  simp only [atomVD, mul_one, Pi.pow_apply]

def fluxAtom (k : ℝ) (f : ℝ → ℝ) (v : ℝ) (r i : ℕ) :=
  (v-1)*(k+1-v) * ((r:ℝ) * atomV f v r i + atomV f v (r+1) (i+1))

lemma fluxAtom_eq (k : ℝ) (f : ℝ → ℝ) (v : ℝ) (r i : ℕ) :
    fluxAtom k f v r i = v*(v-1)*(k+1-v) * atomVD f v r i := by
  cases r <;> simp [fluxAtom,atomVD,atomV,pow_succ] <;> ring

set_option maxHeartbeats 1000000 in
lemma deriv_fluxAtom (k : ℝ) {f : ℝ → ℝ} (hf : SmoothPos f) {v : ℝ} (hv : 0 < v) (r i : ℕ) :
    HasDerivAt (fun x => fluxAtom k f x r i)
      ((v-1) * atomV f v r i - HeunBand.expand k (atomV f v) r i) v := by
  have h1 := ((hasDerivAt_id' v).sub_const 1).mul ((hasDerivAt_id' v).const_sub (k+1))
  have h2 := ((deriv_atomV hf hv r i).const_mul (r:ℝ)).add (deriv_atomV hf hv (r+1) (i+1))
  convert h1.mul h2 using 1
  · rfl
  cases r <;> simp only [HeunBand.expand, atomV, atomVD, Nat.cast_succ, Nat.cast_zero,
    Nat.succ_sub_one, Nat.zero_sub, pow_succ, pow_zero, Pi.mul_apply, Pi.add_apply] <;> ring

def orderedFun (k : ℝ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) := ordered k j (atomV f x)

lemma orderedFun_diff (k : ℝ) (j : ℕ) {f : ℝ → ℝ} (hf : SmoothPos f)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (orderedFun k j f) (ordered k j (atomVD f v)) v :=
  deriv_ordered k j _ _ (deriv_atomV hf hv)

lemma flux_ordered (k : ℝ) (j : ℕ) {f : ℝ → ℝ} (hf : SmoothPos f)
    {v : ℝ} (hv : 0 < v) :
    fluxV k (orderedFun k j f) v = ordered k j (fluxAtom k f v) := by
  unfold fluxV
  rw [(orderedFun_diff k j hf hv).deriv, ← ordered_mul]
  congr 1
  funext r i
  exact (fluxAtom_eq k f v r i).symm

lemma flux_ordered_diff (k : ℝ) (j : ℕ) {f : ℝ → ℝ} (hf : SmoothPos f)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fluxV k (orderedFun k j f))
      ((v-1) * orderedFun k j f v - orderedFun k (j+1) f v) v := by
  have h := deriv_ordered k j (fluxAtom k f)
    (fun r i => (v-1) * atomV f v r i - HeunBand.expand k (atomV f v) r i)
    (deriv_fluxAtom k hf hv)
  have he : ordered k j (fun r i => (v-1) * atomV f v r i -
      HeunBand.expand k (atomV f v) r i) =
      (v-1) * orderedFun k j f v - orderedFun k (j+1) f v := by
    unfold orderedFun
    have hs (a b : ℝ) : a - b = a + (-1)*b := by ring
    rw [ordered]
    simp_rw [hs]
    rw [ordered_add, ordered_mul, ordered_mul]
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with y hy
  exact flux_ordered k j hf hy

/-- Every power in the affine chart is the finite ordering computation. -/
theorem heun_ordered (k : ℝ) (j : ℕ) (f : ℝ → ℝ) (hf : SmoothPos f)
    (v : ℝ) (hv : 0 < v) :
    (heunV k)^[j] f v = ordered k j (fun r i => v^r * ((deriv^[i]) f v)) := by
  change _ = orderedFun k j f v
  induction j generalizing v with
  | zero => simp [orderedFun, ordered, atomV]
  | succ j ih =>
    have hg : (heunV k)^[j] f =ᶠ[𝓝 v] orderedFun k j f := by
      filter_upwards [Ioi_mem_nhds hv] with y hy
      exact ih y hy
    have hfl : fluxV k ((heunV k)^[j] f) =ᶠ[𝓝 v] fluxV k (orderedFun k j f) := by
      unfold fluxV
      filter_upwards [hg.deriv] with y hy
      rw [hy]
    rw [Function.iterate_succ_apply']
    rw [heunV]
    rw [hfl.deriv_eq, (flux_ordered_diff k j hf hv).deriv, hg.eq_of_nhds]
    ring

lemma heunX_ordered (j : ℕ) {k : ℝ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : 0 < 1+k*x) :
    (heunX k)^[j] (kernelX k t) x = orderedFun k j (h0 t) (1+k*x) := by
  induction j generalizing x with
  | zero => simp [kernelX, h0, den, orderedFun, ordered, atomV]
  | succ j ih =>
    rw [Function.iterate_succ_apply', heun_affine hk ih
      (fun _ hv => (orderedFun_diff k j (smooth_h0 ht) hv).differentiableAt)
      (fun _ hv => (flux_ordered_diff k j (smooth_h0 ht) hv).differentiableAt) hx]
    unfold heunV
    rw [(flux_ordered_diff k j (smooth_h0 ht) hx).deriv]
    ring

theorem heunIntegral_ordered (j : ℕ) {k : ℝ} (hk : 0 < k) :
    heunIntegral j k =
      k * ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ordered k j (fun r i => (1+k*x)^r * ((deriv^[i]) (h0 t) (1+k*x))) * h0 t (1+k*x) := by
  unfold heunIntegral
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hv := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le hx.1)
  dsimp only
  rw [heunX_ordered j hk ht x hv]
  have he : kernelX k x t = h0 t (1+k*x) := by
    unfold kernelX h0 den
    rw [add_sub_cancel_left]
    ring
  rw [he]
  rfl

end TraceAudit

