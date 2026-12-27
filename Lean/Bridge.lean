module
public import TraceAudit
public import GaugeTop
public import GaugePower
public import GaugeStep
public import GaugeUnit
public import BandTrace

@[expose] public section
noncomputable section
namespace TraceAudit
open HeunBand Finset
set_option maxHeartbeats 2000000

theorem bernoulli_radial (j : ℕ) {k : ℝ} (hk : 0 < k) :
    mean (twalk k 1 j 0) = logCoeff j k := by
  obtain ⟨H,y,hh,hy,hg⟩ := TraceAudit.gauge_exists k hk
  obtain ⟨U,hu,hcoeff⟩ := Direct.gauge_exists H y hh hy
  obtain ⟨W,huw,hwu⟩ := Direct.prod_inverse U hu
  have step : Direct.times 0 U (Direct.pot (potential (k-1) k)) =
      Direct.times 1 (Direct.top k) U := by
    funext r
    rw [Direct.times_pot,Direct.to_top]
    simpa only [Nat.cast_zero,sub_zero,Int.cast_natCast] using gauge_step k U H y hcoeff hg r
  have left : Direct.times 0 U W = Direct.rowPow (Direct.top k) 0 := by
    funext r
    simpa only [Direct.times,Direct.rowPow,Direct.prod,Nat.cast_zero,sub_zero] using huw r
  have right : Direct.times 0 W U = Direct.rowPow (Direct.top k) 0 := by
    funext r
    simpa only [Direct.times,Direct.rowPow,Direct.prod,Nat.cast_zero,sub_zero] using hwu r
  rw [← Direct.top_eq, Direct.conjugate_mean _ _ U W step left right,Direct.direct_log]

theorem actual_logCoeff (j : ℕ) {k : ℝ} (hk : 0 < k) :
    normalB (supportBox j) (normalCoeff j) k =
      ∑ h ∈ range (j/2+1), (mixed j h : ℝ) * (k-1)^(j-2*h) * k^h :=
  (normalB_mean j hk).trans (bernoulli_radial j hk)

theorem integral_scalar (j : ℕ) {k : ℝ} (hk : 0 < k) :
    heunIntegral j k = scalarTrace j (supportBox j) (normalCoeff j) k := by
  rw [heunIntegral_formula j hk,bernoulli_radial j hk,scalarTrace]

def Classification (j : ℕ) (k M : ℝ) : Prop :=
  ((∃ q : ℚ, M = (q:ℝ)) ↔ k = 1 ∧ Odd j) ∧
    (Transcendental ℚ M ↔ ¬(k = 1 ∧ Odd j))

theorem integral_classification (j : ℕ) {k : ℝ} (hk : 0 < k) (halg : IsAlgebraic ℚ k) :
    Classification j k (heunIntegral j k) := by
  rw [integral_scalar j hk]
  exact scalarClassification _ _ _ hk halg

end TraceAudit
