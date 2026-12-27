module
public import DiagonalPower
public import BandOrder

@[expose] public section
noncomputable section
namespace TraceAudit
open HeunBand Polynomial

/-- Specialization of the universal Leibniz ordering at the same
polynomial coefficients used in the band calculation. -/
theorem ordered_normalAct (k : ℝ) (j : ℕ) (f : ℝ → ℝ) (v : ℝ) :
    ordered k j (fun r i => v^r * ((deriv^[i]) f v)) =
      normalAct (supportBox j) (normalCoeff j) k f v := by
  have h := finite_order j (aeval k : ℚ[X] →ₐ[ℚ] ℝ).toRingHom
    (fun r i => v^r * ((deriv^[i]) f v))
  simpa only [normalAct, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    aeval_X, mul_assoc] using h

theorem normalB_mean (j : ℕ) {k : ℝ} (hk : 0 < k) :
    normalB (supportBox j) (normalCoeff j) k = mean (twalk k 1 j 0) :=
  normal_bridge_explicit hk.ne' j

theorem heunIntegral_diagonal (j : ℕ) {k : ℝ} (hk : 0 < k) :
    heunIntegral j k = diagonalIntegral (supportBox j) (normalCoeff j) k := by
  rw [heunIntegral_ordered j hk]
  simp only [ordered_normalAct, diagonalIntegral]

/-- The actual iterated differential kernel integral, with the logarithm
coefficient evaluated by the polynomial-band Bernoulli functional. -/
theorem heunIntegral_formula (j : ℕ) {k : ℝ} (hk : 0 < k) :
    heunIntegral j k = normalA (supportBox j) (normalCoeff j) k +
      mean (twalk k 1 j 0) * Real.log (1+k) := by
  rw [heunIntegral_diagonal j hk, integral_formula _ _ hk, normalB_mean j hk]

end TraceAudit
