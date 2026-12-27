module
public import GreenFlux
public import BoundFlux

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology

/-- Absolute continuity on each closed interval in the open unit interval. -/
def InteriorAC (u : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 → AbsolutelyContinuousOnInterval u a b

/-- The maximal differential domain with two zero flux conditions.
The flux F is a locally absolutely continuous representative of P u'.
Only one-sided limits are prescribed, with no endpoint values of u or F imposed. -/
def MaximalZero (k : ℝ) (f g : Space) : Prop :=
  ∃ u F : ℝ → ℝ, (∀ᵐ x : I, f x = u x) ∧ InteriorAC u ∧ InteriorAC F ∧
    (∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
      F x = wt k x * deriv u x ∧ deriv F x = rep (potentialOp k f - g) x) ∧
    Tendsto F (𝓝[>] 0) (𝓝 0) ∧ Tendsto F (𝓝[<] 1) (𝓝 0)

lemma interior_of_ac {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1) :
    InteriorAC u := by
  intro a b ha hab hb
  apply hu.mono
  rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha.le hb.le

/-- On the open interval an a.e. derivative determines a locally AC function
up to one constant. The comparison is pointwise throughout the interior. -/
lemma interior_primitive_unique {u v : ℝ → ℝ} (hu : InteriorAC u) (hv : InteriorAC v)
    (hd : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), deriv u x = deriv v x) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0:ℝ) 1, u x = c + v x := by
  have hd' := (ae_restrict_iff' measurableSet_Ioo).mp hd
  have hpair (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
      u b - u a = v b - v a := by
    rw [← (hu a b ha hab hb).integral_deriv_eq_sub,
      ← (hv a b ha hab hb).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd'] with x hx hx'
    rw [uIoc_of_le hab.le] at hx'
    exact hx ⟨ha.trans hx'.1, hx'.2.trans_lt hb⟩
  refine ⟨u (1/2) - v (1/2), ?_⟩
  intro x hx
  rcases lt_trichotomy x (1/2) with h|h|h
  · linarith only [hpair x (1/2) hx.1 h (by norm_num)]
  · rw [h, sub_add_cancel]
  · linarith only [hpair (1/2) x (by norm_num) h hx.2]

lemma deriv_primitive_ae {q : ℝ → ℝ} (hq : IntegrableOn q (Icc (0:ℝ) 1)) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
      deriv (fun y => ∫ t in (0:ℝ)..y, q t) x = q x := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hq
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [h.ae_hasDerivAt_integral] with x hx hx'
  have hmem : x ∈ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hx'
  exact (hx hmem 0 (by simp)).deriv

lemma prim_ac (q : Space) : AbsolutelyContinuousOnInterval (prim q) 0 1 := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (rep_int q)
  exact h.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)

lemma prim_limits (q : Space) :
    Tendsto (prim q) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (prim q) (𝓝[<] 1) (𝓝 (prim q 1)) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0:ℝ)<1 by norm_num),
      ← nhdsWithin_Ioo_eq_nhdsLT (show (0:ℝ)<1 by norm_num)]
  constructor
  · have hz := ((prim_cont q) 0 (by simp)).mono Ioo_subset_Icc_self
    simpa [prim] using hz.tendsto
  · exact (((prim_cont q) 1 (by simp)).mono Ioo_subset_Icc_self).tendsto

/-- A locally AC flux with the indicated derivative and two zero limits is
the canonical primitive on the entire interior and its source has mean zero. -/
lemma flux_from_limits {F : ℝ → ℝ} (q : Space) (hF : InteriorAC F)
    (hd : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), deriv F x = rep q x)
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto F (𝓝[<] 1) (𝓝 0)) :
    EqOn F (prim q) (Ioo (0:ℝ) 1) ∧ prim q 1 = 0 := by
  have hder : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), deriv F x = deriv (prim q) x := by
    filter_upwards [hd, deriv_primitive_ae (rep_int q)] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨c,hc⟩ := interior_primitive_unique hF (interior_of_ac (prim_ac q)) hder
  obtain ⟨hp0,hp1⟩ := prim_limits q
  have hleft : F =ᶠ[𝓝[>] 0] (fun x => c + prim q x) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0:ℝ)<1 by norm_num)]
    filter_upwards [self_mem_nhdsWithin] with x hx using hc x hx
  have hz : c = 0 := by
    simpa using tendsto_nhds_unique (hp0.const_add c) (h0.congr' hleft)
  have he : EqOn F (prim q) (Ioo (0:ℝ) 1) := by
    intro x hx
    simpa [hz] using hc x hx
  have hright : F =ᶠ[𝓝[<] 1] prim q := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (show (0:ℝ)<1 by norm_num)]
    filter_upwards [self_mem_nhdsWithin] with x hx using he hx
  exact ⟨he, tendsto_nhds_unique hp1 (h1.congr' hright)⟩

/-- Exact equivalence of the primitive graph with the locally absolutely
continuous maximal graph satisfying the two separated zero flux conditions. -/
theorem domain_iff {k : ℝ} (hk : 0 < k) (f g : Space) :
    FluxGraph k f g ↔ MaximalZero k f g := by
  let q := potentialOp k f - g
  constructor
  · rintro ⟨hz,c,hf⟩
    have hi := flux_integrable hk q hz
    have hconst : LipschitzWith 0 (fun _ : ℝ => c) := by intro a b; simp
    have hca : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 :=
      hconst.lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨fun x => c + anti k q x, prim q, hf, interior_of_ac (hca.add (anti_ac hi)),
      interior_of_ac (prim_ac q), ?_, (prim_limits q).1, ?_⟩
    · filter_upwards [deriv_primitive_ae hi, deriv_primitive_ae (rep_int q),
        ae_restrict_mem measurableSet_Ioo] with x hx hy hmem
      refine ⟨?_, hy⟩
      rw [deriv_const_add, show deriv (anti k q) x = slopeF k q x from hx, slopeF,
        mul_div_cancel₀ _ (wt_pos hk hmem).ne']
    · have h : prim q 1 = 0 := hz
      simpa only [h] using (prim_limits q).2
  · rintro ⟨u,F,hf,hu,hF,hd,h0,h1⟩
    obtain ⟨he,hz⟩ := flux_from_limits q hF (hd.mono fun _ hx => hx.2) h0 h1
    have hi := flux_integrable hk q hz
    have hder : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), deriv u x = deriv (anti k q) x := by
      filter_upwards [hd, deriv_primitive_ae hi,
        ae_restrict_mem measurableSet_Ioo] with x hx hy hmem
      refine Eq.trans ?_ hy.symm
      unfold slopeF
      rw [← he hmem, hx.1, mul_comm, mul_div_cancel_right₀ _ (wt_pos hk hmem).ne']
    obtain ⟨c,hc⟩ := interior_primitive_unique hu (interior_of_ac (anti_ac hi)) hder
    have ha : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), u x = c + anti k q x := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hc x hx
    refine ⟨hz,c,?_⟩
    filter_upwards [hf, (ae_restrict_iff_subtype measurableSet_Icc).mp ha] with x hx hy
    exact hx.trans hy

end TraceAudit
