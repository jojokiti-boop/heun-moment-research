module
public import BandTrace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.CompactOpen

@[expose] public section
noncomputable section
namespace TraceAudit
open HeunBand MeasureTheory Set Finset
open scoped RealInnerProductSpace
abbrev I := unitInterval
abbrev Space : Type := Lp ℝ 2 (volume : Measure I)

def toH : C(I,ℝ) →L[ℝ] Space := ContinuousMap.toLp 2 volume ℝ
def kernelD (j : ℕ) (k : ℝ) (z : I × I) :=
  ((heunX k)^[j]) (kernelX k z.2) z.1

lemma continuous_kernelD (j : ℕ) {k : ℝ} (hk : 0 < k) : Continuous (kernelD j k) := by
  let v (z : I × I) := 1 + k * (z.1:ℝ)
  have hv (z : I × I) : 0 < v z :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le z.1.property.1)
  have cv : Continuous v := by unfold v; fun_prop
  have ct : Continuous (fun z : I × I => (z.2:ℝ)) := by fun_prop
  have h : kernelD j k = fun z : I × I =>
      ∑ p ∈ supportBox j, Polynomial.aeval k (normalCoeff j p.1 p.2) *
        (v z)^p.1 * dk p.2 (v z) z.2 := by
    funext z
    rw [kernelD,heunX_ordered j hk z.2.property _ (hv z),orderedFun]
    unfold atomV
    rw [ordered_normalAct,normalAct]
    refine sum_congr rfl fun p _ => ?_
    rw [iterated_dk _ (hv z) z.2.property]
  rw [h]
  apply continuous_finsetSum
  intro p _
  refine (continuous_const.mul (cv.pow _)).mul ?_
  unfold dk
  refine (continuous_const.mul (ct.pow _)).div ?_ ?_
  · unfold den
    fun_prop
  · intro z
    exact pow_ne_zero _ (den_pos (hv z) z.2.property).ne'

def sections (j : ℕ) {k : ℝ} (hk : 0 < k) : C(I,Space) :=
  toH.toContinuousMap.comp (ContinuousMap.curry
    (⟨kernelD j k,continuous_kernelD j hk⟩ : C(I × I,ℝ)))

lemma inner_toH (a b : C(I,ℝ)) : ⟪toH a, toH b⟫ = ∫ t : I, a t * b t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume a,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume b] with t ha hb
  rw [Real.inner_apply, toH, ha,hb]

def applySection (a : C(I,Space)) : Space →ₗ[ℝ] C(I,ℝ) where
  toFun f := ⟨fun x => ⟪a x, f⟫, a.continuous.inner continuous_const⟩
  map_add' f g := by ext; simp [inner_add_right]
  map_smul' c f := by ext; simp [inner_smul_right]

def kernelOp (j : ℕ) {k : ℝ} (hk : 0 < k) : Space →L[ℝ] Space :=
  toH.comp ((applySection (sections j hk)).mkContinuous ‖sections j hk‖ (by
    intro f
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((sections j hk).norm_coe_le_norm x) (norm_nonneg f))))

theorem kernelOp_inner (j r : ℕ) {k : ℝ} (hk : 0 < k) (f g : Space) :
    ⟪kernelOp j hk f,kernelOp r hk g⟫ =
      ∫ x : I, ⟪sections j hk x,f⟫ * ⟪sections r hk x,g⟫ :=
  inner_toH (applySection (sections j hk) f) (applySection (sections r hk) g)

theorem interval_as_unit (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, f x) = ∫ x : I, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,
    ←integral_subtype measurableSet_Icc f]

theorem sections_integral (j : ℕ) {k : ℝ} (hk : 0 < k) :
    k * (∫ x : I, ⟪sections j hk x, sections 0 hk x⟫) = heunIntegral j k := by
  rw [heunIntegral,interval_as_unit]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  let a : C(I,ℝ) := (⟨kernelD j k,continuous_kernelD j hk⟩ : C(I × I,ℝ)).curry x
  let b : C(I,ℝ) := (⟨kernelD 0 k,continuous_kernelD 0 hk⟩ : C(I × I,ℝ)).curry x
  change ⟪toH a,toH b⟫ = _
  rw [inner_toH,interval_as_unit]
  apply integral_congr_ae
  filter_upwards with t
  change _ * kernelX k t x = _ * kernelX k x t
  congr 1
  simp only [kernelX]
  ring_nf

end TraceAudit

