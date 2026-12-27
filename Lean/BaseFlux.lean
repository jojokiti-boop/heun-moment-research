module
public import Operator
@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

def wt (k x : ℝ) := x*(1-x)*(1+k*x)
def rep (f : Space) (x : ℝ) := if h : x ∈ Icc (0:ℝ) 1 then f ⟨x,h⟩ else 0
def prim (f : Space) (x : ℝ) := ∫ y in (0:ℝ)..x, rep f y
def slopeF (k : ℝ) (f : Space) (x : ℝ) := prim f x / wt k x
def anti (k : ℝ) (f : Space) (x : ℝ) := ∫ y in (0:ℝ)..x, slopeF k f y

theorem wt_pos {k x:ℝ} (hk:0<k) (hx:x ∈ Ioo (0:ℝ) 1) : 0 < wt k x := by
  unfold wt
  exact mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (pos_affine hk (Ioo_subset_Icc_self hx))

@[simp] lemma rep_subtype (f : Space) (x : I) : rep f x = f x := by
  simp [rep,x.property]

theorem rep_mem (f:Space) : MemLp (rep f) 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  rw [← map_comap_subtypeVal measurableSet_Icc,
    (MeasurableEmbedding.subtypeVal measurableSet_Icc).memLp_map_measure_iff]
  change MemLp (fun x : I => rep f x) 2 volume
  simp only [rep_subtype]
  exact Lp.memLp f

theorem rep_int (f:Space) : IntegrableOn (rep f) (Icc (0:ℝ) 1) :=
  (rep_mem f).integrable (by norm_num)

theorem prim_cont (f:Space) : ContinuousOn (prim f) (Icc (0:ℝ) 1) := by
  rw [← uIcc_of_le zero_le_one]
  exact intervalIntegral.continuousOn_primitive_interval (by
    rw [uIcc_of_le zero_le_one]
    exact rep_int f)

lemma pot_mem (k:ℝ) (f:Space) : MemLp (fun x : I => k*(x:ℝ)*f x) 2 volume := by
  have hb : MemLp (fun x : I => k*(x:ℝ)) ⊤ volume := by
    apply MemLp.of_bound (by fun_prop) ‖k‖
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg x.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) x.property.2
  exact hb.fun_mul (Lp.memLp f)

def potentialOp (k:ℝ) : Space →ₗ[ℝ] Space where
  toFun f := (pot_mem k f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(pot_mem k (f+g)).coeFn_toLp,
      Lp.coeFn_add ((pot_mem k f).toLp _) ((pot_mem k g).toLp _),
      (pot_mem k f).coeFn_toLp,(pot_mem k g).coeFn_toLp,Lp.coeFn_add f g] with x a b c d e
    simp only [a,b,c,d,e,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(pot_mem k (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((pot_mem k f).toLp _),
      (pot_mem k f).coeFn_toLp,Lp.coeFn_smul c f] with x a b h d
    simp only [RingHom.id_apply,a,b,h,d,Pi.smul_apply,smul_eq_mul]
    ring

theorem potentialOp_ae (k:ℝ) (f:Space) :
    ∀ᵐ x : I, potentialOp k f x = k*(x:ℝ)*f x := (pot_mem k f).coeFn_toLp

def FluxGraph (k:ℝ) (f g:Space) : Prop :=
  prim (potentialOp k f - g) 1 = 0 ∧
    ∃ c:ℝ, ∀ᵐ x:I, f x=c+anti k (potentialOp k f - g) x

end TraceAudit
