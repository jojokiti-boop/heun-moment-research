module
public import Kernels

@[expose] public section
noncomputable section
namespace TraceAudit
open MeasureTheory Set Filter Topology

/-- Graph on representatives regular up to both endpoints.
This describes the action on the regular domain, without choosing
any representative of a general L² element pointwise. -/
def RegularGraph (k : ℝ) (f g : Space) : Prop :=
  ∃ u : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u x ∧
    DifferentiableAt ℝ (fun z => z*(1-z)*(1+k*z)*deriv u z) x) ∧
    ContinuousOn (deriv (fun z => z*(1-z)*(1+k*z)*deriv u z)) (Icc (0:ℝ) 1) ∧
    (∀ᵐ x : I, f x = u x) ∧ (∀ᵐ x : I, g x = heunX k u x)

/-- Iterated graph on regular representatives. The intermediate vectors
are identified in L², so that no point value can affect the result. -/
def IterGraph (k : ℝ) : ℕ → Space → Space → Prop
  | 0, f, g => f=g
  | j+1, f, g => ∃ u, IterGraph k j f u ∧ RegularGraph k u g

/-- Almost-everywhere identity of continuous representatives implies
pointwise identity throughout the closed unit interval. -/
theorem regular_rep_eq {f : Space} {u v : ℝ → ℝ}
    (hu : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ v x)
    (hfu : ∀ᵐ x : I, f x = u x) (hfv : ∀ᵐ x : I, f x = v x) :
    EqOn u v (Icc (0:ℝ) 1) := by
  apply Measure.eqOn_Icc_of_ae_eq volume zero_ne_one
  · apply (ae_restrict_iff_subtype measurableSet_Icc).mpr
    have h : ∀ᵐ x : I, u x = v x := by
      filter_upwards [hfu,hfv] with x hx hy
      exact hx.symm.trans hy
    exact h
  · exact fun x hx => (hu x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hv x hx).continuousAt.continuousWithinAt

/-- Equality of the differential expressions even at the endpoints.
Inside the interval this is locality of the derivative. Continuity of
the two flux derivatives extends the equality to the endpoints. -/
theorem regular_expression_eq {k : ℝ} {u v : ℝ → ℝ} (he : EqOn u v (Icc (0:ℝ) 1))
    (hu : ContinuousOn (deriv (fun z => z*(1-z)*(1+k*z)*deriv u z)) (Icc (0:ℝ) 1))
    (hv : ContinuousOn (deriv (fun z => z*(1-z)*(1+k*z)*deriv v z)) (Icc (0:ℝ) 1)) :
    EqOn (heunX k u) (heunX k v) (Icc (0:ℝ) 1) := by
  have hd : EqOn (deriv u) (deriv v) (Ioo (0:ℝ) 1) :=
    (he.mono Ioo_subset_Icc_self).deriv isOpen_Ioo
  have hflux : EqOn (fun z => z*(1-z)*(1+k*z)*deriv u z)
      (fun z => z*(1-z)*(1+k*z)*deriv v z) (Ioo (0:ℝ) 1) :=
    fun x hx => congrArg (fun a => x*(1-x)*(1+k*x)*a) (hd hx)
  have hder := (hflux.deriv isOpen_Ioo).of_subset_closure hu hv
    Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset
  intro x hx
  rw [heunX, heunX, hder hx, he hx]

theorem regular_unique {k : ℝ} {f g h : Space} (hg : RegularGraph k f g)
    (hh : RegularGraph k f h) : g = h := by
  obtain ⟨u,hu,cu,hfu,hgu⟩ := hg
  obtain ⟨v,hv,cv,hfv,hhv⟩ := hh
  have he := regular_rep_eq (fun x hx => (hu x hx).1) (fun x hx => (hv x hx).1) hfu hfv
  have hd := regular_expression_eq he cu cv
  apply Lp.ext
  filter_upwards [hgu, hhv] with x hx hy
  exact hx.trans ((hd x.property).trans hy.symm)

theorem iter_unique {k : ℝ} {j : ℕ} {f g h : Space} (hg : IterGraph k j f g)
    (hh : IterGraph k j f h) : g = h := by
  induction j generalizing g h with
  | zero =>
    rw [IterGraph] at hg hh
    exact hg.symm.trans hh
  | succ j ih =>
    rw [IterGraph] at hg hh
    obtain ⟨u,hu,hu'⟩ := hg
    obtain ⟨v,hv,hv'⟩ := hh
    rw [ih hu hv] at hu'
    exact regular_unique hu' hv'

end TraceAudit
