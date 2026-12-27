module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
namespace TraceAudit
open Module Module.End Set Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
set_option maxHeartbeats 1400000

/-- A compact injective first operator has finite-dimensional eigenspaces even
at the exceptional value zero, where the eigenspace is trivial. -/
theorem compact_all_fibres (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (s : ℝ) :
    FiniteDimensional ℝ (eigenspace A.toLinearMap s) := by
  by_cases hz : s = 0
  · subst s
    have h : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
    rw [eigenspace_zero,h]
    infer_instance
  exact ContinuousLinearMap.finite_dimensional_eigenspace hc s hz

/-- Diagonalize the commuting symmetric operator on the whole fibre,
including repeated eigenvalues. -/
theorem fibre_diagonal (A B : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hB : IsSelfAdjoint B)
    (hab : ∀ x, A (B x) = B (A x)) (s : ℝ) :
    let V := eigenspace A.toLinearMap s
    ∃ e : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V,
    ∃ t : Fin (finrank ℝ V) → ℝ, ∀ j, B (e j) = t j • (e j : E) := by
  let V := eigenspace A.toLinearMap s
  let : FiniteDimensional ℝ V := compact_all_fibres A hc hi s
  have inv : ∀ x ∈ V, B.toLinearMap x ∈ V := by
    intro x hx
    have hx' : A x = s • x := mem_eigenspace_iff.mp hx
    apply mem_eigenspace_iff.mpr
    change A (B x) = s • B x
    rw [hab, hx',map_smul]
  have sym := hB.isSymmetric.restrict_invariant inv
  refine ⟨sym.eigenvectorBasis rfl,sym.eigenvalues rfl,?_⟩
  intro j
  exact congrArg (fun v : V => (v:E)) (sym.apply_eigenvectorBasis rfl j)

/-- Choose an eigenbasis of B in each A-eigenspace. Completeness in E
comes from the compact spectral theorem for A. -/
theorem joint_basis (A B : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hi : Function.Injective A) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hab : ∀ x, A (B x) = B (A x)) :
    ∃ w : Set E, ∃ e : HilbertBasis w ℝ E, ∃ a b : w → ℝ,
      ∀ n, a n ≠ 0 ∧ A (e n) = a n • e n ∧ B (e n) = b n • e n := by
  classical
  let V (s : ℝ) := eigenspace A.toLinearMap s
  let F (s : ℝ) := Fin (finrank ℝ (V s))
  choose v t ht using fibre_diagonal A B hc hi hB hab
  let z (p : Σ s, F s) : E := (v p.1 p.2 : E)
  have hz : Orthonormal ℝ z := hA.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun s => (v s).orthonormal)
  have hs : (⨆ s, V s) ≤ span ℝ (Set.range z) := by
    refine iSup_le fun s => ?_
    have key : (V s).subtype '' (Set.range (v s)) ⊆ Set.range z := by
      rintro _ ⟨x, ⟨j,rfl⟩,rfl⟩
      exact ⟨⟨s,j⟩,rfl⟩
    have h := Submodule.span_mono (R:=ℝ) key
    rw [← map_span, ← (v s).coe_toBasis, (v s).toBasis.span_eq, map_subtype_top] at h
    exact h
  have hp : (span ℝ (Set.range z))ᗮ = ⊥ := by
    exact eq_bot_mono (Submodule.orthogonal_le hs)
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hA.isSymmetric)
  let d := Equiv.ofInjective z hz.linearIndependent.injective
  let e := HilbertBasis.mkOfOrthogonalEqBot hz hp
  refine ⟨Set.range z,e.reindex d, (fun n => (d.symm n).1),
    fun n => t (d.symm n).1 (d.symm n).2,?_⟩
  intro n
  rw [HilbertBasis.reindex_apply]
  have hm : ⇑e = z := HilbertBasis.coe_mkOfOrthogonalEqBot hz hp
  rw [hm]
  let p := d.symm n
  have ha : A (z p) = p.1 • z p := mem_eigenspace_iff.mp (v p.1 p.2).property
  refine ⟨?_,ha,ht p.1 p.2⟩
  intro hzero
  have h0 : p.1 = 0 := hzero
  rw [h0,zero_smul] at ha
  exact hz.ne_zero p (hi (ha.trans (map_zero A).symm))

end TraceAudit
