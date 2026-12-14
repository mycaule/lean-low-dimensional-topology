/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeInverseFunction

/-! A global analytic coordinate map between open sets from the analytic
inverse function theorem, keeping the literal function on the whole source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace


/-- An analytic bijection between the specified domains with surjective
differential in equal dimension has one analytic inverse on the full image. -/
theorem exists_analytic_openPartialHomeomorph_of_bijOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F} (f : E → F) (ho : IsOpen U)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hb : BijOn f U V) (ha : AnalyticOnNhd ℝ f U)
    (hs : ∀ x ∈ U, Function.Surjective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E F, e.source = U ∧ e.target = V ∧
      (e : E → F) = f ∧ AnalyticOnNhd ℝ (e.symm : F → E) V := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have he (x : E) (hx : x ∈ U) : ∃ A : E ≃L[ℝ] F, fderiv ℝ f x = A := by
    have hbij : Function.Bijective (fderiv ℝ f x) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr (hs x hx), hs x hx⟩
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv, ?_⟩
    ext1
    rfl
  have hopen : IsOpenMap (U.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    obtain ⟨A, hA⟩ := he x x.property
    have h : HasStrictFDerivAt f (A : E →L[ℝ] F) x := hA ▸ (ha x x.property).hasStrictFDerivAt
    change 𝓝 (f x) ≤ map (f ∘ (Subtype.val : U → E)) (𝓝 x)
    rw [← map_map, ho.isOpenEmbedding_subtypeVal.map_nhds_eq, h.map_nhds_eq_of_equiv]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hb.toPartialEquiv f U V) ha.continuousOn hopen ho
  refine ⟨e, rfl, rfl, rfl, ?_⟩
  intro y hy
  have hx : e.symm y ∈ U := e.map_target hy
  obtain ⟨A, hA⟩ := he (e.symm y) hx
  exact e.analyticAt_symm (i := A) hy (ha _ hx) hA

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
