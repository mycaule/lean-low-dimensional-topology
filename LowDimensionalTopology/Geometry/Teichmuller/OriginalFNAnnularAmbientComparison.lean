/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedFiniteQuotient
public import LowDimensionalTopology.Geometry.Fuchsian.OriginalLabelledClosedPantsCore
public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedPantsAmbientChart
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPositiveClosedPantsEmbedding
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnnularPantsBoundaryGerms

/-! The actual prescribed annular pants have labelled standard comparisons
on neighbourhoods of their whole closed cores, including both sides of
each original boundary. Every chart is produced from the actual annular
signature and its labelled boundary census. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Mobius

/-- Actual annular mirror data produce a whole ambient comparison with
the literal standard closed pants and its original labelled boundary. -/
theorem exists_annular_labelled_closed_pants_ambient_chart
    (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (C : Fin 3 → Set (MobiusDomainQuotient
      (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData.domain))
    (hC : Function.Injective C)
    (hcensus : range C = {T | ∃ z ∈ frontier (originalFiniteAnnularPantsCore E r x hE hr hin hout),
      connectedComponentIn (frontier (originalFiniteAnnularPantsCore E r x hE hr hin hout)) z = T}) :
    let U := originalFiniteAnnularPantsCore E r x hE hr hin hout
    ∃ (e : closure U ≃ₜ pantsClosedPlanarRegion)
      (Φ : OpenPartialHomeomorph (MobiusDomainQuotient
        (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData.domain) ℂ),
      closure U ⊆ Φ.source ∧
      (∀ q : closure U, Φ q.val = (e q).val) ∧
      pantsClosedPlanarRegion ⊆ Φ.target ∧
      Φ.IsImage (closure U) pantsClosedPlanarRegion ∧
      Φ.IsImage U pantsPlanarRegion ∧
      ∀ (i : Fin 3) (q : closure U), q.val ∈ C i ↔ (e q).val ∈ pantsModelBoundaryCircle i := by
  dsimp only
  let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let M := originalFiniteAnnularPantsModel E r x hE hr hin hout
  let U := originalFiniteAnnularPantsCore E r x hE hr hin hout
  obtain ⟨e₀, G, hG, hpoint, hlabel⟩ := threeBoundaryClosedCore_exists_labelled_ambient_embedding
    (annularPair_originalNielsenSignature E r x hE hr hin hout) C hC hcensus
  let e := (Homeomorph.setCongr (closure_threeBoundaryOpenCore P hNE)).trans e₀
  have he (q : closure U) : G q.val = ((e q).val : Mobius.ExtendedComplex) :=
    hpoint ((Homeomorph.setCongr (closure_threeBoundaryOpenCore P hNE)) q)
  obtain ⟨Φ, hs, hΦ, ht, hcl, hopen, _hglobal⟩ := exists_closed_pants_ambient_chart
    (threeBoundaryQuotientRiemannSurface P) U e G hG he
  have hreg : interior (closure U) = U := by
    apply M.halfPlaneCover_surjective.preimage_injective
    rw [M.halfPlaneCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
      M.halfPlaneCover_covering.continuous,
      M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        M.halfPlaneCover_covering.continuous]
    exact (annularPair_actual_halfPlane_boundary_germs E r x hE hr hin hout).2.1
  rw [hreg] at hopen
  exact ⟨e, Φ, hs, hΦ, ht, hcl, hopen,
    fun i q => hlabel i ((Homeomorph.setCongr (closure_threeBoundaryOpenCore P hNE)) q)⟩

/-- The same actual annular comparison and its whole ambient chart can
be chosen positive for the original complex orientation, keeping every
label and the whole open-source square with the selected sphere embedding. -/
theorem exists_positive_annular_labelled_pants_ambient_chart
    (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (C : Fin 3 → Set (MobiusDomainQuotient
      (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData.domain))
    (hC : Function.Injective C)
    (hcensus : range C = {T | ∃ z ∈ frontier (originalFiniteAnnularPantsCore E r x hE hr hin hout),
      connectedComponentIn (frontier (originalFiniteAnnularPantsCore E r x hE hr hin hout)) z = T}) :
    let U := originalFiniteAnnularPantsCore E r x hE hr hin hout
    let S := threeBoundaryQuotientRiemannSurface
      (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    let := S.t2Space
    let := S.toRiemannAtlas.toChartedSpace
    let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
    ∃ (e : closure U ≃ₜ pantsClosedPlanarRegion)
      (Φ : OpenPartialHomeomorph (MobiusDomainQuotient
        (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData.domain) ℂ)
      (G : C(MobiusDomainQuotient
        (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData.domain, OnePoint ℂ))
      (hG : IsOpenEmbedding G),
      closure U ⊆ Φ.source ∧
      (∀ q : closure U, Φ q.val = (e q).val) ∧
      pantsClosedPlanarRegion ⊆ Φ.target ∧
      Φ.IsImage (closure U) pantsClosedPlanarRegion ∧
      Φ.IsImage U pantsPlanarRegion ∧
      (∀ z ∈ Φ.source, (Φ z : OnePoint ℂ) = G z) ∧
      sphereRiemannSurface.complexHomologicalOrientation.comap hG =
        S.complexHomologicalOrientation ∧
      ∀ (i : Fin 3) (q : closure U), q.val ∈ C i ↔ (e q).val ∈ pantsModelBoundaryCircle i := by
  dsimp only
  let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
  let M := originalFiniteAnnularPantsModel E r x hE hr hin hout
  let U := originalFiniteAnnularPantsCore E r x hE hr hin hout
  obtain ⟨e₀, G, hG, hpoint, hlabel⟩ := threeBoundaryClosedCore_exists_labelled_ambient_embedding
    (annularPair_originalNielsenSignature E r x hE hr hin hout) C hC hcensus
  let e := (Homeomorph.setCongr (closure_threeBoundaryOpenCore P hNE)).trans e₀
  have he (q : closure U) : G q.val = ((e q).val : Mobius.ExtendedComplex) :=
    hpoint ((Homeomorph.setCongr (closure_threeBoundaryOpenCore P hNE)) q)
  let := (threeBoundaryQuotientRiemannSurface P).t2Space
  let := (threeBoundaryQuotientRiemannSurface P).toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  obtain ⟨e', Φ, G', hG', he', hs, hΦ, ht, hcl, hopen, hglobal, hpos⟩ :=
    exists_positive_closed_pants_ambient_chart (threeBoundaryQuotientRiemannSurface P) U e G hG he
  have hreg : interior (closure U) = U := by
    apply M.halfPlaneCover_surjective.preimage_injective
    rw [M.halfPlaneCover_covering.isOpenMap.preimage_interior_eq_interior_preimage
      M.halfPlaneCover_covering.continuous,
      M.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        M.halfPlaneCover_covering.continuous]
    exact (annularPair_actual_halfPlane_boundary_germs E r x hE hr hin hout).2.1
  rw [hreg] at hopen
  exact ⟨e', Φ, G', hG', hs, hΦ, ht, hcl, hopen, hglobal, hpos,
    fun i q => (hlabel i ((Homeomorph.setCongr (closure_threeBoundaryOpenCore P hNE)) q)).trans
      (he' i q).symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
