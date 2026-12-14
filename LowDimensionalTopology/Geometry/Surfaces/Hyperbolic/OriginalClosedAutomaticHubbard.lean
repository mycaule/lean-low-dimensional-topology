/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedHyperbolicExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedHubbardPrescribedDecomposition

/-! The original prescribed Hubbard decomposition on any closed original
hyperbolic model, with the native genus witness supplied automatically. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

/-- Every maximal actual geodesic multicurve on the unchanged closed
hyperbolic model has the full original Hubbard decomposition body. -/
theorem closed_maximal_geodesicMulticurve_hubbardDecompositionBody_of_closed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {Y : Set (EssentialSimpleCircle X)} (hY : Maximal (IsGeodesicMulticurve M) Y) :
    HubbardDecompositionBody M Y := by
  obtain ⟨g, hg, hgenus⟩ := R.exists_hasGenus_ge_two_of_model M
  exact closed_maximal_geodesicMulticurve_hubbardDecompositionBody R hg hgenus hY

/-- Extend every prescribed actual circle literally on any closed
hyperbolic model, supplying finiteness and the full original body. -/
theorem IsGeodesicMulticurve.exists_hubbard_decomposition_of_closed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {F : Set (EssentialSimpleCircle X)} (hF : IsGeodesicMulticurve M F) :
    ∃ Y : Set (EssentialSimpleCircle X), F ⊆ Y ∧
      Maximal (IsGeodesicMulticurve M) Y ∧ Y.Finite ∧ HubbardDecompositionBody M Y := by
  obtain ⟨g, hg, hgenus⟩ := R.exists_hasGenus_ge_two_of_model M
  exact hF.exists_closed_hubbard_decomposition R hg hgenus

/-- The complete original prescribed Hubbard proposition holds on any
specified closed original hyperbolic model, with no genus input. -/
theorem hubbardFinitePrescribedDecomposition_of_closed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    HubbardFinitePrescribedDecomposition M := by
  obtain ⟨g, hg, hgenus⟩ := R.exists_hasGenus_ge_two_of_model M
  exact hubbardFinitePrescribedDecomposition_of_closed_genus R hg hgenus M

end LowDimensionalTopology.Geometry.Surfaces
