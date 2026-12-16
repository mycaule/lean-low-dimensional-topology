/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticMarkedTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedChoiceIndependence

/-! The original full BV phase is independent of the marked
representative. The actual analytic equivalence transports an entire
original realization and its marked correspondence, after which actual
choice independence in the specified target model applies. Neither a
preferred realization nor a preassigned seam transport is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- Compatible original realizations at any two equivalent actual
marked targets have the same full BV phases. All target image geometry
and its original marked correspondence are constructed internally. -/
theorem OriginalFNMarkedTransport.phase_eq_of_equivalent
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m n : MarkedRiemannSurface.{0,0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {P : HyperbolicSurfaceModel n.surface.toRiemannSurface}
    {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ n E)
    (hmn : MarkedRiemannSurface.Equivalent m n) (j : Fin (3 * g - 3)) :
    D.phase j = E.phase j := by
  obtain ⟨e, he, hmark⟩ := hmn
  obtain ⟨C⟩ := D.exists_analytic_construction P e he
  let v : OriginalFNMarkedTransport D₀ n C.realization :=
    OriginalFNAnalyticConstruction.markedTransport t C hmark
  exact (C.phase_eq j).symm.trans (v.phase_eq_of_same_marked u j)

/-- The entire original `hrep` clause holds for every existing geometric
family. Its literal BV phases descend to the original marked equivalence
classes, without assuming a geometry or phase certificate for equivalent
representatives. Family existence and real analyticity remain separate. -/
theorem originalFNGeometricFamily_representative_independent
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc) (A : OriginalFNGeometricFamily hA D₀) :
    ∀ m n : MarkedRiemannSurface.{0,0} R, MarkedRiemannSurface.Equivalent m n →
      ∀ j, (A m).1.phase j = (A n).1.phase j := by
  intro m n hmn j
  exact (A m).2.phase_eq_of_equivalent (A n).2 hmn j

end LowDimensionalTopology.Geometry.Teichmuller
