/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockProved

/-! The second transverse family is the geodesic straightening of the
actual first family after the specified positive annular turns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation LiZhongQC


variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}

include hg hgenus in
/-- The whole marked loop, with its original direction and multiplicity,
is freely homotopic to a genuine simple geodesic on the same model. -/
theorem exists_simple_geodesic_of_homeomorph
    (τ : OriginalClosedGeodesic M)
    (hτ : Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X))
    (e : X ≃ₜ X) :
    ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      FreelyHomotopic ⟨e τ.toLoop.1, τ.toLoop.2.map e.continuous⟩ r.toLoop := by
  let := R.compactSpace
  obtain ⟨c, _, hfree⟩ := τ.exists_essentialSimpleCircle hτ
  obtain ⟨r, hr, hsimple⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus
    (c.mapHomeomorph e)
  exact ⟨r, hsimple, s30b_fh_trans (s30b_fh_symm (s30b_fh_map e.continuous hfree)) hr⟩

include hg hgenus in
/-- Given one simple transverse family, realize the requested second
family by twisting and straightening. No equivariance of representatives
or auxiliary length equation is required. -/
theorem OriginalFNRealization.exists_threeBlockData_of_transversals
    (D₀ : OriginalFNRealization M inc)
    (hA : ∀ j, ∃ A : OriginalFNCuffAnnulus (D₀.cuff j), OriginalFNPositiveAnnulus R A.map)
    (hT : ∀ j, ∃ τ : OriginalClosedGeodesic M,
      Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range τ.curve ⊆ (D₀.component ((inc.copy (j, 0)).1)).val ∪ range (D₀.cuff j).curve ∪
        (D₀.component ((inc.copy (j, 1)).1)).val ∧
      range τ.curve ≠ range (D₀.cuff j).curve ∧
      (range τ.curve ∩ range (D₀.cuff j).curve).Nonempty) :
    Nonempty (OriginalFNThreeBlockData D₀) := by
  choose A hpos using hA
  choose τ hτ hs hn hm using hT
  choose r hr hfree using fun j =>
    exists_simple_geodesic_of_homeomorph R hg hgenus (τ j) (hτ j) (A j).twist
  exact ⟨⟨A, hpos, τ, r, hτ, hr, hs, hn, hm, hfree⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
