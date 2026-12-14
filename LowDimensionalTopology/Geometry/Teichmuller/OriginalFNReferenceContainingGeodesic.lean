/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenCuffAssembly
public import LowDimensionalTopology.Geometry.Teichmuller.ClosedDecomposingSystemCardinalities

/-! # A complete original FN reference containing any given simple cuff

The source concerns oriented simple closed geodesics with one full traversal.
Under exactly that simplicity requirement, extend the singleton to a maximal
family, recognize and count all its actual pants, and assemble the original
FN data while retaining the prescribed geodesic as an equal labelled record.
No reference, recognition, incidence or shortest-seam data are assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- A given original simple single-traversal geodesic belongs, literally,
to a complete original FN reference on the same closed hyperbolic model. -/
theorem originalFNReferenceContainingSimpleGeodesic_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    Unproved.Teichmuller.OriginalFNReferenceContainingGeodesic R g M q := by
  exact original_fn_reference_containing_geodesic_of_maximal_pants R hg hgenus
    (fun _ hL P hP => hL.isHyperbolicPairOfPants_of_mem R hg hgenus P hP) q hq

/-- The exact original reference predicate has precisely the source's
simplicity requirement. Non-simple or multiple-traversal records cannot be
literal cuffs of such a reference. -/
theorem originalFNReferenceContainingGeodesic_iff_simple
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M) :
    Unproved.Teichmuller.OriginalFNReferenceContainingGeodesic R g M q ↔
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
  constructor
  · rintro ⟨inc, D, j, hq⟩
    rw [← hq]
    exact D.simple j
  · exact originalFNReferenceContainingSimpleGeodesic_proved R hg hgenus q

end LowDimensionalTopology.Geometry.Teichmuller
