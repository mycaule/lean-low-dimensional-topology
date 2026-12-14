/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeams

/-! Assemble the original FN realization from actual global cuffs, all
actual complement components and their actual intrinsic pants. Every seam
and every original seam property is produced by the shortest-seam theorem.
Constructing the intrinsic pants and their marked closed comparisons remains
a separate geometric existence problem; no seam hypothesis is an input here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

namespace OriginalFNRealization

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    (inc : OriginalFNCuffIncidence g)

/-- Given the actual global cuff system, all actual complement components
and their specified original intrinsic pants, construct a complete original
FN realization. The seams, strict interiors, regular inward orthogonal germs
and minima against all original rectifiable competitors are all produced. -/
def ofIntrinsicPants
    (cuff : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (simple : ∀ j, Function.Injective ((cuff j).periodic.lift : AddCircle (1 : ℝ) → X))
    (distinct : Function.Injective (fun j => range (cuff j).curve))
    (decomposing : IsGeodesicDecomposingSystem M (range (fun j => range (cuff j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (cuff j).curve))})
    (pants : ∀ a, OriginalFNIntrinsicPants M (component a).val
      (fun i => cuff (inc.copy.symm (a, i)).1)) : OriginalFNRealization M inc := by
  classical
  have hs (s : Fin (3 * g - 3) × Fin 2) :=
    (pants (inc.copy s).1).exists_shortest_orthogonal_c1_seam
      (inc.copy s).2 (inc.other s) (inc.other_ne s).symm
  choose seam hgeo hclosed hinterior hstart hend hstartorth hendorth hminimal using hs
  exact
    { cuff := cuff
      simple := simple
      distinct := distinct
      decomposing := decomposing
      component := component
      pants := pants
      seam := seam
      seam_geodesic := hgeo
      seam_closed := hclosed
      seam_interior := hinterior
      seam_start := hstart
      seam_end := hend
      seam_start_orthogonal := hstartorth
      seam_end_orthogonal := hendorth
      seam_minimal := hminimal }

/-- The seam construction retains the given global cuff clocks literally. -/
theorem ofIntrinsicPants_cuff
    (cuff : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (simple : ∀ j, Function.Injective ((cuff j).periodic.lift : AddCircle (1 : ℝ) → X))
    (distinct : Function.Injective (fun j => range (cuff j).curve))
    (decomposing : IsGeodesicDecomposingSystem M (range (fun j => range (cuff j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (cuff j).curve))})
    (pants : ∀ a, OriginalFNIntrinsicPants M (component a).val
      (fun i => cuff (inc.copy.symm (a, i)).1)) :
    (ofIntrinsicPants inc cuff simple distinct decomposing component pants).cuff = cuff := rfl

/-- The same construction retains the entire given component enumeration. -/
theorem ofIntrinsicPants_component
    (cuff : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (simple : ∀ j, Function.Injective ((cuff j).periodic.lift : AddCircle (1 : ℝ) → X))
    (distinct : Function.Injective (fun j => range (cuff j).curve))
    (decomposing : IsGeodesicDecomposingSystem M (range (fun j => range (cuff j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (cuff j).curve))})
    (pants : ∀ a, OriginalFNIntrinsicPants M (component a).val
      (fun i => cuff (inc.copy.symm (a, i)).1)) :
    (ofIntrinsicPants inc cuff simple distinct decomposing component pants).component = component := rfl

/-- The actual intrinsic models and all three prescribed cuff copies are
retained literally, including when distinct copies share a global image. -/
theorem ofIntrinsicPants_pants
    (cuff : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (simple : ∀ j, Function.Injective ((cuff j).periodic.lift : AddCircle (1 : ℝ) → X))
    (distinct : Function.Injective (fun j => range (cuff j).curve))
    (decomposing : IsGeodesicDecomposingSystem M (range (fun j => range (cuff j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (cuff j).curve))})
    (pants : ∀ a, OriginalFNIntrinsicPants M (component a).val
      (fun i => cuff (inc.copy.symm (a, i)).1)) :
    (ofIntrinsicPants inc cuff simple distinct decomposing component pants).pants = pants := rfl

end OriginalFNRealization
end LowDimensionalTopology.Geometry.Teichmuller
