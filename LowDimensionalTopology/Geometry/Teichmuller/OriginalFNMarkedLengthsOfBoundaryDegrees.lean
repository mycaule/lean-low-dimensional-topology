/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompatibleClosedComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedLengthsOfClosedComparisons

/-! Equal degrees of the actual reference and target boundary pairings
supply all corrected whole pieces and the complete positive marking on the
SAME literal target, in its SAME native model and original incidence.
The degree equality is explicit; no compatible piece map is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R₀ : ClosedRiemannSurface X}
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M₀ inc)

section Target
variable {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
    (C₀ : ∀ a, closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion)
    (C₁ : ∀ a, closure (U a) ≃ₜ pantsClosedPlanarRegion)
    (κ₀ : ∀ s : Fin (3 * g - 3) × Fin 2,
      Circle ≃ₜ range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2))
    (κ₁ : ∀ s : Fin (3 * g - 3) × Fin 2,
      Circle ≃ₜ range (originalPantsCuffParameter (U (inc.copy s).1)
        (q (inc.copy s).1 (inc.copy s).2) (ht _ _)))
    (hκ₀ : ∀ s v, C₀ (inc.copy s).1 (κ₀ s v).val = pantsBoundaryClock (inc.copy s).2 v)
    (hκ₁ : ∀ s v, C₁ (inc.copy s).1 (κ₁ s v).val = pantsBoundaryClock (inc.copy s).2 v)
    (hdeg : ∀ j,
      Homeomorph.circleOrientationHom ((κ₀ (j, 0)).trans
        ((D.referenceCoreBoundaryMap j).trans (κ₀ (j, 1)).symm)) =
      Homeomorph.circleOrientationHom ((κ₁ (j, 0)).trans
        ((originalPantsCoreBoundaryMap inc R M U q ht H j).trans (κ₁ (j, 1)).symm)))


include C₀ C₁ κ₀ κ₁ hκ₀ hκ₁ hdeg in
/-- Actual equal boundary degrees construct the complete positive marked
realization on the SAME geometric quotient and in the SAME hyperbolic model.
The original half-space atlas supplies all collar extensions internally. -/
theorem OriginalFNRealization.exists_marked_lengths_of_boundary_degrees
    (hg : 1 < g) (hR : R₀.HasGenus g)
    (S : ClosedRiemannSurface
      (Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)))
    (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hc : ∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → _))
    (hctrace : ∀ j, range (c j).curve =
      range (originalGeodesicPantsQuotientCuff inc R M U q ht hs hd H j)) :
    ∃ (F : SmoothSurfaceEquiv R₀.toRiemannSurface S.toRiemannSurface)
      (hF : PreservesComplexOrientation R₀.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      let m : MarkedRiemannSurface.{0, 0} R₀ :=
        { carrier := Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)
          topology := inferInstance
          surface := S
          marking := F
          orientation_preserving := hF }
      ∃ (Dtarget : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D m Dtarget),
        ∀ j, (Dtarget.cuff j).length = (c j).length := by
  let (a : Fin (2 * g - 2)) : ChartedSpace (EuclideanHalfSpace 2)
      (closure (D.pants a).kernel) := D.closedPantsChartedSpace a
  obtain ⟨E, b, hEb, hpair⟩ := exists_compatible_closed_pants_comparisons inc C₀ C₁
    (fun _ z => z.val) (fun _ z => z.val) κ₀ κ₁ hκ₀ hκ₁
    D.referenceCoreBoundaryMap (originalPantsCoreBoundaryMap inc R M U q ht H) hdeg
  exact D.exists_marked_lengths_of_closed_comparisons R M U q ht hs hd H E b hEb hpair
    hg hR S N c hc hctrace

end Target
end LowDimensionalTopology.Geometry.Teichmuller
