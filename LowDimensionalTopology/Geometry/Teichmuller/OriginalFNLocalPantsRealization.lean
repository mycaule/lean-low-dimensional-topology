/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsMarkingInputs
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedLengthsOfBoundaryDegrees

/-! The precise local-to-marked implication used by the actual annular
target construction. The target is the same literal quotient, equipped
with its same closed complex structure, native model, and cuff family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Labelled positive ambient pants comparisons and analytic strong germs
for the actual seam pairing suffice for a positive smooth marking of the
same quotient, retaining every complete cuff length. -/
def OriginalFNMarkedLengthsOfLocalPantsInputs
    {X : Type} [TopologicalSpace X] (R₀ : ClosedRiemannSurface X)
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M₀ inc) : Prop :=
  ∀ (Y : Fin (2 * g - 2) → Type) [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hd : ∀ a, Pairwise (fun i k : Fin 3 =>
      Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve),
    (∀ a, OriginalPositivePantsComparison (R a) (U a) (fun i => range (q a i).curve)) →
    (∀ j, OriginalAnalyticSeamGerms
      (R (inc.copy (j, 0)).1) (R (inc.copy (j, 1)).1)
      (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1)
      (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve)
      (range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve) (H j)) →
    ∀ (S : ClosedRiemannSurface
      (Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)))
      (N : HyperbolicSurfaceModel S.toRiemannSurface)
      (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
      (_hc : ∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → _))
      (_hctrace : ∀ j, range (c j).curve =
        range (originalGeodesicPantsQuotientCuff inc R M U q ht hs hd H j)),
      ∃ (F : SmoothSurfaceEquiv R₀.toRiemannSurface S.toRiemannSurface)
        (hF : PreservesComplexOrientation R₀.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
        let m : MarkedRiemannSurface.{0, 0} R₀ :=
          { carrier := Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)
            topology := inferInstance
            surface := S
            marking := F
            orientation_preserving := hF }
        ∃ (Dtarget : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D m Dtarget),
          ∀ j, (Dtarget.cuff j).length = (c j).length

end LowDimensionalTopology.Geometry.Teichmuller
