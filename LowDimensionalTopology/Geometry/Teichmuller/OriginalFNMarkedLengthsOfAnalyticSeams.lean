/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticSeamClocks
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNLocalPantsRealization
public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardPantsBoundaryGermDegree

/-! The two actual seam changes, in the same pair of labelled standard
coordinates, have the same circle degree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Their relative circle homeomorphism has positive degree because its
ambient germ is positive and preserves the designated standard pants side. -/
theorem HasPositiveStandardSeamGerms.degree_eq
    {i k : Fin 3} {hR hT : Circle ≃ₜ Circle}
    (hr : HasPositiveStandardSeamGerms i k hR) (ht : HasPositiveStandardSeamGerms i k hT) :
    Homeomorph.circleOrientationHom hR = Homeomorph.circleOrientationHom hT := by
  obtain ⟨F, hx, hb, hs, hp⟩ := hr.relative ht
  have he := pantsBoundary_circleOrientation_eq_one_of_positive_germ k F (hR.symm.trans hT)
    hx hb hs hp
  rw [Homeomorph.circleOrientationHom_trans, Homeomorph.circleOrientationHom_symm,
    mul_inv_eq_one] at he
  exact he.symm

open scoped Manifold ContDiff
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
    (hp : ∀ a, OriginalPositivePantsComparison (R a) (U a) (fun i => range (q a i).curve))
    (hH : ∀ j, OriginalAnalyticSeamGerms (R (inc.copy (j, 0)).1) (R (inc.copy (j, 1)).1)
      (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1) _ _ (H j))

include hp hH in
/-- The original reference and the actual target use the same labels.
The circle degrees follow from their positive local seam germs, so the
result retains the specified surface, model, incidence and full lengths. -/
theorem OriginalFNRealization.exists_marked_lengths_of_analytic_seams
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
  obtain ⟨C₀, κ₀, hκ₀, h₀⟩ := exists_original_paired_standard_clocks inc
    (fun a => (D.pants a).riemannSurface) (fun a => (D.pants a).model)
    (fun a => (D.pants a).kernel) (fun a => (D.pants a).cuff)
    D.reference_cuff_trace D.referenceCuffBoundaryMap
    (D.reference_positive_pants_comparison R₀ hg hR) D.reference_analytic_seam_germs
  obtain ⟨C₁, κ₁, hκ₁, h₁⟩ := exists_original_paired_standard_clocks inc R M U q ht H hp hH
  exact D.exists_marked_lengths_of_boundary_degrees R M U q ht hs hd H C₀ C₁ κ₀ κ₁
    hκ₀ hκ₁ (fun j => (h₀ j).degree_eq (h₁ j)) hg hR S N c hc hctrace

end Target

/-- One proof, uniform in the carrier of each piece, that the actual
marking inputs suffice for every prescribed target. -/
theorem OriginalFNRealization.markedLengthsOfLocalPantsInputs
    (hg : 1 < g) (hR : R₀.HasGenus g) :
    OriginalFNMarkedLengthsOfLocalPantsInputs R₀ D := by
  intro Y topo R M U q ht hs hd H hp hH
  exact D.exists_marked_lengths_of_analytic_seams R M U q ht hs hd H hp hH hg hR
end LowDimensionalTopology.Geometry.Teichmuller
