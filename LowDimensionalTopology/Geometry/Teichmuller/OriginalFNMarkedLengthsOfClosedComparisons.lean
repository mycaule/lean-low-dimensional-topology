/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPreservingReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedLengthsOfCuffClasses

/-! Actual matched closed-piece maps supply the full positive marking on
the SAME literal geometric target, with its SAME native hyperbolic model,
original incidence and every original complete prescribed cuff length.
The quotient marking, negative correction, smoothing and complete marked
realization are produced internally. -/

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
    (E : ∀ a, closure (D.pants a).kernel ≃ₜ closure (U a))
    (b : ∀ s : Fin (3 * g - 3) × Fin 2,
      range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2) ≃ₜ
        range (originalPantsCuffParameter (U (inc.copy s).1)
          (q (inc.copy s).1 (inc.copy s).2) (ht _ _)))
    (hEb : ∀ s z, E (inc.copy s).1 z.val = (b s z).val)
    (hpair : ∀ j z, b (j, 1) (D.referenceCoreBoundaryMap j z) =
      originalPantsCoreBoundaryMap inc R M U q ht H j (b (j, 0) z))


include E b hEb hpair in
/-- Actual compatible closed-core comparisons produce a positive smooth
marking of the SAME target surface, and the original full realization in
the SAME target hyperbolic model, retaining every supplied cuff length.
No global marking, reflection or target FN realization is input. -/
theorem OriginalFNRealization.exists_marked_lengths_of_closed_comparisons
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
  let f := D.descendedClosedPantsMarking R M U q ht hs hd H E b hEb hpair
  have himage (j : Fin (3 * g - 3)) :
      f '' range (D.cuff j).curve = range (c j).curve :=
    (D.descendedClosedPantsMarking_cuff_image R M U q ht hs hd H E b hEb hpair j).trans
      (hctrace j).symm
  obtain ⟨J, hJcuff, hJ⟩ := D.exists_cuff_preserving_negative_homeomorph R₀ hg hR
  obtain ⟨F, hF, c', _hcsimple, _hctrace, hlength, _hclock, hfree⟩ :=
    D.exists_positive_smooth_marked_trace_family R₀ S hg hR N c hc f himage J hJcuff hJ
  let m : MarkedRiemannSurface.{0, 0} R₀ :=
    { carrier := Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)
      topology := inferInstance
      surface := S
      marking := F
      orientation_preserving := hF }
  obtain ⟨Dtarget, t, hD⟩ := D.exists_marked_realization_of_cuff_classes hg hR m N c' hfree
  exact ⟨F, hF, Dtarget, t, fun j => (hD j).2.trans (hlength j)⟩

end Target
end LowDimensionalTopology.Geometry.Teichmuller
