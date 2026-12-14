/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses Google DeepMind's formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94, through the project-local
adaptation of HyperbolicPants.lean. The original-surface and marked-target
geodesic constructions below are new. See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsCurves
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsGeodesics
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel

/-!
# Standard cuffs on each original closed surface

A genuine original genus witness gives an explicit homeomorphism to the
standard pants surface. Transporting its actual canonical circles and then
taking geodesic representatives gives exactly `3g - 3` distinct, disjoint,
simple original geodesics in every specified original hyperbolic model.
The same prescribed circles work at every marked target, without a
reference `OriginalFNRealization` premise.

Orientation here is the parameter direction of the chosen actual circle.
Identifying it with a positive left/right FN incidence requires a separate
orientation-compatibility bridge for the genus homeomorphism.

Maximality of this finite family, intrinsic pants recognition and a full
FN realization remain separate obligations. Extending the family by Zorn
does not assert that the extension adds no cuffs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic LiZhongQC

/-- The fixed standard cuff circles, on the unchanged original carrier. -/
def paperLibOriginalStandardPantsCircle
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (j : Fin (3 * g - 3)) : EssentialSimpleCircle X :=
  (paperLibStandardPantsCircle hg j).mapHomeomorph
    (originalHomeomorphPaperLibHyperbolicSurface R hg hgenus).symm

/-- The transported canonical circles retain distinct original unoriented
full free classes; no metric-preservation property is needed. -/
theorem paperLibOriginalStandardPantsCircle_freeClass_injective
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    Function.Injective (fun j : Fin (3 * g - 3) =>
      (paperLibOriginalStandardPantsCircle R hg hgenus j).freeClass) := by
  intro i j hij
  exact paperLibStandardPantsCircle_freeClass_injective hg
    ((essentialSimpleFreeClassEquiv
      (originalHomeomorphPaperLibHyperbolicSurface R hg hgenus).symm).injective hij)

/-- All canonical original circle images are pairwise disjoint. -/
theorem paperLibOriginalStandardPantsCircle_disjoint
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    Pairwise (fun i j : Fin (3 * g - 3) =>
      Disjoint (range (paperLibOriginalStandardPantsCircle R hg hgenus i).val)
        (range (paperLibOriginalStandardPantsCircle R hg hgenus j).val)) := by
  intro i j hij
  let e := originalHomeomorphPaperLibHyperbolicSurface R hg hgenus
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  have hst : (paperLibStandardPantsCircle hg i).val s =
      (paperLibStandardPantsCircle hg j).val t := e.symm.injective (hs.trans ht.symm)
  exact Set.disjoint_left.mp (paperLibStandardPantsCircle_disjoint hg i j hij)
    (mem_range_self s) ⟨t, hst.symm⟩

/-- Every original closed genus-at-least-two surface has an actual finite
family of exactly `3g - 3` distinct disjoint simple geodesics in its given
hyperbolic model, in the prescribed standard oriented full free classes.
No pre-existing pants or FN realization is an input. -/
theorem exists_original_standard_pants_cuffs
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ q : Fin (3 * g - 3) → OriginalClosedGeodesic M,
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily M (range (fun j => range (q j).curve)) ∧
      (range (fun j => range (q j).curve)).Finite ∧
      (range (fun j => range (q j).curve)).ncard = 3 * g - 3 ∧
      ∀ j, FreelyHomotopic
        (circleRepresentativeLoop (paperLibOriginalStandardPantsCircle R hg hgenus j).val)
        (q j).toLoop := by
  obtain ⟨q, hqsimple, hqdistinct, hqfamily, hqfree⟩ :=
    exists_original_geodesic_family_of_indexed_multicurve R g M hg hgenus
      (paperLibOriginalStandardPantsCircle R hg hgenus)
      (paperLibOriginalStandardPantsCircle_freeClass_injective R hg hgenus)
      (paperLibOriginalStandardPantsCircle_disjoint R hg hgenus)
  refine ⟨q, hqsimple, hqdistinct, hqfamily, Set.finite_range _, ?_, hqfree⟩
  simpa using Set.ncard_range_of_injective hqdistinct

/-- The same fixed source canonical cuffs have an actual simple, distinct
and disjoint geodesic family in every specified marked target model. Each
full oriented marked circle traversal is retained. -/
theorem exists_marked_original_standard_pants_cuffs
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) :
    ∃ q : Fin (3 * g - 3) → OriginalClosedGeodesic N,
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily N (range (fun j => range (q j).curve)) ∧
      (range (fun j => range (q j).curve)).ncard = 3 * g - 3 ∧
      ∀ j, FreelyHomotopic
        (circleRepresentativeLoop
          ((paperLibOriginalStandardPantsCircle R hg hgenus j).mapHomeomorph
            m.marking.toHomeomorph).val) (q j).toLoop := by
  have hmgenus : m.surface.HasGenus g := by
    obtain ⟨e⟩ := hgenus
    exact ⟨m.marking.toHomeomorph.symm.trans e⟩
  obtain ⟨q, hqsimple, hqdistinct, hqfamily, hqfree⟩ :=
    exists_original_geodesic_family_of_homeomorphic_indexed_multicurve m.surface g N hg hmgenus
      m.marking.toHomeomorph (paperLibOriginalStandardPantsCircle R hg hgenus)
      (paperLibOriginalStandardPantsCircle_freeClass_injective R hg hgenus)
      (paperLibOriginalStandardPantsCircle_disjoint R hg hgenus)
  refine ⟨q, hqsimple, hqdistinct, hqfamily, ?_, hqfree⟩
  simpa using Set.ncard_range_of_injective hqdistinct

/-- The prescribed canonical cuffs are all contained in an actual original
maximal geodesic system. The possible extra cuffs remain explicit. -/
theorem exists_original_decomposing_system_containing_standard_pants_cuffs
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ (q : Fin (3 * g - 3) → OriginalClosedGeodesic M) (L : Set (Set X)),
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      range (fun j => range (q j).curve) ⊆ L ∧
      IsGeodesicDecomposingSystem M L ∧
      ∀ j, FreelyHomotopic
        (circleRepresentativeLoop (paperLibOriginalStandardPantsCircle R hg hgenus j).val)
        (q j).toLoop :=
  exists_original_decomposing_system_containing_indexed_multicurve R g M hg hgenus
    (paperLibOriginalStandardPantsCircle R hg hgenus)
    (paperLibOriginalStandardPantsCircle_freeClass_injective R hg hgenus)
    (paperLibOriginalStandardPantsCircle_disjoint R hg hgenus)

end LowDimensionalTopology.Geometry.Teichmuller
