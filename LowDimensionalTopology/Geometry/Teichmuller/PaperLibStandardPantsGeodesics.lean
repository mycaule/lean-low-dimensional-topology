/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecomposingSystemExistence

/-!
# Simultaneous geodesic representatives of an actual multicurve

All circles retain their full oriented free classes. Distinct unoriented
classes guarantee geometric distinctness, so the representative theorem
and the geometric disjointness theorem give an actual indexed family.
No reference FN realization or ambient straightening is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic LiZhongQC

/-- Any prescribed family of disjoint essential circles with distinct
unoriented classes has distinct disjoint actual simple closed geodesics,
each in its same full oriented free homotopy class. -/
theorem exists_original_geodesic_family_of_indexed_multicurve
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hg : 2 ≤ g) (hgenus : R.HasGenus g) {ι : Type}
    (c : ι → EssentialSimpleCircle X)
    (hclass : Function.Injective (fun j => (c j).freeClass))
    (hdisjoint : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val))) :
    ∃ q : ι → OriginalClosedGeodesic M,
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily M (range (fun j => range (q j).curve)) ∧
      ∀ j, FreelyHomotopic (circleRepresentativeLoop (c j).val) (q j).toLoop := by
  classical
  let := R.compactSpace
  have hq (j : ι) := simpleClosedGeodesicRepresentatives R g M hg hgenus (c j)
  choose q hqfree hqsimple using hq
  have hdistinct : Function.Injective (fun j => range (q j).curve) := by
    intro i j htrace
    exact hclass (circle_class_eq_of_simple_trace_eq (q i) (q j)
      (hqsimple i) (hqsimple j) (c i) (c j) (hqfree i) (hqfree j) htrace)
  have hdis (i j : ι) (hij : i ≠ j) : Disjoint (range (q i).curve) (range (q j).curve) :=
    (q i).disjoint_of_disjoint_circle_representatives_of_trace_ne (q j)
      (c i) (c j) (hqfree i) (hqfree j) (hdisjoint hij)
      (fun h => hij (hdistinct h))
  refine ⟨q, hqsimple, hdistinct, ⟨?_, ?_⟩, hqfree⟩
  · rintro C ⟨j, rfl⟩
    exact ⟨q j, hqsimple j, rfl⟩
  · rintro C ⟨i, rfl⟩ D ⟨j, rfl⟩ hne
    exact hdis i j (fun h => hne (congrArg (fun j => range (q j).curve) h))

/-- Transport an actual circle family to the same original surface before
constructing its geodesic representatives. The homeomorphism need not
preserve the hyperbolic metric. -/
theorem exists_original_geodesic_family_of_homeomorphic_indexed_multicurve
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (g : ℕ)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hg : 2 ≤ g) (hgenus : R.HasGenus g) {ι : Type}
    (e : Y ≃ₜ X) (c : ι → EssentialSimpleCircle Y)
    (hclass : Function.Injective (fun j => (c j).freeClass))
    (hdisjoint : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val))) :
    ∃ q : ι → OriginalClosedGeodesic M,
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsSimpleGeodesicFamily M (range (fun j => range (q j).curve)) ∧
      ∀ j, FreelyHomotopic (circleRepresentativeLoop ((c j).mapHomeomorph e).val) (q j).toLoop := by
  apply exists_original_geodesic_family_of_indexed_multicurve R g M hg hgenus
    (fun j => (c j).mapHomeomorph e)
  · intro i j hij
    exact hclass ((essentialSimpleFreeClassEquiv e).injective hij)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨s, hs⟩ ⟨t, ht⟩
    have hst : (c i).val s = (c j).val t := e.injective (hs.trans ht.symm)
    exact Set.disjoint_left.mp (hdisjoint hij) (mem_range_self s) ⟨t, hst.symm⟩

/-- The actual indexed representatives extend to an original maximal
geodesic family. This does not assert that the extension adds no curves. -/
theorem exists_original_decomposing_system_containing_indexed_multicurve
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hg : 2 ≤ g) (hgenus : R.HasGenus g) {ι : Type}
    (c : ι → EssentialSimpleCircle X)
    (hclass : Function.Injective (fun j => (c j).freeClass))
    (hdisjoint : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val))) :
    ∃ (q : ι → OriginalClosedGeodesic M) (L : Set (Set X)),
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      (range (fun j => range (q j).curve) ⊆ L) ∧
      IsGeodesicDecomposingSystem M L ∧
      ∀ j, FreelyHomotopic (circleRepresentativeLoop (c j).val) (q j).toLoop := by
  obtain ⟨q, hqsimple, hqdistinct, hqfamily, hqfree⟩ :=
    exists_original_geodesic_family_of_indexed_multicurve R g M hg hgenus c hclass hdisjoint
  obtain ⟨L, hsub, hL⟩ := hqfamily.exists_decomposingSystem_superset
  exact ⟨q, L, hqsimple, hqdistinct, hsub, hL, hqfree⟩

end LowDimensionalTopology.Geometry.Teichmuller
