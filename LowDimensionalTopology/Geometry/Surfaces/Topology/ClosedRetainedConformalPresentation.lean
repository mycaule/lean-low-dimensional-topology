/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedConformalPresentation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompleteBoundarylessAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannStandardModels

/-! # Finite retained conformal type of the original closed carrier

Empty deletion data give a genuine finite conformal presentation of a closed
Riemann surface. For a compact original complete metric with empty retained
boundary, the same original interior atlas is identified biholomorphically,
with pointwise compatibility of both inclusions. No genus, pants, finite-CW
or classification input is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

namespace FiniteRetainedBoundaryData

variable {X : Type} [TopologicalSpace X]

/-- Empty puncture and boundary-disk data on an actual closed surface. -/
def empty (R : ClosedRiemannSurface X) : FiniteRetainedBoundaryData R where
  punctures := ∅
  circleCount := 0
  disks := Fin.elim0
  disjoint_closures := by intro i; exact Fin.elim0 i
  punctures_disjoint_closures := by intro i; exact Fin.elim0 i

/-- Empty deletion retains every point of the original closed carrier. -/
def emptyCarrierHomeomorph (R : ClosedRiemannSurface X) : (empty R).Carrier ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, by simp [empty], by intro i; exact Fin.elim0 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by fun_prop

/-- The open interior of empty deletion is the entire original surface. -/
def emptyInteriorHomeomorph (R : ClosedRiemannSurface X) : (empty R).interiorOpen ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, by simp [interiorOpen, empty]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by fun_prop

set_option backward.isDefEq.respectTransparency false in
/-- The inherited open-submanifold atlas agrees analytically with the
actual original atlas, not merely with an abstract topological surface. -/
theorem emptyInteriorHomeomorph_analytic (R : ClosedRiemannSurface X) :
    RiemannAnalyticMap (empty R).interiorAtlas R.toRiemannAtlas
      (emptyInteriorHomeomorph R) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have h := riemannAnalyticMap_of_contMDiff_ofManifold
    (contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω) (U := (empty R).interiorOpen))
  simp only [RiemannAtlas.ofManifold_toChartedSpace] at h
  convert h using 1 <;> rfl

end FiniteRetainedBoundaryData

/-- A closed original surface with its actual full interior has a finite
retained conformal presentation using empty deletion data. -/
theorem ClosedRiemannSurface.hasFiniteRetainedConformalPresentation_of_full_interior
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (U : TopologicalSpace.Opens X) (A : RiemannAtlas U)
    (hU : ∀ x : X, x ∈ U)
    (hanalytic : RiemannAnalyticMap R.toRiemannAtlas A
      (originalWholeInteriorHomeomorph hU)) :
    HasFiniteRetainedConformalPresentation U A := by
  let D := FiniteRetainedBoundaryData.empty R
  let E := FiniteRetainedBoundaryData.emptyCarrierHomeomorph R
  let e := (FiniteRetainedBoundaryData.emptyInteriorHomeomorph R).trans
    (originalWholeInteriorHomeomorph hU)
  have he : RiemannAnalyticMap D.interiorAtlas A e :=
    hanalytic.comp (FiniteRetainedBoundaryData.emptyInteriorHomeomorph_analytic R)
  refine ⟨X, inferInstance, R, D, E, e, ?_, he, ?_⟩
  · intro x
    rfl
  · exact riemannAnalyticMap_homeomorph_symm e he

/-- A compact original complete metric with no retained boundary has finite
conformal type on its unchanged carrier and unchanged designated atlas. -/
theorem OriginalCompleteGeodesicBoundaryMetric.hasFiniteRetainedConformalPresentation_of_compact
    {S : Type} [TopologicalSpace S] [CompactSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hB : (U : Set S)ᶜ = ∅) :
    HasFiniteRetainedConformalPresentation U A := by
  let hU := originalInterior_full_of_empty_boundary U hB
  let R : ClosedRiemannSurface S :=
    { toRiemannSurface := G.boundarylessRiemannSurface hU
      compactSpace := inferInstance }
  exact R.hasFiniteRetainedConformalPresentation_of_full_interior U A hU
    (originalWholeInteriorHomeomorph_analytic (A := A) hU)

end LowDimensionalTopology.Geometry.Surfaces
