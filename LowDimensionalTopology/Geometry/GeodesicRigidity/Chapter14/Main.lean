module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetricLength
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.ProjectiveArcCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.CenteredArcCover
public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.Main

/-! # Original argument for rigidity of complete geodesic carriers

This module re-exports the current proof under the original theorem names.
The final argument from `main-zh.tex` is kept below for comparison.
-/

public section

/-
open Set Function
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic Surfaces

theorem completeGeodesicRigidity {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X → Y)
    (hf : Bijective f) (hfull : ∀ L : HalfPlaneLine, ∃ M : HalfPlaneLine,
      f '' (S.model.halfPlaneCover '' L.carrier) = T.model.halfPlaneCover '' M.carrier) :
    ∀ x y : X, T.model.distance (f x) (f y) = S.model.distance x y := by
  classical
  let F := Equiv.ofBijective f hf
  let z₀ : ℍ := default
  let L := HalfPlaneLine.vertical z₀.re
  have hz : z₀ ∈ L.carrier := rfl
  obtain ⟨A⟩ := ArcReturn.exists_geometric_addition_trace S.model T.model F F.injective hfull L hz
    (O := univ) isOpen_univ (mem_univ z₀)
  obtain ⟨r,hr,hI,P,hP⟩ := A.projectiveCover
  obtain ⟨_,_,_,hdist⟩ := Assembly.isometry_of_centered_arc_cover S T F hfull A hr hI P hP
  exact hdist

theorem completeGeodesicRigidity_isometry {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X → Y)
    (hf : Bijective f) (hfull : ∀ L : HalfPlaneLine, ∃ M : HalfPlaneLine,
      f '' (S.model.halfPlaneCover '' L.carrier) = T.model.halfPlaneCover '' M.carrier) :
    letI : MetricSpace X := S.metricSpace
    letI : MetricSpace Y := T.metricSpace
    Isometry f := by
  let : MetricSpace X := S.metricSpace
  let : MetricSpace Y := T.metricSpace
  apply Isometry.of_dist_eq
  change ∀ x y : X, T.model.distance (f x) (f y) = S.model.distance x y
  exact completeGeodesicRigidity S T f hf hfull

end LowDimensionalTopology.Geometry.GeodesicRigidity
-/
