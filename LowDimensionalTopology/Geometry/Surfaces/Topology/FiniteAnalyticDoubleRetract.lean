/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteAnalyticCompactDouble

/-! The actual compact Riemann double and the injective homotopy retract data
for the original punctured surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces
namespace RoundDiskFamily
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {b : ℕ}
  (D : RoundDiskFamily R b)

/-- The compact complex double uses the original atlas on the first bank and
its conjugate on the second, with the genuine annular seam coordinates. -/
def compactDouble (hconn : ConnectedSpace D.core) (hb : 0 < b) :
    ClosedRiemannSurface D.collars.Double := by
  let := R.t2Space
  let := hconn
  exact
    { toRiemannAtlas := D.collars.doubleAtlas (D.interior_core_nonempty hb)
        R.toRiemannAtlas D.collars_analytic
      t2Space := D.collars.double_t2Space
      connectedSpace := D.collars.double_connectedSpace ⟨⟨0, hb⟩⟩
      compactSpace := D.collars.double_compactSpace }

end RoundDiskFamily
namespace FiniteRetainedBoundaryData
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  (D : FiniteRetainedBoundaryData R)

/-- The actual double of the fixed half-radius puncture truncation. -/
def analyticCompactDouble (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i))
    (hb : 0 < D.circleCount) : ClosedRiemannSurface (D.roundFamily hA).collars.Double :=
  (D.roundFamily hA).compactDouble (D.connected_roundFamily_core hP hA) hb

/-- The same points of the punctured surface move into the positive bank. -/
def doubleEmbedding (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    C(D.CenterPunctured, (D.roundFamily hA).collars.Double) where
  toFun x := (D.roundFamily hA).collars.positive (D.roundCoreMap hA x)
  continuous_toFun := ClosedGluing.continuous_inl.comp (D.roundCoreMap hA).continuous

theorem doubleEmbedding_injective
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    Function.Injective (D.doubleEmbedding hA) :=
  (D.roundFamily hA).collars.positive_injective.comp (D.roundCoreMap_injective hA)

/-- Fold the compact double and then forget the fixed truncation. -/
def doubleRetraction (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    C((D.roundFamily hA).collars.Double, D.CenterPunctured) where
  toFun x := D.roundCoreInclusion hP hA ((D.roundFamily hA).collars.fold x)
  continuous_toFun := (D.roundCoreInclusion hP hA).continuous.comp
    (D.roundFamily hA).collars.continuous_fold

theorem doubleRetraction_comp (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    (D.doubleRetraction hP hA).comp (D.doubleEmbedding hA) = D.partialRadialMap halfTime := rfl

/-- The positive-bank embedding has an actual continuous homotopy left inverse. -/
theorem doubleEmbedding_homotopy_left_inverse (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    ((D.doubleRetraction hP hA).comp (D.doubleEmbedding hA)).Homotopic
      (ContinuousMap.id D.CenterPunctured) :=
  ⟨(D.partialRadialHomotopy halfTime).symm⟩

end FiniteRetainedBoundaryData
end LowDimensionalTopology.Geometry.Surfaces
