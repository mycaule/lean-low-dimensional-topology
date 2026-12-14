/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteAnalyticRoundDisks
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedPartialRadialEmbedding
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedHalfSpaceCharts

/-! One fixed compact analytic double receives the entire actual punctured surface
injectively, with an explicit continuous homotopy left inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
namespace FiniteRetainedBoundaryData
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  (D : FiniteRetainedBoundaryData R)

/-- The intermediate radius is fixed once, independently of any curve family. -/
def halfTime : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem halfDisk_closed_subset (i : Fin D.circleCount) :
    (D.disks i).halfDisk.closedDisk ⊆ (D.disks i).closedDisk := by
  rintro x ⟨z, hz, rfl⟩
  apply (D.disks i).halfChart_target_subset
  apply (D.disks i).halfChart.map_source
  rw [(D.disks i).halfChart_source]
  exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))

/-- Halve the same retained coordinate disks without moving their centers. -/
def halfData : FiniteRetainedBoundaryData R where
  punctures := D.punctures
  circleCount := D.circleCount
  disks i := (D.disks i).halfDisk
  disjoint_closures := by
    intro i j hij
    rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R,
      ← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R]
    have h : Disjoint (D.disks i).closedDisk (D.disks j).closedDisk := by
      simpa only [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using D.disjoint_closures hij
    exact h.mono (D.halfDisk_closed_subset i) (D.halfDisk_closed_subset j)
  punctures_disjoint_closures := by
    intro i
    rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R]
    have h : Disjoint (D.punctures : Set X) (D.disks i).closedDisk := by
      simpa only [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using D.punctures_disjoint_closures i
    exact h.mono_right (D.halfDisk_closed_subset i)

theorem roundFamily_core (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    (D.roundFamily hA).core = D.partialCore halfTime := by
  ext x
  rw [RoundDiskFamily.mem_core_iff]
  change (∀ i, x ∉ (D.disks i).halfChart '' ball (0 : ℂ) 1) ↔
    ∀ i, x ∉ (D.disks i).chart '' ball (0 : ℂ) (1 / 2)
  simp only [SmoothDiskNeighborhood.halfChart_openImage]

def halfDataCoreHomeomorph (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    D.halfData.Carrier ≃ₜ (D.roundFamily hA).core where
  toFun x := ⟨x.val, (RoundDiskFamily.mem_core_iff _).mpr x.property.2⟩
  invFun x := ⟨x.val, by simp [halfData, hP], (RoundDiskFamily.mem_core_iff _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem connected_roundFamily_core (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    ConnectedSpace (D.roundFamily hA).core := by
  let := RetainedHalfSpace.retained_pathConnected D.halfData
  exact (D.halfDataCoreHomeomorph hP hA).surjective.connectedSpace
    (D.halfDataCoreHomeomorph hP hA).continuous

/-- The stopped radial motion lands in the same fixed round kernel. -/
def roundCoreMap (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    C(D.CenterPunctured, (D.roundFamily hA).core) where
  toFun x := ⟨(D.partialRadialMap halfTime x).val,
    (D.roundFamily_core hA).symm.subset (D.partialCoreMap halfTime x).property⟩
  continuous_toFun := (continuous_subtype_val.comp (D.partialRadialMap halfTime).continuous).subtype_mk _

theorem roundCoreMap_injective (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    Function.Injective (D.roundCoreMap hA) := by
  intro x y h
  apply D.partialRadialMap_injective halfTime (by norm_num [halfTime])
  exact Subtype.ext (congrArg (fun z : (D.roundFamily hA).core => z.val) h)

/-- Forget the compact truncation into the original punctured surface. -/
def roundCoreInclusion (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    C((D.roundFamily hA).core, D.CenterPunctured) where
  toFun x := D.partialCoreInclusion hP halfTime (by norm_num [halfTime])
    ⟨x.val, (D.roundFamily_core hA).subset x.property⟩
  continuous_toFun := (D.partialCoreInclusion hP halfTime (by norm_num [halfTime])).continuous.comp
    (continuous_subtype_val.subtype_mk _)

theorem roundCoreMap_homotopy_left_inverse (hP : D.punctures = ∅)
    (hA : ∀ i, IsAnalyticDiskNeighborhood R.toRiemannSurface (D.disks i)) :
    ((D.roundCoreInclusion hP hA).comp (D.roundCoreMap hA)).Homotopic
      (ContinuousMap.id D.CenterPunctured) :=
  ⟨(D.partialRadialHomotopy halfTime).symm⟩

end FiniteRetainedBoundaryData
end LowDimensionalTopology.Geometry.Surfaces
