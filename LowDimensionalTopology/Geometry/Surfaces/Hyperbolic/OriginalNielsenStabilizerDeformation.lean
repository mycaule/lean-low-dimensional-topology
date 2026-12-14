module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerFoldEquivariance
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicInterpolation
public import Mathlib.Topology.Homotopy.Basic

/-!
# A true deformation of the whole stabilizer surface onto the original S

Actual native geodesic interpolation from z to the constructed fold lift r z
commutes with every actual stabilizer deck matrix. It therefore descends to
the same whole-surface quotient. Its joint continuity uses the true open
quotient I x H to I x Y, and every point of the original S, including its
retained boundary, is fixed throughout. No homotopy certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- Actual native geodesics run from every lift to its constructed fold point. -/
def OriginalGeodesicBoundaryInput.stabilizerLiftDeformation : C(I × ℍ, ℍ) :=
  ⟨fun p => halfPlaneGeodesicInterpolation p.1 p.2 (input.doubleFoldLift p.2),
    continuous_halfPlaneGeodesicInterpolation.comp
      (continuous_fst.prodMk (continuous_snd.prodMk
        (input.doubleFoldLift.continuous.comp continuous_snd)))⟩

/-- Both endpoints and the native distance-ratio parameter respect the same
actual deck matrix, so the deformation descends to the actual surface. -/
theorem OriginalGeodesicBoundaryInput.stabilizerLiftDeformation_deck
    (g : input.stabilizerModel.halfPlaneDeckGroup) (t : I) (z : ℍ) :
    input.stabilizerLiftDeformation (t, g • z) = g • input.stabilizerLiftDeformation (t, z) := by
  change halfPlaneGeodesicInterpolation t (g • z) (input.doubleFoldLift (g • z)) =
    g • halfPlaneGeodesicInterpolation t z (input.doubleFoldLift z)
  exact (congrArg (halfPlaneGeodesicInterpolation t (g • z))
    (input.doubleFoldLift_stabilizerDeck g z)).trans
      (halfPlaneGeodesicInterpolation_isometry (fun w : ℍ => g • w)
        (isometry_smul ℍ g.val) t z (input.doubleFoldLift z)).symm

theorem OriginalGeodesicBoundaryInput.stabilizerLiftDeformation_fiber
    (t : I) (z w : ℍ)
    (hzw : input.stabilizerModel.halfPlaneCover z = input.stabilizerModel.halfPlaneCover w) :
    input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, z)) =
      input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, w)) := by
  obtain ⟨g, hg⟩ := (input.stabilizerModel.halfPlaneCover_eq_iff_exists_deck z w).mp hzw
  calc
    input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, z)) =
        input.stabilizerModel.halfPlaneCover (g • input.stabilizerLiftDeformation (t, z)) :=
      ((input.stabilizerModel.mem_halfPlaneDeckGroup g.val).mp g.property _).symm
    _ = input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, g • z)) :=
      congrArg input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation_deck g t z).symm
    _ = input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, w)) := by rw [hg]

/-- This is only a set-theoretic choice of representatives; its continuity
is neither needed nor asserted. -/
def OriginalGeodesicBoundaryInput.stabilizerCoverSection (y : input.stabilizerSurface) : ℍ :=
  (input.stabilizerModel.halfPlaneCover_surjective y).choose

theorem OriginalGeodesicBoundaryInput.stabilizerCoverSection_spec (y : input.stabilizerSurface) :
    input.stabilizerModel.halfPlaneCover (input.stabilizerCoverSection y) = y :=
  (input.stabilizerModel.halfPlaneCover_surjective y).choose_spec

/-- The actual descended deformation is continuous by the true open quotient
I × H → I × Y, not by continuity of the chosen representatives. -/
def OriginalGeodesicBoundaryInput.stabilizerDeformationMap :
    C(I × input.stabilizerSurface, input.stabilizerSurface) where
  toFun p := input.stabilizerModel.halfPlaneCover
    (input.stabilizerLiftDeformation (p.1, input.stabilizerCoverSection p.2))
  continuous_toFun := by
    let q : I × ℍ → I × input.stabilizerSurface := fun p => (p.1, input.stabilizerModel.halfPlaneCover p.2)
    have hqC : Continuous q := continuous_fst.prodMk
      (input.stabilizerModel.halfPlaneCover_covering.continuous.comp continuous_snd)
    have hqS : Function.Surjective q := by
      intro p
      obtain ⟨z, hz⟩ := input.stabilizerModel.halfPlaneCover_surjective p.2
      exact ⟨(p.1, z), Prod.ext rfl hz⟩
    have hqO : IsOpenMap q :=
      IsOpenMap.id.prodMap input.stabilizerModel.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap
    apply (hqO.isQuotientMap hqC hqS).continuous_iff.mpr
    have heq : (fun p : I × ℍ => input.stabilizerModel.halfPlaneCover
        (input.stabilizerLiftDeformation
          (p.1, input.stabilizerCoverSection (input.stabilizerModel.halfPlaneCover p.2)))) =
        input.stabilizerModel.halfPlaneCover ∘ input.stabilizerLiftDeformation := by
      funext p
      exact input.stabilizerLiftDeformation_fiber p.1 _ p.2 (input.stabilizerCoverSection_spec _)
    change Continuous (fun p : I × ℍ => input.stabilizerModel.halfPlaneCover
      (input.stabilizerLiftDeformation
        (p.1, input.stabilizerCoverSection (input.stabilizerModel.halfPlaneCover p.2))))
    rw [heq]
    exact input.stabilizerModel.halfPlaneCover_covering.continuous.comp
      input.stabilizerLiftDeformation.continuous

/-- The descended map retains its genuine covering-coordinate formula. -/
theorem OriginalGeodesicBoundaryInput.stabilizerDeformationMap_cover (t : I) (z : ℍ) :
    input.stabilizerDeformationMap (t, input.stabilizerModel.halfPlaneCover z) =
      input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, z)) :=
  input.stabilizerLiftDeformation_fiber t _ z (input.stabilizerCoverSection_spec _)

/-- A genuine strong deformation retraction of the whole constructed extension
onto the same original S, fixing all retained boundary points at every time. -/
def OriginalGeodesicBoundaryInput.stabilizerDeformation :
    ContinuousMap.HomotopyRel (ContinuousMap.id input.stabilizerSurface)
      (input.stabilizerInclusion.comp input.stabilizerRetraction) (range input.stabilizerInclusion) where
  toContinuousMap := input.stabilizerDeformationMap
  map_zero_left y := by
    obtain ⟨z, rfl⟩ := input.stabilizerModel.halfPlaneCover_surjective y
    change input.stabilizerDeformationMap (0, input.stabilizerModel.halfPlaneCover z) =
      input.stabilizerModel.halfPlaneCover z
    exact (input.stabilizerDeformationMap_cover 0 z).trans
      (congrArg input.stabilizerModel.halfPlaneCover (halfPlaneGeodesicInterpolation_zero z _))
  map_one_left y := by
    obtain ⟨z, rfl⟩ := input.stabilizerModel.halfPlaneCover_surjective y
    change input.stabilizerDeformationMap (1, input.stabilizerModel.halfPlaneCover z) =
      input.stabilizerInclusion (input.stabilizerRetraction (input.stabilizerModel.halfPlaneCover z))
    exact (input.stabilizerDeformationMap_cover 1 z).trans
      ((congrArg input.stabilizerModel.halfPlaneCover (halfPlaneGeodesicInterpolation_one z _)).trans
        (input.stabilizerHalfPlaneCover_fold z))
  prop' t y hy := by
    obtain ⟨z, hz⟩ := input.stabilizerModel.halfPlaneCover_surjective y
    have hzK : z ∈ input.doubleOriginalLift := by
      rw [← input.stabilizerHalfPlane_preimage]
      change input.stabilizerModel.halfPlaneCover z ∈ range input.stabilizerInclusion
      exact hz.symm ▸ hy
    change input.stabilizerDeformationMap (t, y) = y
    calc
      input.stabilizerDeformationMap (t, y) =
          input.stabilizerDeformationMap (t, input.stabilizerModel.halfPlaneCover z) :=
        congrArg (fun w => input.stabilizerDeformationMap (t, w)) hz.symm
      _ = input.stabilizerModel.halfPlaneCover (input.stabilizerLiftDeformation (t, z)) :=
        input.stabilizerDeformationMap_cover t z
      _ = input.stabilizerModel.halfPlaneCover z := by
        apply congrArg input.stabilizerModel.halfPlaneCover
        change halfPlaneGeodesicInterpolation t z (input.doubleFoldLift z) = z
        rw [input.doubleFoldLift_fixes_component z hzK, halfPlaneGeodesicInterpolation_self]
      _ = y := hz

end LowDimensionalTopology.Geometry.Surfaces
