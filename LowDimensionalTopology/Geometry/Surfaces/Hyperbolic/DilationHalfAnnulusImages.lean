module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.DilationHalfAnnulus
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric

/-! The true logarithmic coordinate identifies the open and closed images
of an actual half-plane preimage in the original quotient surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Closure is taken in the open upper half-plane; no ideal points enter. -/
theorem closure_halfPlane_positive_real :
    closure {z : ℍ | 0 < z.re} = {z : ℍ | 0 ≤ z.re} := by
  change closure (UpperHalfPlane.re ⁻¹' Ioi (0 : ℝ)) = UpperHalfPlane.re ⁻¹' Ici (0 : ℝ)
  rw [← UpperHalfPlane.isOpenMap_re.preimage_closure_eq_closure_preimage UpperHalfPlane.continuous_re,
    closure_Ioi]

/-- An actual open half-plane full preimage identifies the corresponding
closed full preimage, in the same real SL coordinate. -/
theorem HyperbolicSurfaceModel.preimage_closure_of_positive_halfPlane
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (K : Set X) (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hK : M.halfPlaneCover ⁻¹' K = {z : ℍ | 0 < (B • z).re}) :
    M.halfPlaneCover ⁻¹' closure K = {z : ℍ | 0 ≤ (B • z).re} := by
  rw [M.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
    M.halfPlaneCover_covering.continuous, hK]
  let b := (hSLIsometry B).toHomeomorph
  change closure (b ⁻¹' {z : ℍ | 0 < z.re}) = b ⁻¹' {z : ℍ | 0 ≤ z.re}
  rw [← b.isOpenMap.preimage_closure_eq_closure_preimage b.continuous,
    closure_halfPlane_positive_real]

/-- Exact logarithmic coordinates send the actual open and closed quotient
regions to the annular halves, including every point of the core circle. -/
theorem HyperbolicSurfaceModel.log_coordinate_half_images
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (K : Set X) (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hK : M.halfPlaneCover ⁻¹' K = {z : ℍ | 0 < (B • z).re})
    (lam : ℝ) (hlam : 1 < lam) (r : ℝ)
    (e : X ≃ₜ LiZhongQC.annulus 1 r)
    (hcoord : ∀ z : ℍ, (e (M.halfPlaneCover z)).val = dilationAnnulusCoordinate lam (B • z : ℍ)) :
    e '' K = {w | dilationAnnulusCoreRadius lam < ‖w.val‖} ∧
      e '' closure K = {w | dilationAnnulusCoreRadius lam ≤ ‖w.val‖} := by
  constructor
  · ext w
    obtain ⟨x, rfl⟩ := e.surjective w
    obtain ⟨z, rfl⟩ := M.halfPlaneCover_surjective x
    rw [e.injective.mem_set_image]
    change z ∈ M.halfPlaneCover ⁻¹' K ↔
      dilationAnnulusCoreRadius lam < ‖(e (M.halfPlaneCover z)).val‖
    rw [hK, hcoord]
    exact (dilationAnnulusCoordinate_mem_open_half_iff hlam (B • z)).symm
  · ext w
    obtain ⟨x, rfl⟩ := e.surjective w
    obtain ⟨z, rfl⟩ := M.halfPlaneCover_surjective x
    rw [e.injective.mem_set_image]
    change z ∈ M.halfPlaneCover ⁻¹' closure K ↔
      dilationAnnulusCoreRadius lam ≤ ‖(e (M.halfPlaneCover z)).val‖
    rw [M.preimage_closure_of_positive_halfPlane K B hK, hcoord]
    exact (dilationAnnulusCoordinate_mem_closed_half_iff hlam (B • z)).symm

end LowDimensionalTopology.Geometry.Surfaces
