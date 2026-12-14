module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.CoveringSurjectivity
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.PencilExtension
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ProjectiveDiscIsometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

open Set Metric
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic Surfaces

private theorem continuous_projective_halfPlane_lift (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (F : ℍ → ℍ) (hd : ∀ z, projectiveAffineDenominator A.val (halfPlaneKleinCoordinate z) ≠ 0)
    (hcoord : ∀ z, halfPlaneKleinCoordinate (F z) =
      projectiveAffineImage A.val (halfPlaneKleinCoordinate z)) : Continuous F := by
  let K := halfPlaneKleinCoordinate
  have hk : Continuous K := isOpenEmbedding_halfPlaneKleinCoordinate.continuous
  have hl : Continuous complexAffineLift := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  let v := fun z : ℍ => A.val.mulVec (complexAffineLift (K z))
  have hv : Continuous v := A.val.mulVecLin.continuous_of_finiteDimensional.comp (hl.comp hk)
  have hc (i : Fin 3) : Continuous fun z => v z i := (continuous_apply i).comp hv
  have h₂ : ∀ z, v z 2 ≠ 0 := hd
  apply isOpenEmbedding_halfPlaneKleinCoordinate.isInducing.continuous_iff.mpr
  rw [show halfPlaneKleinCoordinate ∘ F = fun z => projectiveAffineImage A.val (K z) from
    funext hcoord]
  change Continuous fun z => (⟨v z 0 / v z 2, v z 1 / v z 2⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp ((hc 0).div (hc 2) h₂)).add
    ((Complex.continuous_ofReal.comp ((hc 1).div (hc 2) h₂)).mul continuous_const)

theorem isometry_lift_of_local_projective_agreement {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X → Y) (hf : Function.Bijective f) (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) (hUd : U ⊆ ball 0 1)
    (hlocal : ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z)
    (hpres : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) :
    IsHomeomorph f ∧ ∃ e : ℍ ≃ᵢ ℍ,
      (∀ z, halfPlaneKleinCoordinate (e z) =
        projectiveAffineImage A.val (halfPlaneKleinCoordinate z)) ∧
      (∀ z, T.model.halfPlaneCover (e z) = f (S.model.halfPlaneCover z)) ∧
      ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y := by
  classical
  have hall := global_projective_cover_agreement S T f hf A hU hUn hUd hlocal hpres
  choose F hcoord hπ using fun z => (hall z).2
  have hd (z : ℍ) := (hall z).1
  have hc := continuous_projective_halfPlane_lift A F hd hcoord
  obtain ⟨hhomeo, hsur⟩ := homeomorph_and_surjective_of_halfPlane_lift S T f hf F hc hπ
  let K := halfPlaneKleinCoordinate
  have hin (z : ℍ) : K z ∈ ball 0 1 := by
    rw [← range_halfPlaneKleinCoordinate]
    exact ⟨z, rfl⟩
  have hD : ∀ x ∈ ball (0 : ℂ) 1, projectiveAffineDenominator A.val x ≠ 0 := by
    rw [← range_halfPlaneKleinCoordinate]
    rintro _ ⟨z, rfl⟩
    exact hd z
  have hMaps : MapsTo (projectiveAffineImage A.val) (ball 0 1) (ball 0 1) := by
    intro x hx
    rw [← range_halfPlaneKleinCoordinate] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [← hcoord z]
    exact hin (F z)
  have hSurj : SurjOn (projectiveAffineImage A.val) (ball 0 1) (ball 0 1) := by
    intro y hy
    rw [← range_halfPlaneKleinCoordinate] at hy
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨z, rfl⟩ := hsur w
    exact ⟨K z, hin z, (hcoord z).symm⟩
  have hiso := isometry_of_projectiveAffineImage_unitDisc A hD hMaps hSurj hcoord
  let e : ℍ ≃ᵢ ℍ := ⟨Equiv.ofBijective F ⟨hiso.injective, hsur⟩, hiso⟩
  exact ⟨hhomeo, e, hcoord, hπ, distance_eq_of_halfPlane_isometry_lift S T f hf.injective e hπ⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
