module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationCoveringIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionModel
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
/-!
# The given reflection is isometric on its own original FN pants model

Every actual disc lift of the given anticonformal involution differs, after
the literal Cayley coordinate, from its known isometric lift by a genuine SL
deck action. The existing same-atlas uniformization comparison transports this
to the independent model already present in the original FN record. Thus the
actual quotient involution preserves its model distance and has an actual
covering isometry. No isometry or seam-matching certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius LiZhongQC

/-- Every actual disc lift of the same given anticonformal involution is a genuine half-plane
isometry in the original Cayley coordinate. -/
theorem HyperbolicSurfaceModel.exists_isometry_of_anticonformal_discLift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u)) :
    ∃ ι : ℍ ≃ᵢ ℍ, ∀ z,
      f (discFiniteHomeomorph.symm (halfPlaneToDisc z)) =
        discFiniteHomeomorph.symm (halfPlaneToDisc (ι z)) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨ι₀, hι₀⟩ := M.exists_originalAnticonformal_isometricLift R J hJ
  let C : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let G : ℍ ≃ₜ ℍ := C.trans (f.trans C.symm)
  have hG (z : ℍ) : M.halfPlaneCover (G z) = J (M.halfPlaneCover z) := by
    change M.discCover (C (C.symm (f (C z)))) = J (M.discCover (C z))
    rw [C.apply_symm_apply, hf]
  obtain ⟨Γ, hdeck, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, hAI⟩ := (hp.2.2.2 (ι₀ UpperHalfPlane.I) (G UpperHalfPlane.I)).mp
    ((hι₀ UpperHalfPlane.I).trans (hG UpperHalfPlane.I).symm)
  let ι : ℍ ≃ᵢ ℍ := ι₀.trans (hSLIsometry A)
  have hGι : (G : ℍ → ℍ) = ι :=
    M.halfPlaneCover_covering.eq_of_comp_eq G.continuous ι.continuous
      (by
        funext z
        change M.halfPlaneCover (G z) = M.halfPlaneCover (A • ι₀ z)
        rw [(hdeck A).mp hA, hG, hι₀]) UpperHalfPlane.I hAI.symm
  refine ⟨ι, ?_⟩
  intro z
  change f (C z) = C (ι z)
  calc
    f (C z) = C (G z) := (C.apply_symm_apply _).symm
    _ = C (ι z) := congrArg C (congrFun hGι z)

/-- An actual involution with a genuine covering isometry preserves the original model distance. -/
theorem HyperbolicSurfaceModel.distance_of_involutive_covering_isometry
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (F : X ≃ₜ X) (hFF : Function.Involutive F)
    (ι : ℍ ≃ᵢ ℍ) (hι : ∀ z, M.halfPlaneCover (ι z) = F (M.halfPlaneCover z))
    (x y : X) : M.distance (F x) (F y) = M.distance x y := by
  have hle (a b : X) : M.distance (F a) (F b) ≤ M.distance a b := by
    obtain ⟨w, rfl⟩ := M.halfPlaneCover_surjective a
    obtain ⟨t, ht, hd⟩ := M.exists_distance_realizing_halfPlane_lift w b
    calc
      M.distance (F (M.halfPlaneCover w)) (F b) =
          M.distance (M.halfPlaneCover (ι w)) (M.halfPlaneCover (ι t)) := by rw [hι, hι, ht]
      _ ≤ dist (ι w) (ι t) := M.distance_halfPlaneCover_le _ _
      _ = dist w t := ι.dist_eq _ _
      _ = M.distance (M.halfPlaneCover w) b := hd.symm
  apply le_antisymm (hle x y)
  have h := hle (F x) (F y)
  rwa [hFF x, hFF y] at h
end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- The constructed quotient reflection has an actual isometric lift through the same original
intrinsic model covering. -/
theorem OriginalFNIntrinsicPants.covering_isometry_of_induced_reflection
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (F : D.Extension ≃ₜ D.Extension) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hF : ∀ u : extendedUnitDisc,
      F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (f u)) :
    ∃ ι : ℍ ≃ᵢ ℍ, ∀ z, D.model.halfPlaneCover (ι z) = F (D.model.halfPlaneCover z) := by
  let B : HyperbolicSurfaceModel D.riemannSurface := pantsNielsenExtensionModel M C D.seed
  obtain ⟨ι, hι⟩ := M.exists_isometry_of_anticonformal_discLift R J hJ f hf
  obtain ⟨ΓN, _hΓN, hpN⟩ := D.model.exists_halfPlaneCover_uniformization
  obtain ⟨ΓB, _hΓB, hpB⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨κ, hκ⟩ := D.riemannSurface.exists_covering_isometry hpN hpB
  have hFB (z : ℍ) : F (B.halfPlaneCover z) = B.halfPlaneCover (ι z) := by
    change F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed)
      (discFiniteHomeomorph.symm (halfPlaneToDisc z))) =
      mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed)
        (discFiniteHomeomorph.symm (halfPlaneToDisc (ι z)))
    exact (hF _).trans (congrArg (fun u : extendedUnitDisc =>
      mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) (hι z))
  refine ⟨κ.trans (ι.trans κ.symm), ?_⟩
  intro z
  change D.model.halfPlaneCover (κ.symm (ι (κ z))) = F (D.model.halfPlaneCover z)
  calc
    D.model.halfPlaneCover (κ.symm (ι (κ z))) =
        B.halfPlaneCover (κ (κ.symm (ι (κ z)))) := (hκ _).symm
    _ = B.halfPlaneCover (ι (κ z)) := congrArg B.halfPlaneCover (κ.apply_symm_apply _)
    _ = F (B.halfPlaneCover (κ z)) := (hFB (κ z)).symm
    _ = F (D.model.halfPlaneCover z) := congrArg F (hκ z)

/-- The given reflection induces an actual involutive isometry on the chosen intrinsic pants
extension, with its true cuff-copy permutation. -/
theorem OriginalFNIntrinsicPants.exists_isometric_induced_reflection
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (σ : Equiv.Perm (Fin 3)) (ι : ℍ ≃ᵢ ℍ),
      (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (σ i)).curve) ∧
      (∀ z, D.model.halfPlaneCover (ι z) = F (D.model.halfPlaneCover z)) ∧
      ∀ x y, D.model.distance (F x) (F y) = D.model.distance x y := by
  obtain ⟨F, f, hf, hF, hinv, hK, hcl⟩ :=
    M.exists_originalPants_reflection_homeomorph R C D.pants D.seed J hJ hJC
  obtain ⟨σ, hσ⟩ := D.exists_boundary_permutation F hK
  obtain ⟨ι, hι⟩ := D.covering_isometry_of_induced_reflection J hJ F f hf hF
  exact ⟨F, σ, ι, D.projection_square_of_discLift J F f hf hF, hinv, hK, hcl, hσ, hι,
    D.model.distance_of_involutive_covering_isometry F hinv ι hι⟩

end LowDimensionalTopology.Geometry.Teichmuller
