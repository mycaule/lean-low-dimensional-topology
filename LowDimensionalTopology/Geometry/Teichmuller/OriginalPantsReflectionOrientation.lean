module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionIsometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffActualPerpendicularMirror
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.FullDisplacementDetermination
/-!
# The actual negative covering action on the original intrinsic pants model

The old original-J negative-matrix theorem is reused through a public alias.
The genuine same-atlas covering comparison supplies a real SL matrix, so
conjugating the actual original negative lift keeps its determinant negative.
The result covers the same induced quotient involution on the independent
model already in the original FN record. No new orientation certificate is
assumed and no cuff-copy permutation is forced to be the identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- The actual induced reflection has a genuine negative-determinant GL
covering action through the SAME intrinsic model's original cover. -/
theorem OriginalFNIntrinsicPants.negative_matrix_of_induced_reflection
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (F : D.Extension ≃ₜ D.Extension) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hF : ∀ u : extendedUnitDisc,
      F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (f u)) :
    ∃ g : GL (Fin 2) ℝ, g.val.det < 0 ∧
      ∀ z, D.model.halfPlaneCover (g • z) = F (D.model.halfPlaneCover z) := by
  let B : HyperbolicSurfaceModel D.riemannSurface := pantsNielsenExtensionModel M C D.seed
  let coord : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  obtain ⟨ι, hι⟩ := M.exists_isometry_of_anticonformal_discLift R J hJ f hf
  have hιcover (z : ℍ) : M.halfPlaneCover (ι z) = J (M.halfPlaneCover z) := by
    change M.discCover (coord (ι z)) = J (M.discCover (coord z))
    exact (congrArg M.discCover (hι z).symm).trans (hf (coord z))
  obtain ⟨g, hg, hgι⟩ := M.anticonformalLift_negative_matrix R J hJ ι hιcover
  have hdisc (z : ℍ) : f (coord z) = coord (g • z) :=
    (hι z).trans (congrArg coord (hgι z).symm)
  obtain ⟨ΓN, _hΓN, hpN⟩ := D.model.exists_halfPlaneCover_uniformization
  obtain ⟨ΓB, _hΓB, hpB⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA⟩ := D.riemannSurface.exists_covering_realSL hpN hpB
  let gD : GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹ * g * Matrix.SpecialLinearGroup.mapGL ℝ A
  have hdet : gD.val.det < 0 := by
    change Matrix.det (A⁻¹.val * g.val * A.val) < 0
    rw [Matrix.det_mul, Matrix.det_mul, A.det_coe, A⁻¹.det_coe, one_mul, mul_one]
    exact hg
  have hFB (z : ℍ) : F (B.halfPlaneCover z) = B.halfPlaneCover (g • z) := by
    change F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (coord z)) =
      mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (coord (g • z))
    exact (hF _).trans (congrArg (fun u : extendedUnitDisc =>
      mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) (hdisc z))
  have hAinv (w : ℍ) : D.model.halfPlaneCover (A⁻¹ • w) = B.halfPlaneCover w := by
    have h := hA (A⁻¹ • w)
    rw [smul_inv_smul] at h
    exact h.symm
  refine ⟨gD, hdet, ?_⟩
  intro z
  change D.model.halfPlaneCover
    ((Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹ * g * Matrix.SpecialLinearGroup.mapGL ℝ A) • z) = _
  rw [mul_smul, mul_smul]
  change D.model.halfPlaneCover (A⁻¹ • (g • (A • z))) = _
  rw [hAinv, ← hFB, hA]

/-- Produce the entire actual quotient reflection and its negative covering
matrix directly from the given original pants-preserving involution. -/
theorem OriginalFNIntrinsicPants.exists_negative_matrix_induced_reflection
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (σ : Equiv.Perm (Fin 3)) (g : GL (Fin 2) ℝ),
      g.val.det < 0 ∧ (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (σ i)).curve) ∧
      (∀ z, D.model.halfPlaneCover (g • z) = F (D.model.halfPlaneCover z)) ∧
      ∀ x y, D.model.distance (F x) (F y) = D.model.distance x y := by
  obtain ⟨F, f, hf, hF, hinv, hK, hcl⟩ :=
    M.exists_originalPants_reflection_homeomorph R C D.pants D.seed J hJ hJC
  obtain ⟨σ, hσ⟩ := D.exists_boundary_permutation F hK
  obtain ⟨g, hg, hcover⟩ := D.negative_matrix_of_induced_reflection J hJ F f hf hF
  exact ⟨F, σ, g, hg, D.projection_square_of_discLift J F f hf hF, hinv, hK, hcl, hσ, hcover,
    D.model.distance_of_involutive_covering_isometry F hinv (hGLIsometry g) hcover⟩

end LowDimensionalTopology.Geometry.Teichmuller
