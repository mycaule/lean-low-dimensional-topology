module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnticonformalIsometricLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPerpendicularReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.IsometricCircle.GeneralizedIsometricCircles

/-!
# The actual perpendicular mirror of the same reversing lift

The given lift still covers the same original anticonformal involution.
Composing that lift with the existing minus-conjugation map and using the
same-J conformal-lift theorem retains its actual negative-determinant
matrix representation. Its actual fixed point supplies the trace-zero
reflection criterion already proved for the hyperbolic plane.

The actual reversed axis exchanges two specified symmetric points. The
existing perpendicular-bisector theorem then identifies the mirror at
their genuine midpoint. The resulting covering square and orthogonality
are the inputs of `originalCuffTwistPhase_of_perpendicular_reflection`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC Teichmuller.GeneralQC

private theorem original_anticonformal_lift_negative_matrix
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z)) :
    ∃ g : GL (Fin 2) ℝ, g.val.det < 0 ∧ ∀ z : ℍ, g • z = ι z := by
  classical
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  obtain ⟨Γ, _hdeck, hp⟩ := B.exists_halfPlaneCover_uniformization
  have hΓ : IsFuchsian Γ := LiZhongQC.utm_x_isFuchsian hp
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  have hσ (z : ℍ) : σ z = verticalReflection 0 z := by
    apply UpperHalfPlane.ext
    rw [hs.2.2.1, verticalReflection_coe]
    simp
  have hσσ (z : ℍ) : σ (σ z) = z := by
    apply UpperHalfPlane.ext
    rw [hs.2.2.1, hs.2.2.1]
    simp
  have hJinv (x : X) : J.symm x = J x := by
    apply J.injective
    rw [J.apply_symm_apply, hJ.1]
  let wJ : ℍ ≃ₜ ℍ := σ.trans ι.toHomeomorph
  have hwJ : IsLift (fun τ => B.halfPlaneCover (σ τ)) B.halfPlaneCover J.symm wJ := by
    intro τ
    change B.halfPlaneCover (ι (σ τ)) = J.symm (B.halfPlaneCover (σ τ))
    rw [hcover, hJinv]
  obtain ⟨A, hA⟩ := originalMirror_referenceLift_mobius R hp hΓ J hJ wJ hwJ
  let g : GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.mapGL ℝ A * (HalfPlaneLine.vertical 0).reflectionMatrix
  have hdet : g.val.det < 0 := by
    change Matrix.det (A.val * (HalfPlaneLine.vertical 0).reflectionMatrix.val) < 0
    rw [Matrix.det_mul, A.det_coe, one_mul]
    exact (HalfPlaneLine.vertical 0).reflectionMatrix_det_neg
  refine ⟨g, hdet, ?_⟩
  intro z
  have h := hA (σ z)
  change ι (σ (σ z)) = A • σ z at h
  rw [hσσ z] at h
  dsimp only [g]
  rw [mul_smul, HalfPlaneLine.reflectionMatrix_action]
  change A • verticalReflection 0 z = ι z
  rw [← hσ z]
  exact h.symm

/-- The negative-determinant matrix of the actual lift of the SAME given
anticonformal involution, without an axis-reversal or fixed-point input. -/
theorem HyperbolicSurfaceModel.anticonformalLift_negative_matrix
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z)) :
    ∃ g : GL (Fin 2) ℝ, g.val.det < 0 ∧ ∀ z : ℍ, g • z = ι z :=
  original_anticonformal_lift_negative_matrix R B J hJ ι hcover

/-- The same actual lift, covering the given original anticonformal map
and reversing the given axis, is reflection in a mirror perpendicular to
that very axis at its specified reversal center. -/
theorem HyperbolicSurfaceModel.exists_actualPerpendicularMirror_of_axisReversingLift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z))
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) (K : HalfPlaneLine)
    (hrange : range γ = K.carrier) (s₀ : ℝ)
    (hline : ∀ s : ℝ, ι (γ s) = γ (2 * s₀ - s)) :
    ∃ L : HalfPlaneLine,
      (∀ z : ℍ, L.reflection z = ι z) ∧
      (∀ z : ℍ, B.halfPlaneCover (L.reflection z) = J (B.halfPlaneCover z)) ∧
      L.OrthogonalAt K (γ s₀) := by
  obtain ⟨g, hdet, hg⟩ := original_anticonformal_lift_negative_matrix R B J hJ ι hcover
  have hfixed : g • γ s₀ = γ s₀ := by
    rw [hg (γ s₀), hline s₀, show 2 * s₀ - s₀ = s₀ by ring]
  have htrace : Matrix.trace g.val = 0 :=
    (UpperHalfPlane.exists_gl_smul_eq_self_iff_trace_eq_zero hdet).mp ⟨γ s₀, hfixed⟩
  obtain ⟨L, hL⟩ := realGL_trace_zero_is_reflection g hdet htrace
  have hLi (z : ℍ) : L.reflection z = ι z := (congrFun hL z).symm.trans (hg z)
  let a := γ (s₀ - 1)
  let b := γ (s₀ + 1)
  have hab : a ≠ b := by
    intro he
    have ht : s₀ - 1 = s₀ + 1 := hγ.1.injective he
    linarith
  have hswap : L.reflection a = b := by
    rw [hLi]
    change ι (γ (s₀ - 1)) = γ (s₀ + 1)
    rw [hline]
    congr 1
    ring
  have hmid : IsHMidpoint a b (γ s₀) := by
    constructor
    · exact ⟨γ, hγ, s₀ - 1, s₀ + 1, by linarith, rfl, rfl,
        s₀, ⟨by linarith, by linarith⟩, rfl⟩
    · change dist (γ (s₀ - 1)) (γ s₀) = dist (γ s₀) (γ (s₀ + 1))
      rw [hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq]
      congr 1
      ring
  have hbisector : IsHPerpendicularBisector L a b :=
    (hPerpendicularBisector_iff_carrier hab).mpr
      (L.carrier_eq_equidistant_of_reflection_swap a b hab hswap)
  obtain ⟨K', w, ha, hb, hw, horth⟩ := hbisector
  have hK : K' = K := by
    apply K'.eq_of_two_points K hab ha hb
    · rw [← hrange]
      exact ⟨s₀ - 1, rfl⟩
    · rw [← hrange]
      exact ⟨s₀ + 1, rfl⟩
  have hwcenter : w = γ s₀ := hmid.unique hw hab
  have hKL : K.OrthogonalAt L (γ s₀) := by
    simpa only [hK, hwcenter] using horth
  refine ⟨L, hLi, ?_, ?_⟩
  · intro z
    rw [hLi, hcover]
  · exact ⟨hKL.2.1, hKL.1, (real_inner_comm _ _).trans hKL.2.2⟩

end LowDimensionalTopology.Geometry.Surfaces
