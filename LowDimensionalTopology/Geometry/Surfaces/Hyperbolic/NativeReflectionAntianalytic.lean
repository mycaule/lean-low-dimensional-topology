module
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticCoveringDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ChartwiseRectifiability
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneUniformization

/-! The actual negative native isometries are antiholomorphic in every
original chart. Their true Cayley disc conjugates and analytic covering
descents retain that property, without an antianalyticity certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem upperHalfPlane_axisReflection_antianalytic :
    RiemannAntianalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
      (UpperHalfPlane.J • · : ℍ → ℍ) := by
  refine ⟨continuous_const_smul UpperHalfPlane.J, ?_⟩
  intro e he g hg
  change e ∈ ({chartAt ℂ UpperHalfPlane.I} : Set (OpenPartialHomeomorph ℍ ℂ)) at he
  change g ∈ ({chartAt ℂ UpperHalfPlane.I} : Set (OpenPartialHomeomorph ℍ ℂ)) at hg
  rw [mem_singleton_iff] at he hg
  subst e
  subst g
  apply (differentiable_id.neg.differentiableOn).congr
  intro z hz
  change conj (((UpperHalfPlane.J • (chartAt ℂ UpperHalfPlane.I).symm z : ℍ) : ℂ)) = -z
  rw [UpperHalfPlane.coe_J_smul, map_neg, Complex.conj_conj]
  congr 1
  exact (chartAt ℂ UpperHalfPlane.I).right_inv hz.1

theorem upperHalfPlane_negativeSL_antianalytic
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    RiemannAntianalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
      (fun u : ℍ => A • (UpperHalfPlane.J • u)) := by
  have hA : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
      (A • · : ℍ → ℍ) := by
    apply riemannAnalyticMap_of_contMDiff_ofManifold
    exact UpperHalfPlane.contMDiff_smul (by simp)
  exact hA.comp_antianalytic upperHalfPlane_axisReflection_antianalytic

/-- The actual Cayley homeomorphism into the original sphere-disc atlas. -/
theorem cayleyExtendedDiscHomeomorph_analytic :
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) discRiemannSurface.toRiemannAtlas
      (cayleyHomeomorph.trans discFiniteHomeomorph.symm) := by
  obtain ⟨e, he, _heinv⟩ := LiZhongQC.s22c6_cayley_diffeomorph
  have heq : (e : ℍ → standardUnitDiscOpens) = halfPlaneToDisc := by
    funext z
    apply Subtype.ext
    exact he z
  have hcayley : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ)
      standardUnitDiscRiemannSurface.toRiemannAtlas halfPlaneToDisc := by
    rw [← heq]
    exact riemannAnalyticMap_of_contMDiff_ofManifold e.contMDiff_toFun
  exact (riemannAnalyticMap_homeomorph_symm standardUnitDiscHomeomorph
    standardUnitDiscHomeomorph_analytic).comp hcayley

/-- Actual negative native matrices give antiholomorphic whole-disc
homeomorphisms in the specified original disc atlas. -/
theorem cayley_negativeSL_antianalytic
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    let C := cayleyHomeomorph.trans discFiniteHomeomorph.symm
    RiemannAntianalyticMap discRiemannSurface.toRiemannAtlas discRiemannSurface.toRiemannAtlas
      (fun u => C (A • (UpperHalfPlane.J • C.symm u))) := by
  let C := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  exact cayleyExtendedDiscHomeomorph_analytic.comp_antianalytic
    ((upperHalfPlane_negativeSL_antianalytic A).comp_analytic
      (riemannAnalyticMap_homeomorph_symm C cayleyExtendedDiscHomeomorph_analytic))

/-- A true negative native covering square proves antiholomorphicity of
the actual map between the original two surface atlases. -/
theorem HyperbolicSurfaceModel.antianalytic_of_negativeSL_cover_square
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X → Y) (he : Continuous e) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (A • (UpperHalfPlane.J • u)) = e (M.halfPlaneCover u)) :
    RiemannAntianalyticMap R.toRiemannAtlas S.toRiemannAtlas e :=
  RiemannAntianalyticMap.descend_cover_square M.halfPlaneCover N.halfPlaneCover
    M.halfPlaneCover_analytic M.halfPlaneCover_covering.isLocalHomeomorph M.halfPlaneCover_surjective
    N.halfPlaneCover_analytic _ e (upperHalfPlane_negativeSL_antianalytic A) he hcover

end LowDimensionalTopology.Geometry.Surfaces
