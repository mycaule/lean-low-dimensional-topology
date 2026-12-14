module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicCircle

/-! The same covering element for a full original simple geodesic is primitive
in the original projective deck group. Only the actual period-circle parameter
is changed to the ordinary circle; neither its traversal nor its matrix changes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Teichmuller

/-- The full covering period of the original embedded period circle is
primitive in the same whole group. No compactness of the surface is needed. -/
theorem OriginalClosedGeodesic.isPrimitive_of_covers_of_circle_injective
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    Fuchsian.IsPrimitive (Γ.map realSLMobius) (realSLMobius A) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun w => q.periodic.lift (e.symm w), hcont.comp e.symm.continuous⟩
  have hexp (t : I) : e ((t : ℝ) : AddCircle (1 : ℝ)) = Circle.expLoop t := by
    dsimp only [e]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.expLoop_apply]
    simp only [div_one]
  have hpoint (t : I) : (circleRepresentativeLoop c).2 t = q.toLoop.2 t := by
    change q.periodic.lift (e.symm (Circle.expLoop t)) = q.curve (t : ℝ)
    simpa only [← hexp t, e.symm_apply_apply] using q.periodic.lift_coe (t : ℝ)
  have hcov' : LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop c) := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcov
    refine ⟨γ, hγ, ?_, hend⟩
    intro t htI
    rw [hproj t htI, Path.extend_apply _ htI, Path.extend_apply _ htI]
    exact (hpoint ⟨t, htI⟩).symm
  exact Fuchsian.isPrimitive_of_covers_embeddedCircle hp c (hq.comp e.symm.injective)
    A hAΓ hA ht hcov'

end LowDimensionalTopology.Geometry.Surfaces
