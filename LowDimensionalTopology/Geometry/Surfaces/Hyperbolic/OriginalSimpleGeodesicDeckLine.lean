module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftDisjointness

/-! The complete lift of any original simple closed geodesic is simple
modulo every subgroup of the actual ambient deck action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem OriginalClosedGeodesic.complete_lift_line_deck_simple
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ z : ℍ, M.halfPlaneCover (A • z) = M.halfPlaneCover z) :
    Disjoint L.carrier ((A • · : ℍ → ℍ) '' L.carrier) ∨
      (A • · : ℍ → ℍ) '' L.carrier = L.carrier := by
  let K := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)
  have hK : K.carrier = (A • · : ℍ → ℍ) '' L.carrier :=
    L.realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ A)
  by_cases he : L = K
  · exact Or.inr (hK.symm.trans (congrArg HalfPlaneLine.carrier he).symm)
  · left
    rw [← hK]
    apply (q.complete_lift_lines_hDisjoint hq L K hL ?_ he).2.2
    rintro _ ⟨z, hz, rfl⟩
    rw [hK] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [hA]
    exact hL ⟨u, hu, rfl⟩

theorem OriginalClosedGeodesic.complete_lift_line_group_simple
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover) :
    ∀ A ∈ Γ, Disjoint L.carrier ((A • · : ℍ → ℍ) '' L.carrier) ∨
      (A • · : ℍ → ℍ) '' L.carrier = L.carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  intro A hA
  exact q.complete_lift_line_deck_simple hq L hL A (LiZhongQC.s30a_p_smul hp hA)

end LowDimensionalTopology.Geometry.Surfaces
