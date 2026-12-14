module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneUniformization
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S23_QCOnSurfaces

/-! The genuine covering-isometry comparison of two uniformizations in the
same original Riemann atlas. This exposes the existing mirror-model helper
for reuse on the actual intrinsic pants extension; it is not a new uniqueness
assumption or an independent choice of surface model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

/-- Two actual uniformizations of the same original Riemann surface differ
by an actual SL matrix above the identity of its carrier. -/
theorem RiemannSurface.exists_covering_realSL
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    {Γ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p q : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hq : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Δ q) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ z, q (A • z) = p z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let f := Homeomorph.refl X
  obtain ⟨b, hb⟩ := hq.2.2.1 (p UpperHalfPlane.I)
  obtain ⟨F, hF, _⟩ := exists_lift hp hq f UpperHalfPlane.I b hb
  have hf : IsKQCRS f 1 := (isKQCRS_one_iff f).mpr
    ⟨mdifferentiable_id, f.symm, mdifferentiable_id, f.symm_apply_apply, f.apply_symm_apply⟩
  obtain ⟨A, hA⟩ := utm_eq_smul_of_isKQC_one F (h23l_lift_isKQC hp hq hf hF)
  refine ⟨A, ?_⟩
  intro z
  rw [← hA z]
  exact hF z

/-- The same comparison, packaged as its genuine half-plane isometry. -/
theorem RiemannSurface.exists_covering_isometry
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    {Γ Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p q : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hq : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Δ q) :
    ∃ ι : ℍ ≃ᵢ ℍ, ∀ z, q (ι z) = p z := by
  obtain ⟨A, hA⟩ := R.exists_covering_realSL hp hq
  exact ⟨hSLIsometry A, hA⟩

end LowDimensionalTopology.Geometry.Surfaces
