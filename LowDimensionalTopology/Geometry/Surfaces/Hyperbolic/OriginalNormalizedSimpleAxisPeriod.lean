module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleAxisPeriod

/-! Positive real coordinate changes retain the original simple full axis period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- The same original full loop supplies an actual simple axis period
after any specified real SL normalization of the original covering. -/
theorem OriginalClosedGeodesic.exists_normalized_simple_unit_axis_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (b : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hb : Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → X))
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ B ∈ LiZhongQC.conjGroup Γ Q,
      LiZhongQC.Covers (LiZhongQC.adjustProjection M.halfPlaneCover Q) B b.toLoop ∧
      ∃ δ : ℝ → ℍ, IsHGeodesicParam δ ∧
        range (LiZhongQC.adjustProjection M.halfPlaneCover Q ∘ δ) = range b.curve ∧
        (∀ t : ℝ, δ (t + b.length.toReal) = B • δ t) ∧
        ∀ a : ℝ, InjOn (LiZhongQC.adjustProjection M.halfPlaneCover Q ∘ δ)
          (Ico a (a + b.length.toReal)) := by
  obtain ⟨A, hA, htA, hAΓ, hcov, γ, hγ, hrange, himage, hperiod, hinj⟩ :=
    b.exists_simple_unit_axis_period hp hb
  let B := Q * A * Q⁻¹
  let δ : ℝ → ℍ := fun t => Q • γ t
  let L := (hHyperbolicAxis A hA htA).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  have hδrange : range δ = L.carrier := by
    change range ((fun z : ℍ => Q • z) ∘ γ) = L.carrier
    rw [range_comp, hrange, HalfPlaneLine.realGLMap_carrier]
    rfl
  have hδ : IsHGeodesicParam δ :=
    ⟨(isometry_smul ℍ Q).comp hγ.1, hδrange.symm ▸ L.isHLine⟩
  have hproj : LiZhongQC.adjustProjection M.halfPlaneCover Q ∘ δ = M.halfPlaneCover ∘ γ := by
    funext t
    change M.halfPlaneCover (Q⁻¹ • (Q • γ t)) = M.halfPlaneCover (γ t)
    rw [inv_smul_smul]
  refine ⟨B, Subgroup.mem_map.mpr ⟨A, hAΓ, rfl⟩, ?_, δ, hδ, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hcp, hcend⟩ := hcov
    refine ⟨fun t => Q • c t, (continuous_const_smul Q).comp_continuousOn hc, ?_, ?_⟩
    · intro t ht
      change M.halfPlaneCover (Q⁻¹ • (Q • c t)) = _
      rw [inv_smul_smul]
      exact hcp t ht
    · change Q • c 1 = (Q * A * Q⁻¹) • (Q • c 0)
      rw [hcend]
      simp only [mul_smul, inv_smul_smul]
  · rw [hproj, range_comp]
    exact himage
  · intro t
    change Q • γ (t + b.length.toReal) = (Q * A * Q⁻¹) • (Q • γ t)
    rw [hperiod]
    simp only [mul_smul, inv_smul_smul]
  · intro a
    rw [hproj]
    exact hinj a

end LowDimensionalTopology.Geometry.Surfaces
