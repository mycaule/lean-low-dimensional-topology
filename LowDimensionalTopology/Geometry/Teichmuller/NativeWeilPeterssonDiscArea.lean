module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscRegion
public import LowDimensionalTopology.Geometry.Teichmuller.SourceCompactFundamentalDomain

/-! # Finite area of the same original Cayley fundamental region -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Metric
open scoped ENNReal UpperHalfPlane Complex.UnitDisc

namespace LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare

open Hyperbolic WeilPetersson Surfaces

/-- The curvature minus one density gives exactly the original hyperbolic area.
The full matrix lift introduces no multiplicity factor. -/
theorem cayleyRegion_hyperbolicArea (F : Set ℍ) (hF : MeasurableSet F) :
    (∫⁻ w in cayleyRegion F, ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) =
      (volume : Measure ℍ) F := by
  let S : Set 𝔻 := cayleyHomeomorph '' F
  have hS : MeasurableSet S := cayleyHomeomorph.measurableEmbedding.measurableSet_image.mpr hF
  have himg : ((↑) : 𝔻 → ℂ) '' S = cayleyRegion F := by
    dsimp only [S]
    rw [Set.image_image]
    rfl
  have hinv : discToHalfPlane '' S = F := by
    change discToHalfPlane '' (halfPlaneToDisc '' F) = F
    rw [Set.image_image]
    simp only [discToHalfPlane_halfPlaneToDisc, Set.image_id']
  have h := discHyperbolicArea_eq_halfPlane_volume S hS
  rw [discHyperbolicArea, himg, hinv, discAreaMeasure,
    withDensity_apply _ (cayleyRegion_measurable F hF)] at h
  simpa only [discAreaDensity_formula] using h

theorem cayleyRegion_hyperbolicArea_lt_top (F : Set ℍ) (hF : MeasurableSet F)
    (hC : IsCompact (closure F)) :
    (∫⁻ w in cayleyRegion F, ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) < ⊤ := by
  rw [cayleyRegion_hyperbolicArea F hF]
  exact (measure_mono subset_closure).trans_lt hC.measure_lt_top

/-- The original compact uniformization supplies a finite-area disc fundamental
domain of its actual full determinant-one lift. -/
theorem exists_sourceFiniteDiscFundDomain {X : Type*} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p) :
    ∃ D : Set ℂ, TakhtajanTeo.IsFundDomainOn (liftedDiscGroup Γ) LiZhongQC.unitDisc D ∧
      (∫⁻ w in D, ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2)) < ⊤ := by
  obtain ⟨F, hF, hC⟩ := exists_sourceCompactHalfPlaneFundamentalRegion R hΓ hp
  exact ⟨cayleyRegion F, cayleyRegion_sourceFundDomain (sourceHalfPlaneFuchsianGroup hΓ) F hF,
    cayleyRegion_hyperbolicArea_lt_top F hF.1.measurableSet hC⟩

end LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare
