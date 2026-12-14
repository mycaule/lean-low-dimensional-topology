module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFundamentalReflection
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscArea

/-! # Source cofiniteness for the original compact uniformization

The already proved finite-area witness is compared with the source's actual
chosen exterior domain using its full existing reflection and domain-comparison
proofs. Both ineffective signs remain in the same lifted matrix group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare

open Surfaces

/-- The actual full matrix lift of the original compact uniformizing group
satisfies the unchanged source `IsCofinite`, including its chosen exterior area. -/
theorem liftedDiscGroup_sourceCofinite {X : Type*} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p) :
    TakhtajanTeo.IsCofinite (liftedDiscGroup Γ) := by
  obtain ⟨F, hF, harea⟩ := exists_sourceFiniteDiscFundDomain R hΓ hp
  exact TakhtajanTeo.isCofinite_of_finiteDiscDomain
    (liftedDiscGroup_sourceFuchsian Γ hΓ) hF harea

/-- The source's chosen disc domain also has the original finite hyperbolic
area. No source domain or area assumption is supplied by the caller. -/
theorem liftedDiscGroup_chosenDiscArea_lt_top {X : Type*} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p) :
    (∫⁻ z in TakhtajanTeo.fundDomainOn (liftedDiscGroup Γ) LiZhongQC.unitDisc,
      ENNReal.ofReal (TakhtajanTeo.rho z)) < ⊤ := by
  obtain ⟨F, hF, harea⟩ := exists_sourceFiniteDiscFundDomain R hΓ hp
  have hchosen := TakhtajanTeo.isFundDomainOn_fundDomainOn_of_exists ⟨F, hF⟩
  rw [TakhtajanTeo.fdD_lintegral_rho_independent
    (liftedDiscGroup_sourceFuchsian Γ hΓ) hchosen hF]
  exact harea

end LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare
