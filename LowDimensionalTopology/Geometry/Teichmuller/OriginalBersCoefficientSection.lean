module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeNonzeroBersDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCoefficientProjection

/-!
# A differentiable local coefficient section at the original Bers point

Compose the actual Bers translation, the literal Ahlfors--Weill coefficient,
and the actual normalized coefficient pullback. The resulting section takes
values in the original coefficient ball and is a local right inverse to the
original projection. Its derivative comes from the existing derivatives of
these same three maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami Surfaces

variable {Γ : Subgroup Deck}

/-- The literal original compatible coefficient section at a fixed actual point. -/
def originalBersCoefficientSection (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ)
    (φ : BersWeighted.Automorphic Γ) : Space Γ :=
  gammaPullback hΓ ν (BersWeighted.ahlforsWeill (bersTranslation hΓ ν φ))

/-- The section always has the original strict subunit coefficient norm. -/
theorem norm_originalBersCoefficientSection_lt_one
    (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) (φ : BersWeighted.Automorphic Γ) :
    ‖originalBersCoefficientSection hΓ ν φ‖ < 1 := by
  change ‖pullback ν (BersWeighted.ahlforsWeill (bersTranslation hΓ ν φ)).val‖ < 1
  exact norm_pullback_lt_one ν _

/-- The section has the original coefficient as its actual base value. -/
theorem originalBersCoefficientSection_base (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) :
    originalBersCoefficientSection hΓ ν (baseBersValue hΓ ν) = ν.val := by
  unfold originalBersCoefficientSection
  rw [bersTranslation_base,
    (BersWeighted.ahlforsWeill (Γ := deformedGroup hΓ ν)).map_zero]
  apply Subtype.ext
  exact pullback_base ν

/-- The original Bers projection cancels the section on a genuine neighborhood. -/
theorem automorphicProjection_originalBersCoefficientSection_eventually
    (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) :
    ∀ᶠ φ in 𝓝 (baseBersValue hΓ ν),
      BersWeighted.automorphicProjection hΓ (originalBersCoefficientSection hΓ ν φ) = φ :=
  inverseBersGerm_bersTranslation_eventually hΓ ν

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

/-- The actual continuous linear derivative of the original coefficient section. -/
def originalBersCoefficientSectionDerivative (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) :
    BersWeighted.Automorphic Γ →L[ℂ] Space Γ :=
  ((gammaInverse hΓ ν).comp
    (BersWeighted.ahlforsWeill (Γ := deformedGroup hΓ ν))).comp
      (inverseBersDerivativeEquiv R hp hg hgenus hΓ ν).symm.toContinuousLinearMap

/-- The section is genuinely differentiable in the original Banach norms. -/
theorem hasFDerivAt_originalBersCoefficientSection
    (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) :
    HasFDerivAt (originalBersCoefficientSection hΓ ν)
      (originalBersCoefficientSectionDerivative R hp hg hgenus hΓ ν)
      (baseBersValue hΓ ν) := by
  let A := BersWeighted.ahlforsWeill (Γ := deformedGroup hΓ ν)
  have hpull : HasFDerivAt (gammaPullback hΓ ν) (gammaInverse hΓ ν)
      (A (0 : BersWeighted.Automorphic (deformedGroup hΓ ν))) := by
    rw [A.map_zero]
    exact hasFDerivAt_gammaPullback hΓ ν
  have hcomp := hpull.comp (0 : BersWeighted.Automorphic (deformedGroup hΓ ν)) A.hasFDerivAt
  have hcomp' : HasFDerivAt (gammaPullback hΓ ν ∘ A) ((gammaInverse hΓ ν).comp A)
      (bersTranslation hΓ ν (baseBersValue hΓ ν)) := by
    rw [bersTranslation_base]
    exact hcomp
  exact hcomp'.comp (baseBersValue hΓ ν) (hasFDerivAt_bersTranslation R hp hg hgenus hΓ ν)

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open GammaMeasurableBeltrami NormalizedCoefficientTransport Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hP" => canonicalHandleGroupPresentation g
local notation "π" => coefficientProjection R hg hgenus hP hΓ hfree hp

/-- Near any coefficient of the same original Bers point, the same fixed
section recovers precisely the actual marked-surface projection. -/
theorem coefficientProjection_originalBersCoefficientSection_eventually
    (ν μ₀ : Ball Γ) (hbase : baseBersValue hΓ μ₀ = baseBersValue hΓ ν) :
    ∀ᶠ μ : Space Γ in 𝓝 μ₀.val,
      π (originalBersCoefficientSection hΓ ν (BersWeighted.automorphicProjection hΓ μ)) = π μ := by
  have ht : Tendsto (BersWeighted.automorphicProjection hΓ) (𝓝 μ₀.val)
      (𝓝 (baseBersValue hΓ ν)) := by
    have h := (hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ μ₀).continuousAt
    change Tendsto (BersWeighted.automorphicProjection hΓ) (𝓝 μ₀.val)
      (𝓝 (baseBersValue hΓ μ₀)) at h
    exact hbase ▸ h
  filter_upwards [ht.eventually
    (automorphicProjection_originalBersCoefficientSection_eventually hΓ ν)] with μ hμ
  apply bersCoordinates_injective R hg hgenus hP hΓ hfree hp
  rw [coefficientProjection_coordinates, coefficientProjection_coordinates]
  exact congrArg (weightedLinearBersCoordinates R hg hgenus hP hΓ hp) hμ

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
