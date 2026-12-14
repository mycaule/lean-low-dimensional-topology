module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanAlong
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanLieForm
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPTwistCoefficientInvariance

/-!
# Direct consumers of the original WP Cartan identity

The original pullback derivative and coefficient-invariance theorems receive
the proved Cartan identity internally. Their other geometric, regularity,
length-duality and closedness inputs remain explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3*g-3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "Ω" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "ωWP" => nativeWeilPeterssonRealFundamentalForm
  R hp hg hgenus hΓ hfree hsmooth
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  (I := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)

/-- The actual given-flow derivative equals the existing smooth field form,
with its Cartan premise supplied by the original producer. -/
theorem nativeWP_formLieDerivativeAlong_eq_field_of_flow
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (V : TopologicalSpace.Opens T) (ε : ℝ) (hε : 0 < ε) (Φ : ℝ → T → T) :
    letI := C
    letI : IsManifold RI ω T := realManifold
    ∀ (W _Y _Z : FormInterior.SmoothVectorField RI (M := T))
      (hzero : ∀ r ∈ V, Φ 0 r = r)
      (hflow : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        ∀ r ∈ V, s+t ∈ Ioo (-ε) ε → Φ t r ∈ V → Φ (s+t) r = Φ s (Φ t r))
      (hΦ : ContMDiffOn (𝓘(ℝ).prod RI) RI ∞
        (fun z : ℝ × T => Φ z.1 z.2) (Ioo (-ε) ε ×ˢ (V : Set T)))
      (hgen : ∀ t ∈ Ioo (-ε) ε, ∀ r ∈ V,
        mfderiv 𝓘(ℝ) RI (fun s : ℝ => Φ s r) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = W (Φ t r)),
      ∀ (q : T) (hq : q ∈ V),
        nativeWeilPeterssonFormLieDerivativeAlong R hp hg hgenus hΓ hfree hsmooth
          q V hq ε hε Φ W hzero hflow hΦ hgen =
        nativeWeilPeterssonFormLieDerivative R hp hg hgenus hΓ hfree hsmooth hWP W q := by
  let := C
  let : IsManifold RI ω T := realManifold
  intro W Y Z hzero hflow hΦ hgen
  exact nativeWP_formLieDerivativeAlong_eq_field
    R hp hg hgenus hΓ hfree hsmooth hWP V ε hε Φ W Y Z hzero hflow hΦ hgen
    (originalWeilPeterssonFormCartanAlong
      R hp hg hgenus hΓ hfree hsmooth hWP V ε hε Φ W Y Z hzero hflow hΦ hgen)

/-- Length duality, closedness and commuting fields imply the original
coefficient derivative vanishes, using the proved Cartan identity. -/
theorem nativeWP_coefficient_twistDerivative_zero_of_flow_and_lengthDuality
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (α : LiZhongQC.Loop X) (V : TopologicalSpace.Opens T)
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ → T → T) :
    letI := C
    letI : IsManifold RI ω T := realManifold
    ∀ (W Y Z : FormInterior.SmoothVectorField RI (M := T))
      (_hzero : ∀ r ∈ V, Φ 0 r = r)
      (_hflow : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        ∀ r ∈ V, s+t ∈ Ioo (-ε) ε → Φ t r ∈ V → Φ (s+t) r = Φ s (Φ t r))
      (_hΦ : ContMDiffOn (𝓘(ℝ).prod RI) RI ∞
        (fun z : ℝ × T => Φ z.1 z.2) (Ioo (-ε) ε ×ˢ (V : Set T)))
      (_hgen : ∀ t ∈ Ioo (-ε) ε, ∀ r ∈ V,
        mfderiv 𝓘(ℝ) RI (fun s : ℝ => Φ s r) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = W (Φ t r)),
      ContMDiffOn RI 𝓘(ℝ) ∞
        (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α) (V : Set T) →
      (∀ q ∈ V, Unproved.Teichmuller.WolpertLengthDualityAt
        R hp hg hgenus hΓ hfree hsmooth q α (W q)) →
      (∀ z ∈ (c).target, extDerivWithin Ω (c).target z = 0) →
      (∀ q ∈ V, VectorField.mlieBracket RI W Y q = 0) →
      (∀ q ∈ V, VectorField.mlieBracket RI W Z q = 0) →
      ∀ q ∈ V, mfderiv RI 𝓘(ℝ) (fun r => ωWP r ![Y r,Z r]) q (W q) = 0 := by
  let := C
  let : IsManifold RI ω T := realManifold
  intro W Y Z hzero hflow hΦ hgen
  exact nativeWP_coefficient_twistDerivative_zero_of_lengthDuality
    R hp hg hgenus hΓ hfree hsmooth hWP α V ε hε Φ W Y Z hzero hflow hΦ hgen
    (originalWeilPeterssonFormCartanAlong
      R hp hg hgenus hΓ hfree hsmooth hWP V ε hε Φ W Y Z hzero hflow hΦ hgen)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
