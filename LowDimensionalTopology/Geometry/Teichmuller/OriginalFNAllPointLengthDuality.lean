module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoefficientTwistDuality

/-!
# Length duality for the same physical FN field at every original point

The actual marked cuff supplies its full oriented normalization on the
prescribed deformed cover. The same original unit curve, its actual rebased
coefficient direction, and the harmonic endpoint series identify the physical
velocity. The proved reference pullback and marked-length covector chain
transport the base-point numerical identity back to the fixed original space.
The intrinsic seam-side sign remains explicit throughout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Bundle Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami
open NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D₁ : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D₁)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D₁.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)
    (left : Fin (3 * g - 3) → Fin 2)

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3 * g - 3) → ℂ
local notation "V" => (Fin (3 * g - 3) → ℝ) × (Fin (3 * g - 3) → ℝ)
local notation "TI" => 𝓘(ℂ, E)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "c" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "N" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "sigma" => sameOriginalFNUnitCurve R hg hgenus hA hAlt D₀
  hU φ Θ hφ hΘ hRigid hRealize
local notation "unitTwist" => (fun j : Fin (3 * g - 3) =>
  ((0 : Fin (3 * g - 3) → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))
local notation "Xj" => (fun (j : Fin (3 * g - 3)) (a : T) =>
  VectorField.mpullback RI FI N
    (fun y : V => ContinuousLinearEquiv.symm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y) (unitTwist j)) a)
local notation "Compat" => Unproved.Teichmuller.OriginalFNNativeSmoothInverse
  R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
local notation "Rebase" => Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking
  R hp hg hgenus hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree hsmooth
local notation "Omega" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

variable (ν : Ball Γ)

local notation "a" => coefficientProjectionBall R hg hgenus hP hΓ hfree hp ν

/-- At an actual coefficient centre of the fixed original space, the physical
unit FN vector has the full marked-length contraction with the actual WP form. -/
theorem sameOriginalFN_signed_twist_length_duality_at_coefficient
    (hCompat : Compat) (hRebase : Rebase) (j : Fin (3 * g - 3)) :
    letI := C
    Unproved.Teichmuller.WolpertLengthDualityAt R hp hg hgenus hΓ hfree hsmooth
      a (D₀.cuff j).toLoop (originalFNUnitSideSign (left j) • Xj j a) := by
  let := C
  obtain ⟨v, hv, hdual⟩ := sameOriginalFN_exists_twist_velocity_at_coefficient
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left ν hRebase j
  have hunit := sameOriginalFN_unitCurve_native_twistDerivative
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
      hCompat a j (left j)
  have hbc : HasDerivAt (fun t : ℝ => BC (sigma a j (left j) t))
      (D a (originalFNUnitSideSign (left j) • Xj j a)) 0 := by
    simpa only [nativeWeilPeterssonCoordinateChart_coe] using hunit.2.2.2
  rw [← (D a).injective (hv.unique hbc)]
  exact hdual

/-- Every point of the same fixed original Teichmuller space has physical
FN length duality, for its same actual native signed pullback field. -/
theorem sameOriginalFN_signed_twist_length_duality
    (hCompat : Compat) (hRebase : Rebase) :
    letI := C
    ∀ (q : T) (j : Fin (3 * g - 3)),
      Unproved.Teichmuller.WolpertLengthDualityAt R hp hg hgenus hΓ hfree hsmooth
        q (D₀.cuff j).toLoop (originalFNUnitSideSign (left j) • Xj j q) := by
  let := C
  dsimp only
  intro q j
  obtain ⟨μ, rfl⟩ := coefficientProjectionBall_surjective R hg hgenus hΓ hfree hp q
  exact sameOriginalFN_signed_twist_length_duality_at_coefficient
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left μ
      hCompat hRebase j

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
