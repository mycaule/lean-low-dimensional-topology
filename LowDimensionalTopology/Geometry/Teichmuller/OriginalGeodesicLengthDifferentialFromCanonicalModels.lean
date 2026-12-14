module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeBersRealAnalyticCompatibilityProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicLengthDifferential
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof

/-!
# The original marked-length differential from the supplied canonical models

The proved Fricke/Bers compatibility now supplies the former compatibility
input to the existing length theorem. The length, its actual differential,
the original canonical atlas, and all remaining geometric inputs are unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ContDiff Bundle

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation TeichmullerSpace

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth

/-- The actual original length and its tangent-chart differential coefficients
are real analytic, using the proved alternation and Fricke/Bers compatibility
of the supplied canonical models. -/
theorem originalClosedGeodesic_nativeLength_realAnalytic_differential_of_canonicalModels
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M) :
    let := C
    let : IsManifold RI ω T :=
      (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
        (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth).isManifold_singleton
    let L : T → ℝ :=
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus q.toLoop
    let dL := originalClosedGeodesic_nativeLengthDifferential
      R hg hgenus hΓ hfree hp hsmooth q
    ContMDiff RI 𝓘(ℝ, ℝ) ω L ∧
      (∀ a : T, MDifferentiableAt RI 𝓘(ℝ, ℝ) L a) ∧
      (∀ a : T,
        ContMDiffAt RI 𝓘(ℝ, E →L[ℝ] ℝ) ω
          (inTangentCoordinates RI 𝓘(ℝ, ℝ) id L
            (mfderiv RI 𝓘(ℝ, ℝ) L) a) a) ∧
      ∀ a : T, dL a = mvfderiv RI L a := by
  exact originalClosedGeodesic_nativeLength_realAnalytic_differential
    R hg hgenus hΓ hfree hp hsmooth hA
    (fun m => (chosenCanonicalModel hA m).canonicalLastPairAxisAlternation)
    (nativeFrickeBersRealAnalyticCompatibility R hg hgenus hΓ hfree hp hsmooth hA) q

end LowDimensionalTopology.Geometry.Teichmuller
