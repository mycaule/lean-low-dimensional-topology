/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeSmoothInverseProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNWPGeometricInvariance
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSignedUnitAnalyticVelocity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookUnitCurve
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanAlong
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicIntegralFirstVariation
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets

/-! The original unit FN fields, actual pullback-time Lie derivative and
all-time WP coefficient invariance with their analytic prerequisites proved.
The book side is required to be the actual geometric left copy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "E" => I → ℂ
local notation "F" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  («I» := RI) (n := ω) (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "D" => nativeWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "hU" => originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt
local notation "hRigid" => originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt D₀ φ Θ
local notation "hRealize" => originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt D₀ φ Θ
local notation "hCompat" => originalFNNativeSmoothInverse_proved R hp hg hgenus hΓ hfree hsmooth
  hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
local notation "hWP" => nativeWeilPeterssonLocalCoefficientSmoothness
  R hp hg hgenus hΓ hfree hsmooth
local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "sigma" => sameOriginalFNUnitCurve R hg hgenus hA hAlt D₀
  hU φ Θ hφ hΘ hRigid hRealize
local notation "W" => sameOriginalFNSignedTwistField R hp hg hgenus hΓ hfree hsmooth
  hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hCompat
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree hsmooth
local notation "unitTwist" => (fun j : I =>
  ((0 : I → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))
local notation "J" => I ⊕ I
local notation "b" => (fun a : J => match a with
  | Sum.inl j => (Pi.single (M := fun _ => ℝ) j (1 : ℝ), (0 : I → ℝ))
  | Sum.inr j => ((0 : I → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))

/-- The original signed unit field is real analytic and is exactly the
native velocity of its unchanged actual one-parameter FN curve. -/
theorem sameOriginalFN_signed_unit_field_realAnalytic_and_velocity_proved
    (j : I) (side : Fin 2) :
    let := C
    let : IsManifold RI ω T := realManifold
    ContMDiff RI (RI).tangent ω
      (fun q : T => (⟨q, originalFNUnitSideSign side • VectorField.mpullback RI FI FN
        (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist j)) q⟩ :
          TangentBundle RI T)) ∧
    ∀ a : T,
      sigma a j side 0 = a ∧
      (∀ t : ℝ, FN (sigma a j side t) = FN a + (originalFNUnitSideSign side * t) • unitTwist j) ∧
      ContMDiffAt 𝓘(ℝ) RI ∞ (sigma a j side) 0 ∧
      HasDerivAt (fun t : ℝ => (c) (sigma a j side t))
        (D a (originalFNUnitSideSign side • VectorField.mpullback RI FI FN
          (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist j)) a)) 0 :=
  sameOriginalFN_signed_unit_field_realAnalytic_and_velocity
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
    (nativeFrickeBersRealAnalyticCompatibility R hg hgenus hΓ hfree hp hsmooth hA) hCompat j side

/-- For the actual geometric book order the same physical curve has
positive unit book speed, with its literal native derivative. -/
theorem sameOriginalFN_unitCurve_book_coordinates_and_twistDerivative_proved
    (left : I → Fin 2) (hl : ∀ j, OriginalFNCopyLeftGerm D₀ j (left j)) :
    (∀ j, OriginalFNCopyLeftGerm D₀ j (left j)) ∧
    let := C
    let : IsManifold RI ω T := realManifold
    ∀ (a : T) (j : I),
      sigma a j (left j) 0 = a ∧
      (∀ t : ℝ,
        originalFNBookNativeCoordinateMap R hg hgenus hA hAlt D₀ Θ left (sigma a j (left j) t) =
          originalFNBookNativeCoordinateMap R hg hgenus hA hAlt D₀ Θ left a + t • unitTwist j) ∧
      ContMDiffAt 𝓘(ℝ) RI ∞ (sigma a j (left j)) 0 ∧
      HasDerivAt (fun t : ℝ => (c) (sigma a j (left j) t))
        (D a (VectorField.mpullback RI FI
          (originalFNBookNativeCoordinateMap R hg hgenus hA hAlt D₀ Θ left)
          (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist j)) a)) 0 :=
  ⟨hl, sameOriginalFN_unitCurve_book_coordinates_and_twistDerivative
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hCompat left⟩

/-- The actual signed unit curve's pullback-time derivative is the
field-defined Lie derivative of the original WP form. -/
theorem sameOriginalFN_unitCurve_wpLieDerivative_eq_field_proved
    (k : I) (side : Fin 2) :
    let := C
    let : IsManifold RI ω T := realManifold
    ∀ q : T,
      sameOriginalFNUnitWPLieDerivative R hp hg hgenus hΓ hfree hsmooth
        hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hCompat k side q =
      nativeWeilPeterssonFormLieDerivative R hp hg hgenus hΓ hfree hsmooth hWP (W k side) q := by
  let := C
  let : IsManifold RI ω T := realManifold
  dsimp only
  have hflow := sameOriginalFN_unitCurve_localFlowData R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hCompat k side
  exact sameOriginalFN_unitCurve_wpLieDerivative_eq_field R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hWP hCompat k side
    (originalWeilPeterssonFormCartanAlong R hp hg hgenus hΓ hfree hsmooth hWP
      ⊤ 1 (by norm_num) (fun t a => sigma a k side t) (W k side) 0 0
      hflow.1 hflow.2.1 hflow.2.2.1 hflow.2.2.2)

/-- Every original FN coefficient is invariant along the actual physical
book-side twist direction and remains constant for all real twist times. -/
theorem sameOriginalFN_wpCoefficients_invariant_proved
    (left : I → Fin 2) (hl : ∀ j, OriginalFNCopyLeftGerm D₀ j (left j)) (k : I) :
    let := C
    let : IsManifold RI ω T := realManifold
    ∃ frame : J → FormInterior.SmoothVectorField RI (M := T),
      (∀ a q, frame a q = VectorField.mpullback RI FI FN
        (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (b a)) q) ∧
      (∀ (a d : J) (r s : ℝ) (q : T),
        mfderiv RI 𝓘(ℝ) (fun x => omega x ![(r • frame a) x, (s • frame d) x])
          q (W k (left k) q) = 0) ∧
      ∀ (a d : J) (r s : ℝ) (q : T) (t : ℝ),
        omega (sigma q k (left k) t)
          ![(r • frame a) (sigma q k (left k) t), (s • frame d) (sigma q k (left k) t)] =
        omega q ![(r • frame a) q, (s • frame d) q] := by
  let := C
  let : IsManifold RI ω T := realManifold
  dsimp only
  have hRebase := originalFNSameCurveDeformedReferenceMarking_proved
    R hp hg hgenus hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hl
  have hflow := sameOriginalFN_unitCurve_localFlowData R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hCompat k (left k)
  have hjets := HarmonicFirstVariation.canonicalHarmonicEichlerJets.{0}
  have hvariation (ν : Ball Γ) := nativeWeilPeterssonHarmonicIntegralFirstVariation
    (deformedNativeSurface R hgenus hΓ hp ν)
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν) hg
    (deformedNativeSurface_hasGenus R hgenus hΓ hp ν)
    (deformedGroup_spec hΓ ν).1 (deformedNativeSurface_actsFreely R hgenus hΓ hp ν) hsmooth hjets
  exact sameOriginalFN_wpCoefficients_invariant_of_geometric_family
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize hWP
    (nativeFrickeBersRealAnalyticCompatibility R hg hgenus hΓ hfree hp hsmooth hA)
    hvariation hjets hCompat left hRebase k
    (fun Y Z => originalWeilPeterssonFormCartanAlong R hp hg hgenus hΓ hfree hsmooth hWP
      ⊤ 1 (by norm_num) (fun t a => sigma a k (left k) t) (W k (left k)) Y Z
      hflow.1 hflow.2.1 hflow.2.2.1 hflow.2.2.2)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
