/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSimpleGeodesicFNConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeSmoothInverseProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport

/-! Original WP length duality and cross-length reciprocity for prescribed
simple full-period geodesics. All phase, marked gluing, native inverse and
same-curve reference obligations are discharged. The original geodesic
records, normalized real branches and actual geometric left copies remain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "E" => I → ℂ
local notation "F" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "r" => nativeRealComplexTangentEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "metric" => nativeWeilPeterssonRealBilinForm R hp hg hgenus hΓ hfree hsmooth
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree hsmooth
local notation "unitTwist" => (fun j : I =>
  ((0 : I → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))
local notation "lengthOf" => markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus

/-- A prescribed original simple full-period geodesic has the literal book
unit-twist field with both original metric and WP length duality at every
native point, without an additional analytic or gluing prerequisite. -/
theorem simpleOriginalGeodesic_exists_book_FN_length_duality_proved
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc)
      (j : I) (_hC : D₀.cuff j = q),
      ∃ (φ : C(nativeFrickeImage hA, I → Circle))
        (Θ : C(nativeFrickeImage hA, I → ℝ))
        (_hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
          (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
          (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
          (k : I),
          φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
        (_hΘ : ∀ k, Circle.exp ∘ (fun t => Θ t k) = fun t => φ t k),
        (∀ k, Θ (nativeFrickeHomeomorph hA hAlt (basePoint R)) k =
          Complex.arg (φ (nativeFrickeHomeomorph hA hAlt (basePoint R)) k)) ∧
        ∃ left : I → Fin 2,
          (∀ k, OriginalFNCopyLeftGerm D₀ k (left k)) ∧
          (∀ (m : MarkedRiemannSurface.{0,0} R)
            (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization N inc),
            OriginalFNMarkedTransport D₀ m D → ∀ k, OriginalFNCopyLeftGerm D k (left k)) ∧
          let := C
          ∀ (a : T) (z : TangentSpace RI a),
            let v := VectorField.mpullback RI FI
              (originalFNBookNativeCoordinateMap R hg hgenus hA hAlt D₀ Θ left)
              (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist j)) a
            metric a (Complex.I • r a v) (r a z) = mfderiv RI 𝓘(ℝ) (lengthOf q.toLoop) a z ∧
              omega a ![v, z] = mfderiv RI 𝓘(ℝ) (lengthOf q.toLoop) a z := by
  obtain ⟨inc, D₀, j, hC, hrest⟩ :=
    simpleOriginalGeodesic_exists_book_FN_length_duality
      R hp hg hgenus hΓ hfree hsmooth hA hAlt q hq
  let hU := originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt
  obtain ⟨φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked, hdual⟩ :=
    hrest hU (originalFNBookLeftCopyTransport_proved D₀)
  let hRigid := originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt D₀ φ Θ
  let hRealize := originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt D₀ φ Θ
  have hCompat := originalFNNativeSmoothInverse_proved R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize
  have hRebase := originalFNSameCurveDeformedReferenceMarking_proved
    R hp hg hgenus hΓ hfree hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hleft
  exact ⟨inc, D₀, j, hC, φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked,
    hdual hRigid hRealize hCompat hRebase⟩

/-- Two independent prescribed simple full-period geodesics have their
actual book cross-length reciprocity on the same original native space.
The two literal references and their geometric sides are retained. -/
theorem simpleOriginalGeodesics_exists_book_FN_cross_length_reciprocity_proved
    (q : Fin 2 → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (inc : Fin 2 → OriginalFNCuffIncidence g)
      (D₀ : ∀ i, OriginalFNRealization M (inc i))
      (j : Fin 2 → I) (_hC : ∀ i, (D₀ i).cuff (j i) = q i),
      ∃ (φ : Fin 2 → C(nativeFrickeImage hA, I → Circle))
        (Θ : Fin 2 → C(nativeFrickeImage hA, I → ℝ))
        (_hφ : ∀ (i : Fin 2) (m : MarkedRiemannSurface.{0,0} R)
          (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
          (D : OriginalFNRealization N (inc i))
          (_transport : OriginalFNMarkedTransport (D₀ i) m D) (k : I),
          φ i ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
        (_hΘ : ∀ i k, Circle.exp ∘ (fun t => Θ i t k) = fun t => φ i t k),
        (∀ i k, Θ i (nativeFrickeHomeomorph hA hAlt (basePoint R)) k =
          Complex.arg (φ i (nativeFrickeHomeomorph hA hAlt (basePoint R)) k)) ∧
        ∃ left : Fin 2 → I → Fin 2,
          (∀ i k, OriginalFNCopyLeftGerm (D₀ i) k (left i k)) ∧
          (∀ (i : Fin 2) (m : MarkedRiemannSurface.{0,0} R)
            (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization N (inc i)),
            OriginalFNMarkedTransport (D₀ i) m D →
              ∀ k, OriginalFNCopyLeftGerm D k (left i k)) ∧
          let := C
          ∀ a : T,
            let v := fun i : Fin 2 => VectorField.mpullback RI FI
              (originalFNBookNativeCoordinateMap R hg hgenus hA hAlt (D₀ i) (Θ i) (left i))
              (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist (j i))) a
            mfderiv RI 𝓘(ℝ) (lengthOf (q 1).toLoop) a (v 0) =
              -mfderiv RI 𝓘(ℝ) (lengthOf (q 0).toLoop) a (v 1) := by
  obtain ⟨inc, D₀, j, hC, hrest⟩ :=
    simpleOriginalGeodesics_exists_book_FN_cross_length_reciprocity
      R hp hg hgenus hΓ hfree hsmooth hA hAlt q hq
  let hU (i : Fin 2) := originalFNTwistPhaseAnalytic_proved (D₀ i) hg hgenus hA hAlt
  obtain ⟨φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked, hrecip⟩ :=
    hrest hU (fun i => originalFNBookLeftCopyTransport_proved (D₀ i))
  let hRigid (i : Fin 2) :=
    originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt (D₀ i) (φ i) (Θ i)
  let hRealize (i : Fin 2) :=
    originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt (D₀ i) (φ i) (Θ i)
  have hCompat (i : Fin 2) := originalFNNativeSmoothInverse_proved R hp hg hgenus hΓ hfree hsmooth
    hA hAlt (D₀ i) (hU i) (φ i) (Θ i) (hφ i) (hΘ i) (hRigid i) (hRealize i)
  have hRebase (i : Fin 2) := originalFNSameCurveDeformedReferenceMarking_proved
    R hp hg hgenus hΓ hfree hA hAlt (D₀ i) (hU i) (φ i) (Θ i) (hφ i) (hΘ i)
      (hRigid i) (hRealize i) (left i) (hleft i)
  exact ⟨inc, D₀, j, hC, φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked,
    hrecip hRigid hRealize hCompat hRebase⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
