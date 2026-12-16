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
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "E" => I → ℂ
local notation "F" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  hΓ hfree hp
local notation "r" => nativeRealComplexTangentEquiv R hp hg hgenus hΓ hfree
local notation "metric" => nativeWeilPeterssonRealBilinForm R hp hg hgenus hΓ hfree
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree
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
        (∀ k, Θ (nativeFrickeHomeomorph hA (basePoint R)) k =
          Complex.arg (φ (nativeFrickeHomeomorph hA (basePoint R)) k)) ∧
        ∃ left : I → Fin 2,
          (∀ k, OriginalFNCopyLeftGerm D₀ k (left k)) ∧
          (∀ (m : MarkedRiemannSurface.{0,0} R)
            (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization N inc),
            OriginalFNMarkedTransport D₀ m D → ∀ k, OriginalFNCopyLeftGerm D k (left k)) ∧
          let := C
          ∀ (a : T) (z : TangentSpace RI a),
            let v := VectorField.mpullback RI FI
              (originalFNBookNativeCoordinateMap R hg hgenus hA D₀ Θ left)
              (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist j)) a
            metric a (Complex.I • r a v) (r a z) = mfderiv RI 𝓘(ℝ) (lengthOf q.toLoop) a z ∧
              omega a ![v, z] = mfderiv RI 𝓘(ℝ) (lengthOf q.toLoop) a z := by
  obtain ⟨inc, D₀, j, hC, hrest⟩ :=
    simpleOriginalGeodesic_exists_book_FN_length_duality
      R hp hg hgenus hΓ hfree hA q hq
  obtain ⟨φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked, hdual⟩ :=
    hrest
  have hRebase := originalFNSameCurveDeformedReferenceMarking_proved
    R hp hg hgenus hΓ hfree hA D₀ φ Θ hφ hΘ left hleft
  exact ⟨inc, D₀, j, hC, φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked,
    hdual hRebase⟩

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
        (∀ i k, Θ i (nativeFrickeHomeomorph hA (basePoint R)) k =
          Complex.arg (φ i (nativeFrickeHomeomorph hA (basePoint R)) k)) ∧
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
              (originalFNBookNativeCoordinateMap R hg hgenus hA (D₀ i) (Θ i) (left i))
              (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist (j i))) a
            mfderiv RI 𝓘(ℝ) (lengthOf (q 1).toLoop) a (v 0) =
              -mfderiv RI 𝓘(ℝ) (lengthOf (q 0).toLoop) a (v 1) := by
  obtain ⟨inc, D₀, j, hC, hrest⟩ :=
    simpleOriginalGeodesics_exists_book_FN_cross_length_reciprocity
      R hp hg hgenus hΓ hfree hA q hq
  obtain ⟨φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked, hrecip⟩ :=
    hrest
  have hRebase (i : Fin 2) := originalFNSameCurveDeformedReferenceMarking_proved
    R hp hg hgenus hΓ hfree hA (D₀ i) (φ i) (Θ i) (hφ i) (hΘ i)
      (left i) (hleft i)
  exact ⟨inc, D₀, j, hC, φ, Θ, hφ, hΘ, hbase, left, hleft, hmarked,
    hrecip hRebase⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
