/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookWolpertProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceContainingGeodesic

/-! The length-field contraction for any prescribed simple closed geodesic
with its original clock, on the original native Teichmüller space. -/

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
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree hsmooth
local notation "unitLength" => (fun j : I =>
  (Pi.single (M := fun _ => ℝ) j (1 : ℝ), (0 : I → ℝ)))

/-- Keep the actual simple cuff, all real branch data, and the fixed geometric
left label at all targets. The sign is that of the book's length derivative. -/
theorem simpleOriginalGeodesic_exists_book_length_contraction_proved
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
              (fun y : F => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitLength j)) a
            omega a ![v, z] = -mfderiv RI 𝓘(ℝ)
              (fun x : T => (originalFNBookNativeCoordinateMap R hg hgenus hA hAlt D₀ Θ left x).2 j) a z := by
  obtain ⟨inc, D₀, j, hC⟩ := originalFNReferenceContainingSimpleGeodesic_proved
    R (Nat.succ_le_of_lt hg) hgenus q hq
  obtain ⟨φ, Θ, hφ, hΘ, hbase⟩ := exists_originalFN_normalized_branch R hg hA hgenus D₀
  let hBook := originalFNBookLeftCopyTransport_proved D₀
  refine ⟨inc, D₀, j, hC, φ, Θ, hφ, hΘ, hbase, Classical.choose hBook,
    (Classical.choose_spec hBook).1, (Classical.choose_spec hBook).2, ?_⟩
  have h := originalFN_book_Wolpert_and_length_contraction_proved
    R hp hg hgenus hΓ hfree hsmooth D₀ hA hAlt φ Θ hφ hΘ
  let := C
  exact fun a z => h.2 a j z

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
