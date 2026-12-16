/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookSymmetricSelection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReferenceCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeSmoothInverseProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedReflectionPhaseExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionWPIsometryProof
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonLocalCoefficientSmoothnessProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeBersRealAnalyticCompatibilityProof
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicIntegralFirstVariation
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanAlong

/-! Use the actual matching symmetric target in the book formula.
The normalized polygon is transported to it, and every analysis hypothesis
on that target is proved on the very same marked realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami TeichmullerSpace
open NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "V" => (I → ℝ) × (I → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "T" => TeichmullerSpace R
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  («I» := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp)
local notation "left" => Classical.choose (originalFNBookLeftCopyTransport_proved D₀)
local notation "Nbook" => originalFNBookNativeCoordinateMap R hg hgenus hA D₀ Θ left
local notation "omega" => nativeWeilPeterssonRealFundamentalForm
  R hp hg hgenus hΓ hfree
local notation "unitLength" => (fun j : I => (Pi.single (M := fun _ => ℝ) j (1 : ℝ), (0 : I → ℝ)))
local notation "L" => (fun (j : I) (q : T) => VectorField.mpullback RI FI Nbook
  (fun y : V => (ContinuousLinearEquiv.symm (NormedSpace.fromTangentSpace (𝕜 := ℝ) y)) (unitLength j)) q)

include hφ hΘ in
/-- The physical WP form and the length-field contraction on the original
space, with only the symmetric geometry still supplied as an input. -/
theorem originalFN_book_formula_of_compatible_symmetric_reference :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := C
    letI : IsManifold RI ω T := realManifold
    (∀ (q : T) (v w : TangentSpace RI q),
      omega q ![v, w] = ∑ j,
        ((mvfderiv RI Nbook q v).2 j * (mvfderiv RI Nbook q w).1 j -
          (mvfderiv RI Nbook q v).1 j * (mvfderiv RI Nbook q w).2 j)) ∧
    ∀ (q : T) (j : I) (z : TangentSpace RI q),
      omega q ![L j q, z] =
        -mfderiv RI 𝓘(ℝ) (fun a : T => (Nbook a).2 j) q z := by
  classical
  obtain ⟨ν, F, hF, hmark, N, D₁, t, J, hJ, hc, hpants, h⟩ :=
    exists_originalFN_book_formula_from_symmetric_reference R hp hg hgenus hΓ hfree
      D₀ hA φ Θ hφ hΘ
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let hΔ := (deformedGroup_spec hΓ ν).1
  let hfY := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
  let m : MarkedRiemannSurface.{0, 0} R :=
    { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
      topology := inferInstance
      surface := Y
      marking := F
      orientation_preserving := hF }
  have hA₁ := canonicalNormalizedModelsAvailable_at_marked_reference R hg hA m
  obtain ⟨φ₁, Θ₁, hφ₁, hΘ₁, _⟩ := exists_originalFN_normalized_branch Y hg hA₁ hY D₁
  have hleft : ∀ j, OriginalFNCopyLeftGerm D₁ j (left j) :=
    (Classical.choose_spec (originalFNBookLeftCopyTransport_proved D₀)).2 m N D₁ t
  have hb := originalFNSameCurveDeformedReferenceMarking_proved Y hpY hg hY hΔ hfY
    hA₁ D₁ φ₁ Θ₁ hφ₁ hΘ₁ left hleft
  exact h hA₁ φ₁ Θ₁ hφ₁ hΘ₁ hb

end LowDimensionalTopology.Geometry.Teichmuller
