module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNDeformedSymmetricReference
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookWolpertReferenceChange
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealization
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceChangeDerivative

/-!
# The actual matching symmetric reference in the original book formula

The pictured-reference geometry selects one actual deformed target with
the same complete ordered pants transport. Each remaining analysis input
is the existing concrete predicate on that selected target. The actual
reference-change consumer then proves the original formula and contraction.
-/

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
/-- The geometric source selects the actual matching target before the
existing concrete target analysis predicates are supplied. The conclusions
are the original-reference English formula and its same-cuff contraction. -/
theorem exists_originalFN_book_formula_from_symmetric_reference :
    ∃ ν : Ball Γ,
      let Yν := deformedNativeSurface R hgenus hΓ hp ν
      let hYν := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
      let eν := deformedTargetMarking R hgenus hΓ hp ν
      let hpYν := deformedNativeSurface_uniformization R hgenus hΓ hp ν
      let hΔν := (deformedGroup_spec hΓ ν).1
      let hfYν := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
      ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface Yν.toRiemannSurface)
        (hF : PreservesComplexOrientation R.toRiemannAtlas Yν.toRiemannAtlas F.toHomeomorph)
        (_hmark : ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
          (ContinuousMap.ofClass eν)),
        let mν : MarkedRiemannSurface.{0, 0} R :=
          { carrier := (deformedTargetSource R hgenus hΓ hp ν).carrier
            topology := inferInstance
            surface := Yν
            marking := F
            orientation_preserving := hF }
        ∃ (N : HyperbolicSurfaceModel Yν.toRiemannSurface)
          (D₁ : OriginalFNRealization N inc)
          (_t₀₁ : OriginalFNMarkedTransport D₀ mν D₁)
          (J : (deformedTargetSource R hgenus hΓ hp ν).carrier ≃ₜ
            (deformedTargetSource R hgenus hΓ hp ν).carrier)
          (_hJ : @LiZhongQC.IsAnticonformalInvolution
            (deformedTargetSource R hgenus hΓ hp ν).carrier inferInstance
            Yν.toRiemannAtlas.toChartedSpace J)
          (_hJcuffs : ∀ j, J '' range (D₁.cuff j).curve = range (D₁.cuff j).curve)
          (_hJpants : ∀ a, J '' (D₁.component a).val = (D₁.component a).val),
          ∀ {e₁ : (deformedTargetSource R hgenus hΓ hp ν).carrier ≃ₜ PolygonQuotient g}
            (hA₁ : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := Yν) hg e₁ m))
            (φ₁ : C(nativeFrickeImage hA₁, I → Circle))
            (Θ₁ : C(nativeFrickeImage hA₁, I → ℝ))
            (hφ₁ : ∀ (m : MarkedRiemannSurface.{0, 0} Yν)
              (P : HyperbolicSurfaceModel m.surface.toRiemannSurface)
              (D : OriginalFNRealization P inc) (_t : OriginalFNMarkedTransport D₁ m D)
              (j : I),
              φ₁ ⟨finiteFrickeCoordinates hA₁ (TeichmullerSpace.mk m),
                ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
            (hΘ₁ : ∀ j, Circle.exp ∘ (fun x => Θ₁ x j) = fun x => φ₁ x j)
            (_hRebase₁ : Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking
              Yν hpYν hg hYν hΔν hfYν hA₁ D₁ φ₁ Θ₁ hφ₁ hΘ₁ left),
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
  obtain ⟨ν, F, hF, hmark, N, D₁, t₀₁, J, hJ, hJcuffs, hJpants⟩ :=
    (originalFNCompatibleDeformedSymmetricReference_proved R hp hg hgenus hΓ D₀)
  refine ⟨ν, F, hF, hmark, N, D₁, t₀₁, J, hJ, hJcuffs, hJpants, ?_⟩
  intro e₁ hA₁ φ₁ Θ₁ hφ₁ hΘ₁ hRebase₁
  let := R.toRiemannAtlas.toChartedSpace
  let := C
  let Yν := deformedNativeSurface R hgenus hΓ hp ν
  let hYν := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let hpYν := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let hΔν := (deformedGroup_spec hΓ ν).1
  let hfYν := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
  let := canonicalComplexChartedSpace Yν hg hYν hΔν hfYν hpYν
  let : IsManifold RI ω T := realManifold
  let : IsManifold RI ω (TeichmullerSpace Yν) :=
    Topology.IsOpenEmbedding.isManifold_singleton («I» := RI) (n := ω)
      (canonicalBersCoordinates_isOpenEmbedding Yν hg hYν hΔν hfYν hpYν)
  dsimp only
  constructor
  · exact originalFN_book_Wolpert_via_matching_deformed_reference
      R hp hg hgenus hΓ hfree ν F hF hmark D₀ D₁ t₀₁ hA hA₁
      φ φ₁ Θ Θ₁ hφ hφ₁ hΘ hΘ₁
      hRebase₁ J hJ hJcuffs hJpants
  · exact originalFN_book_length_contraction_via_matching_deformed_reference
      R hp hg hgenus hΓ hfree ν F hF hmark D₀ D₁ t₀₁ hA hA₁
      φ φ₁ Θ Θ₁ hφ hφ₁ hΘ hΘ₁
      hRebase₁ J hJ hJcuffs hJpants

end LowDimensionalTopology.Geometry.Teichmuller
