/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SimpleOriginalGeodesicSignedFNDeformation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicActualSignedFNDeformation

/-! The prescribed literal simple original geodesic has its actual signed
QC deformation, with the original marking geometry now constructed. The
same selected reference, full-period frame, real angle, raw coefficients
and compatible native coefficient projections are retained. No global coordinate rigidity or arbitrary gluing premise is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped unitInterval UpperHalfPlane Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q : OriginalClosedGeodesic M)
variable (hcircle : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace
  LiZhongQC.IsUniformization Γ M.halfPlaneCover)

local notation "frame" => simpleOriginalGeodesicSignedFNFrame R hg hgenus q hcircle hA hAlt hp
local notation "inc" => OriginalSimpleGeodesicSignedFNFrame.incidence frame
local notation "D₀" => OriginalSimpleGeodesicSignedFNFrame.reference frame
local notation "j" => OriginalSimpleGeodesicSignedFNFrame.label frame
local notation "hC" => OriginalSimpleGeodesicSignedFNFrame.cuff_eq frame
local notation "A" => OriginalSimpleGeodesicSignedFNFrame.matrix frame
local notation "Q" => OriginalSimpleGeodesicSignedFNFrame.normalizer frame
local notation "s" => OriginalSimpleGeodesicSignedFNFrame.scale frame
local notation "hs" => OriginalSimpleGeodesicSignedFNFrame.scale_pos frame
local notation "hAΓ" => OriginalSimpleGeodesicSignedFNFrame.matrix_mem frame
local notation "hcov" => OriginalSimpleGeodesicSignedFNFrame.covers frame
local notation "hQA" => OriginalSimpleGeodesicSignedFNFrame.normalized frame

/-- An actual signed family, using the SAME selected reference
and full-period frame, with the original marking geometry constructed. -/
def simpleOriginalGeodesicActualSignedFNDeformation
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k) :
    let := R.toRiemannAtlas.toChartedSpace
    ℝ → LiZhongQC.MarkedRS X := by
  let := R.toRiemannAtlas.toChartedSpace
  exact originalGeodesicActualSignedFNDeformation R hg hgenus hA hAlt D₀
    φ Θ hφ hΘ hp j q hC A Q s hs hAΓ hcov hQA

/-- The complete original specification of the constructed family:
exact real branch, actual negative seam germ, literal raw coefficient and
all compatible coefficient realizations, with no marking-geometry input. -/
theorem simpleOriginalGeodesicActualSignedFNDeformation_spec
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := nativeFrickeTopology hA
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    let hpQ : LiZhongQC.IsUniformization ΓQ pQ :=
      LiZhongQC.adjustProjection_isUniformization hp Q
    let hΓQ := LiZhongQC.utm_x_isFuchsian hpQ
    let hfreeQ := LiZhongQC.s27g_actsFreely hpQ
    let θ := canonicalBandWidth s hs
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    let lengths₀ := (F x₀).1
    let angles₀ := (F x₀).2
    let m := simpleOriginalGeodesicActualSignedFNDeformation R hg hgenus q hcircle hA hAlt hp
      φ Θ hφ hΘ
    ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
      (∀ ξ : ℝ, F (nativeFrickeHomeomorph hA hAlt (γ ξ)) =
        (lengths₀, Function.update angles₀ j ξ)) ∧
      γ (angles₀ j) = TeichmullerSpace.basePoint R ∧
      ∃ (b : Fin 2) (v : C(I, ℍ)),
        (∀ u : I, pQ (v u) =
          ((D₀).pants ((inc).copy (j, b)).1).projection (((D₀).seam (j, b)).curve u)) ∧
        (v 0 : ℂ).re = 0 ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < δ → (v u : ℂ).re < 0) ∧
        let sideSign : ℝ := if b = 0 then 1 else -1
        let ξ : ℝ → ℝ := fun t => angles₀ j + sideSign * (2 * Real.pi / q.length.toReal) * t
        (∀ t : ℝ, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (m t) =
          TeichmullerSpace.toSource R (γ (ξ t))) ∧
        (∀ t : ℝ, LiZhongQC.s27u_liftCoeff pQ (m t).marking =ᵐ[
            volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum θ ΓQ s t) ∧
        ∀ (t : ℝ) (μ : GammaMeasurableBeltrami.Ball ΓQ),
          GammaMeasurableBeltrami.planeRepresentative μ.val.val =ᵐ[
              volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum θ ΓQ s t →
          TeichmullerSpace.coefficientProjectionBall R hg hgenus
            (canonicalHandleGroupPresentation g) hΓQ hfreeQ hpQ μ = γ (ξ t) := by
  let := R.toRiemannAtlas.toChartedSpace
  exact originalGeodesicActualSignedFNDeformation_spec R hg hgenus hA hAlt D₀
    φ Θ hφ hΘ hp j q hC A Q s hs hAΓ hcov hQA

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
