/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSimpleGeodesicFNConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicSignedFNDeformation

/-! # The signed deformation of a given original simple geodesic

Choose a complete actual reference containing the given literal geodesic,
with a positive normalization of its unchanged full period. The existing
signed deformation definition and its entire specification then apply to
that reference. All independent analytic, gluing and marked-realization
inputs remain explicit. This is an interface construction from the proved
simple-geodesic existence theorem, with no new geometric assumption.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped unitInterval UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Actual reference and full-period normalization data for the prescribed
literal geodesic. These data are constructed, rather than requested. -/
structure OriginalSimpleGeodesicSignedFNFrame
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M) (Γ : Subgroup Deck) where
  incidence : OriginalFNCuffIncidence g
  reference : OriginalFNRealization M incidence
  label : Fin (3 * g - 3)
  cuff_eq : reference.cuff label = q
  matrix : Deck
  normalizer : Deck
  scale : ℝ
  scale_pos : 0 < scale
  matrix_mem : matrix ∈ Γ
  covers : LiZhongQC.Covers M.halfPlaneCover matrix q.toLoop
  normalized : Hyperbolic.realSLMobius (normalizer * matrix * normalizer⁻¹) =
    Hyperbolic.realSLMobius (Fuchsian.hLogDilationSL scale)
  support_separated :
    let ΓQ := Γ.map (MulAut.conj normalizer).toMonoidHom
    let θ := canonicalBandWidth scale scale_pos
    ∀ ζ : ℂ,
      ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ scale)),
        rightCosetInfinitesimalZeroExtension θ ΓQ scale u ζ ≠ 0 →
        rightCosetInfinitesimalZeroExtension θ ΓQ scale v ζ ≠ 0 → u = v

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

include hg hgenus hcircle hA hAlt hp

/-- Supply the literal reference and its genuine full-period frame from
the proved original simple-geodesic signed realization theorem. -/
theorem exists_simpleOriginalGeodesicSignedFNFrame :
    Nonempty (OriginalSimpleGeodesicSignedFNFrame (g := g) q Γ) := by
  obtain ⟨inc, D₀, j, hC, A, Q, s, hs, hAΓ, hcov, hQA, hsep, _hfamily⟩ :=
    simpleOriginalGeodesic_signedFN_realization R hg hgenus q hcircle hA hAlt hp
  exact ⟨⟨inc, D₀, j, hC, A, Q, s, hs, hAΓ, hcov, hQA, hsep⟩⟩

/-- Select one such actual reference and positive full-period frame. -/
def simpleOriginalGeodesicSignedFNFrame :
    OriginalSimpleGeodesicSignedFNFrame (g := g) q Γ :=
  Classical.choice (exists_simpleOriginalGeodesicSignedFNFrame R hg hgenus q hcircle hA hAlt hp)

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

/-- The actual signed marked deformation of the given simple geodesic,
with its reference supplied automatically and its original clock retained. -/
def simpleOriginalGeodesicSignedFNDeformation
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)
    (hGeom : Unproved.Teichmuller.OriginalSignedAngularTwistMarkingRealization
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
      (originalFNRealCoordinateMap_isHomeomorph R hg hgenus hA hAlt D₀
        hU φ Θ hφ hΘ hRigid hRealize)
      hp j A Q s hs hAΓ (by simpa only [hC] using hcov) hQA) :
    let := R.toRiemannAtlas.toChartedSpace
    ℝ → LiZhongQC.MarkedRS X := by
  let := R.toRiemannAtlas.toChartedSpace
  exact originalGeodesicSignedFNDeformation R hg hgenus hA hAlt D₀
    hU φ Θ hφ hΘ hRigid hRealize hp j q hC A Q s hs hAΓ hcov hQA hGeom

/-- The selected deformation has the full original signed specification,
including the basepoint, actual seam germ, literal coefficient, and equality
of every compatible coefficient realization with the same native point. -/
theorem simpleOriginalGeodesicSignedFNDeformation_spec
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)
    (hGeom : Unproved.Teichmuller.OriginalSignedAngularTwistMarkingRealization
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
      (originalFNRealCoordinateMap_isHomeomorph R hg hgenus hA hAlt D₀
        hU φ Θ hφ hΘ hRigid hRealize)
      hp j A Q s hs hAΓ (by simpa only [hC] using hcov) hQA) :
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
    let m := simpleOriginalGeodesicSignedFNDeformation R hg hgenus q hcircle hA hAlt hp
      hU φ Θ hφ hΘ hRigid hRealize hGeom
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
  exact originalGeodesicSignedFNDeformation_spec R hg hgenus hA hAlt D₀
    hU φ Θ hφ hΘ hRigid hRealize hp j q hC A Q s hs hAΓ hcov hQA hGeom

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
