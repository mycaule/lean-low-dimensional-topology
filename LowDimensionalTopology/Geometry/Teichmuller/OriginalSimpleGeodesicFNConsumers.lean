/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceContainingGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.ArbitraryOriginalGeodesicSignedFN
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicFNOriginalSeries
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicFNLengthDuality
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicFNLengthReciprocity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicBookLengthContraction

/-!
# Oriented simple geodesics in the original FN consumers

These direct consumers discharge reference existence for oriented simple
closed geodesics,
using injectivity of the same full-period circle. The prescribed geodesic is
retained literally as a cuff, so its original clock, period, orientation and
BV length remain unchanged.

All independent marked-family, phase, gluing, smoothness and signed-deformation
inputs in the original conclusions remain explicit. The old APIs and the
original reference predicate are retained; no existence claim is made for
arbitrary self-intersecting or multiple-traversal geodesic records.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

section Signed

open Set MeasureTheory
open scoped unitInterval UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

open Surfaces Surfaces.HandlePresentation

local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The source-oriented simple original geodesic has the literal signed FN marking
family. The complete reference retaining that same record is produced. -/
theorem simpleOriginalGeodesic_signedFN_realization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hcircle : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover) :
    ∃ (inc : OriginalFNCuffIncidence g) (D0 : OriginalFNRealization M inc)
      (j : Fin (3 * g - 3)) (_hC : D0.cuff j = q),
      ∃ (A Q : Deck) (s : ℝ) (hs : 0 < s) (_hAΓ : A ∈ Γ)
        (_hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
        (_hQA : Hyperbolic.realSLMobius (Q * A * Q⁻¹) =
          Hyperbolic.realSLMobius (Fuchsian.hLogDilationSL s)),
        let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
        let θ := canonicalBandWidth s hs
        (∀ ζ : ℂ,
          ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s)),
            rightCosetInfinitesimalZeroExtension θ ΓQ s u ζ ≠ 0 →
            rightCosetInfinitesimalZeroExtension θ ΓQ s v ζ ≠ 0 → u = v) ∧
        ∀
          (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
          (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
          (_hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
            (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D0 m D)
            (k : Fin (3 * g - 3)),
            φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
              ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
          (_hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k),
          let := R.toRiemannAtlas.toChartedSpace
          let := nativeFrickeTopology hA
          let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
          let F := originalFNRealCoordinateMap R hg hgenus hA D0 Θ
          let x0 := nativeFrickeHomeomorph hA (TeichmullerSpace.basePoint R)
          let lengths0 := (F x0).1
          let angles0 := (F x0).2
          ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
            (∀ ξ : ℝ,
              F (nativeFrickeHomeomorph hA (γ ξ)) =
                (lengths0, Function.update angles0 j ξ)) ∧
            ∃ (b : Fin 2) (v : C(I, ℍ)),
              (∀ u : I, pQ (v u) =
                (D0.pants (inc.copy (j, b)).1).projection ((D0.seam (j, b)).curve u)) ∧
              (v 0 : ℂ).re = 0 ∧
              (∃ δ : ℝ, 0 < δ ∧
                ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < δ → (v u : ℂ).re < 0) ∧
              let sideSign : ℝ := if b = 0 then 1 else -1
              ∃ m : ℝ → LiZhongQC.MarkedRS X,
                (∀ t : ℝ,
                  Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (m t) =
                    TeichmullerSpace.toSource R
                      (γ (angles0 j + sideSign * (2 * Real.pi / q.length.toReal) * t))) ∧
                ∀ t : ℝ,
                  LiZhongQC.s27u_liftCoeff pQ (m t).marking =ᵐ[
                      volume.restrict LiZhongQC.upperHalf]
                    rightCosetCoefficientSum θ ΓQ s t :=
  arbitraryOriginalGeodesic_signedFN_realization R hg hgenus q hcircle hA hp
    (originalFNReferenceContainingSimpleGeodesic_proved R (Nat.succ_le_of_lt hg) hgenus q hcircle)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

end Signed

section Series

open Set MeasureTheory Filter
open scoped unitInterval UpperHalfPlane ComplexConjugate Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The same simple full-period original geodesic has its signed original Bers
derivative and harmonic series, with the reference-existence input discharged. -/
theorem simpleOriginalGeodesic_exists_same_signedFN_original_series
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hcircle : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover) :
    ∃ (inc : OriginalFNCuffIncidence g) (D0 : OriginalFNRealization M inc)
      (j : Fin (3 * g - 3)) (_hC : D0.cuff j = q),
      ∃ (A Q : Deck) (s : ℝ) (hs : 0 < s) (_hAΓ : A ∈ Γ)
        (_hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
        (_hQA : Hyperbolic.realSLMobius (Q * A * Q⁻¹) =
          Hyperbolic.realSLMobius (Fuchsian.hLogDilationSL s)),
        let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
        let θ := canonicalBandWidth s hs
        ∃ ν : Space ΓQ,
          ((ν.val : ℍ → ℂ) =ᵐ[volume]
            (fun z : ℍ => rightCosetInfinitesimalSum θ ΓQ s (z : ℂ))) ∧
          ‖ν‖ ≤ 1 / (4 * (θ : ℝ)) ∧
          ∃ μP : ℝ → MeasurableBeltramiBall,
            (∀ t : ℝ, ((μP t).val : ℂ → ℂ) =ᵐ[volume]
              rightCosetCoefficientSum θ ΓQ s t) ∧
            (∀ ζ : ℂ,
              ∀ u v : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s)),
                rightCosetInfinitesimalZeroExtension θ ΓQ s u ζ ≠ 0 →
                rightCosetInfinitesimalZeroExtension θ ΓQ s v ζ ≠ 0 → u = v) ∧
            ∀
              (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
              (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
              (_hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
                (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
                (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D0 m D)
                (j : Fin (3 * g - 3)),
                φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
                  ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
              (_hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j),
              let := R.toRiemannAtlas.toChartedSpace
              let := R.toRiemannAtlas.isManifold
              let := R.t2Space
              let := R.connectedSpace
              let := R.compactSpace
              let := nativeFrickeTopology hA
              let L := q.length.toReal
              let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
              let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
              let hpQ : LiZhongQC.IsUniformization ΓQ pQ :=
                LiZhongQC.adjustProjection_isUniformization hp Q
              let hΓ := LiZhongQC.utm_x_isFuchsian hp
              let hΓQ : LiZhongQC.IsFuchsian ΓQ := LiZhongQC.utm_x_isFuchsian hpQ
              let hfree := LiZhongQC.s27g_actsFreely hp
              let θ := canonicalBandWidth s hs
              let CQ := Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s))
              let mQ : ΓQ → ℂ → ℂ := fun δ => LiZhongQC.h36p_m δ.val
              let F := originalFNRealCoordinateMap R hg hgenus hA D0 Θ
              let x₀ := nativeFrickeHomeomorph hA (TeichmullerSpace.basePoint R)
              let lengths₀ := (F x₀).1
              let angles₀ := (F x₀).2
              let πOriginal := TeichmullerSpace.coefficientProjectionBall
                R hg hgenus hΓ hfree hp
              let BCOriginal := TeichmullerSpace.bersCoordinates
                R hg hgenus hΓ hfree hp
              let WOriginal := TeichmullerSpace.weightedLinearBersCoordinates R hg hgenus hΓ hp
              let coefficientIso := coefficientRealMobiusIsometry Γ Q
              let U := BersWeighted.automorphicRealMobiusIsometry Γ Q
              let νOriginal := coefficientIso ν
              let DQ := fderiv ℂ (BersWeighted.automorphicProjection hΓQ) 0 ν
              let DOriginal := fderiv ℂ (BersWeighted.automorphicProjection hΓ) 0 νOriginal
              let := NormedSpace.restrictScalars ℝ ℂ (Space ΓQ)
              let := NormedSpace.restrictScalars ℝ ℂ (Space Γ)
              let := NormedSpace.restrictScalars ℝ ℂ (BersWeighted.Automorphic ΓQ)
              let := NormedSpace.restrictScalars ℝ ℂ (BersWeighted.Automorphic Γ)
              let := IsScalarTower.restrictScalars ℝ ℂ (Space ΓQ)
              let := IsScalarTower.restrictScalars ℝ ℂ (Space Γ)
              let := IsScalarTower.restrictScalars ℝ ℂ (BersWeighted.Automorphic ΓQ)
              let := IsScalarTower.restrictScalars ℝ ℂ (BersWeighted.Automorphic Γ)
              let : ContinuousSMul ℝ (BersWeighted.Automorphic ΓQ) := IsScalarTower.continuousSMul ℂ
              let : ContinuousSMul ℝ (BersWeighted.Automorphic Γ) := IsScalarTower.continuousSMul ℂ
              ∃ (hNontrivial : Hyperbolic.realSLMobius A ≠ 1)
                (hTrace : 4 < (Matrix.trace A.val) ^ 2),
                ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
                  (∀ ξ : ℝ, F (nativeFrickeHomeomorph hA (γ ξ)) =
                    (lengths₀, Function.update angles₀ j ξ)) ∧
                  ∃ (b : Fin 2) (v : C(I, ℍ)),
                    (∀ u : I, pQ (v u) =
                      (D0.pants (inc.copy (j, b)).1).projection ((D0.seam (j, b)).curve u)) ∧
                    (v 0 : ℂ).re = 0 ∧
                    (∃ δ : ℝ, 0 < δ ∧
                      ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < δ → (v u : ℂ).re < 0) ∧
                    let sideSign : ℝ := if b = 0 then 1 else -1
                    let ξ : ℝ → ℝ := fun t => angles₀ j + sideSign * (2 * Real.pi / L) * t
                    ∃ (m : ℝ → LiZhongQC.MarkedRS X) (μG : ℝ → Ball ΓQ),
                      let μOriginal : ℝ → Ball Γ := fun t => coefficientRealMobiusBallEquiv Γ Q (μG t)
                      (∀ t : ℝ,
                        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) (m t) =
                          TeichmullerSpace.toSource R (γ (ξ t))) ∧
                      (∀ t : ℝ, LiZhongQC.s27u_liftCoeff pQ (m t).marking =ᵐ[
                          volume.restrict LiZhongQC.upperHalf] rightCosetCoefficientSum θ ΓQ s t) ∧
                      (∀ t : ℝ, planeRepresentative (μG t).val.val
                        =ᵐ[volume.restrict LiZhongQC.upperHalf] ((μP t).val : ℂ → ℂ)) ∧
                      (∀ t : ℝ, (μG t).val =
                        ((t : ℂ) / (1 - (t : ℂ) * infinitesimalScale θ)) • ν) ∧
                      (∀ t : ℝ, (μOriginal t).val =
                        ((t : ℂ) / (1 - (t : ℂ) * infinitesimalScale θ)) • νOriginal) ∧
                      (μOriginal 0).val = 0 ∧
                      HasDerivAt (fun t : ℝ => (μOriginal t).val) νOriginal 0 ∧
                      (∀ t : ℝ, πOriginal (μOriginal t) = γ (ξ t)) ∧
                      γ (angles₀ j) = TeichmullerSpace.basePoint R ∧
                      (∀ t : ℝ, WOriginal.symm (BCOriginal (γ (ξ t))) =
                        BersWeighted.automorphicProjection hΓ (μOriginal t).val) ∧
                      HasDerivAt (fun t : ℝ => WOriginal.symm (BCOriginal (γ (ξ t)))) DOriginal 0 ∧
                      U DQ = DOriginal ∧
                      (∀ ρ : CQ → ΓQ, (∀ u : CQ, Quotient.mk _ (ρ u) = u) →
                        TendstoLocallyUniformlyOn
                          (fun (E : Finset CQ) (z : ℂ) => (Complex.I / (2 * (Real.pi : ℂ))) *
                            ∑ u ∈ E, (deriv (mQ (ρ u)) z / mQ (ρ u) z) ^ 2)
                          ((DQ.toSource) : ℂ → ℂ)
                          (atTop : Filter (Finset CQ)) LiZhongQC.lowerHalf ∧
                        ∀ z : ℂ, z ∈ LiZhongQC.lowerHalf →
                          HasSum (fun u : CQ => (Complex.I / (2 * (Real.pi : ℂ))) *
                            (deriv (mQ (ρ u)) z / mQ (ρ u) z) ^ 2) ((DQ.toSource : ℂ → ℂ) z) ∧
                          (DQ.toSource : ℂ → ℂ) z = (Complex.I / (2 * (Real.pi : ℂ))) *
                            ∑' u : CQ, (deriv (mQ (ρ u)) z / mQ (ρ u) z) ^ 2) ∧
                      let CA := Quotient (QuotientGroup.rightRel
                        (Subgroup.comap (Hyperbolic.realSLMobius.comp Γ.subtype)
                          (Subgroup.zpowers (Hyperbolic.realSLMobius A))))
                      (∀ (ρ : CA → Γ), (∀ u : CA, Quotient.mk _ (ρ u) = u) →
                        ∀ z : ℂ, z ∈ LiZhongQC.lowerHalf →
                          (DOriginal.toSource : ℂ → ℂ) z = (Complex.I / (2 * (Real.pi : ℂ))) *
                            conj (GeodesicSeries.peterssonSeries Γ A hNontrivial hTrace ρ (conj z))) ∧
                      ∀ (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map Hyperbolic.realSLMobius))
                        (FOriginal : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P FOriginal),
                        ∃ Ψ : HolomorphicQuadraticDifferential R.toRiemannAtlas,
                          (∀ (ρ : CA → Γ), (∀ u : CA, Quotient.mk _ (ρ u) = u) →
                            ∀ z : ℂ, z ∈ LiZhongQC.upperHalf →
                              QuadraticBergman.uniformizedQuadratic R M.halfPlaneCover Ψ z =
                                  GeodesicSeries.peterssonSeries Γ A hNontrivial hTrace ρ z ∧
                                HasSum (fun u : CA =>
                                  GeodesicSeries.seed (Hyperbolic.hHyperbolicAxis A hNontrivial hTrace)
                                      (LiZhongQC.h36p_m (ρ u).val z) *
                                    (deriv (LiZhongQC.h36p_m (ρ u).val) z) ^ 2)
                                  (QuadraticBergman.uniformizedQuadratic R M.halfPlaneCover Ψ z) ∧
                                Summable (fun u : CA =>
                                  ‖GeodesicSeries.seed (Hyperbolic.hHyperbolicAxis A hNontrivial hTrace)
                                      (LiZhongQC.h36p_m (ρ u).val z) *
                                    (deriv (LiZhongQC.h36p_m (ρ u).val) z) ^ 2‖)) ∧
                          NativePetersson.harmonicProjection R P M.halfPlaneCover hp FOriginal hF νOriginal =
                            (-(Complex.I / (Real.pi : ℂ))) •
                              NativeHarmonicBeltrami.ofQuadratic R M.halfPlaneCover hp Ψ ∧
                          νOriginal - (-(Complex.I / (Real.pi : ℂ))) •
                              NativeHarmonicBeltrami.ofQuadratic R M.halfPlaneCover hp Ψ ∈
                            NativePetersson.infinitesimalSubmodule Γ :=
  originalGeodesic_exists_same_signedFN_original_series R hg hgenus q hcircle hA hp
    (originalFNReferenceContainingSimpleGeodesic_proved R (Nat.succ_le_of_lt hg) hgenus q hcircle)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

end Series

section Duality

open Bundle Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3 * g - 3) → ℂ
local notation "V" => (Fin (3 * g - 3) → ℝ) × (Fin (3 * g - 3) → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "r" => nativeRealComplexTangentEquiv R hp hg hgenus hΓ hfree
local notation "metric" => nativeWeilPeterssonRealBilinForm R hp hg hgenus hΓ hfree
local notation "omega" => nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree
local notation "unitTwist" => (fun j : Fin (3 * g - 3) =>
  ((0 : Fin (3 * g - 3) → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))

/-- A prescribed original simple full-period geodesic has the same complete
original book length-duality conclusion, with its complete reference produced. -/
theorem simpleOriginalGeodesic_exists_book_FN_length_duality
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc)
      (j : Fin (3 * g - 3)) (_hC : D₀.cuff j = q),
        ∃ (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
          (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
          (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
            (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
            (k : Fin (3 * g - 3)),
            φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
              ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
          (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k),
          (∀ k, Θ (nativeFrickeHomeomorph hA (basePoint R)) k =
            Complex.arg (φ (nativeFrickeHomeomorph hA (basePoint R)) k)) ∧
          ∃ left : Fin (3 * g - 3) → Fin 2,
            (∀ k, OriginalFNCopyLeftGerm D₀ k (left k)) ∧
            (∀ (m : MarkedRiemannSurface.{0, 0} R)
              (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
              (D : OriginalFNRealization N inc),
              OriginalFNMarkedTransport D₀ m D →
                ∀ k, OriginalFNCopyLeftGerm D k (left k)) ∧
            ∀
              (_hRebase : Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking
                R hp hg hgenus hΓ hfree hA D₀ φ Θ hφ hΘ left),
              letI := C
              ∀ (a : T) (z : TangentSpace RI a),
                let v := VectorField.mpullback RI FI
                  (originalFNBookNativeCoordinateMap R hg hgenus hA D₀ Θ left)
                  (fun y : V => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist j)) a
                metric a (Complex.I • r a v) (r a z) =
                    mfderiv RI 𝓘(ℝ)
                      (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus q.toLoop) a z ∧
                  omega a ![v, z] =
                    mfderiv RI 𝓘(ℝ)
                      (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus q.toLoop) a z :=
  originalGeodesic_exists_book_FN_length_duality R hp hg hgenus hΓ hfree hA q
    (originalFNReferenceContainingSimpleGeodesic_proved R (Nat.succ_le_of_lt hg) hgenus q hq)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

end Duality

section Reciprocity

open Bundle Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3 * g - 3) → ℂ
local notation "V" => (Fin (3 * g - 3) → ℝ) × (Fin (3 * g - 3) → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "unitTwist" => (fun j : Fin (3 * g - 3) =>
  ((0 : Fin (3 * g - 3) → ℝ), Pi.single (M := fun _ => ℝ) j (1 : ℝ)))
local notation "lengthOf" => markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus

/-- Two prescribed original simple full-period geodesics have the complete
original book cross-length reciprocity conclusion, with both literal
references produced independently. -/
theorem simpleOriginalGeodesics_exists_book_FN_cross_length_reciprocity
    (q : Fin 2 → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (inc : Fin 2 → OriginalFNCuffIncidence g)
      (D₀ : ∀ i, OriginalFNRealization M (inc i))
      (j : Fin 2 → Fin (3 * g - 3)) (_hC : ∀ i, (D₀ i).cuff (j i) = q i),
        ∃ (φ : Fin 2 → C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
          (Θ : Fin 2 → C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
          (hφ : ∀ (i : Fin 2) (m : MarkedRiemannSurface.{0, 0} R)
            (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization N (inc i))
            (_transport : OriginalFNMarkedTransport (D₀ i) m D) (k : Fin (3 * g - 3)),
            φ i ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
              ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
          (hΘ : ∀ i k, Circle.exp ∘ (fun x => Θ i x k) = fun x => φ i x k),
          (∀ i k, Θ i (nativeFrickeHomeomorph hA (basePoint R)) k =
            Complex.arg (φ i (nativeFrickeHomeomorph hA (basePoint R)) k)) ∧
          ∃ left : Fin 2 → Fin (3 * g - 3) → Fin 2,
            (∀ i k, OriginalFNCopyLeftGerm (D₀ i) k (left i k)) ∧
            (∀ (i : Fin 2) (m : MarkedRiemannSurface.{0, 0} R)
              (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
              (D : OriginalFNRealization N (inc i)),
              OriginalFNMarkedTransport (D₀ i) m D →
                ∀ k, OriginalFNCopyLeftGerm D k (left i k)) ∧
            ∀
              (_hRebase : ∀ i, Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking
                R hp hg hgenus hΓ hfree hA (D₀ i)
                  (φ i) (Θ i) (hφ i) (hΘ i) (left i)),
              letI := C
              ∀ a : T,
                let v := fun i : Fin 2 => VectorField.mpullback RI FI
                  (originalFNBookNativeCoordinateMap R hg hgenus hA (D₀ i) (Θ i) (left i))
                  (fun y : V => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (unitTwist (j i))) a
                mfderiv RI 𝓘(ℝ) (lengthOf (q 1).toLoop) a (v 0) =
                  -mfderiv RI 𝓘(ℝ) (lengthOf (q 0).toLoop) a (v 1) :=
  originalGeodesics_exists_book_FN_cross_length_reciprocity R hp hg hgenus hΓ hfree hA q
    (fun i => originalFNReferenceContainingSimpleGeodesic_proved R
      (Nat.succ_le_of_lt hg) hgenus (q i) (hq i))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

end Reciprocity

section Contraction

open Set
open scoped UpperHalfPlane Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami
open NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "V" => (I → ℝ) × (I → ℝ)
local notation "T" => TeichmullerSpace R
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, V)
local notation "nativeC" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "realManifold" => Topology.IsOpenEmbedding.isManifold_singleton
  («I» := RI) (n := ω)
  (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp)
local notation "omega" => nativeWeilPeterssonRealFundamentalForm
  R hp hg hgenus hΓ hfree
local notation "unitLength" => (fun j : I => (Pi.single (M := fun _ => ℝ) j (1 : ℝ), (0 : I → ℝ)))

/-- A prescribed original simple full-period geodesic has the exact book length
contraction, with its complete reference produced on the same original model. -/
theorem simpleOriginalGeodesic_exists_book_length_contraction
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc)
      (j : I) (_hC : D₀.cuff j = q),
        ∃ (φ : C(nativeFrickeImage hA, I → Circle))
          (Θ : C(nativeFrickeImage hA, I → ℝ))
          (_hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
            (P : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization P inc) (_t : OriginalFNMarkedTransport D₀ m D)
            (k : I),
            φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
              ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
          (_hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k),
          (∀ k, Θ (nativeFrickeHomeomorph hA (basePoint R)) k =
            Complex.arg (φ (nativeFrickeHomeomorph hA (basePoint R)) k)) ∧
          (∀ k, OriginalFNCopyLeftGerm D₀ k ((Classical.choose (originalFNBookLeftCopyTransport_proved D₀)) k)) ∧
          (∀ (m : MarkedRiemannSurface.{0, 0} R)
            (P : HyperbolicSurfaceModel m.surface.toRiemannSurface)
            (D : OriginalFNRealization P inc),
            OriginalFNMarkedTransport D₀ m D →
              ∀ k, OriginalFNCopyLeftGerm D k ((Classical.choose (originalFNBookLeftCopyTransport_proved D₀)) k)) ∧
            let left := Classical.choose (originalFNBookLeftCopyTransport_proved D₀)
            let sourceFN := originalFNBookNativeCoordinateMap R hg hgenus hA D₀ Θ left
            (∀ a : T, (sourceFN a).1 j =
              markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus q.toLoop a) ∧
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
                    let e₁ := F.toHomeomorph.symm.trans e
                    ∀ (hA₁ : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := Yν) hg e₁ m)),
                      ∃ (φ₁ : C(nativeFrickeImage hA₁, I → Circle))
                        (Θ₁ : C(nativeFrickeImage hA₁, I → ℝ))
                        (hφ₁ : ∀ (m : MarkedRiemannSurface.{0, 0} Yν)
                          (P : HyperbolicSurfaceModel m.surface.toRiemannSurface)
                          (D : OriginalFNRealization P inc) (_t : OriginalFNMarkedTransport D₁ m D)
                          (j : I),
                          φ₁ ⟨finiteFrickeCoordinates hA₁ (TeichmullerSpace.mk m),
                            ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
                        (hΘ₁ : ∀ j, Circle.exp ∘ (fun x => Θ₁ x j) = fun x => φ₁ x j),
                        (∀ k, Θ₁ (nativeFrickeHomeomorph hA₁ (basePoint Yν)) k =
                          Complex.arg (φ₁ (nativeFrickeHomeomorph hA₁ (basePoint Yν)) k)) ∧
                        ∀
                          (_hRebase₁ : Unproved.Teichmuller.OriginalFNSameCurveDeformedReferenceMarking
                            Yν hpYν hg hYν hΔν hfYν hA₁ D₁ φ₁ Θ₁ hφ₁ hΘ₁ left),
                          letI := R.toRiemannAtlas.toChartedSpace
                          letI := nativeC
                          letI : IsManifold RI ω T := realManifold
                          ∀ (a : T) (z : TangentSpace RI a),
                            omega a ![VectorField.mpullback RI FI sourceFN
                              (fun y : V => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
                                (unitLength j)) a, z] =
                              -mfderiv RI 𝓘(ℝ) (fun x : T => (sourceFN x).2 j) a z :=
  originalGeodesic_exists_book_length_contraction R hp hg hgenus hΓ hfree hA q
    (originalFNReferenceContainingSimpleGeodesic_proved R (Nat.succ_le_of_lt hg) hgenus q hq)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

end Contraction
