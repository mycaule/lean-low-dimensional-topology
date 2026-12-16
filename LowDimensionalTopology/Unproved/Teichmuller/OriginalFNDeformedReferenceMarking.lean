module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNUnitCurve
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceChangeDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistCanonicalCoefficientCurve

/-!
# Legacy FN statement allowing arbitrary cuff labels

The geometric prerequisite concerns the same inverse-coordinate curve on
the fixed original Teichmuller space. Its actual reference change has a QC
marking with the literal angular coefficient on the actual deformed target.
The proof `originalFNSameCurveDeformedReferenceMarking_proved` requires geometric
left labels. This older formulation also allows choices that reverse the twist.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Unproved.Teichmuller

open LowDimensionalTopology.Geometry
open Geometry.Surfaces Geometry.Surfaces.HandlePresentation
open Geometry.Teichmuller Geometry.Teichmuller.TeichmullerSpace
open Geometry.Teichmuller.GammaMeasurableBeltrami
open Geometry.Teichmuller.NormalizedCoefficientTransport

/-- The actual reference change of the same physical FN unit curve admits
the original cut/twist/reglue QC marking with its raw angular coefficient.
The full oriented cuff class and the prescribed normalization are retained.
Availability of these normalizing data and the actual left-copy convention
are separate geometric inputs. No tangent, differential or pairing is assumed. -/
def OriginalFNSameCurveDeformedReferenceMarking
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    (left : Fin (3 * g - 3) → Fin 2) : Prop := by
  let := R.toRiemannAtlas.toChartedSpace
  let σ := sameOriginalFNUnitCurve R hg hgenus hA D₀
    φ Θ hφ hΘ
  exact ∀ ν : Ball Γ,
    let Y := deformedNativeSurface R hgenus hΓ hp ν
    letI := Y.toRiemannAtlas.toChartedSpace
    let Δ := deformedGroup hΓ ν
    let pY := deformedTargetCover R hgenus hΓ hp ν
    let eY := deformedTargetMarking R hgenus hΓ hp ν
    let a := coefficientProjectionBall R hg hgenus
      hΓ hfree hp ν
    let Aν := deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
    ∀ j : Fin (3 * g - 3),
      let α : LiZhongQC.Loop (deformedTargetSource R hgenus hΓ hp ν).carrier :=
        ⟨eY (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map eY.continuous⟩
      ∀ (A Q : Deck) (s : ℝ) (hs : 0 < s),
        A ∈ Δ → LiZhongQC.Covers pY A α →
        Hyperbolic.realSLMobius (Q * A * Q⁻¹) =
          Hyperbolic.realSLMobius (Fuchsian.hLogDilationSL s) →
        let ΔQ := Δ.map (MulAut.conj Q).toMonoidHom
        let θ := AngularTwist.canonicalBandWidth s hs
        (∀ ζ : ℂ,
          ∀ u v : Quotient (QuotientGroup.rightRel
            (AngularTwist.projectiveDilationSubgroup ΔQ s)),
            AngularTwist.rightCosetInfinitesimalZeroExtension θ ΔQ s u ζ ≠ 0 →
              AngularTwist.rightCosetInfinitesimalZeroExtension θ ΔQ s v ζ ≠ 0 →
                u = v) →
        ∃ m : ℝ → LiZhongQC.MarkedRS (deformedTargetSource R hgenus hΓ hp ν).carrier,
          (∀ t : ℝ,
            Quot.mk (LiZhongQC.MarkedRS.Equiv
              (S₀ := (deformedTargetSource R hgenus hΓ hp ν).carrier)) (m t) =
                toSource Y (Aν (σ a j (left j) t))) ∧
          ∀ t : ℝ,
            LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection pY Q) (m t).marking
              =ᵐ[volume.restrict LiZhongQC.upperHalf]
                AngularTwist.rightCosetCoefficientSum θ ΔQ s t

end LowDimensionalTopology.Unproved.Teichmuller
