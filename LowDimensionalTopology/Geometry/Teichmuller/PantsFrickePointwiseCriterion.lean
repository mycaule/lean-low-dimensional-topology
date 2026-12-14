/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPointwisePeriod
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsCostCriterion
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeGeodesicLengthAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealBranchAnalytic

/-! Pointwise period certificates in the actual finite Fricke coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


theorem pantsAnalytic_marked_length (b : A₀) :
    PantsAnalytic (fun t => (((Y₀) t).val b : ℝ)) := by
  classical
  obtain ⟨c,rfl⟩ := Quotient.exists_rep b
  refine ⟨_,frickeGeodesicLength_zeroExtension_analyticOnNhd R hg hgenus hA hAlt
    (circleRepresentativeLoop c.1) (essentialSimpleCircle_loop_not_null c),fun t => ?_⟩
  dsimp only
  rw [dite_eq_left t.property]
  rfl

theorem fricke_period_model_of_pointwise
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : L₁)
    (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁)
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htw : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) * Θ ((Y₀).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j)
    (b : A₀)
    (hp : ∀ t : nativeFrickeImage hA, PointwisePantsPeriod (H ((Y₀) t)) (((Y₀) t).val b : ℝ)) :
    HasPantsPeriodModel (fun x => ((H.symm x).val b : ℝ)) ∧
      ∃ p : PantsPeriodCode J₀, ∀ x, 2 * Real.cosh ((H.symm x).val b : ℝ) = pantsCodeCosh p x := by
  classical
  let φ : C(nativeFrickeImage hA, J₀ → Circle) :=
    ⟨fun t j => Circle.exp (Θ t j), by fun_prop⟩
  have ha := originalFNRealBranch_analyticOnNhd R hg hgenus hA hAlt D
    (originalFNTwistPhaseAnalytic_proved D hg hgenus hA hAlt) φ Θ hphase (fun j => rfl)
  have hθ (j : J₀) : PantsAnalytic (fun t => Θ t j) := by
    exact ⟨_,ha j,fun t => dite_eq_left t.property⟩
  obtain ⟨ho,hc,_⟩ := nativeFrickeImage_domain R hg hgenus hA hAlt
  apply hasPantsPeriodModel_of_pointwise ho hc (F := fun t => H ((Y₀) t))
    (H.surjective.comp (Y₀).surjective)
  · intro j
    simp only [hlen]
    exact pantsAnalytic_marked_length R hg hgenus hA hAlt _
  · intro j
    simp only [htw,Homeomorph.symm_apply_apply]
    exact ((pantsAnalytic_marked_length R hg hgenus hA hAlt (L j).freeClass).div
      (PantsAnalytic.const (2 * Real.pi)) (fun _ => by positivity)).mul (hθ j)
  · simpa only [Homeomorph.symm_apply_apply] using pantsAnalytic_marked_length R hg hgenus hA hAlt b
  · intro t
    exact ((H.symm (H ((Y₀) t))).val b).property
  · simpa only [Homeomorph.symm_apply_apply] using hp

end LowDimensionalTopology.Geometry.Teichmuller
