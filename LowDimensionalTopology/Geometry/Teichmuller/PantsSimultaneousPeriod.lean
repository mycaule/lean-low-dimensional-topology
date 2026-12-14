/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsGeometricPointwise
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsFrickeRealization

/-! A single exact clock formula for each non-cuff curve across all marked closed targets. -/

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


/-- Both the variational estimates and a positive matrix formula hold on
the full coordinate range, for any allowed continuous twist branch. -/
theorem original_pants_period_model
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : L₁)
    (htrace : ∀ j, range (D.cuff j).curve = range (L j).val)
    (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁)
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htw : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) * Θ ((Y₀).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j)
    (b : A₀) (hb : b ∉ range (fun j => (L j).freeClass)) :
    HasPantsPeriodModel (fun x => ((H.symm x).val b : ℝ)) ∧
      ∃ p : PantsPeriodCode J₀, ∀ x, 2 * Real.cosh ((H.symm x).val b : ℝ) = pantsCodeCosh p x := by
  apply fricke_period_model_of_pointwise R hg hgenus hA hAlt D L Θ H hlen htw hphase b
  intro t
  obtain ⟨m,N,D',f,b',he,_,hb',hperiod,hcuff⟩ :=
    exists_originalFNPantsFrickeRealization R hg hgenus hA hAlt D L
      (fun j => (htrace j).symm) b hb t
  obtain ⟨P⟩ := D'.exists_nonCuff_period_data b' hb'
  have hc (j : J₀) : (D'.cuff j).length.toReal = (((Y₀) t).val (L j).freeClass : ℝ) := hcuff j
  have hp : P.geodesic.length.toReal = (((Y₀) t).val b : ℝ) := hperiod P
  rw [← hp]
  apply geometric_pointwise_pants_period D' _ _ _ P
  · intro j
    rw [hlen,hc]
  · intro j
    rw [htw,Homeomorph.symm_apply_apply, ← hc j]
    have hph : Circle.exp (Θ t j) = D'.phase j := he.symm ▸ hphase m N D' f j
    have hpos := (D'.cuff j).length_toReal_pos
    rw [← hph]
    congr 1
    field_simp

/-- Direct unconditional comparison in length-unit Fenchel–Nielsen
coordinates for the actual full length spectrum. -/
theorem original_pants_sublinear_estimate
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : L₁)
    (htrace : ∀ j, range (D.cuff j).curve = range (L j).val)
    (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁)
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htw : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) * Θ ((Y₀).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j) :
    Nonempty (PantsSublinearEstimate D₀ (fun j => (L j).freeClass) H) :=
  exists_pants_costs_for_given_coordinates R hg hgenus hA hAlt D L htrace Θ H hlen htw hphase
    (fun b hb => (original_pants_period_model R hg hgenus hA hAlt
      D L htrace Θ H hlen htw hphase b hb).1)

/-- With the geometric error and the simultaneous period problem solved,
only the identification of the remainder is needed here. -/
theorem nativePantsIntersectionChart_of_remainder_eq
    (a₀ : A₀) (he : K₀ a₀ = B₀) :
    Unproved.Teichmuller.NativePantsIntersectionChart R hg hgenus hA hAlt hGeom :=
  nativePantsIntersectionChart_of_period_models R hg hgenus hA hAlt hGeom a₀ he
    (fun L _ _ _ D Θ H htrace hlen htw hphase b hb =>
      (original_pants_period_model R hg hgenus hA hAlt D L htrace Θ H hlen htw hphase b hb).1)

end LowDimensionalTopology.Geometry.Teichmuller
