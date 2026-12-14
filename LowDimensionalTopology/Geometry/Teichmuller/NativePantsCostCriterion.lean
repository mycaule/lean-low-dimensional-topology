/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPeriodEstimate
public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostIntersectionChart
public import LowDimensionalTopology.Geometry.Surfaces.GivenPantsIntegralSpectralEquivariance

/-! Reduction of the full intersection chart to cyclic geometric length models and recognition of the remainder. -/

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

/-- Integral twists are realized on the entire original spectrum.
Only the geometric period formulas for non-cuff classes enter this step. -/
theorem exists_pants_costs_for_given_coordinates
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (L : L₁)
    (htrace : ∀ j, range (D.cuff j).curve = range (L j).val)
    (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁)
    (hlen : ∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ))
    (htwist : ∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) *
      Θ ((Y₀).symm x) j)
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j)
    (hp : ∀ b ∉ range (fun j => (L j).freeClass),
      HasPantsPeriodModel (fun x => ((H.symm x).val b : ℝ))) :
    Nonempty (PantsSublinearEstimate D₀ (fun j => (L j).freeClass) H) := by
  refine exists_pantsSublinearEstimate_of_periods ?_ ?_ hp
  · intro x j
    rw [← hlen, H.apply_symm_apply]
  · intro k b
    obtain ⟨perm, hperm⟩ := givenPants_integral_spectral_reindexing R hg hgenus hA hAlt
      D L htrace Θ H hlen htwist hphase k
    exact ⟨perm b, fun x => hperm x.1 x.2 b⟩

/-- Conditional criterion for 72.32. The geodesic reference, all real
branches, the change of coordinates, global bijectivity and continuity
of the inverse are constructed internally. -/
theorem nativePantsIntersectionChart_of_period_models
    (a₀ : A₀) (he : K₀ a₀ = B₀)
    (hp : ∀ (L : L₁), Function.Injective (fun j => range (L j).val) →
      IsGeodesicDecomposingSystem M₁ (range (fun j => range (L j).val)) →
      ∀ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M₁ inc)
        (Θ : C(nativeFrickeImage hA, J₀ → ℝ)) (H : D₀ ≃ₜ P₁),
      (∀ j, range (D.cuff j).curve = range (L j).val) →
      (∀ x j, ((H x).1 j : ℝ) = (x.val (L j).freeClass : ℝ)) →
      (∀ x j, (H x).2 j = (x.val (L j).freeClass : ℝ) / (2 * Real.pi) * Θ ((Y₀).symm x) j) →
      (∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D' : OriginalFNRealization N inc)
        (_transport : OriginalFNMarkedTransport D m D') (j : J₀),
        Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D'.phase j) →
      ∀ b ∉ range (fun j => (L j).freeClass),
        HasPantsPeriodModel (fun x => ((H.symm x).val b : ℝ))) :
    Unproved.Teichmuller.NativePantsIntersectionChart R hg hgenus hA hAlt hGeom := by
  have : Nonempty J₀ := ⟨⟨0, by omega⟩⟩
  intro L hi hs
  obtain ⟨inc, D, Θ, H, ht, hlen, htw, hφ⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hgenus hA hAlt M₁ L hi hs
  obtain ⟨Q⟩ := exists_pants_costs_for_given_coordinates R hg hgenus hA hAlt
    D L ht Θ H hlen htw hφ (hp L hi hs inc D Θ H ht hlen htw hφ)
  exact Q.intersection_chart R hg hgenus hA hAlt hGeom a₀ he

end LowDimensionalTopology.Geometry.Teichmuller
