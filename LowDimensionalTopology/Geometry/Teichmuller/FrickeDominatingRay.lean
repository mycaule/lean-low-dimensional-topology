/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ZeroSpectrumMulticurve
public import LowDimensionalTopology.Geometry.Teichmuller.PantsRemainderChart

/-! Realizing every point at infinity by marked metrics with uniform lower domination. -/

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


set_option quotPrecheck false in
local notation "T₁" => TeichmullerSpace.{0,0} R
local notation "ℓ" => markedLengthSpectrum R hg hgenus

/-- A single family of genuine marked structures dominates each scaled
spectrum at all simple classes *simultaneously*. The additive upper error
depends on the curve but not on the scale. -/
theorem exists_fricke_dominating_ray (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀) :
    ∃ (t : W₀ → T₁) (C : A₀ → ℝ), ∀ᶠ r : W₀ in atTop, ∀ b,
      r.val * (f.val b : ℝ) ≤ (ℓ (t r) b : ℝ) ∧
        (ℓ (t r) b : ℝ) ≤ r.val * (f.val b : ℝ) + C b := by
  let := nativeFrickeTopology hA
  let _ : Nonempty J₀ := ⟨⟨0, by omega⟩⟩
  let hGeom' := closedCurveIntersectionGeometry R hg hgenus
  have hw := hf.1
  rw [frickeMarkedLengthSpectrumProjectiveClosure_eq] at hw
  have hgrowth := positiveBoundaryDehnGrowth_of_mem_markedLengthClosure R hg hgenus hGeom' a₀ f hw
  obtain ⟨L,hi,hs,hp⟩ := exists_positive_geodesic_pants_of_dehnGrowth R hg hgenus hGeom' f hgrowth
  obtain ⟨inc,D,Θ,H,ht,hlen,htw,hφ⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hgenus hA hAlt M₁ L hi hs
  obtain ⟨Q⟩ := original_pants_sublinear_estimate R hg hgenus hA hAlt D L ht Θ H hlen htw hφ
  obtain ⟨x,hx⟩ := Q.scaled_limit_mem_range R hg hgenus hA hAlt a₀ f hf hp
  let d := fun r => H.symm (scalePants r x)
  let t := fun r => (nativeFrickeHomeomorph hA hAlt).symm ((Y₀).symm (d r))
  choose C hC using Q.bound 1 zero_lt_one
  refine ⟨t,C,?_⟩
  filter_upwards [PantsSublinearEstimate.eventually_scale_thick x] with r hr
  intro b
  have he : (ℓ (t r) b : ℝ) = ((d r).val b : ℝ) :=
    congrArg (fun v : D₀ => (v.val b : ℝ)) ((Y₀).apply_symm_apply (d r))
  have h := hC b (scalePants r x) hr
  rw [pantsVector_scale, (Q.cost b).smul _ r.property.le] at h
  rw [he, ← hx]
  exact h

/-- In particular every zero coordinate stays bounded, even when the
curve is chosen after the whole ray. -/
theorem exists_discrete_thin_ray (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀)
    (hd : WDiscretelyValued f.val) :
    ∃ t : W₀ → T₁, (∀ b, (f.val b : ℝ) = 0 → ∃ B : ℝ,
      ∀ᶠ r in atTop, (ℓ (t r) b : ℝ) ≤ B) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ r in atTop, ∃ b, (ℓ (t r) b : ℝ) ≤ δ ∧ (f.val b : ℝ) = 0 := by
  obtain ⟨t,C,ht⟩ := exists_fricke_dominating_ray R hg hgenus hA hAlt a₀ f hf
  refine ⟨t,?_,?_⟩
  · intro b hb
    refine ⟨C b,?_⟩
    filter_upwards [ht] with r hr
    simpa only [hb,mul_zero,zero_add] using (hr b).2
  · intro δ hδ
    filter_upwards [discrete_dominating_metric_thin R hg hgenus hA hAlt a₀ f hf hd δ hδ,ht]
      with r hr h
    obtain ⟨⟨b,hb⟩,hzero⟩ := hr (t r) (fun b => (h b).1)
    exact ⟨b,hb,hzero b hb⟩

end LowDimensionalTopology.Geometry.Teichmuller
