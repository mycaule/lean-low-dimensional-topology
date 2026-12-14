/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.DiscreteRemainderUniformPinching

/-! Discrete spectra with a finite nonempty set of isolated zeros are dense in the entire remainder. -/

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

/-- Dense representatives can even be taken on the *same* quarter
lattice. The rescaling may of course depend on the representative. -/
theorem fricke_remainder_eq_closure_quarter_lattice (a₀ : A₀) :
    K₀ a₀ = closure {w | ∃ f : V₀, π₀ f = w ∧ w ∈ K₀ a₀ ∧
      (∀ b, ∃ n : ℤ, (f.val b : ℝ) = (n : ℝ) / 4) ∧
      (isolatedZeroClasses R hg hgenus hGeom f.val).Finite ∧
      (isolatedZeroClasses R hg hgenus hGeom f.val).Nonempty} := by
  let _ : Nonempty J₀ := ⟨⟨0,by omega⟩⟩
  let S : Set P₀ := {w | ∃ f : V₀, π₀ f = w ∧ w ∈ K₀ a₀ ∧
      (∀ b, ∃ n : ℤ, (f.val b : ℝ) = (n : ℝ) / 4) ∧
      (isolatedZeroClasses R hg hgenus hGeom f.val).Finite ∧
      (isolatedZeroClasses R hg hgenus hGeom f.val).Nonempty}
  refine subset_antisymm ?_ (closure_minimal (fun _ ⟨_,_,h,_⟩ => h)
    (isCompact_fricke_remainder R hg hgenus hA hAlt a₀).isClosed)
  intro w hw
  obtain ⟨f,rfl⟩ := Quotient.exists_rep w
  change π₀ f ∈ K₀ a₀ at hw
  have hm := hw.1
  rw [frickeMarkedLengthSpectrumProjectiveClosure_eq] at hm
  have hgrowth := positiveBoundaryDehnGrowth_of_mem_markedLengthClosure R hg hgenus hGeom a₀ f hm
  obtain ⟨L,hi,hs,hp⟩ := exists_positive_geodesic_pants_of_dehnGrowth R hg hgenus hGeom f hgrowth
  obtain ⟨inc,D,Θ,H,ht,hlen,htw,hφ⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hgenus hA hAlt M₁ L hi hs
  obtain ⟨Q⟩ := original_pants_sublinear_estimate R hg hgenus hA hAlt D L ht Θ H hlen htw hφ
  let g := fun x : P₁ => (⟨_,Q.spectrum_ne_zero R hg hgenus hA hAlt x⟩ : V₀)
  have hq := original_pants_integer_quarter_valued R hg hgenus hA hAlt D L ht Θ H hlen htw hφ Q
  have hc : Continuous (π₀ ∘ g) := isQuotientMap_projectivizeNonnegativeSpectrum.continuous.comp
    ((Q.continuous_spectrum.comp continuous_pantsVector).subtype_mk _)
  have hh : {x : P₁ | RationalPantsParameters x} ⊆ (π₀ ∘ g) ⁻¹' S := by
    intro x hx
    obtain ⟨r,hr⟩ := rational_pants_parameters_scale_to_integer x hx
    let y := scalePants r x
    have he : g y = scaleNonzeroNonnegativeSpectrumPositive r (g x) := by
      apply Subtype.ext
      funext b
      apply Subtype.ext
      change Q.q b (pantsVector (scalePants r x)) = r.val * Q.q b (pantsVector x)
      rw [pantsVector_scale,(Q.cost b).smul r.val r.property.le]
    have he' : π₀ (g y) = π₀ (g x) := by
      rw [he]
      exact projectivize_nonzeroNonnegativeSpectrumScaleHomeomorph r (g x)
    have hk := Q.spectrum_mem_remainder R hg hgenus hA hAlt a₀ y (g y) rfl
    have hlat := hq y hr.1 hr.2
    exact ⟨g y,he',Q.spectrum_mem_remainder R hg hgenus hA hAlt a₀ x (g x) rfl,
      hlat,isolatedZeroClasses_finite R hg hgenus hGeom _,
      discrete_remainder_isolatedZeroClasses_nonempty R hg hgenus hA hAlt hGeom a₀ (g y) hk
        (WDiscretelyValued.of_quarter_values hlat)⟩
  obtain ⟨x,hx⟩ := Q.scaled_limit_mem_range R hg hgenus hA hAlt a₀ f hw hp
  change π₀ f ∈ closure S
  rw [← (show g x = f from Subtype.ext hx)]
  exact closure_minimal (hh.trans (preimage_mono subset_closure))
    (isClosed_closure.preimage hc) (dense_rational_pants_parameters x)

end LowDimensionalTopology.Geometry.Teichmuller
