/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSimultaneousPeriod
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsBoundaryCollar
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedClosurePositivePants

/-! Unconditional coordinates for the whole positive part of the actual Fricke remainder. -/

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


def positivePantsRayCone {X : Type} [TopologicalSpace X] {κ : Type*}
    (L : κ → EssentialSimpleCircle X) (K : Set (ProjectiveNonnegativeSpectrum X)) :
    Set (NonnegativeSpectrum X) :=
  {u | (∃ f : NonzeroNonnegativeSpectrum X, f.val = u ∧ projectivizeNonnegativeSpectrum f ∈ K) ∧
    ∀ j, 0 < (u (L j).freeClass : ℝ)}

theorem actual_pants_remainder_chart
    (a₀ : A₀) (L : L₁) (hi : Function.Injective (fun j => range (L j).val))
    (hs : IsGeodesicDecomposingSystem M₁ (range (fun j => range (L j).val))) :
    ∃ q : ↥D₀ ≃ₜ ↥(positivePantsRayCone L (K₀ a₀)),
      (∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ b : A₀, ∃ C : ℝ, ∀ x : D₀,
        (∀ j, ε < (x.val (L j).freeClass : ℝ)) → ((q x).val b : ℝ) ≤ (x.val b : ℝ) ∧
          (x.val b : ℝ) ≤ ((q x).val b : ℝ) + C := by
  let _ : Nonempty J₀ := ⟨⟨0, by omega⟩⟩
  obtain ⟨inc,D,Θ,H,ht,hlen,htw,hφ⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hgenus hA hAlt M₁ L hi hs
  obtain ⟨Q⟩ := original_pants_sublinear_estimate R hg hgenus hA hAlt D L ht Θ H hlen htw hφ
  let h := Q.native_isEmbedding R hg hgenus hA hAlt
  let e' := Q.range_eq_positive_remainder R hg hgenus hA hAlt a₀
  let q := H.trans (h.toHomeomorph.trans (Homeomorph.setCongr e'))
  refine ⟨q,fun x j => (Q.spectrum_cuff (H x) j).trans (hlen x j),?_⟩
  intro ε hε b
  obtain ⟨C,hC⟩ := Q.bound ε hε b
  refine ⟨C,fun x hx => ?_⟩
  have h' := hC (H x) fun j => (hx j).trans_eq (hlen x j).symm
  rw [H.symm_apply_apply] at h'
  exact h'

end LowDimensionalTopology.Geometry.Teichmuller
