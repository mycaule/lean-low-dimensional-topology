/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderSubordinateCosts
public import LowDimensionalTopology.Geometry.Teichmuller.DiscreteRemainderPantsSystem

/-! An intrinsic systolic test for the entire Fricke compactification. -/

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

/-- The smallest spectrum value has infimum zero on *all* added rays,
without assuming identification with the intersection boundary. -/
theorem fricke_remainder_arbitrarily_small (a₀ : A₀) (f : V₀)
    (hf : π₀ f ∈ K₀ a₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ b, (f.val b : ℝ) < ε := by
  by_contra! h
  obtain ⟨t,C,ht⟩ := exists_fricke_dominating_ray R hg hgenus hA hAlt a₀ f hf
  obtain ⟨B,hB⟩ := thick_detects_remainder R hg hgenus hA hAlt a₀ 1 zero_lt_one
  have hp : 0 < max 1 B := lt_max_of_lt_left zero_lt_one
  obtain ⟨r,hr,h'⟩ := (ht.and (eventually_gt_atTop (⟨max 1 B / ε,div_pos hp hε⟩ : W₀))).exists
  have he (b) : max 1 B < (ℓ (t r) b : ℝ) :=
    ((div_lt_iff₀ hε).mp h').trans_le ((mul_le_mul_of_nonneg_left (h b) r.property.le).trans
      (hr b).1)
  obtain ⟨b,_,hb⟩ := hB (t r) (fun a => (le_max_left _ _).trans_lt (he a)) f hf
  exact hb.not_gt ((le_max_right _ _).trans_lt (he b))

/-- Intrinsic detection within the projective closure. The representative
is arbitrary, so there is no dependence on a normalization convention. -/
theorem fricke_remainder_iff_small_values (a₀ : A₀) (f : V₀)
    (hf : π₀ f ∈ C₀ a₀) :
    π₀ f ∈ K₀ a₀ ↔ ∀ ε : ℝ, 0 < ε → ∃ b, (f.val b : ℝ) < ε := by
  refine ⟨fricke_remainder_arbitrarily_small R hg hgenus hA hAlt a₀ f, fun h => ⟨hf,?_⟩⟩
  rw [range_frickeProjectiveMarkedLengthSpectrum]
  rintro ⟨t,he⟩
  obtain ⟨r,hr,hcoord⟩ := (projectivizeNonnegativeSpectrum_eq_iff f
    (nonzeroMarkedLengthSpectrum R hg hgenus a₀ t)).mp he.symm
  obtain ⟨δ,hδ,hlower⟩ := markedLengthSpectrum_uniformly_pos R hg hgenus t
  obtain ⟨b,hb⟩ := h (r * δ) (mul_pos hr hδ)
  rw [hcoord] at hb
  exact hb.not_ge (mul_le_mul_of_nonneg_left (hlower b) hr.le)

/-- If a spectrum vanishes at every cuff of a fixed geodesic decomposition
and can be approximated in its positive added domain, it is a weighted
intersection limit. All coordinate and reindexing inputs are discharged. -/
theorem zero_pants_of_positive_cone_closure (a₀ : A₀)
    (L : L₁) (hL : L ∈ indexedReferencePants R hg hgenus)
    (f : N₀) (hf : f ∈ closure (positivePantsRayCone L (K₀ a₀)))
    (hz : ∀ j, (f (L j).freeClass : ℝ) = 0) :
    f ∈ closure (range (fun p : W₀ × A₀ =>
      (weightedIntersectionSpectrum R hg hgenus hGeom p).val)) := by
  let _ : Nonempty J₀ := ⟨⟨0,by omega⟩⟩
  obtain ⟨inc,D,Θ,H,ht,hlen,htw,hφ⟩ :=
    exists_givenPants_length_twist_spectral_coordinates R hg hgenus hA hAlt M₁ L hL.1 hL.2
  obtain ⟨Q⟩ := original_pants_sublinear_estimate R hg hgenus hA hAlt D L ht Θ H hlen htw hφ
  exact Q.zero_cuff_closure_positive_remainder_mem_weightedIntersectionClosure R hg hgenus
    hA hAlt hGeom (givenPants_integral_homeomorphic_shift R hg hgenus hA hAlt
      D L ht Θ H hlen htw hφ) a₀ f hf hz

end LowDimensionalTopology.Geometry.Teichmuller
