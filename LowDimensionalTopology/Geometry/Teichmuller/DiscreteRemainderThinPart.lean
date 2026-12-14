/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ThickFiniteMarkings
public import LowDimensionalTopology.Geometry.Teichmuller.PantsDiscreteRemainderCriterion

/-! Every dominating metric for a sufficiently large discrete remainder lies in the thin part. -/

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

/-- The uniform detection bound is independent of the ray in the remainder. -/
theorem thick_detects_remainder (a₀ : A₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ t : T₁, (∀ b, δ < (ℓ t b : ℝ)) →
      ∀ f : V₀, π₀ f ∈ K₀ a₀ → ∃ b, 0 < (f.val b : ℝ) ∧ (ℓ t b : ℝ) ≤ B := by
  obtain ⟨F,hF⟩ := exists_uniform_remainder_test R hg hgenus hA hAlt a₀
  obtain ⟨B,hB⟩ := thick_finite_marking_bound R hg hgenus δ hδ F
  refine ⟨B,?_⟩
  intro t ht f hf
  obtain ⟨u,hu⟩ := hB t ht
  obtain ⟨b,hb,hp⟩ := hF f hf u
  refine ⟨_,hp,?_⟩
  have he : (ℓ (u • t) b : ℝ) =
      (ℓ t ((essentialSimpleFreeClassEquiv u.toHomeomorph).symm b) : ℝ) :=
    congrArg (fun w : N₀ => (w b : ℝ)) (markedLengthSpectrum_smul R hg hgenus u t)
  exact he.ge.trans (hu b hb)

theorem discrete_spectrum_gap (f : N₀) (hd : WDiscretelyValued f) :
    ∃ c : ℝ, 0 < c ∧ ∀ b, 0 < (f b : ℝ) → c ≤ (f b : ℝ) := by
  obtain ⟨c,hc,h⟩ := hd
  refine ⟨c,hc,fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := h b
  rw [hn] at hb ⊢
  have hn' : 0 < n := by exact_mod_cast pos_of_mul_pos_left hb hc.le
  exact le_mul_of_one_le_left hc.le (by exact_mod_cast (show (1 : ℤ) ≤ n by omega))

/-- A quantitative thin-part test. Every sufficiently short simple curve
has zero limit value, and at least one such curve exists. -/
theorem discrete_dominating_metric_thin (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀)
    (hd : WDiscretelyValued f.val) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r : W₀ in atTop, ∀ t : T₁, (∀ b, r.val * (f.val b : ℝ) ≤ (ℓ t b : ℝ)) →
      (∃ b, (ℓ t b : ℝ) ≤ δ) ∧ ∀ b, (ℓ t b : ℝ) ≤ δ → (f.val b : ℝ) = 0 := by
  obtain ⟨B,hB⟩ := thick_detects_remainder R hg hgenus hA hAlt a₀ δ hδ
  obtain ⟨c,hc,hg'⟩ := discrete_spectrum_gap f.val hd
  have hm : 0 < max δ B := hδ.trans_le (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (⟨max δ B / c,div_pos hm hc⟩ : W₀)] with r hr
  intro t ht
  have hu (b) (hb : 0 < (f.val b : ℝ)) : max δ B < (ℓ t b : ℝ) :=
    ((div_lt_iff₀ hc).mp hr).trans_le
      ((mul_le_mul_of_nonneg_left (hg' b hb) r.property.le).trans (ht b))
  constructor
  · by_contra! h
    obtain ⟨b,hp,hb⟩ := hB t h f hf
    exact hb.not_gt ((le_max_right _ _).trans_lt (hu b hp))
  · intro b hb
    exact le_antisymm (le_of_not_gt fun hp =>
      hb.not_gt ((le_max_left _ _).trans_lt (hu b hp))) (f.val b).property

end LowDimensionalTopology.Geometry.Teichmuller
