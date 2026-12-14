/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsRemainderInteriorChart
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsBoundaryCollar
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderConnected

/-! The actual positive remainder attaches at height zero, before identifying its rays. -/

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


variable {κ : Type*} [Fintype κ] [Nonempty κ] (L : κ → EssentialSimpleCircle X) (a₀ : EssentialSimpleFreeClass X)
local notation "U₁" => positivePantsRayCone L (K₀ a₀)
set_option quotPrecheck false in
local notation "W₁" =>
  ((K₀ a₀) ∩ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass))
local notation "D₁" => nativePantsThickProjectiveDomain R hg hgenus hA hAlt L a₀
local notation "T₁" => nativePantsThickFrickeDomain R hg hgenus hA hAlt L

set_option backward.isDefEq.respectTransparency false in
/-- The local comparison law in the original projective quotient.
Only the bound at threshold one is needed, separately for each coordinate. -/
theorem actualPantsInteriorChart_tendsto_iff (q : D₀ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (hb : ∀ b : A₀, ∃ C : ℝ, ∀ x : D₀, (∀ j, 1 < (x.val (L j).freeClass : ℝ)) →
      ((q x).val b : ℝ) ≤ x.val b ∧ (x.val b : ℝ) ≤ (q x).val b + C)
    (w : ↥W₁) (l : Filter (D₁)) :
    let e := actualPantsInteriorChart R hg hgenus hA hAlt L a₀ q hq
    Tendsto (fun x => x.val) l (𝓝 w.val) ↔
      Tendsto (fun x => (e x).1.val) l (𝓝 w.val) ∧
      Tendsto (fun x => (e x).2.val) l (𝓝 (0 : ℝ)) := by
  let := nativeFrickeTopology hA
  let f := fun y => nonzeroMarkedLengthSpectrum R hg hgenus a₀ ((nativeFrickeHomeomorph hA hAlt).symm y)
  let a := fun j => (L j).freeClass
  let e := actualPantsInteriorChart R hg hgenus hA hAlt L a₀ q hq
  choose u hu he using fun x : D₁ => (show ∃ y ∈ T₁, I₀ a₀ y = x.val from x.property)
  let d := fun x => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt (u x)
  let v : D₁ → NonzeroNonnegativeSpectrum X := fun x =>
    ⟨(q (d x)).val, positivePantsRayCone_nonzero L (K₀ a₀) (q (d x))⟩
  have hval (x : D₁) : (⟨I₀ a₀ (u x), ⟨_, hu x, rfl⟩⟩ : D₁) = x := Subtype.ext (he x)
  have hp : (fun x : D₁ => x.val) = fun x => π₀ (f (u x)) := funext fun x => (he x).symm
  have h₁ : (fun x => (e x).1.val) = fun x => π₀ (v x) := by
    funext x
    exact (congrArg (fun y => (e y).1.val) (hval x).symm).trans
      (actualPantsInteriorChart_fst_image R hg hgenus hA hAlt L a₀ q hq (u x) (hu x))
  have h₂ : (fun x => (e x).2.val) = fun x =>
      (testMin Finset.univ Finset.univ_nonempty a (f (u x)).val)⁻¹ := by
    funext x
    exact (congrArg (fun y => (e y).2.val) (hval x).symm).trans
      (actualPantsInteriorChart_snd_image R hg hgenus hA hAlt L a₀ q hq (u x) (hu x))
  have hn : w.val ∉ range (π₀ ∘ f) := w.property.1.2
  have hGeom := closedCurveIntersectionGeometry R hg hgenus
  obtain ⟨K, hk⟩ := exists_finite_intersection_filling_system R hg hgenus hGeom
  dsimp only
  rw [hp, h₁, h₂]
  refine projective_collar_tendsto_iff Finset.univ Finset.univ_nonempty a f K
    (isCompact_fricke_filling_length_sublevel R hg hgenus hA hAlt hGeom K hk)
    (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀).continuous
    ⟨w.val, w.property.2⟩ hn u (fun x j _ => (L₀ (u x) (a j)).property)
    v (fun x j _ => (q (d x)).property.2 j) ?_ ?_ l
  · intro x
    apply congrArg (Finset.univ.inf' Finset.univ_nonempty)
    exact funext fun j => hq (d x) j
  · intro b
    obtain ⟨C, hC⟩ := hb b
    exact ⟨C, fun x => hC (d x) (hu x)⟩

/-- Attach the entire positive remainder domain at height zero. The chart
on the interior keeps its given rays and reciprocal minimum coordinate. -/
theorem exists_actualPantsRemainderCollar (q : D₀ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (hb : ∀ b : A₀, ∃ C : ℝ, ∀ x : D₀, (∀ j, 1 < (x.val (L j).freeClass : ℝ)) →
      ((q x).val b : ℝ) ≤ x.val b ∧ (x.val b : ℝ) ≤ (q x).val b + C) :
    let e := actualPantsInteriorChart R hg hgenus hA hAlt L a₀ q hq
    ∃ H : (D₁ ∪ W₁ : Set (P₀)) ≃ₜ ↥W₁ × Ico (0 : ℝ) 1,
      (∀ x : D₁, H ⟨x.val, Or.inl x.property⟩ =
        ((e x).1, ⟨(e x).2.val, (e x).2.property.1.le, (e x).2.property.2⟩)) ∧
      (∀ w : ↥W₁, H ⟨w.val, Or.inr w.property⟩ = (w, ⟨0, le_rfl, zero_lt_one⟩)) := by
  refine exists_halfOpenCollarExtension _ ?_
    (actualPantsInteriorChart_tendsto_iff R hg hgenus hA hAlt L a₀ q hq hb)
  rintro _ ⟨t, _, rfl⟩ h
  have hcl : closure (W₁) ⊆ K₀ a₀ := closure_minimal inter_subset_left
    (isCompact_fricke_remainder R hg hgenus hA hAlt a₀).isClosed
  exact (hcl h).2 (mem_range_self t)

end LowDimensionalTopology.Geometry.Teichmuller
