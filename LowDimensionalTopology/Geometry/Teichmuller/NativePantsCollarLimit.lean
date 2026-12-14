/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsProjectiveInteriorChart
public import LowDimensionalTopology.Geometry.Teichmuller.ProjectiveCollarOpenness
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistIntersectionLimit

/-! The actual pants chart coordinates approach the added rays in both directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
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

variable {κ : Type*} [Fintype κ] [Nonempty κ] (L : κ → EssentialSimpleCircle X)
local notation "D₁" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "U₁" => pantsIntersectionSpectrumDomain R hg hgenus hGeom L
local notation "D₀" => nativePantsThickProjectiveDomain R hg hgenus hA hAlt L
local notation "W₁" => nativePantsBoundaryDomain R hg hgenus L hGeom
local notation "T₀" => nativePantsThickFrickeDomain R hg hgenus hA hAlt L

set_option backward.isDefEq.respectTransparency false in
/-- The local comparison law in the original projective quotient.
Only the bound at threshold one is needed, separately for each coordinate. -/
theorem nativePantsProjectiveInteriorChart_tendsto_iff (q : D₁ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (hb : ∀ b : A₀, ∃ C : ℝ, ∀ x : D₁, (∀ j, 1 < (x.val (L j).freeClass : ℝ)) →
      ((q x).val b : ℝ) ≤ x.val b ∧ (x.val b : ℝ) ≤ (q x).val b + C)
    (a₀ : A₀) (w : W₁) (l : Filter (D₀ a₀)) :
    let e := nativePantsProjectiveInteriorChart R hg hgenus hA hAlt L hGeom q hq a₀
    Tendsto (fun x => x.val) l (𝓝 w.val) ↔
      Tendsto (fun x => (e x).1.val) l (𝓝 w.val) ∧
      Tendsto (fun x => (e x).2.val) l (𝓝 (0 : ℝ)) := by
  let := nativeFrickeTopology hA
  let f := fun y => nonzeroMarkedLengthSpectrum R hg hgenus a₀ ((nativeFrickeHomeomorph hA hAlt).symm y)
  let a := fun j => (L j).freeClass
  let e := nativePantsProjectiveInteriorChart R hg hgenus hA hAlt L hGeom q hq a₀
  choose u hu he using fun x : D₀ a₀ => (show ∃ y ∈ T₀, I₀ a₀ y = x.val from x.property)
  let d := fun x => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt (u x)
  let v : D₀ a₀ → NonzeroNonnegativeSpectrum X := fun x =>
    ⟨(q (d x)).val, (q (d x)).property.1.2⟩
  have hval (x : D₀ a₀) : (⟨I₀ a₀ (u x), ⟨_, hu x, rfl⟩⟩ : D₀ a₀) = x := Subtype.ext (he x)
  have hp : (fun x : D₀ a₀ => x.val) = fun x => π₀ (f (u x)) := funext fun x => (he x).symm
  have h₁ : (fun x => (e x).1.val) = fun x => π₀ (v x) := by
    funext x
    exact (congrArg (fun y => (e y).1.val) (hval x).symm).trans
      (nativePantsProjectiveInteriorChart_fst_image R hg hgenus hA hAlt L hGeom q hq a₀ (u x) (hu x))
  have h₂ : (fun x => (e x).2.val) = fun x =>
      (testMin Finset.univ Finset.univ_nonempty a (f (u x)).val)⁻¹ := by
    funext x
    exact (congrArg (fun y => (e y).2.val) (hval x).symm).trans
      (nativePantsProjectiveInteriorChart_snd_image R hg hgenus hA hAlt L hGeom q hq a₀ (u x) (hu x))
  have hdis := frickeProjectiveMarkedLengthSpectrum_disjoint_originalThurstonBoundary
    R hg hgenus hA hAlt hGeom a₀
  have hn : w.val ∉ range (π₀ ∘ f) := fun h => disjoint_left.mp hdis h w.property.1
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

end LowDimensionalTopology.Geometry.Teichmuller
