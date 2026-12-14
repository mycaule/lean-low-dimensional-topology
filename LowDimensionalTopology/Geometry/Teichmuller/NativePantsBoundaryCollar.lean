/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsCollarLimit
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeBoundaryByPositivePants

/-! Open half-collar coordinates from an actual positive pants chart. -/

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

/-- Attach the entire positive intersection domain at height zero. The chart
on the interior keeps its given rays and reciprocal minimum coordinate. -/
theorem exists_nativePantsBoundaryCollar (q : D₁ ≃ₜ U₁)
    (hq : ∀ x j, ((q x).val (L j).freeClass : ℝ) = (x.val (L j).freeClass : ℝ))
    (hb : ∀ b : A₀, ∃ C : ℝ, ∀ x : D₁, (∀ j, 1 < (x.val (L j).freeClass : ℝ)) →
      ((q x).val b : ℝ) ≤ x.val b ∧ (x.val b : ℝ) ≤ (q x).val b + C)
    (a₀ : A₀) :
    let e := nativePantsProjectiveInteriorChart R hg hgenus hA hAlt L hGeom q hq a₀
    ∃ H : (D₀ a₀ ∪ W₁ : Set (P₀)) ≃ₜ W₁ × Ico (0 : ℝ) 1,
      (∀ x : D₀ a₀, H ⟨x.val, Or.inl x.property⟩ =
        ((e x).1, ⟨(e x).2.val, (e x).2.property.1.le, (e x).2.property.2⟩)) ∧
      (∀ w : W₁, H ⟨w.val, Or.inr w.property⟩ = (w, ⟨0, le_rfl, zero_lt_one⟩)) := by
  refine exists_halfOpenCollarExtension _ ?_
    (nativePantsProjectiveInteriorChart_tendsto_iff R hg hgenus hA hAlt hGeom L q hq hb a₀)
  rintro _ ⟨t, _, rfl⟩ h
  have hcl : closure (W₁) ⊆ B₀ := closure_minimal inter_subset_left isClosed_closure
  exact disjoint_left.mp
    (frickeProjectiveMarkedLengthSpectrum_disjoint_originalThurstonBoundary R hg hgenus hA hAlt
      hGeom a₀) (mem_range_self t) (hcl h)

set_option backward.isDefEq.respectTransparency false in
/-- The thick part and all positive new points form an open set in the actual
compactification. This particular assertion needs no intersection chart. -/
theorem isOpen_fricke_projective_thick_collar (a₀ : A₀) :
    IsOpen ((Subtype.val : C₀ a₀ → P₀) ⁻¹'
      (D₀ a₀ ∪ ((C₀ a₀ \ range (I₀ a₀)) ∩
        finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)))) := by
  let := nativeFrickeTopology hA
  let f := fun y => nonzeroMarkedLengthSpectrum R hg hgenus a₀ ((nativeFrickeHomeomorph hA hAlt).symm y)
  let a := fun j => (L j).freeClass
  have hT : T₀ = {y | 1 < testMin Finset.univ Finset.univ_nonempty a (f y).val} := by
    ext t
    change _ ↔ 1 < testMin Finset.univ Finset.univ_nonempty a (f t).val
    rw [lt_testMin_iff]
    simp only [Finset.mem_univ, forall_const]
    rfl
  have hGeom' := closedCurveIntersectionGeometry R hg hgenus
  obtain ⟨K, hk⟩ := exists_finite_intersection_filling_system R hg hgenus hGeom'
  have hc := continuous_subtype_val.comp (nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt).continuous
  unfold nativePantsThickProjectiveDomain
  rw [hT]
  exact isOpen_projective_thick_collar Finset.univ Finset.univ_nonempty a f K
    (isCompact_fricke_filling_length_sublevel R hg hgenus hA hAlt hGeom' K hk)
    (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀)
    (fun y j _ => (L₀ y (a j)).property)
    ((continuous_testMin Finset.univ Finset.univ_nonempty a).comp hc)

end LowDimensionalTopology.Geometry.Teichmuller
