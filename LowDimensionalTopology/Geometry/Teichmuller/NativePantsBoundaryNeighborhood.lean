/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsBoundaryCollar

/-! A full open product neighborhood of the positive part of the intersection boundary. -/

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
local notation "J₀" => Fin (3 * g - 3)
local notation "N₀" => NonnegativeSpectrum X
local notation "Chart" => Unproved.Teichmuller.NativePantsIntersectionChart R hg hgenus hA hAlt hGeom
variable (L : Fin (3 * g - 3) → EssentialSimpleCircle X)
local notation "D₁" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "U₁" => pantsIntersectionSpectrumDomain R hg hgenus hGeom L
local notation "D₀" => nativePantsThickProjectiveDomain R hg hgenus hA hAlt L
local notation "W₁" => nativePantsBoundaryDomain R hg hgenus L hGeom
local notation "T₀" => nativePantsThickFrickeDomain R hg hgenus hA hAlt L

/-- Assuming the proposed pants chart for this surface, its positive pants
locus has open product coordinates in the original compactification. The
coordinate at each added point is exactly that point at height zero. -/
theorem nativePantsBoundary_open_product_neighborhood (a₀ : A₀) (h : Chart)
    (hinj : Function.Injective (fun j => range (L j).val))
    (hsys : IsGeodesicDecomposingSystem (R := R) (R.hyperbolicOfGenusGeTwo hg hgenus).model
      (range (fun j => range (L j).val))) :
    (D₀ a₀ ∪ W₁) ⊆ C₀ a₀ ∧
    IsOpen ((Subtype.val : C₀ a₀ → P₀) ⁻¹' (D₀ a₀ ∪ W₁)) ∧
    ∃ H : (D₀ a₀ ∪ W₁ : Set (P₀)) ≃ₜ W₁ × Ico (0 : ℝ) 1,
      (∀ w : W₁, H ⟨w.val, Or.inr w.property⟩ = (w, ⟨0, le_rfl, zero_lt_one⟩)) ∧
      ∀ p, (H p).2.val = 0 ↔ p.val ∈ B₀ := by
  let : Nonempty (Fin (3 * g - 3)) := ⟨⟨0, by omega⟩⟩
  have hi := originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt hGeom a₀
  have hd : D₀ a₀ ⊆ range (I₀ a₀) := image_subset_range _ _
  have hw : W₁ = (C₀ a₀ \ range (I₀ a₀)) ∩
      finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) := by
    refine subset_antisymm (inter_subset_inter_left _ hi) ?_
    rintro _ ⟨hy, v, hv, rfl⟩
    exact ⟨fricke_remainder_mem_of_positive_pants R hg hgenus hA hAlt hGeom a₀ h L hinj hsys
      v hy (fun j => hv j (Finset.mem_univ j)), ⟨v, hv, rfl⟩⟩
  refine ⟨union_subset (hd.trans subset_closure) (fun _ hw' => (hi hw'.1).1), ?_, ?_⟩
  · rw [hw]
    exact isOpen_fricke_projective_thick_collar R hg hgenus hA hAlt L a₀
  obtain ⟨q, hq, hb⟩ := h L hinj hsys
  obtain ⟨H, h₁, h₂⟩ := exists_nativePantsBoundaryCollar R hg hgenus hA hAlt hGeom L q hq
    (hb 1 zero_lt_one) a₀
  refine ⟨H, h₂, ?_⟩
  rintro ⟨p, hp | hp⟩
  · rw [h₁ ⟨p, hp⟩]
    let e := nativePantsProjectiveInteriorChart R hg hgenus hA hAlt L hGeom q hq a₀
    exact iff_of_false (e ⟨p, hp⟩).2.property.1.ne' (fun h' => (hi h').2 (hd hp))
  · rw [h₂ ⟨p, hp⟩]
    exact iff_of_true rfl hp.1

end LowDimensionalTopology.Geometry.Teichmuller
