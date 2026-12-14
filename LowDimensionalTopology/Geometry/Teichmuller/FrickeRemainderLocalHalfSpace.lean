/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsRemainderCollar
public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsRemainderEuclidean

/-! Half-space neighborhoods at every point of the actual projective remainder. -/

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


set_option backward.isDefEq.respectTransparency false in
/-- Every added point has an open half-space chart in the compactification.
Precisely the added points are at height zero. -/
theorem fricke_remainder_half_space (a₀ : A₀) (w : P₀) (hw : w ∈ K₀ a₀) :
    ∃ U : TopologicalSpace.Opens (C₀ a₀), (⟨w,hw.1⟩ : C₀ a₀) ∈ U ∧
      ∃ H : U ≃ₜ ((Fin (6 * g - 7) → ℝ) × Ico (0 : ℝ) 1),
        ∀ p, (H p).2.val = 0 ↔ p.val.val ∈ K₀ a₀ := by
  let : Nonempty J₀ := ⟨⟨0, by omega⟩⟩
  have hm : w ∈ markedLengthSpectrumProjectiveClosure R hg hgenus a₀ := by
    rw [← frickeMarkedLengthSpectrumProjectiveClosure_eq R hg hgenus hA hAlt a₀]
    exact hw.1
  obtain ⟨L,⟨hi,hs⟩,hp⟩ := markedLengthClosure_positive_pants R hg hgenus
    (closedCurveIntersectionGeometry R hg hgenus) a₀ w hm
  let W := (K₀ a₀) ∩ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)
  let D := nativePantsThickProjectiveDomain R hg hgenus hA hAlt L a₀
  have hd : D ⊆ range (I₀ a₀) := image_subset_range _ _
  have hsub : D ∪ W ⊆ C₀ a₀ := union_subset (hd.trans subset_closure) (fun _ h => h.1.1)
  let U : TopologicalSpace.Opens (C₀ a₀) :=
    ⟨Subtype.val ⁻¹' (D ∪ W),isOpen_fricke_projective_thick_collar R hg hgenus hA hAlt L a₀⟩
  let E : U ≃ₜ ↥(D ∪ W) :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,hsub x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨q,hq,hb⟩ := actual_pants_remainder_chart R hg hgenus hA hAlt a₀ L hi hs
  obtain ⟨H,h₁,h₂⟩ := exists_actualPantsRemainderCollar R hg hgenus hA hAlt L a₀ q hq
    (hb 1 zero_lt_one)
  obtain ⟨G⟩ := positivePantsRemainder_homeomorphic_euclidean R hg hgenus hA hAlt a₀ L hi hs
  refine ⟨U,Or.inr ⟨hw,hp⟩,E.trans (H.trans (Homeomorph.prodCongr G (Homeomorph.refl _))),?_⟩
  intro p
  change (H (E p)).2.val = 0 ↔ (E p).val ∈ K₀ a₀
  generalize E p = y
  rcases y with ⟨y,hy | hy⟩
  · rw [h₁ ⟨y,hy⟩]
    let e' := actualPantsInteriorChart R hg hgenus hA hAlt L a₀ q hq
    exact iff_of_false (e' ⟨y,hy⟩).2.property.1.ne' (fun h => h.2 (hd hy))
  · rw [h₂ ⟨y,hy⟩]
    exact iff_of_true rfl hy.1

end LowDimensionalTopology.Geometry.Teichmuller
