/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostEmbedding
public import LowDimensionalTopology.Geometry.Teichmuller.OneDomainFrickeRemainder

/-! All positive remainder representatives are attained by the sublinear costs of one fixed chart. -/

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
variable {J : Type} [Fintype J]
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)

theorem compact_sublevels_of_native_length_image :
    ∃ F : Finset (A₀), ∀ B : ℝ, IsCompact {x : D₀ | ∑ b ∈ F, (x.val b : ℝ) ≤ B} := by
  let := nativeFrickeTopology hA
  have h := closedCurveIntersectionGeometry R hg hgenus
  obtain ⟨F, hF⟩ := exists_finite_intersection_filling_system R hg hgenus h
  refine ⟨F, fun B => ?_⟩
  rw [← (Y₀).isCompact_preimage]
  exact isCompact_fricke_filling_length_sublevel R hg hgenus hA hAlt h F hF B

namespace PantsSublinearEstimate


variable {a : J → EssentialSimpleFreeClass X}
    {H : ↥(nativeNonnegativeLengthImage R hg hgenus hA hAlt) ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))}
    (Q : PantsSublinearEstimate _ a H)

theorem native_isEmbedding : IsEmbedding (fun x : P₁ => Q.spectrum (pantsVector x)) := by
  obtain ⟨F, hF⟩ := compact_sublevels_of_native_length_image R hg hgenus hA hAlt
  exact Q.isEmbedding_spectrum F hF

theorem scaled_limit_mem_range (a₀ : A₀) (v : V₀)
    (hv : π₀ v ∈ K₀ a₀) (hp : ∀ j, 0 < (v.val (a j) : ℝ)) :
    v.val ∈ range (fun x : P₁ => Q.spectrum (pantsVector x)) := by
  let := nativeFrickeTopology hA
  obtain ⟨l, hl, hzero, ht⟩ :=
    exists_fricke_remainder_scaled_limit R hg hgenus hA hAlt a₀ v hv
  let x := fun t => H (Y₀ t)
  let u := fun z : W₀ × nativeFrickeImage hA => scalePants z.1 (x z.2)
  have he (t : nativeFrickeImage hA) (j : J) : ((x t).1 j).val = (L₀ t (a j) : ℝ) := by
    rw [← Q.cuff, show H.symm (x t) = Y₀ t from H.symm_apply_apply _]
    rfl
  have hthick : ∀ᶠ z in l, ∀ j, 1 < ((x z.2).1 j).val := by
    apply eventually_all.mpr
    intro j
    simp only [he]
    exact (tendsto_atTop_of_rescaled_positive (hp j) (fun z => z.1.property)
      hzero (ht (a j))).eventually (eventually_gt_atTop 1)
  let w : positiveTarget a := ⟨v.val, hp⟩
  have hlim : Tendsto (fun z => Q.positiveMap (u z)) l (𝓝 w) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro b
    apply tendsto_subtype_rng.mpr
    obtain ⟨C, hC⟩ := Q.bound 1 zero_lt_one b
    change Tendsto (fun z => Q.q b (pantsVector (scalePants z.1 (x z.2)))) l (𝓝 (v.val b : ℝ))
    have hsc (r : W₀) (y : P₁) : Q.q b (pantsVector (scalePants r y)) =
        r.val * Q.q b (pantsVector y) := (Q.cost b).smul _ r.property.le (pantsVector y)
    simp only [hsc]
    apply tendsto_of_scale_additive_bounds (C := C) hzero (fun z => z.1.property) (ht b)
    filter_upwards [hthick] with z hz
    have h := hC (x z.2) hz
    rw [show H.symm (x z.2) = Y₀ z.2 from H.symm_apply_apply _] at h
    exact h
  obtain ⟨F, hF⟩ := compact_sublevels_of_native_length_image R hg hgenus hA hAlt
  obtain ⟨y, hy⟩ := (Q.positiveMap_isClosedEmbedding F hF).isClosed_range.mem_of_tendsto
    hlim (Eventually.of_forall fun z => mem_range_self (u z))
  exact ⟨y, congrArg (fun z : positiveTarget a => z.val) hy⟩

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
