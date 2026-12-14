/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderScaling
public import LowDimensionalTopology.Unproved.Teichmuller.NativePantsIntersectionChart

/-! The additive estimate in a positive pants chart determines the limit of an escaping ray. -/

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

/-- Bounded additive errors disappear after a common vanishing rescaling. -/
theorem tendsto_of_scale_additive_bounds {J : Type*} {l : Filter J} {r u v : J → ℝ}
    {x C : ℝ} (hr : Tendsto r l (𝓝 0)) (hp : ∀ t, 0 < r t)
    (hu : Tendsto (fun t => r t * u t) l (𝓝 x))
    (h : ∀ᶠ t in l, v t ≤ u t ∧ u t ≤ v t + C) :
    Tendsto (fun t => r t * v t) l (𝓝 x) := by
  have hl : Tendsto (fun t => r t * u t - r t * C) l (𝓝 x) := by
    simpa only [zero_mul, sub_zero] using hu.sub (hr.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h] with t ht
    rw [sub_le_iff_le_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left ht.2 (hp t).le
  · filter_upwards [h] with t ht
    exact mul_le_mul_of_nonneg_left ht.1 (hp t).le

set_option backward.isDefEq.respectTransparency false in
/-- Conditional on the original chart, positivity of the limiting pants
coordinates forces the full spectrum, including all zero coordinates,
to be an actual projective intersection limit. -/
theorem fricke_remainder_mem_of_positive_pants (a₀ : A₀) (H : Chart)
    (L : J₀ → EssentialSimpleCircle X)
    (hinj : Function.Injective (fun j => range (L j).val))
    (hsys : IsGeodesicDecomposingSystem (R := R) (R.hyperbolicOfGenusGeTwo hg hgenus).model
      (range (fun j => range (L j).val)))
    (v : V₀) (hv : π₀ v ∈ C₀ a₀ \ range (I₀ a₀))
    (hp : ∀ j, 0 < (v.val (L j).freeClass : ℝ)) :
    π₀ v ∈ B₀ := by
  obtain ⟨l, hn, hzero, ht⟩ :=
    exists_fricke_remainder_scaled_limit R hg hgenus hA hAlt a₀ v hv
  obtain ⟨q, _, hbound⟩ := H L hinj hsys
  let d : Set (N₀) := range fun t => positiveSpectrumToNonnegative (L₀ t)
  let x : nativeFrickeImage hA → d := fun t => ⟨_, mem_range_self t⟩
  let f : nativeFrickeImage hA → (V₀) := fun t => ⟨(q (x t)).val, (q (x t)).property.1.2⟩
  have hf (t) : π₀ (f t) ∈ B₀ :=
    (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
      R hg hgenus hGeom (f t)).mpr (q (x t)).property.1.1
  have hlarge : ∀ᶠ z in l, ∀ j, 1 < (L₀ z.2 (L j).freeClass : ℝ) := by
    apply eventually_all.mpr
    intro j
    exact (tendsto_atTop_of_rescaled_positive (hp j) (fun z => z.1.property)
      hzero (ht (L j).freeClass)).eventually (eventually_gt_atTop 1)
  have hlim : Tendsto (fun z => scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2))
      l (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_subtype_rng.mpr
    obtain ⟨C, hc⟩ := hbound 1 zero_lt_one a
    change Tendsto (fun z => z.1.val * ((f z.2).val a : ℝ)) l (𝓝 (v.val a : ℝ))
    exact tendsto_of_scale_additive_bounds (C := C)
      hzero (fun z => z.1.property) (ht a) (hlarge.mono fun z hz => hc (x z.2) hz)
  apply (isClosed_closure (s := range (projectiveIntersectionSpectrum R hg hgenus hGeom))).mem_of_tendsto
    (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.continuousAt.tendsto.comp hlim)
  refine Eventually.of_forall fun z => ?_
  change π₀ (scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2)) ∈ B₀
  rw [show π₀ (scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2)) = π₀ (f z.2) from
    projectivize_nonzeroNonnegativeSpectrumScaleHomeomorph z.1 (f z.2)]
  exact hf z.2

end LowDimensionalTopology.Geometry.Teichmuller
