/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostRange

/-! The normalized limits along length and twist rays exhaust precisely the positive part of the marked remainder. -/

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

namespace PantsSublinearEstimate

variable {a : J → EssentialSimpleFreeClass X}
    {H : ↥(nativeNonnegativeLengthImage R hg hgenus hA hAlt) ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))}
    (Q : PantsSublinearEstimate _ a H)

/-- The asymptotic value at positive cuff lengths is an actual added ray.
An interior limit is impossible since every cuff goes to infinity. -/
theorem spectrum_mem_remainder [Nonempty J] (a₀ : A₀)
    (x : P₁) (f : V₀) (hf : f.val = Q.spectrum (pantsVector x)) : π₀ f ∈ K₀ a₀ := by
  let := nativeFrickeTopology hA
  let y := fun r : W₀ => (Y₀).symm (H.symm (scalePants r x))
  let g := fun r : W₀ => nonzeroMarkedLengthSpectrum R hg hgenus a₀
    ((nativeFrickeHomeomorph hA hAlt).symm (y r))
  let c := fun r : W₀ => (⟨r.val⁻¹, inv_pos.mpr r.property⟩ : W₀)
  let v := fun r : W₀ => scaleNonzeroNonnegativeSpectrumPositive (c r) (g r)
  have he (r : W₀) : Y₀ (y r) = H.symm (scalePants r x) := (Y₀).apply_symm_apply _
  have hv : Tendsto v atTop (𝓝 f) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro b
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun r => r.val⁻¹ * ((Y₀ (y r)).val b : ℝ)) atTop (𝓝 (f.val b : ℝ))
    simp only [he, hf, ← div_eq_inv_mul]
    exact Q.tendsto_scaled_length x b
  have hI : Tendsto (fun r => I₀ a₀ (y r)) atTop (𝓝 (π₀ f)) := by
    refine (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.continuousAt.tendsto.comp
      hv).congr' (Eventually.of_forall fun r => ?_)
    exact projectivize_nonzeroNonnegativeSpectrumScaleHomeomorph (c r) (g r)
  refine ⟨mem_closure_of_tendsto hI (Eventually.of_forall fun r => mem_range_self _), ?_⟩
  rintro ⟨z, hz⟩
  rw [← hz] at hI
  have hy : Tendsto y atTop (𝓝 z) :=
    (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀).tendsto_nhds_iff.mpr hI
  let j := Classical.arbitrary J
  let w (t : nativeFrickeImage hA) : ℝ := ((H (Y₀ t)).1 j).val
  have hw : Continuous w := by unfold w; fun_prop
  have hu := ((hw.tendsto _).comp hy).eventually (eventually_lt_nhds
    (show w z < w z + 1 by linarith))
  let r₀ : W₀ := ⟨max 1 ((w z + 1) / (x.1 j).val), lt_max_of_lt_left zero_lt_one⟩
  obtain ⟨r, hr, hr₀⟩ := (hu.and (eventually_ge_atTop r₀)).exists
  change ((H (Y₀ (y r))).1 j).val < _ at hr
  rw [he, H.apply_symm_apply] at hr
  exact hr.not_ge ((div_le_iff₀ (x.1 j).property).mp ((le_max_right _ _).trans hr₀))

theorem spectrum_ne_zero [Nonempty J] (x : P₁) : Q.spectrum (pantsVector x) ≠ 0 := by
  intro he
  let j := Classical.arbitrary J
  have h := Q.spectrum_cuff x j
  rw [he] at h
  exact (x.1 j).property.ne' h.symm

theorem range_eq_positive_remainder [Nonempty J] (a₀ : A₀) :
    range (fun x : P₁ => Q.spectrum (pantsVector x)) =
      {u : N₀ | (∃ f : V₀, f.val = u ∧ π₀ f ∈ K₀ a₀) ∧ ∀ j, 0 < (u (a j) : ℝ)} := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    let f := (⟨_, Q.spectrum_ne_zero R hg hgenus hA hAlt x⟩ : V₀)
    exact ⟨⟨f, rfl, Q.spectrum_mem_remainder R hg hgenus hA hAlt a₀ x f rfl⟩,
      fun j => by rw [Q.spectrum_cuff]; exact (x.1 j).property⟩
  · rintro ⟨⟨f, rfl, hf⟩, hp⟩
    exact Q.scaled_limit_mem_range R hg hgenus hA hAlt a₀ f hf hp

end PantsSublinearEstimate

end LowDimensionalTopology.Geometry.Teichmuller
