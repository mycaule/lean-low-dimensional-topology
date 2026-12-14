/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedIntersectionClosureProof
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeProjectiveOpenBall

/-! Convergence in the full projective topology from simultaneous rescaling of the lengths. -/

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

/-- One common length parameter suffices for convergence in the actual quotient
of the whole nonnegative cone, including the coordinates that go to zero. -/
theorem tendsto_projectiveMarkedLengthSpectrum_of_div
    (a₀ a : A₀) (T : ℝ → TeichmullerSpace.{0, 0} R)
    (h : ∀ b : A₀, Tendsto
      (fun t : ℝ => (markedLengthSpectrum R hg hgenus (T t) b : ℝ) / t)
      atTop (𝓝 (ι a b : ℝ))) :
    Tendsto (fun t => projectiveMarkedLengthSpectrum R hg hgenus a₀ (T t)) atTop
      (𝓝 (projectiveIntersectionSpectrum R hg hgenus hGeom a)) := by
  let f := fun t => nonzeroMarkedLengthSpectrum R hg hgenus a₀ (T t)
  let c : ℝ → Ioi (0 : ℝ) := fun t => ⟨(max t 1)⁻¹, inv_pos.mpr (lt_max_of_lt_right zero_lt_one)⟩
  let u := fun t => scaleNonzeroNonnegativeSpectrumPositive (c t) (f t)
  have hu : Tendsto u atTop (𝓝 (intersectionSpectrum R hg hgenus hGeom a)) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr ?_)
    intro b
    apply tendsto_subtype_rng.mpr
    refine (h b).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    change _ / t = (max t 1)⁻¹ * (markedLengthSpectrum R hg hgenus (T t) b : ℝ)
    rw [max_eq_left ht, div_eq_inv_mul]
  refine (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.continuousAt.tendsto.comp
    hu).congr' (Eventually.of_forall fun t => ?_)
  exact (projectivizeNonnegativeSpectrum_eq_iff (u t) (f t)).mpr
    ⟨(c t).val, (c t).property, fun _ => rfl⟩

/-- Only the individual simple rays require approximating families. Closedness
takes care of all projective intersection limits, without choosing sequences. -/
theorem originalThurstonBoundary_subset_of_length_limits
    (a₀ : A₀)
    (h : ∀ a : A₀, ∃ T : ℝ → TeichmullerSpace.{0, 0} R, ∀ b : A₀, Tendsto
      (fun t : ℝ => (markedLengthSpectrum R hg hgenus (T t) b : ℝ) / t)
      atTop (𝓝 (ι a b : ℝ))) :
    originalThurstonBoundary R hg hgenus hGeom ⊆
      frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt a₀ := by
  rw [frickeMarkedLengthSpectrumProjectiveClosure_eq]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨a, rfl⟩
  obtain ⟨T, hT⟩ := h a
  apply mem_closure_of_tendsto
    (tendsto_projectiveMarkedLengthSpectrum_of_div R hg hgenus hGeom a₀ a T hT)
  exact Eventually.of_forall fun t => mem_range_self (T t)

end LowDimensionalTopology.Geometry.Teichmuller
