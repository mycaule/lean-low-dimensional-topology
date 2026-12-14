/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderConnected
public import LowDimensionalTopology.Geometry.Teichmuller.ProjectiveRemainderScaling
public import LowDimensionalTopology.Geometry.Surfaces.MarkedFillingLengthCompactness

/-! Limits at infinity in the original Fricke image require a vanishing common factor. -/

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

/-- Simultaneous approximation of any representative by a single nontrivial
filter of rescaled marked spectra. The common factor necessarily tends to zero. -/
theorem exists_fricke_remainder_scaled_limit (a₀ : A₀) (v : V₀)
    (hv : π₀ v ∈ C₀ a₀ \ range (I₀ a₀)) :
    ∃ l : Filter (W₀ × nativeFrickeImage hA), l.NeBot ∧
      Tendsto (fun z => z.1.val) l (𝓝 (0 : ℝ)) ∧
      ∀ a : A₀, Tendsto (fun z => z.1.val * (L₀ z.2 a : ℝ)) l (𝓝 (v.val a : ℝ)) := by
  let := nativeFrickeTopology hA
  let f := fun y => nonzeroMarkedLengthSpectrum R hg hgenus a₀ ((nativeFrickeHomeomorph hA hAlt).symm y)
  let k := fun z : W₀ × nativeFrickeImage hA => scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2)
  have hmem : v ∈ closure (range k) := (mem_closure_scaled_range_iff f v).mpr hv.1
  let l := comap k (𝓝 v)
  have hn : l.NeBot := by
    apply comap_neBot_iff.mpr
    intro U hU
    obtain ⟨_, hy, z, rfl⟩ := mem_closure_iff_nhds.mp hmem _ hU
    exact ⟨z, hy⟩
  have hlim : Tendsto k l (𝓝 v) := tendsto_comap
  have hGeom' := closedCurveIntersectionGeometry R hg hgenus
  obtain ⟨F, hfill⟩ := exists_finite_intersection_filling_system R hg hgenus hGeom'
  refine ⟨l, hn, tendsto_zero_scale_of_compact_mass f F
    (isCompact_fricke_filling_length_sublevel R hg hgenus hA hAlt hGeom' F hfill)
    (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀).continuous
    hv.2 hlim, ?_⟩
  intro a
  exact tendsto_subtype_rng.mp (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hlim) a)

/-- Every coordinate with nonzero limiting weight tends to infinity before
rescaling. This is simultaneous for a finite list of such coordinates. -/
theorem tendsto_atTop_of_rescaled_positive {J : Type*} {l : Filter J} {w u : J → ℝ}
    {c : ℝ} (hc : 0 < c) (hw : ∀ i, 0 < w i) (hzero : Tendsto w l (𝓝 0))
    (hu : Tendsto (fun i => w i * u i) l (𝓝 c)) :
    Tendsto u l atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  have hz : Tendsto (fun i => w i * b) l (𝓝 0) := by
    simpa only [zero_mul] using hzero.mul_const b
  filter_upwards [hz.eventually_lt hu hc] with i hi
  exact (le_of_mul_le_mul_left hi.le (hw i))

end LowDimensionalTopology.Geometry.Teichmuller
