/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeLengthSlope
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthProjectiveLimit
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeRemainderConnected
public import LowDimensionalTopology.Geometry.Surfaces.OriginalThurstonBoundaryCompactness

/-! The full projective intersection closure lies in the actual Fricke remainder. -/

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

open AngularTwist Hyperbolic LowDimensionalTopology.Geometry.Fuchsian
open scoped UpperHalfPlane MatrixGroups

/-- On a closed surface, every simple intersection profile is the simultaneous
rescaled limit of marked spectra along a single twist family. -/
theorem exists_marked_twist_intersection_limit (a : A₀) :
    ∃ T : ℝ → TeichmullerSpace.{0, 0} R, ∀ b : A₀, Tendsto
      (fun t : ℝ => (markedLengthSpectrum R hg hgenus (T t) b : ℝ) / t)
      atTop (𝓝 (ι a b : ℝ)) := by
  let := R.t2Space
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  let M := (R.hyperbolicOfGenusGeTwo hg hgenus).model
  obtain ⟨q, c, hq, hc, rfl⟩ := choose_simple_representative R hg hgenus M a
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hne, ht⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hne).mpr ht)
  obtain ⟨T, F, hF, h⟩ := exists_marked_twist_coordinates R hg hgenus q hq hp A Q s hs
    hAΓ hcov hQA hGeom c hc
  refine ⟨T, fun b => ?_⟩
  rcases h b with ⟨hn, L, hl⟩ | ⟨hn, β, d, D, hD⟩
  · simp only [hn, Nat.cast_zero, hl]
    exact tendsto_id.const_div_atTop L
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  exact D.tendsto_actual_length_div hn hpQ s hs
    (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA)
    (hK.isClosed.isOpen_compl.preimage hpQ.1.continuous)
    (q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA) F hF
    (fun t => (markedLengthSpectrum R hg hgenus (T t) b : ℝ)) hD

/-- Every point of the projective intersection closure occurs in the
compactification, and no such point is an interior length ray. -/
theorem originalThurstonBoundary_subset_fricke_remainder (a₀ : A₀) :
    B₀ ⊆ C₀ a₀ \ range (I₀ a₀) := by
  have hsub := originalThurstonBoundary_subset_of_length_limits R hg hgenus hA hAlt hGeom a₀
    (exists_marked_twist_intersection_limit R hg hgenus hGeom)
  have hd := frickeProjectiveMarkedLengthSpectrum_disjoint_originalThurstonBoundary
    R hg hgenus hA hAlt hGeom a₀
  exact fun _ h => ⟨hsub h, fun h' => disjoint_left.mp hd h' h⟩

theorem isConnected_fricke_remainder (a₀ : A₀) :
    IsConnected (C₀ a₀ \ range (I₀ a₀)) := by
  have hi := originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt
    (closedCurveIntersectionGeometry R hg hgenus) a₀
  exact ⟨⟨_, hi (subset_closure (mem_range_self a₀))⟩,
    isPreconnected_fricke_remainder R hg hgenus hA hAlt a₀⟩

end LowDimensionalTopology.Geometry.Teichmuller
