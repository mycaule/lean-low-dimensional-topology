module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingBundle

/-! The original public developing API, now supplied by the shared proof on
the actual original double. Full mathematical contracts are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
theorem OriginalGeodesicBoundaryInput.doubleChartIndex_cover (x : BoundaryDouble S (U : Set S)ᶜ) :
    ∃ i : input.DoubleChartIndex, x ∈ (input.doubleChartOfIndex i).source :=
  input.developingAtlasData.halfChart_cover x

def OriginalGeodesicBoundaryInput.developingFrameChange
    (i j : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ) : NielsenDevelopingFrame :=
  input.developingAtlasData.developingFrameChange i j x

theorem OriginalGeodesicBoundaryInput.developingFrameChange_self
    (i : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChartOfIndex i).source) : input.developingFrameChange i i x = 1 :=
  input.developingAtlasData.developingFrameChange_self i x hx

theorem OriginalGeodesicBoundaryInput.developingFrameChange_cocycle
    (i j k : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hxi : x ∈ (input.doubleChartOfIndex i).source)
    (hxj : x ∈ (input.doubleChartOfIndex j).source)
    (hxk : x ∈ (input.doubleChartOfIndex k).source) :
    input.developingFrameChange j k x * input.developingFrameChange i j x =
      input.developingFrameChange i k x :=
  input.developingAtlasData.developingFrameChange_cocycle i j k x hxi hxj hxk

theorem OriginalGeodesicBoundaryInput.developingFrameChange_apply
    (i j : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hxi : x ∈ (input.doubleChartOfIndex i).source)
    (hxj : x ∈ (input.doubleChartOfIndex j).source) :
    developingFrameHomeomorph (input.developingFrameChange i j x) (input.doubleChartOfIndex i x) =
      input.doubleChartOfIndex j x :=
  input.developingAtlasData.developingFrameChange_apply i j x hxi hxj

theorem OriginalGeodesicBoundaryInput.developingFrameChange_continuousOn
    (i j : input.DoubleChartIndex) :
    ContinuousOn (input.developingFrameChange i j) (input.doubleChartOverlap i j) :=
  input.developingAtlasData.developingFrameChange_continuousOn i j

def OriginalGeodesicBoundaryInput.developingFrameBundleCore :
    FiberBundleCore input.DoubleChartIndex (BoundaryDouble S (U : Set S)ᶜ) NielsenDevelopingFrame :=
  input.developingAtlasData.developingFrameBundleCore

def OriginalGeodesicBoundaryInput.DevelopingSpace : Type :=
  input.developingAtlasData.DevelopingSpace

instance OriginalGeodesicBoundaryInput.developingSpaceTopology : TopologicalSpace input.DevelopingSpace :=
  inferInstanceAs (TopologicalSpace input.developingFrameBundleCore.TotalSpace)

def OriginalGeodesicBoundaryInput.developingProjection :
    input.DevelopingSpace → BoundaryDouble S (U : Set S)ᶜ :=
  input.developingAtlasData.developingProjection

theorem OriginalGeodesicBoundaryInput.developingProjection_isCoveringMap :
    IsCoveringMap input.developingProjection :=
  input.developingAtlasData.developingProjection_isCoveringMap

theorem OriginalGeodesicBoundaryInput.developingProjection_surjective :
    Function.Surjective input.developingProjection :=
  input.developingAtlasData.developingProjection_surjective

def OriginalGeodesicBoundaryInput.developingEvaluation (z : input.DevelopingSpace) : ℍ :=
  input.developingAtlasData.developingEvaluation z

theorem OriginalGeodesicBoundaryInput.developingEvaluation_localTriv
    (i : input.DoubleChartIndex) (z : input.DevelopingSpace)
    (hz : z.proj ∈ (input.doubleChartOfIndex i).source) :
    input.developingEvaluation z =
      (developingFrameHomeomorph ((input.developingFrameBundleCore.localTriv i z).2)).symm
        (input.doubleChartOfIndex i z.proj) :=
  input.developingAtlasData.developingEvaluation_localTriv i z hz

theorem developingFrameEvaluation_continuous :
    Continuous (fun p : NielsenDevelopingFrame × ℍ => (developingFrameHomeomorph p.1).symm p.2) :=
  completeFrameEvaluation_continuous

theorem OriginalGeodesicBoundaryInput.developingEvaluation_continuous :
    Continuous input.developingEvaluation :=
  input.developingAtlasData.developingEvaluation_continuous

theorem OriginalGeodesicBoundaryInput.developingEvaluation_local_formula
    (z : input.DevelopingSpace) :
    ∃ (i : input.DoubleChartIndex) (k : NielsenDevelopingFrame),
      z.proj ∈ (input.doubleChartOfIndex i).source ∧
      ∀ᶠ w in 𝓝 z, input.developingEvaluation w =
        (developingFrameHomeomorph k).symm (input.doubleChartOfIndex i w.proj) :=
  input.developingAtlasData.developingEvaluation_local_formula z

theorem OriginalGeodesicBoundaryInput.developingEvaluation_isLocalHomeomorph :
    IsLocalHomeomorph input.developingEvaluation :=
  input.developingAtlasData.developingEvaluation_isLocalHomeomorph

theorem OriginalGeodesicBoundaryInput.developingEvaluation_locally_isometric
    (z : input.DevelopingSpace) :
    letI := input.doubleMetric
    ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (input.developingEvaluation u) (input.developingEvaluation v) =
        dist (input.developingProjection u) (input.developingProjection v) :=
  input.developingAtlasData.developingEvaluation_locally_isometric z

def OriginalGeodesicBoundaryInput.developingAtlas : RiemannAtlas input.DevelopingSpace :=
  input.developingAtlasData.developingAtlas

theorem OriginalGeodesicBoundaryInput.developingProjection_analytic :
    RiemannAnalyticMap input.developingAtlas input.doubleAtlas input.developingProjection :=
  input.developingAtlasData.developingProjection_analytic

theorem OriginalGeodesicBoundaryInput.developingEvaluation_analytic :
    RiemannAnalyticMap input.developingAtlas (RiemannAtlas.ofManifold ℍ)
      input.developingEvaluation :=
  input.developingAtlasData.developingEvaluation_analytic
end LowDimensionalTopology.Geometry.Surfaces
