/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RealSLAlongCurveContinuation
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHyperbolicAtlasCoverGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTraceIsometricImage

/-! Actual local hyperbolic chart squares produce one whole native cuff
square and its original full-length geodesic, with no target geodesic or
global isometry given as input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
local notation "Deck" => SL(2, ℝ)

universe u v
variable {Y : Type u} [TopologicalSpace Y] {S : RiemannSurface Y}
variable (N : HyperbolicSurfaceModel S) {ι : Type v}
variable (T : ι → OpenPartialHomeomorph Y ℍ)

/-- Local raw-chart formulas on one injective real curve determine one
whole native covering square, retaining the literal source curve clock. -/
theorem exists_native_realSL_curve_square_of_chart_germs
    (hSL : ∀ i z, N.halfPlaneCover z ∈ (T i).source →
      ∃ A : Deck, (fun w => T i (N.halfPlaneCover w)) =ᶠ[𝓝 z] fun w => A • w)
    (γ : ℝ → ℍ) (hγ : Function.Injective γ) (α : C(ℝ, Y))
    (hraw : ∀ t, ∃ (i : ι) (B : Deck), α t ∈ (T i).source ∧
      (fun s => T i (α s)) =ᶠ[𝓝 t] fun s => B • γ s) :
    ∃ A : Deck, ∀ t, N.halfPlaneCover (A • γ t) = α t := by
  obtain ⟨z, hz⟩ := N.halfPlaneCover_surjective (α 0)
  obtain ⟨f, ⟨_hf₀, hpf⟩, _hfu⟩ :=
    N.halfPlaneCover_covering.existsUnique_continuousMap_lifts α 0 z hz
  have hproj (t : ℝ) : N.halfPlaneCover (f t) = α t := congrFun hpf t
  have hlocal (t : ℝ) : ∃ A : Deck, (fun s => A • γ s) =ᶠ[𝓝 t] (f : ℝ → ℍ) := by
    obtain ⟨i, B, hti, hB⟩ := hraw t
    obtain ⟨C, hC⟩ := hSL i (f t) (by rwa [hproj])
    refine ⟨C⁻¹ * B, ?_⟩
    filter_upwards [hB, f.continuous.continuousAt.eventually hC] with s hs hCs
    have he : C • f s = B • γ s := by
      have he' : C • f s = T i (α s) := by simpa only [hproj] using hCs.symm
      exact he'.trans hs
    rw [mul_smul, ← he, inv_smul_smul]
  obtain ⟨A, hA⟩ := exists_realSL_along_curve_eq_of_germs γ f hγ hlocal
  exact ⟨A, fun t => (congrArg N.halfPlaneCover (hA t)).trans (hproj t)⟩

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}

/-- The SAME actual cuff trace map, on its complete covering axis. -/
def originalCuffLiftTraceMap (q : OriginalClosedGeodesic M)
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (F : C(range q.curve, Y)) : C(L.carrier, Y) :=
  F.comp ⟨fun z => ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, z.property, rfl⟩⟩,
    (M.halfPlaneCover_covering.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Raw hyperbolic chart squares along the entire actual cuff construct
its original target geodesic, retaining all source BV prefixes and full
length. Neither a target geodesic nor a whole native lift square is assumed. -/
theorem OriginalClosedGeodesic.exists_simple_image_of_local_chart_realSL
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (F : C(range q.curve, Y)) (hF : Function.Injective F)
    {ι : Type*} (T : ι → OpenPartialHomeomorph Y ℍ)
    (hSL : ∀ i z, N.halfPlaneCover z ∈ (T i).source →
      ∃ A : SL(2, ℝ), (fun w => T i (N.halfPlaneCover w)) =ᶠ[𝓝 z] fun w => A • w)
    (hraw : ∀ z : L.carrier, ∃ (i : ι) (B : SL(2, ℝ)),
      originalCuffLiftTraceMap q L haxis F z ∈ (T i).source ∧
      (fun w : L.carrier => T i (originalCuffLiftTraceMap q L haxis F w)) =ᶠ[𝓝 z]
        fun w => B • w.val) :
    ∃ u : OriginalClosedGeodesic N,
      (∀ t : ℝ, u.curve t = originalCuffTraceCurve q F t) ∧
      Function.Injective (u.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      range u.curve = range F ∧
      (∀ r : I, N.rectifiableCurveLength (originalCuffPrefixPiece u r) =
        M.rectifiableCurveLength (originalCuffPrefixPiece q r)) ∧ u.length = q.length := by
  obtain ⟨γ, _κ, hγ, hγrange, _hκc, _hκm, _hproj, _hκperiod⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L haxis
  let γL : C(ℝ, L.carrier) := ⟨fun t => ⟨γ t, hγrange ▸ mem_range_self t⟩,
    hγ.1.continuous.subtype_mk _⟩
  let α := (originalCuffLiftTraceMap q L haxis F).comp γL
  have hraw' (t : ℝ) : ∃ (i : ι) (B : SL(2, ℝ)), α t ∈ (T i).source ∧
      (fun s => T i (α s)) =ᶠ[𝓝 t] fun s => B • γ s := by
    obtain ⟨i, B, hi, hB⟩ := hraw (γL t)
    exact ⟨i, B, hi, γL.continuous.continuousAt.eventually hB⟩
  obtain ⟨A, hA⟩ := exists_native_realSL_curve_square_of_chart_germs N T hSL
    γ hγ.1.injective α hraw'
  apply q.exists_simple_image_of_trace_covering_realSL hq L haxis A F hF
  intro z hz
  obtain ⟨t, ht⟩ := hγrange.symm ▸ hz
  subst z
  exact hA t

/-- On an actual closed Riemann surface, analytic raw charts with real
Mobius overlaps supply the native-cover germ comparison internally.
Their actual cuff squares therefore produce the full-length target cuff. -/
theorem OriginalClosedGeodesic.exists_simple_image_of_closed_hyperbolic_atlas
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (F : C(range q.curve, Y)) (hF : Function.Injective F)
    (S₀ : ClosedRiemannSurface Y) (N₀ : HyperbolicSurfaceModel S₀.toRiemannSurface)
    {ι : Type*} (T : ι → OpenPartialHomeomorph Y ℍ)
    (hcover : ∀ y, ∃ i, y ∈ (T i).source)
    (ha : ∀ i (e : OriginalComplexChart S₀.toRiemannSurface),
      AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source)
    (hSL : ∀ i j y, y ∈ (T i).source → y ∈ (T j).source →
      ∃ A : SL(2, ℝ), (T j : Y → ℍ) =ᶠ[𝓝 y] fun w => A • T i w)
    (hraw : ∀ z : L.carrier, ∃ (i : ι) (B : SL(2, ℝ)),
      originalCuffLiftTraceMap q L haxis F z ∈ (T i).source ∧
      (fun w : L.carrier => T i (originalCuffLiftTraceMap q L haxis F w)) =ᶠ[𝓝 z]
        fun w => B • w.val) :
    ∃ u : OriginalClosedGeodesic N₀,
      (∀ t : ℝ, u.curve t = originalCuffTraceCurve q F t) ∧
      Function.Injective (u.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      range u.curve = range F ∧
      (∀ r : I, N₀.rectifiableCurveLength (originalCuffPrefixPiece u r) =
        M.rectifiableCurveLength (originalCuffPrefixPiece q r)) ∧ u.length = q.length :=
  q.exists_simple_image_of_local_chart_realSL hq L haxis F hF T
    (LocalPoincareAtlas.native_halfPlane_cover_realSL_germ S₀ T hcover ha hSL N₀) hraw

end LowDimensionalTopology.Geometry.Surfaces
