/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularAmbientCopyFrame
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-! Realize a given oriented actual full period on the same intrinsic cuff.
The supplied intrinsic cuff may have the opposite orientation. Its complete
trace, full BV length and component/copy label remain explicitly identified. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- Taking the actual inverse preserves a primitive hyperbolic period. -/
theorem primitive_hyperbolic_inverse
    {H : Subgroup complexMobiusGroup} {f : complexMobiusGroup}
    (hf : IsPrimitive H f) (hInv : MobiusHyperbolic f⁻¹) : IsPrimitive H f⁻¹ := by
  apply (primitive_iff_of_hyperbolic hInv).mpr
  refine ⟨H.inv_mem hf.mem, ?_⟩
  intro z hz
  have hfix : f.val z = z := by simpa only [inv_inv] using mobius_inv_fixed hz
  simpa only [Subgroup.zpowers_inv] using hf.generates z hfix

set_option backward.isDefEq.respectTransparency false in
/-- A given full intrinsic period, in either orientation of the original
cuff, produces an actual simple geodesic with that oriented full period
and the exact same trace and full BV length. -/
theorem originalCuff_exists_oriented_period_realization
    {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (B : Deck) (hBΓ : B ∈ Γ) (hB : realSLMobius B ≠ 1)
    (hcov : LiZhongQC.Covers M.halfPlaneCover B q.toLoop ∨
      LiZhongQC.Covers M.halfPlaneCover B ⟨q.toLoop.1, q.toLoop.2.symm⟩) :
    ∃ r : OriginalClosedGeodesic M,
      LiZhongQC.Covers M.halfPlaneCover B r.toLoop ∧
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      range r.curve = range q.curve ∧ r.length = q.length := by
  let := R.toRiemannAtlas.toChartedSpace
  have hBI : realSLMobius B⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hB
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    rcases hcov with h | h
    · exact q.trace_sq_gt_four_of_actual_covers hp B hBΓ hB h
    · have hi : LiZhongQC.Covers M.halfPlaneCover B⁻¹ q.toLoop := by
        simpa only [Path.symm_symm] using covers_reverse h
      have ht := q.trace_sq_gt_four_of_actual_covers hp B⁻¹ (Γ.inv_mem hBΓ) hBI hi
      rwa [hSL_trace_inverse] at ht
  have hhyper := (realSLMobius_hyperbolic_iff B hB).mpr htB
  have hsame : MobiusSameFixedPoints (realSLMobius B⁻¹) (realSLMobius B) := by
    rw [map_inv]
    intro z
    constructor
    · intro hz
      simpa only [inv_inv] using mobius_inv_fixed hz
    · exact mobius_inv_fixed
  have hsimple : IsSimple (Γ.map realSLMobius) (realSLMobius B) := by
    rcases hcov with h | h
    · exact q.isSimple_of_covers_of_circle_injective hp hq B hBΓ hB htB h
    · have hi : LiZhongQC.Covers M.halfPlaneCover B⁻¹ q.toLoop := by
        simpa only [Path.symm_symm] using covers_reverse h
      have htI : 4 < (Matrix.trace (B⁻¹).val) ^ 2 := by rwa [hSL_trace_inverse]
      have hh := q.isSimple_of_covers_of_circle_injective hp hq B⁻¹ (Γ.inv_mem hBΓ) hBI htI hi
      exact hh.of_same_fixedPoints (Subgroup.mem_map.mpr ⟨B, hBΓ, rfl⟩) hhyper hsame
  have hprim : IsPrimitive (Γ.map realSLMobius) (realSLMobius B) := by
    rcases hcov with h | h
    · exact q.isPrimitive_of_covers_of_circle_injective hp hq B hBΓ hB htB h
    · have hi : LiZhongQC.Covers M.halfPlaneCover B⁻¹ q.toLoop := by
        simpa only [Path.symm_symm] using covers_reverse h
      have htI : 4 < (Matrix.trace (B⁻¹).val) ^ 2 := by rwa [hSL_trace_inverse]
      have hh := q.isPrimitive_of_covers_of_circle_injective hp hq B⁻¹ (Γ.inv_mem hBΓ) hBI htI hi
      have hInv : MobiusHyperbolic (realSLMobius B⁻¹)⁻¹ := by simpa only [map_inv, inv_inv] using hhyper
      simpa only [map_inv, inv_inv] using primitive_hyperbolic_inverse hh hInv
  obtain ⟨r, hrcov, hr⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hp B hBΓ hB htB hsimple hprim
  have hqtrace := original_axis_image_of_oriented_or_reversed_cover M q B
    (LiZhongQC.s30a_p_smul hp hBΓ) hB htB hcov
  have hrtrace := r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hrcov
  have htrace : range r.curve = range q.curve := hrtrace.trans hqtrace.symm
  exact ⟨r, hrcov, hr, htrace, r.length_eq_of_simple_trace_eq q hr hq htrace⟩

set_option backward.isDefEq.respectTransparency false in
/-- A same-trace intrinsic cuff reorientation retains the actual model,
seed, projection, kernel, copy labels, and all three whole boundary sets. -/
def replaceIntrinsicCuffBySameTrace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    (r : OriginalClosedGeodesic D.model)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → D.Extension))
    (htrace : range r.curve = range (D.cuff i).curve) : OriginalFNIntrinsicPants M C global := by
  classical
  let q : Fin 3 → OriginalClosedGeodesic D.model := fun j => if j = i then r else D.cuff j
  have hqtrace (j : Fin 3) : range (q j).curve = range (D.cuff j).curve := by
    by_cases hj : j = i
    · simpa [q, hj] using htrace
    · simp [q, hj]
  refine { D with
    cuff := q
    simple := ?_
    distinct := ?_
    frontier_census := ?_
    cuffMap := fun j => (Homeomorph.setCongr (hqtrace j)).trans (D.cuffMap j)
    cuffMap_val := ?_ }
  · intro j
    by_cases hj : j = i
    · have he : q j = r := by dsimp only [q]; rw [ite_eq_left hj]
      change Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → D.Extension)
      rw [he]
      exact hr
    · have he : q j = D.cuff j := by dsimp only [q]; rw [ite_eq_right hj]
      change Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → D.Extension)
      rw [he]
      exact D.simple j
  · intro j k h
    apply D.distinct
    exact (hqtrace j).symm.trans (h.trans (hqtrace k))
  · exact (congrArg range (funext hqtrace)).trans D.frontier_census
  · intro j x
    exact D.cuffMap_val j ((Homeomorph.setCongr (hqtrace j)) x)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
