/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSignedPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
public import LowDimensionalTopology.Geometry.Fuchsian.CyclicClass.PrimitiveBoundaryTransfer
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Actual simple full-period geodesics with the same entire original
trace have the same full BV length. Continuous singular monotone clocks
and either orientation are permitted, without surface compactness. -/
theorem OriginalClosedGeodesic.length_eq_of_simple_trace_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : range q.curve = range r.curve) : q.length = r.length := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcovA, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨B₀, hB₀Γ, hcovB₀, hB₀, htB₀⟩ := r.exists_actual_hyperbolic_cover hp
  let L := hHyperbolicAxis A hA htA
  have hqAxis : range q.curve = M.halfPlaneCover '' L.carrier :=
    q.trace_eq_axis_image_of_covers hp A hAΓ hA htA hcovA
  have hrAxis₀ := r.trace_eq_axis_image_of_covers hp B₀ hB₀Γ hB₀ htB₀ hcovB₀
  obtain ⟨u, _u', hu, _hu', _hne⟩ := L.exists_two_points
  have hur : M.halfPlaneCover u ∈ range r.curve := by
    rw [← htrace, hqAxis]
    exact ⟨u, hu, rfl⟩
  obtain ⟨v, hv, hpvu⟩ := hrAxis₀ ▸ hur
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hpvu
  have hdeckg := (hΓ g).mp hg
  let B := g * B₀ * g⁻¹
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation B₀ g hB₀
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by dsimp only [B]; rwa [hSL_trace_conjugation]
  have hBΓ : B ∈ Γ := Γ.mul_mem (Γ.mul_mem hg hB₀Γ) (Γ.inv_mem hg)
  have hcovB : LiZhongQC.Covers M.halfPlaneCover B r.toLoop := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcovB₀
    refine ⟨fun t => g • γ t, (continuous_const_smul g).comp_continuousOn hγ, ?_, ?_⟩
    · intro t ht
      rw [hdeckg, hproj t ht]
    · change g • γ 1 = B • (g • γ 0)
      rw [hend]
      simp only [B, mul_smul, inv_smul_smul]
  have hrAxis := r.trace_eq_axis_image_of_covers hp B hBΓ hB htB hcovB
  have huB : u ∈ (hHyperbolicAxis B hB htB).carrier := by
    rw [hHyperbolicAxis_conjugation B₀ g hB₀ htB₀, HalfPlaneLine.realGLMap_carrier]
    exact ⟨v, hv, hgv⟩
  obtain ⟨K, O, hO, huO, _hKO, hOK⟩ := r.trace_preimage_isolated_line hr u hur
  have hLK : L = K := halfPlaneLine_eq_of_open_segment K L O hO ⟨u, hu, huO⟩ (by
    intro w hw
    have hwq : M.halfPlaneCover w ∈ range q.curve := hqAxis.symm ▸ ⟨w, hw.1, rfl⟩
    have hwr : M.halfPlaneCover w ∈ range r.curve := htrace ▸ hwq
    have hh : w ∈ O ∩ M.halfPlaneCover ⁻¹' range r.curve := ⟨hw.2, hwr⟩
    rwa [hOK] at hh)
  have hBK : hHyperbolicAxis B hB htB = K :=
    halfPlaneLine_eq_of_open_segment K _ O hO ⟨u, huB, huO⟩ (by
      intro w hw
      have hwr : M.halfPlaneCover w ∈ range r.curve := hrAxis.symm ▸ ⟨w, hw.1, rfl⟩
      have hh : w ∈ O ∩ M.halfPlaneCover ⁻¹' range r.curve := ⟨hw.2, hwr⟩
      rwa [hOK] at hh)
  have hAB : hHyperbolicAxis A hA htA = hHyperbolicAxis B hB htB := hLK.trans hBK.symm
  have hsame : MobiusSameFixedPoints (realSLMobius A) (realSLMobius B) := by
    intro p
    change p ∈ Function.fixedPoints (realSLMobius A).val ↔
      p ∈ Function.fixedPoints (realSLMobius B).val
    rw [← hHyperbolicAxis_idealEndpoints A hA htA, ← hHyperbolicAxis_idealEndpoints B hB htB, hAB]
  have hprimA := q.isPrimitive_of_covers_of_circle_injective hp hq A hAΓ hA htA hcovA
  have hprimB := r.isPrimitive_of_covers_of_circle_injective hp hr B hBΓ hB htB hcovB
  have hAH := (realSLMobius_hyperbolic_iff A hA).mpr htA
  have hor := hprimA.eq_or_inv_of_same_fixedPoints hprimB hAH hsame
  have hqlen := q.length_eq_translationLength_of_covers hp A hAΓ htA hcovA
  have hrlen := r.length_eq_translationLength_of_covers hp B hBΓ htB hcovB
  rw [hqlen, hrlen]
  rcases hor with he | he
  · rw [hSLIsometry_eq_of_realSLMobius_eq A B he]
  · have he' : realSLMobius A = realSLMobius B⁻¹ := by rw [map_inv]; exact he
    rw [hSLIsometry_eq_of_realSLMobius_eq A B⁻¹ he', hSL_translationLength_inverse]

end LowDimensionalTopology.Geometry.Surfaces
