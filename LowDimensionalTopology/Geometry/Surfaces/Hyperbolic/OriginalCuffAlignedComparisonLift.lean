/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftAxis
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport

/-! A genuine whole covering comparison can be aligned to two specified
complete cuff lifts by an actual target deck transformation. The same
surface map is retained, without requiring its cuff parameter orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1000000 in
/-- Align the actual positive SL lift of a whole comparison with the two
specified imaginary-axis cuff lifts. The original whole covering square
and map are unchanged; no along-axis orientation is assumed. -/
theorem exists_axis_aligned_realSL_of_cuff_comparison
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (F : X ≃ₜ Y) (A Q P : Deck)
    (hA : ∀ z, N.halfPlaneCover (A • z) = F (M.halfPlaneCover z))
    (hqaxis : range q.curve = LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      (HalfPlaneLine.vertical 0).carrier)
    (hraxis : range r.curve = LiZhongQC.adjustProjection N.halfPlaneCover P ''
      (HalfPlaneLine.vertical 0).carrier)
    (htrace : F '' range q.curve = range r.curve) :
    ∃ B : Deck,
      (∀ z, N.halfPlaneCover (B • z) = F (M.halfPlaneCover z)) ∧
      ∀ z : ℍ, z.re = 0 → ((P * B * Q⁻¹) • z).re = 0 := by
  let := S.toRiemannAtlas.toChartedSpace
  let u : ℍ := Q⁻¹ • UpperHalfPlane.I
  have hu : M.halfPlaneCover u ∈ range q.curve := by
    rw [hqaxis]
    exact ⟨UpperHalfPlane.I, rfl, rfl⟩
  have htarget : F (M.halfPlaneCover u) ∈ range r.curve :=
    htrace.le (mem_image_of_mem F hu)
  obtain ⟨v, hv, hpoint⟩ := hraxis ▸ htarget
  obtain ⟨Γ, _hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  have heq : N.halfPlaneCover (A • u) = N.halfPlaneCover (P⁻¹ • v) := by
    rw [hA]
    exact hpoint.symm
  obtain ⟨T, hT, hTu⟩ := (hp.2.2.2 (A • u) (P⁻¹ • v)).mp heq
  let B : Deck := T * A
  have hB (z : ℍ) : N.halfPlaneCover (B • z) = F (M.halfPlaneCover z) := by
    rw [show B • z = T • (A • z) by simp only [B, mul_smul], LiZhongQC.s30a_p_smul hp hT, hA]
  let L := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
  let K := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹)
  let J := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
  have hL : L.carrier = (fun z : ℍ => Q⁻¹ • z) '' (HalfPlaneLine.vertical 0).carrier := by
    exact HalfPlaneLine.realGLMap_carrier _ _
  have hK : K.carrier = (fun z : ℍ => P⁻¹ • z) '' (HalfPlaneLine.vertical 0).carrier := by
    exact HalfPlaneLine.realGLMap_carrier _ _
  have hJ : J.carrier = (fun z : ℍ => B • z) '' L.carrier := by
    exact HalfPlaneLine.realGLMap_carrier _ _
  have huL : u ∈ L.carrier := hL.symm ▸ ⟨UpperHalfPlane.I, rfl, rfl⟩
  have huJ : B • u ∈ J.carrier := hJ.symm ▸ mem_image_of_mem (fun z : ℍ => B • z) huL
  have huK : B • u ∈ K.carrier := by
    rw [hK]
    exact ⟨v, hv, by simpa only [B, mul_smul] using hTu.symm⟩
  have hJtrace : N.halfPlaneCover '' J.carrier ⊆ range r.curve := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hJ ▸ hz
    rw [hB]
    apply htrace.le
    refine ⟨M.halfPlaneCover w, ?_, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hL ▸ hw
    exact hqaxis.symm.le ⟨a, ha, rfl⟩
  have hKtrace : N.halfPlaneCover '' K.carrier ⊆ range r.curve := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hK ▸ hz
    exact hraxis.symm.le ⟨w, hw, rfl⟩
  have hJK : J = K := r.complete_lift_line_unique hr J K (B • u) huJ huK hJtrace hKtrace
  refine ⟨B, hB, ?_⟩
  intro z hz
  have hQz : Q⁻¹ • z ∈ L.carrier := hL.symm ▸ ⟨z, hz, rfl⟩
  have hBz : B • (Q⁻¹ • z) ∈ K.carrier := hJK ▸ (hJ.symm ▸ mem_image_of_mem (fun w : ℍ => B • w) hQz)
  obtain ⟨w, hw, he⟩ := hK ▸ hBz
  have he' : P • (B • (Q⁻¹ • z)) = w := by rw [← he, smul_inv_smul]
  simpa only [mul_smul, he'] using (show w.re = 0 from hw)

end LowDimensionalTopology.Geometry.Surfaces
