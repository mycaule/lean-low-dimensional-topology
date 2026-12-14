/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.DisjointHyperbolicDirections

/-! The full original cuff period on the actual complete lift through a
specified point. Simplicity makes that complete native lift unique through
the point, by the true isolated covering-line neighborhood.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}

/-- Any specified lift of an original cuff point lies on the axis of an
actual full-period deck transformation of that same original cuff clock. -/
theorem OriginalClosedGeodesic.exists_actual_axis_through_lift
    (q : OriginalClosedGeodesic M) (u : ℍ) (hu : M.halfPlaneCover u ∈ range q.curve) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      (∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      u ∈ (hHyperbolicAxis A hA ht).carrier ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  have hdeckA := (hΓ A).mp hAΓ
  have htrace := q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  obtain ⟨v, hv, hpvu⟩ := htrace ▸ hu
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hpvu
  have hdeckg := (hΓ g).mp hg
  let B := g * A * g⁻¹
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A g hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    dsimp only [B]
    rwa [hSL_trace_conjugation]
  have hdeckB (w : ℍ) : M.halfPlaneCover (B • w) = M.halfPlaneCover w := by
    dsimp only [B]
    simp only [mul_smul]
    rw [hdeckg, hdeckA, ← hdeckg (g⁻¹ • w), smul_inv_smul]
  have hcovB : LiZhongQC.Covers M.halfPlaneCover B q.toLoop := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcov
    refine ⟨fun t => g • γ t, (continuous_const_smul g).comp_continuousOn hγ, ?_, ?_⟩
    · intro t htI
      rw [hdeckg, hproj t htI]
    · change g • γ 1 = B • (g • γ 0)
      rw [hend]
      simp only [B, mul_smul, inv_smul_smul]
  refine ⟨B, hB, htB, hdeckB, hcovB, ?_,
    q.trace_eq_axis_image_of_covers hp B ((hΓ B).mpr hdeckB) hB htB hcovB⟩
  rw [hHyperbolicAxis_conjugation A g hA ht, HalfPlaneLine.realGLMap_carrier]
  exact ⟨v, hv, hgv⟩

/-- Two complete native lines through the same lift of a simple original
cuff, both projecting into that cuff, are the same actual native line. -/
theorem OriginalClosedGeodesic.complete_lift_line_unique
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L K : HalfPlaneLine) (u : ℍ) (huL : u ∈ L.carrier) (huK : u ∈ K.carrier)
    (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (hK : M.halfPlaneCover '' K.carrier ⊆ range q.curve) : L = K := by
  have hu : M.halfPlaneCover u ∈ range q.curve := hL ⟨u, huL, rfl⟩
  obtain ⟨N, O, hO, huO, _hNO, htrace⟩ := q.trace_preimage_isolated_line hq u hu
  have heq (A : HalfPlaneLine) (huA : u ∈ A.carrier)
      (hA : M.halfPlaneCover '' A.carrier ⊆ range q.curve) : A = N := by
    apply halfPlaneLine_eq_of_open_segment N A O hO ⟨u, huA, huO⟩
    intro w hw
    have hh : w ∈ O ∩ M.halfPlaneCover ⁻¹' range q.curve :=
      ⟨hw.2, hA ⟨w, hw.1, rfl⟩⟩
    rwa [htrace] at hh
  exact (heq L huL hL).trans (heq K huK hK).symm

end LowDimensionalTopology.Geometry.Surfaces
