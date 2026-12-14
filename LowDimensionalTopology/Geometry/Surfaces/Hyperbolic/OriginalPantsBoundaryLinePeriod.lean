/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLocalBoundary
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- An actual complete boundary lift has a full simple original ambient
period on that exact line, preserving the specified adjacent original
component. The full Covers and simple circle are produced, not inferred
from an arbitrary nontrivial axis element. -/
theorem IsHyperbolicPairOfPants.exists_simple_period_of_boundary_line
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {P : Set X} (hP : IsHyperbolicPairOfPants M P)
    (z : M.halfPlaneCover ⁻¹' P) (L : HalfPlaneLine)
    (hL : M.halfPlaneCover '' L.carrier ⊆ frontier P)
    (hmeet : (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) ∩ L.carrier).Nonempty) :
    ∃ (q : OriginalClosedGeodesic M)
      (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      hHyperbolicAxis A hA ht = L ∧ range q.curve = M.halfPlaneCover '' L.carrier ∧
      (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
        connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let V := M.halfPlaneCover ⁻¹' P
  let C := connectedComponentIn V z.val
  obtain ⟨u, huC, huL⟩ := hmeet
  have huF : M.halfPlaneCover u ∈ frontier P := hL ⟨u, huL, rfl⟩
  obtain ⟨q, hq, hqtrace⟩ := hP.2.2.2 (M.halfPlaneCover u) huF
  obtain ⟨A, hA, ht, hdeckA, hcovA, haxisA, hperiod⟩ :=
    hP.exists_boundary_period_stabilizes_adjacent_components q hq huF hqtrace
  have huq : M.halfPlaneCover u ∈ range q.curve := hqtrace.symm ▸ mem_connectedComponentIn huF
  obtain ⟨v, hv, hpvu⟩ := haxisA ▸ huq
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hpvu
  have hdeckg := (hΓ g).mp hg
  let B := g * A * g⁻¹
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A g hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by dsimp only [B]; rwa [hSL_trace_conjugation]
  have hdeckB (w : ℍ) : M.halfPlaneCover (B • w) = M.halfPlaneCover w := by
    dsimp only [B]
    simp only [mul_smul]
    rw [hdeckg, hdeckA, ← hdeckg (g⁻¹ • w), smul_inv_smul]
  have hcovB : LiZhongQC.Covers M.halfPlaneCover B q.toLoop := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcovA
    refine ⟨fun t => g • γ t, (continuous_const_smul g).comp_continuousOn hγ, ?_, ?_⟩
    · intro t htI
      rw [hdeckg, hproj t htI]
    · change g • γ 1 = B • (g • γ 0)
      rw [hend]
      simp only [B, mul_smul, inv_smul_smul]
  have hBaxis : range q.curve = M.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier :=
    q.trace_eq_axis_image_of_covers hp B ((hΓ B).mpr hdeckB) hB htB hcovB
  have huB : u ∈ (hHyperbolicAxis B hB htB).carrier := by
    rw [hHyperbolicAxis_conjugation A g hA ht, HalfPlaneLine.realGLMap_carrier]
    exact ⟨v, hv, hgv⟩
  have hBF : M.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier ⊆ frontier P := by
    rw [← hBaxis, hqtrace]
    exact connectedComponentIn_subset _ _
  obtain ⟨K, O, hO, huO, _hKO, hOF⟩ := hP.halfPlane_frontier_isolated_line M P u huF
  have hLK : L = K := halfPlaneLine_eq_of_open_segment K L O hO ⟨u, huL, huO⟩ (by
    intro w hw
    have hh : w ∈ O ∩ M.halfPlaneCover ⁻¹' frontier P := ⟨hw.2, hL ⟨w, hw.1, rfl⟩⟩
    rwa [hOF] at hh)
  have hBK : hHyperbolicAxis B hB htB = K :=
    halfPlaneLine_eq_of_open_segment K _ O hO ⟨u, huB, huO⟩ (by
      intro w hw
      have hh : w ∈ O ∩ M.halfPlaneCover ⁻¹' frontier P := ⟨hw.2, hBF ⟨w, hw.1, rfl⟩⟩
      rwa [hOF] at hh)
  have hBL : hHyperbolicAxis B hB htB = L := hBK.trans hLK.symm
  let G := (hSLIsometry g).toHomeomorph
  have hGV : G '' V = V := by
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      change M.halfPlaneCover (g • w) ∈ P
      rwa [hdeckg]
    · intro w hw
      refine ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
      change M.halfPlaneCover (g⁻¹ • w) ∈ P
      rw [← hdeckg (g⁻¹ • w), smul_inv_smul]
      exact hw
  let z' : V := ⟨g⁻¹ • z.val, by
    change M.halfPlaneCover (g⁻¹ • z.val) ∈ P
    rw [← hdeckg (g⁻¹ • z.val), smul_inv_smul]
    exact z.property⟩
  let C' := connectedComponentIn V z'.val
  have hGC : G '' C' = C := by
    rw [G.image_connectedComponentIn z'.property, hGV]
    change connectedComponentIn V (g • (g⁻¹ • z.val)) = C
    rw [smul_inv_smul]
  have hvC' : v ∈ closure C' := by
    apply G.injective.mem_set_image.mp
    rw [G.image_closure, hGC]
    change g • v ∈ closure C
    rw [hgv]
    exact huC
  have hAC' : (A • · : ℍ → ℍ) '' C' = C' := hperiod z' ⟨v, hvC', hv⟩
  have hBC : (B • · : ℍ → ℍ) '' C = C := by
    have hfun : (fun w : ℍ => B • G w) = (fun w : ℍ => G (A • w)) := by
      funext w
      change (g * A * g⁻¹) • (g • w) = g • (A • w)
      simp only [mul_smul, inv_smul_smul]
    rw [← hGC, image_image, hfun, ← image_image, hAC']
  refine ⟨q, B, hB, htB, hq, hdeckB, hcovB, hBL, ?_, hBC⟩
  rwa [hBL] at hBaxis

end LowDimensionalTopology.Geometry.Surfaces
