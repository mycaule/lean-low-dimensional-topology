module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers

/-! Every point on the actual frontier of a selected pants lift lies on an
actual hyperbolic period axis whose deck transformation preserves that same
component. The original covering fiber supplies the necessary conjugator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- In a locally connected space, the frontier of an open component lies
on the frontier of the original open set. -/
theorem frontier_connectedComponentIn_open_subset
    {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {V : Set Y} (hV : IsOpen V) (z : Y) :
    frontier (connectedComponentIn V z) ⊆ frontier V := by
  intro x hx
  have hxc := frontier_subset_closure hx
  have hxn : x ∉ connectedComponentIn V z := by
    rw [(hV.connectedComponentIn).frontier_eq] at hx
    exact hx.2
  rw [hV.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset V z) hxc, ?_⟩
  intro hxV
  obtain ⟨w, hwx, hwz⟩ := mem_closure_iff.mp hxc (connectedComponentIn V x)
    hV.connectedComponentIn (mem_connectedComponentIn hxV)
  have he : connectedComponentIn V z = connectedComponentIn V x :=
    (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwx).symm
  exact hxn (he.symm ▸ mem_connectedComponentIn hxV)

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- Every actual chosen-lift boundary point lies on an axis of a genuine
nontrivial hyperbolic element preserving that exact original component. -/
theorem IsHyperbolicPairOfPants.halfPlane_component_frontier_period
    (hP : IsHyperbolicPairOfPants M P) (z : M.halfPlaneCover ⁻¹' P)
    (u : ℍ) (hu : u ∈ frontier (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val)) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2),
      (∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w) ∧
      (B • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
        connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val ∧
      u ∈ (hHyperbolicAxis B hB htB).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  let V := M.halfPlaneCover ⁻¹' P
  let C := connectedComponentIn V z.val
  have hV : IsOpen V := hP.1.preimage M.halfPlaneCover_covering.continuous
  have hPu : M.halfPlaneCover u ∈ frontier P := by
    change u ∈ M.halfPlaneCover ⁻¹' frontier P
    rw [M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P]
    exact frontier_connectedComponentIn_open_subset hV z.val hu
  obtain ⟨q, hq, htrace⟩ := hP.2.2.2 (M.halfPlaneCover u) hPu
  obtain ⟨A, hA, ht, hdeck, _hcov, haxis, hperiod⟩ :=
    hP.exists_boundary_period_stabilizes_adjacent_components q hq hPu htrace
  have huq : M.halfPlaneCover u ∈ range q.curve := htrace.symm ▸ mem_connectedComponentIn hPu
  rw [haxis] at huq
  obtain ⟨v, hv, hpvu⟩ := huq
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v u).mp hpvu
  have hdeckg := (hΓ g).mp hg
  let G := (hSLIsometry g).toHomeomorph
  have hpre : G ⁻¹' V = V := by
    ext w
    change M.halfPlaneCover (g • w) ∈ P ↔ M.halfPlaneCover w ∈ P
    rw [hdeckg]
  have hGV : G '' V = V := by
    have h := G.image_preimage V
    rwa [hpre] at h
  let z' : M.halfPlaneCover ⁻¹' P := ⟨g⁻¹ • z.val, by
    change M.halfPlaneCover (g⁻¹ • z.val) ∈ P
    rw [← hdeckg (g⁻¹ • z.val), smul_inv_smul]
    exact z.property⟩
  let C' := connectedComponentIn V z'.val
  have hGC : G '' C' = C := by
    rw [G.image_connectedComponentIn z'.property, hGV]
    change connectedComponentIn V (g • (g⁻¹ • z.val)) = C
    rw [smul_inv_smul]
  have hGcl : G '' closure C' = closure C := by rw [G.image_closure, hGC]
  have hvcl : v ∈ closure C' := by
    apply G.injective.mem_set_image.mp
    rw [hGcl]
    change g • v ∈ closure C
    rw [hgv]
    exact frontier_subset_closure hu
  have hAC' : (A • · : ℍ → ℍ) '' C' = C' := hperiod z' ⟨v, hvcl, hv⟩
  let B := g * A * g⁻¹
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A g hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by
    dsimp only [B]
    rwa [hSL_trace_conjugation]
  refine ⟨B, hB, htB, ?_, ?_, ?_⟩
  · intro w
    change M.halfPlaneCover ((g * A * g⁻¹) • w) = M.halfPlaneCover w
    simp only [mul_smul]
    rw [hdeckg, hdeck, ← hdeckg (g⁻¹ • w), smul_inv_smul]
  · have hfun : (fun w : ℍ => B • G w) = (fun w : ℍ => G (A • w)) := by
      funext w
      change (g * A * g⁻¹) • (g • w) = g • (A • w)
      simp only [mul_smul, inv_smul_smul]
    change (B • · : ℍ → ℍ) '' C = C
    rw [← hGC, image_image, hfun, ← image_image, hAC']
  · change u ∈ (hHyperbolicAxis (g * A * g⁻¹) hB htB).carrier
    rw [hHyperbolicAxis_conjugation A g hA ht, HalfPlaneLine.realGLMap_carrier]
    exact ⟨v, hv, hgv⟩

end LowDimensionalTopology.Geometry.Surfaces
