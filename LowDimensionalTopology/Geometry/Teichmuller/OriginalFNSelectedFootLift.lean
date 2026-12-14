/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamLiftOrthogonality
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods

/-! Genuine ambient common-perpendicular geometry at the actual selected
original seam foot. A true intrinsic shortest seam lifts, and its real SL
projection is aligned to any prescribed lift on a specified full cuff axis.
The other full-period deck axis and both perpendicular feet are produced.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- The true real SL projection sends a whole intrinsic cuff lift onto
exactly its prescribed global cuff trace. -/
theorem OriginalFNIntrinsicPants.projected_complete_cuff_line_image
    (D : OriginalFNIntrinsicPants M C global)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ z, D.projection (D.model.halfPlaneCover z) = M.halfPlaneCover (S • z))
    (i : Fin 3) (L : HalfPlaneLine)
    (hL : range (D.cuff i).curve = D.model.halfPlaneCover '' L.carrier) :
    M.halfPlaneCover '' (L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ S)).carrier =
      range (global i).curve := by
  rw [HalfPlaneLine.realGLMap_carrier, image_image]
  change (fun z : ℍ => M.halfPlaneCover (S • z)) '' L.carrier = range (global i).curve
  have he : (fun z : ℍ => M.halfPlaneCover (S • z)) = D.projection ∘ D.model.halfPlaneCover :=
    funext fun z => (hS z).symm
  rw [he]
  calc
    _ = D.projection '' (D.model.halfPlaneCover '' L.carrier) :=
      (image_image D.projection D.model.halfPlaneCover L.carrier).symm
    _ = D.projection '' range (D.cuff i).curve := congrArg (fun V => D.projection '' V) hL.symm
    _ = range (global i).curve := D.projection_image_cuff i

/-- At any specified lift on any actual full-period global cuff axis,
the given intrinsic shortest seam has a genuine ambient common perpendicular
to another actual full-period axis of its prescribed other global cuff.
Both axes may project onto the same global cuff in a self-gluing. -/
theorem OriginalFNIntrinsicPants.shortest_c1_seam_projected_common_perpendicular
    (D : OriginalFNIntrinsicPants M C global) (i j : Fin 3) (hij : i ≠ j)
    (hsimplei : Function.Injective ((global i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hsimplej : Function.Injective ((global j).periodic.lift : AddCircle (1 : ℝ) → X))
    (p : HyperbolicSurfaceC1CurvePiece D.model)
    (hp0 : p.curve 0 ∈ range (D.cuff i).curve)
    (hp1 : p.curve 1 ∈ range (D.cuff j).curve)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range q.curve ⊆ closure D.kernel → q.curve 0 ∈ range (D.cuff i).curve →
      q.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength q)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hdeckA : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hcovA : LiZhongQC.Covers M.halfPlaneCover A (global i).toLoop)
    (u : ℍ) (huA : u ∈ (hHyperbolicAxis A hA htA).carrier)
    (hup : M.halfPlaneCover u = D.projection (p.curve 0)) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
      (v : ℍ) (N : HalfPlaneLine),
      (∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w) ∧
      LiZhongQC.Covers M.halfPlaneCover B (global j).toLoop ∧
      M.halfPlaneCover v = D.projection (p.curve 1) ∧
      u ≠ v ∧
      (hHyperbolicAxis A hA htA).OrthogonalAt N u ∧
      (hHyperbolicAxis B hB htB).OrthogonalAt N v ∧
      hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hcover⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨S, hS⟩ := D.exists_projection_realSL
  obtain ⟨z, hz⟩ := D.model.halfPlaneCover_surjective (p.curve 0)
  let f := D.model.halfPlaneCover_covering.liftPath p.curve z hz.symm
  have hf (t : I) : D.model.halfPlaneCover (f t) = p.curve t :=
    congrFun (D.model.halfPlaneCover_covering.liftPath_lifts p.curve z hz.symm) t
  have hf0 : f 0 = z := D.model.halfPlaneCover_covering.liftPath_zero p.curve z hz.symm
  obtain ⟨L, K, N, hL, hK, hne, horth0, horth1⟩ :=
    D.shortest_c1_seam_lift_common_perpendicular i j hij p hp0 hp1 hmin f hf
  have hsz : M.halfPlaneCover (S • z) = M.halfPlaneCover u :=
    (hS z).symm.trans ((congrArg D.projection hz).trans hup.symm)
  obtain ⟨g, hg, hgz⟩ := (hcover.2.2.2 (S • z) u).mp hsz
  have hdeckg := (hΓ g).mp hg
  let T := g * S
  have hT (w : ℍ) : D.projection (D.model.halfPlaneCover w) = M.halfPlaneCover (T • w) := by
    change D.projection (D.model.halfPlaneCover w) = M.halfPlaneCover ((g * S) • w)
    rw [mul_smul, hdeckg]
    exact hS w
  have hTf0 : T • f 0 = u := by
    rw [hf0]
    exact (mul_smul g S z).trans hgz
  let L' := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ T)
  let K' := K.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ T)
  let N' := N.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ T)
  let v := T • f 1
  have hmap (Q : HalfPlaneLine) :
      (T • · : ℍ → ℍ) '' Q.carrier =
        (Q.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ T)).carrier :=
    (Q.realGLMap_carrier (Matrix.SpecialLinearGroup.mapGL ℝ T)).symm
  have horth0' : L'.OrthogonalAt N' u := by
    rw [← hTf0]
    exact L.orthogonalAt_isometry_image N L' N' (T • ·) (hSLIsometry T).isometry
      (hmap L) (hmap N) horth0
  have horth1' : K'.OrthogonalAt N' v :=
    K.orthogonalAt_isometry_image N K' N' (T • ·) (hSLIsometry T).isometry
      (hmap K) (hmap N) horth1
  have hLi : M.halfPlaneCover '' L'.carrier = range (global i).curve :=
    D.projected_complete_cuff_line_image T hT i L hL
  have hKj : M.halfPlaneCover '' K'.carrier = range (global j).curve :=
    D.projected_complete_cuff_line_image T hT j K hK
  have haxisA := (global i).trace_eq_axis_image_of_covers hcover A
    ((hΓ A).mpr hdeckA) hA htA hcovA
  have hLA : L' = hHyperbolicAxis A hA htA :=
    (global i).complete_lift_line_unique hsimplei L' (hHyperbolicAxis A hA htA) u
      horth0'.1 huA hLi.le haxisA.symm.le
  have hvj : M.halfPlaneCover v ∈ range (global j).curve :=
    hKj ▸ mem_image_of_mem M.halfPlaneCover horth1'.1
  obtain ⟨B, hB, htB, hdeckB, hcovB, hvB, haxisB⟩ :=
    (global j).exists_actual_axis_through_lift v hvj
  have hKB : K' = hHyperbolicAxis B hB htB :=
    (global j).complete_lift_line_unique hsimplej K' (hHyperbolicAxis B hB htB) v
      horth1'.1 hvB hKj.le haxisB.symm.le
  have huv : u ≠ v := by
    intro he
    exact hne ((hSLIsometry T).injective (hTf0.trans he))
  have huorth : (hHyperbolicAxis A hA htA).OrthogonalAt N' u := hLA ▸ horth0'
  have hvorth : (hHyperbolicAxis B hB htB).OrthogonalAt N' v := hKB ▸ horth1'
  have haxes : hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB := by
    intro he
    have hd := (hHyperbolicAxis A hA htA).pointDist_eq_dist_of_perpendicular N' u v huorth hvorth.2.1
    have hz : (hHyperbolicAxis B hB htB).pointDist v = 0 := Metric.infDist_zero_of_mem hvorth.1
    rw [he, hz] at hd
    exact huv (dist_eq_zero.mp hd.symm).symm
  refine ⟨B, hB, htB, v, N', hdeckB, hcovB, ?_, huv, huorth, hvorth, haxes⟩
  exact (hT (f 1)).symm.trans (congrArg D.projection (hf 1))

/-- The actual selected foot in the original complete FN record lifts
to the genuine common-perpendicular foot on any specified full global
cuff axis. The other axis is an actual full-period deck for exactly the
prescribed other global cuff, including self-glued cuffs. -/
theorem OriginalFNRealization.selected_foot_lift_common_perpendicular
    {g : ℕ} {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (s : Fin (3 * g - 3) × Fin 2)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hdeckA : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hcovA : LiZhongQC.Covers M.halfPlaneCover A (D.cuff s.1).toLoop)
    (u : ℍ) (huA : u ∈ (hHyperbolicAxis A hA htA).carrier)
    (hup : M.halfPlaneCover u = (D.foot s).val) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
      (v : ℍ) (N : HalfPlaneLine),
      (∀ w : ℍ, M.halfPlaneCover (B • w) = M.halfPlaneCover w) ∧
      LiZhongQC.Covers M.halfPlaneCover B
        (D.cuff (inc.copy.symm ((inc.copy s).1, inc.other s)).1).toLoop ∧
      M.halfPlaneCover v = (D.pants (inc.copy s).1).projection ((D.seam s).curve 1) ∧
      u ≠ v ∧
      (hHyperbolicAxis A hA htA).OrthogonalAt N u ∧
      (hHyperbolicAxis B hB htB).OrthogonalAt N v ∧
      hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB := by
  have hcov : LiZhongQC.Covers M.halfPlaneCover A
      (D.cuff (inc.copy.symm ((inc.copy s).1, (inc.copy s).2)).1).toLoop := by
    simpa only [Prod.eta, Equiv.symm_apply_apply] using hcovA
  exact (D.pants (inc.copy s).1).shortest_c1_seam_projected_common_perpendicular
    (inc.copy s).2 (inc.other s) (inc.other_ne s).symm (D.simple _) (D.simple _)
    (D.seam s) (D.seam_start s) (D.seam_end s) (D.seam_minimal s)
    A hA htA hdeckA hcov u huA hup

end LowDimensionalTopology.Geometry.Teichmuller
