/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalPolygonChordCircles

/-! Essential embedded representatives of the four actual final-handle words.
The representatives of `AB` and `AB⁻¹` are chords replacing two consecutive
polygon sides. Both their orientation and their original polygon free class
are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

open HandlePresentation
open LowDimensionalTopology.Geometry.Teichmuller

private def blockVertex {g : ℕ} (i : Fin g) (k : Fin 4) : Disc :=
  handleBoundaryPoint ((4 * (i.val : ℝ) + (k.val : ℝ)) / (4 * (g : ℝ)))

private theorem blockVertex_projection {g : ℕ} (i : Fin g) (k : Fin 4) :
    projection g (blockVertex i k) = (boundaryBase g).val := by
  have hi := i.isLt
  have hk := k.isLt
  simpa only [blockVertex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    clockVertex_eq_base (show 0 < g by omega)
      (⟨4 * i.val + k.val, by omega⟩ : Fin (4 * g + 1))

private theorem blockVertex_ne {g : ℕ} (i : Fin g) {a b : Fin 4}
    (hab : a < b) : blockVertex i a ≠ blockVertex i b := by
  intro he
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hx0 : (0 : ℝ) < 4 * (i.val : ℝ) + b.val := by
    have h : (0 : ℝ) < b.val := by exact_mod_cast (show 0 < b.val by omega)
    positivity
  have hx1 : 4 * (i.val : ℝ) + b.val < 4 * (g : ℝ) := by
    exact_mod_cast (show 4 * i.val + b.val < 4 * g by omega)
  have hy0 : (0 : ℝ) ≤ 4 * (i.val : ℝ) + a.val := by positivity
  have hy1 : 4 * (i.val : ℝ) + a.val ≤ 4 * (g : ℝ) := by
    exact_mod_cast (show 4 * i.val + a.val ≤ 4 * g by omega)
  have hh := HandleSeparation.boundaryPoint_clock_injective (show 0 < g by omega)
    ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ he.symm
  have hab' : (a.val : ℝ) < b.val := by exact_mod_cast hab
  linarith

private def blockSidePath {g : ℕ} (i : Fin g) (k : Fin 3) :
    Path (blockVertex i k.castSucc) (blockVertex i k.succ) where
  toFun t := HandleSeparation.sidePoint (i, ⟨k.val, by omega⟩) t
  continuous_toFun := HandleSeparation.sidePoint_continuous (i, ⟨k.val, by omega⟩)
  source' := by
    simp only [HandleSeparation.sidePoint, HandleSeparation.sideClock,
      blockVertex, Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Set.Icc.coe_zero, add_zero]
  target' := by
    simp only [HandleSeparation.sidePoint, HandleSeparation.sideClock,
      blockVertex, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Set.Icc.coe_one]
    congr 2
    ring

private theorem blockSidePath_projection {g : ℕ} (i : Fin g) (k : Fin 3) :
    polygonVertexPath (blockSidePath i k) (blockVertex_projection i k.castSucc)
      (blockVertex_projection i k.succ) =
      (sideLoop (i, ⟨k.val, by omega⟩)).map continuous_subtype_val := by
  ext t
  rfl

private theorem polygonVertexPath_trans {g : ℕ} {x y z : Disc}
    (p : Path x y) (q : Path y z)
    (hx : projection g x = (boundaryBase g).val)
    (hy : projection g y = (boundaryBase g).val)
    (hz : projection g z = (boundaryBase g).val) :
    polygonVertexPath (p.trans q) hx hz =
      (polygonVertexPath p hx hy).trans (polygonVertexPath q hy hz) := by
  ext t
  simp only [polygonVertexPath, Path.cast_coe, Path.map_coe, Function.comp_apply,
    Path.trans_apply]
  split_ifs <;> rfl

private theorem polygonVertexPath_symm {g : ℕ} {x y : Disc} (p : Path x y)
    (hx : projection g x = (boundaryBase g).val)
    (hy : projection g y = (boundaryBase g).val) :
    polygonVertexPath p.symm hy hx = (polygonVertexPath p hx hy).symm := rfl

private theorem positivePolygonLoop_pathClass {g : ℕ} (d : HandleCW.Edge g) :
    pathClass (positivePolygonLoop d) =
      polygonBoundaryClass g (pathClass (sideLoop (HandleCW.edgeSide d))) := by
  rw [polygonBoundaryClass_eq_map]
  exact (TauCeti.FundamentalGroup.map_fromPath
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Boundary g, PolygonQuotient g))
    (boundaryBase g) (sideLoop (HandleCW.edgeSide d))).symm

/-- The final `A`, `B`, `AB`, and `AB⁻¹` words are represented by actual
essential simple circles on the original canonical polygon quotient. -/
theorem exists_finalHandle_simple_word_circles {g : ℕ} (hg : 1 < g) :
    ∃ cA cB cAB cABinv : EssentialSimpleCircle (PolygonQuotient g),
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cA.val)
        ⟨(boundaryBase g).val, positivePolygonLoop (finalHandle hg, (0 : Fin 2))⟩ ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cB.val)
        ⟨(boundaryBase g).val, positivePolygonLoop (finalHandle hg, (1 : Fin 2))⟩ ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cAB.val)
        ⟨(boundaryBase g).val,
          (positivePolygonLoop (finalHandle hg, (0 : Fin 2))).trans
            (positivePolygonLoop (finalHandle hg, (1 : Fin 2)))⟩ ∧
      LiZhongQC.FreelyHomotopic (circleRepresentativeLoop cABinv.val)
        ⟨(boundaryBase g).val,
          (positivePolygonLoop (finalHandle hg, (0 : Fin 2))).trans
            (positivePolygonLoop (finalHandle hg, (1 : Fin 2))).symm⟩ := by
  let i := finalHandle hg
  let A := positivePolygonLoop (i, (0 : Fin 2))
  let B := positivePolygonLoop (i, (1 : Fin 2))
  have hnc : ¬Commute (pathClass A) (pathClass B) := by
    dsimp only [A, B]
    rw [positivePolygonLoop_pathClass, positivePolygonLoop_pathClass]
    apply polygon_side_ne_commute_final_b hg
    simp only [edgeLabelEquiv_a, ne_eq, Sum.inl_ne_inr, not_false_eq_true]
  have hA : pathClass A ≠ 1 := by
    intro h
    exact hnc (h.symm ▸ Commute.one_left _)
  have hB : pathClass B ≠ 1 := by
    intro h
    exact hnc (h.symm ▸ Commute.one_right _)
  have hAB : pathClass (A.trans B) ≠ 1 := by
    rw [pathClass_trans]
    intro h
    have he : pathClass B = (pathClass A)⁻¹ := by
      calc
        pathClass B = pathClass B * pathClass A * (pathClass A)⁻¹ := by group
        _ = (pathClass A)⁻¹ := by rw [h, one_mul]
    apply hnc
    rw [he]
    exact Commute.inv_right_self _
  have hABinv : pathClass (A.trans B.symm) ≠ 1 := by
    rw [pathClass_trans, pathClass_symm]
    intro h
    have he : pathClass A = pathClass B := (inv_mul_eq_one.mp h).symm
    exact hnc (he.symm ▸ Commute.refl _)
  have hpa : polygonVertexPath (blockSidePath i 0) (blockVertex_projection i 0)
      (blockVertex_projection i 1) = A := by
    exact blockSidePath_projection i 0
  have hpb : polygonVertexPath (blockSidePath i 1) (blockVertex_projection i 1)
      (blockVertex_projection i 2) = B := by
    exact blockSidePath_projection i 1
  have hpab : polygonVertexPath ((blockSidePath i 0).trans (blockSidePath i 1))
      (blockVertex_projection i 0) (blockVertex_projection i 2) = A.trans B := by
    rw [polygonVertexPath_trans _ _ _ (blockVertex_projection i 1), hpa, hpb]
  have hpabinv : polygonVertexPath
      ((blockSidePath i 1).trans (blockSidePath i 2)).symm
      (blockVertex_projection i 3) (blockVertex_projection i 1) = A.trans B.symm := by
    rw [polygonVertexPath_symm, polygonVertexPath_trans _ _ _
      (blockVertex_projection i 2), hpb, blockSidePath_projection]
    change (B.trans ((sideLoop (i, (2 : Fin 4))).map continuous_subtype_val)).symm =
      A.trans B.symm
    rw [sideLoop_a_reverse, ← Path.map_symm, Path.trans_symm, Path.symm_symm]
    rfl
  obtain ⟨cA, hcA⟩ := exists_essentialSimpleCircle_of_polygonVertexPath
    (blockSidePath i 0) (blockVertex_ne i (show (0 : Fin 4) < 1 by decide))
    (blockVertex_projection i 0) (blockVertex_projection i 1) (hpa.symm ▸ hA)
  obtain ⟨cB, hcB⟩ := exists_essentialSimpleCircle_of_polygonVertexPath
    (blockSidePath i 1) (blockVertex_ne i (show (1 : Fin 4) < 2 by decide))
    (blockVertex_projection i 1) (blockVertex_projection i 2) (hpb.symm ▸ hB)
  obtain ⟨cAB, hcAB⟩ := exists_essentialSimpleCircle_of_polygonVertexPath
    ((blockSidePath i 0).trans (blockSidePath i 1))
    (blockVertex_ne i (show (0 : Fin 4) < 2 by decide))
    (blockVertex_projection i 0) (blockVertex_projection i 2) (hpab.symm ▸ hAB)
  obtain ⟨cABinv, hcABinv⟩ := exists_essentialSimpleCircle_of_polygonVertexPath
    ((blockSidePath i 1).trans (blockSidePath i 2)).symm
    (blockVertex_ne i (show (1 : Fin 4) < 3 by decide)).symm
    (blockVertex_projection i 3) (blockVertex_projection i 1) (hpabinv.symm ▸ hABinv)
  rw [hpa] at hcA
  rw [hpb] at hcB
  rw [hpab] at hcAB
  rw [hpabinv] at hcABinv
  exact ⟨cA, cB, cAB, cABinv, hcA, hcB, hcAB, hcABinv⟩

end LowDimensionalTopology.Geometry.Surfaces
