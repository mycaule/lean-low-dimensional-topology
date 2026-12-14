/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The convex-disc homotopies and path cancellation below are adapted from
Li-Zhong-QC-formalization, LiZhongQC/Lemmas/StdGenChord.lean. They are applied
directly to the native polygon quotient and its prescribed positive side paths.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedPolygonMonodromy

/-!
# Midpoint chords of a prescribed handle polygon

The two explicit radial midpoint chords are compared with the original
positive side paths using one common radial basepath. The comparison is an
equality of based path classes, before any choice of surface-group presentation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Surfaces.HandleChord
open HandlePresentation

def boundaryPoint (g : ℕ) (u : ℝ) : HandleSeparation.Disc :=
  handleBoundaryPoint (u / (4 * g))

def boundaryImage (g : ℕ) (u : ℝ) : PolygonQuotient g :=
  projection g (boundaryPoint g u)

private theorem boundaryPoint_norm (g : ℕ) (u : ℝ) :
    ‖(boundaryPoint g u : ℂ)‖ = 1 := handleBoundaryPoint_norm _

/-- Every point of a radial segment stays in the closed polygon disc. -/
theorem radial_mem (g : ℕ) (u : ℝ) (t : unitInterval) :
    (t.val : ℂ) * (boundaryPoint g u : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_mul, boundaryPoint_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact t.property.2

/-- The literal radial segment in the original closed polygon disc. -/
def radialPath (g : ℕ) (u : ℝ) : Path (center g) (boundaryImage g u) where
  toFun t := projection g ⟨(t.val : ℂ) * (boundaryPoint g u : ℂ), radial_mem g u t⟩
  continuous_toFun := (projection_continuous g).comp
    (((Complex.continuous_ofReal.comp continuous_subtype_val).mul
      continuous_const).subtype_mk _)
  source' := by
    apply congrArg (projection g)
    apply Subtype.ext
    simp [zeroDisc]
  target' := by
    apply congrArg (projection g)
    apply Subtype.ext
    simp

private def complexRadialPath (g : ℕ) (u : ℝ) :
    Path (0 : ℂ) (boundaryPoint g u : ℂ) where
  toFun t := (t.val : ℂ) * (boundaryPoint g u : ℂ)
  continuous_toFun := (Complex.continuous_ofReal.comp continuous_subtype_val).mul
    continuous_const
  source' := by simp
  target' := by simp

private theorem boundaryImage_continuous (g : ℕ) : Continuous (boundaryImage g) :=
  (projection_continuous g).comp (handleBoundaryPoint_continuous.comp
    ((continuous_id : Continuous (fun u : ℝ => u)).div_const (4 * (g : ℝ))))

private def boundaryPath (g : ℕ) (u v : ℝ) :
    Path (boundaryImage g u) (boundaryImage g v) where
  toFun t := boundaryImage g (u + (v - u) * t.val)
  continuous_toFun := (boundaryImage_continuous g).comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
  source' := by simp
  target' := by simp

private def complexBoundaryPath (g : ℕ) (u v : ℝ) :
    Path (boundaryPoint g u : ℂ) (boundaryPoint g v : ℂ) where
  toFun t := (boundaryPoint g (u + (v - u) * t.val) : ℂ)
  continuous_toFun := continuous_subtype_val.comp
    (handleBoundaryPoint_continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_subtype_val)).div_const _))
  source' := by simp
  target' := by simp

/-- All five vertices of one handle block project to the chosen vertex. -/
theorem vertex_eq {g : ℕ} (i : Fin g) (j : Fin 5) :
    boundaryImage g (4 * (i.val : ℝ) + j.val) = (boundaryBase g).val := by
  change canonicalHandleVertex g (4 * (i.val : ℝ) + j.val) = (boundaryBase g).val
  exact (HandleSeparation.blockVertex_quotient_zero i j).trans
    (by simp [canonicalHandleVertex, boundaryBase, projection])

private theorem paired_a {g : ℕ} (i : Fin g) (t : unitInterval) :
    boundaryImage g (4 * (i.val : ℝ) + t.val) =
      boundaryImage g (4 * (i.val : ℝ) + 3 - t.val) :=
  canonicalHandleVertex_a g i t

private theorem paired_b {g : ℕ} (i : Fin g) (t : unitInterval) :
    boundaryImage g (4 * (i.val : ℝ) + 1 + t.val) =
      boundaryImage g (4 * (i.val : ℝ) + 4 - t.val) :=
  canonicalHandleVertex_b g i t

/-- The two a-side midpoints have the same quotient image. -/
theorem midpoint_a_eq {g : ℕ} (i : Fin g) :
    boundaryImage g (4 * (i.val : ℝ) + 1 / 2) =
      boundaryImage g (4 * (i.val : ℝ) + 5 / 2) := by
  convert paired_a i ⟨1 / 2, by norm_num, by norm_num⟩ using 2
  ring

/-- The two b-side midpoints have the same quotient image. -/
theorem midpoint_b_eq {g : ℕ} (i : Fin g) :
    boundaryImage g (4 * (i.val : ℝ) + 3 / 2) =
      boundaryImage g (4 * (i.val : ℝ) + 7 / 2) := by
  convert paired_b i ⟨1 / 2, by norm_num, by norm_num⟩ using 2 <;> ring

/-- The two halves are the actual radii to the paired a-side midpoints. -/
def aChord {g : ℕ} (i : Fin g) : Path (center g) (center g) :=
  (radialPath g (4 * (i.val : ℝ) + 1 / 2)).trans
    ((radialPath g (4 * (i.val : ℝ) + 5 / 2)).symm.cast (midpoint_a_eq i) rfl)

/-- The two halves are the actual radii to the paired b-side midpoints. -/
def bChord {g : ℕ} (i : Fin g) : Path (center g) (center g) :=
  (radialPath g (4 * (i.val : ℝ) + 3 / 2)).trans
    ((radialPath g (4 * (i.val : ℝ) + 7 / 2)).symm.cast (midpoint_b_eq i) rfl)

/-- The same radial basepath is used for both chord classes. -/
def sharedRadialPath {g : ℕ} (i : Fin g) : Path (center g) (boundaryBase g).val :=
  (radialPath g (4 * (i.val : ℝ) + 1)).cast rfl
    (by simpa using (vertex_eq i (1 : Fin 5)).symm)

private theorem projected_paths_homotopic {g : ℕ} {x y : PolygonQuotient g}
    (L L' : Path x y) {a b : ℂ} (C C' : Path a b)
    (hL : ∀ t, ∃ z : HandleSeparation.Disc,
      (z : ℂ) = C t ∧ L t = projection g z)
    (hL' : ∀ t, ∃ z : HandleSeparation.Disc,
      (z : ℂ) = C' t ∧ L' t = projection g z) : L.Homotopic L' := by
  have hC : ∀ t, C t ∈ closedBall (0 : ℂ) 1 := fun t => by
    obtain ⟨z, hz, _⟩ := hL t
    rw [← hz]
    exact z.property
  have hC' : ∀ t, C' t ∈ closedBall (0 : ℂ) 1 := fun t => by
    obtain ⟨z, hz, _⟩ := hL' t
    rw [← hz]
    exact z.property
  have hmem (st : unitInterval × unitInterval) :
      (1 - st.1.val) • C st.2 + st.1.val • C' st.2 ∈ closedBall (0 : ℂ) 1 :=
    convex_closedBall (0 : ℂ) 1 (hC st.2) (hC' st.2)
      (sub_nonneg.mpr st.1.property.2) st.1.property.1 (by ring)
  have hval (t : unitInterval) (w : HandleSeparation.Disc) (hw : (w : ℂ) = C t) :
      L t = projection g w := by
    obtain ⟨z, hz, hz'⟩ := hL t
    exact hz'.trans (congrArg (projection g) (Subtype.ext (hz.trans hw.symm)))
  have hval' (t : unitInterval) (w : HandleSeparation.Disc) (hw : (w : ℂ) = C' t) :
      L' t = projection g w := by
    obtain ⟨z, hz, hz'⟩ := hL' t
    exact hz'.trans (congrArg (projection g) (Subtype.ext (hz.trans hw.symm)))
  refine ⟨{ toFun := fun st => projection g ⟨_, hmem st⟩
            continuous_toFun := (projection_continuous g).comp
              ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                (C.continuous.comp continuous_snd)).add
                ((continuous_subtype_val.comp continuous_fst).smul
                  (C'.continuous.comp continuous_snd))).subtype_mk _)
            map_zero_left := fun t => (hval t ⟨_, hmem (0, t)⟩ (by simp)).symm
            map_one_left := fun t => (hval' t ⟨_, hmem (1, t)⟩ (by simp)).symm
            prop' := ?_ }⟩
  intro s t ht
  rcases ht with rfl | rfl
  · refine (hval 0 ⟨_, hmem (s, 0)⟩ ?_).symm
    change (1 - s.val) • C 0 + s.val • C' 0 = C 0
    rw [C.source, C'.source, ← add_smul, sub_add_cancel, one_smul]
  · refine (hval 1 ⟨_, hmem (s, 1)⟩ ?_).symm
    change (1 - s.val) • C 1 + s.val • C' 1 = C 1
    rw [C.target, C'.target, ← add_smul, sub_add_cancel, one_smul]

private theorem projected_trans {g : ℕ} {x y z : PolygonQuotient g}
    (L₁ : Path x y) (L₂ : Path y z) {a b c : ℂ} (C₁ : Path a b) (C₂ : Path b c)
    (h₁ : ∀ t, ∃ w : HandleSeparation.Disc, (w : ℂ) = C₁ t ∧ L₁ t = projection g w)
    (h₂ : ∀ t, ∃ w : HandleSeparation.Disc, (w : ℂ) = C₂ t ∧ L₂ t = projection g w) :
    ∀ t, ∃ w : HandleSeparation.Disc,
      (w : ℂ) = (C₁.trans C₂) t ∧ (L₁.trans L₂) t = projection g w := by
  intro t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

private theorem projected_symm {g : ℕ} {x y : PolygonQuotient g}
    (L : Path x y) {a b : ℂ} (C : Path a b)
    (h : ∀ t, ∃ w : HandleSeparation.Disc, (w : ℂ) = C t ∧ L t = projection g w) :
    ∀ t, ∃ w : HandleSeparation.Disc,
      (w : ℂ) = C.symm t ∧ L.symm t = projection g w := fun _ => h _

private theorem quotient_cancel {X : Type*} [TopologicalSpace X] {x y z : X}
    (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient x z) :
    γ.trans (γ.symm.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem quotient_cancel' {X : Type*} [TopologicalSpace X] {x y z : X}
    (γ : Path.Homotopic.Quotient y x) (δ : Path.Homotopic.Quotient x z) :
    γ.symm.trans (γ.trans δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Both actual midpoint chords are tracked through the same radial path to
the prescribed positive side loops of the same handle. -/
theorem chord_path_classes {g : ℕ} (i : Fin g) :
    Path.Homotopic.Quotient.mk
        ((sharedRadialPath i).symm.trans ((aChord i).trans (sharedRadialPath i))) =
      Path.Homotopic.Quotient.mk (positivePolygonLoop (i, (1 : Fin 2))).symm ∧
    Path.Homotopic.Quotient.mk
        ((sharedRadialPath i).symm.trans ((bChord i).trans (sharedRadialPath i))) =
      Path.Homotopic.Quotient.mk ((positivePolygonLoop (i, (1 : Fin 2))).trans
        ((positivePolygonLoop (i, (0 : Fin 2))).trans
          (positivePolygonLoop (i, (1 : Fin 2))).symm)) := by
  let m : ℝ := 4 * i.val
  have hv1 : boundaryImage g (m + 1) = (boundaryBase g).val := by
    simpa [m] using vertex_eq i (1 : Fin 5)
  have hv2 : boundaryImage g (m + 2) = (boundaryBase g).val := by
    simpa [m] using vertex_eq i (2 : Fin 5)
  have hv3 : boundaryImage g (m + 3) = (boundaryBase g).val := by
    simpa [m] using vertex_eq i (3 : Fin 5)
  let R1 := sharedRadialPath i
  let R2 := (radialPath g (m + 2)).cast rfl hv2.symm
  let R3 := (radialPath g (m + 3)).cast rfl hv3.symm
  let La := positivePolygonLoop (i, (0 : Fin 2))
  let Lb := positivePolygonLoop (i, (1 : Fin 2))
  let Ga := (boundaryPath g (m + 1) (m + 1 / 2)).cast hv1.symm rfl
  let Gb := (boundaryPath g (m + 2) (m + 3 / 2)).cast hv2.symm rfl
  let A1 := radialPath g (m + 1 / 2)
  let A2 := (radialPath g (m + 5 / 2)).symm.cast (midpoint_a_eq i) rfl
  let B1 := radialPath g (m + 3 / 2)
  let B2 := (radialPath g (m + 7 / 2)).symm.cast (midpoint_b_eq i) rfl
  have hray (u : ℝ) (t : unitInterval) : ∃ z : HandleSeparation.Disc,
      (z : ℂ) = complexRadialPath g u t ∧ radialPath g u t = projection g z :=
    ⟨_, rfl, rfl⟩
  have hover {x y : PolygonQuotient g} (L : Path x y) {a b : ℂ} (C : Path a b)
      (f f' : unitInterval → ℝ)
      (h₁ : ∀ t, L t = boundaryImage g (f t))
      (h₂ : ∀ t, C t = (boundaryPoint g (f' t) : ℂ))
      (h₃ : ∀ t, boundaryImage g (f t) = boundaryImage g (f' t)) :
      ∀ t, ∃ z : HandleSeparation.Disc, (z : ℂ) = C t ∧ L t = projection g z :=
    fun t => ⟨boundaryPoint g (f' t), (h₂ t).symm, (h₁ t).trans (h₃ t)⟩
  have oR1 : ∀ t, ∃ z : HandleSeparation.Disc,
      (z : ℂ) = complexRadialPath g (m + 1) t ∧ R1 t = projection g z := hray _
  have oR2 : ∀ t, ∃ z : HandleSeparation.Disc,
      (z : ℂ) = complexRadialPath g (m + 2) t ∧ R2 t = projection g z := hray _
  have oR3 : ∀ t, ∃ z : HandleSeparation.Disc,
      (z : ℂ) = complexRadialPath g (m + 3) t ∧ R3 t = projection g z := hray _
  have hLa (t : unitInterval) : La t = boundaryImage g (m + t.val) := by
    change projection g (HandleSeparation.sidePoint (HandleCW.edgeSide (i, 0)) t) = _
    simp [HandleSeparation.sidePoint, HandleSeparation.sideClock, HandleCW.edgeSide,
      boundaryImage, boundaryPoint, m]
  have hLb (t : unitInterval) : Lb t = boundaryImage g (m + 1 + t.val) := by
    change projection g (HandleSeparation.sidePoint (HandleCW.edgeSide (i, 1)) t) = _
    simp [HandleSeparation.sidePoint, HandleSeparation.sideClock, HandleCW.edgeSide,
      boundaryImage, boundaryPoint, m]
  have oLb := hover Lb (complexBoundaryPath g (m + 1) (m + 2))
    (fun t => m + 1 + t.val) (fun t => m + 1 + (m + 2 - (m + 1)) * t.val)
    hLb (fun _ => rfl) (fun t => by congr 1; ring)
  have oLa := hover La (complexBoundaryPath g (m + 3) (m + 2))
    (fun t => m + t.val) (fun t => m + 3 + (m + 2 - (m + 3)) * t.val)
    hLa (fun _ => rfl) (fun t => by
      convert paired_a i t using 2
      dsimp only [m]
      ring)
  have oGa := hover Ga (complexBoundaryPath g (m + 1) (m + 1 / 2))
    (fun t => m + 1 + (m + 1 / 2 - (m + 1)) * t.val)
    (fun t => m + 1 + (m + 1 / 2 - (m + 1)) * t.val)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have oGa' := hover Ga (complexBoundaryPath g (m + 2) (m + 5 / 2))
    (fun t => m + 1 + (m + 1 / 2 - (m + 1)) * t.val)
    (fun t => m + 2 + (m + 5 / 2 - (m + 2)) * t.val)
    (fun _ => rfl) (fun _ => rfl) (fun t => by
      convert paired_a i ⟨1 - t.val / 2,
        by linarith [t.property.2], by linarith [t.property.1]⟩ using 2 <;>
        dsimp only [m] <;> ring)
  have oGb := hover Gb (complexBoundaryPath g (m + 2) (m + 3 / 2))
    (fun t => m + 2 + (m + 3 / 2 - (m + 2)) * t.val)
    (fun t => m + 2 + (m + 3 / 2 - (m + 2)) * t.val)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have oGb' := hover Gb (complexBoundaryPath g (m + 3) (m + 7 / 2))
    (fun t => m + 2 + (m + 3 / 2 - (m + 2)) * t.val)
    (fun t => m + 3 + (m + 7 / 2 - (m + 3)) * t.val)
    (fun _ => rfl) (fun _ => rfl) (fun t => by
      convert paired_b i ⟨1 - t.val / 2,
        by linarith [t.property.2], by linarith [t.property.1]⟩ using 2 <;>
        dsimp only [m] <;> ring)
  have hA1 : A1.Homotopic (R1.trans Ga) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 1 / 2))
      ((complexRadialPath g (m + 1)).trans (complexBoundaryPath g (m + 1) (m + 1 / 2)))
      (hray _) (projected_trans R1 Ga _ _ oR1 oGa)
  have hA2 : A2.Homotopic (Ga.symm.trans R2.symm) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 5 / 2)).symm
      ((complexBoundaryPath g (m + 2) (m + 5 / 2)).symm.trans (complexRadialPath g (m + 2)).symm)
      (projected_symm (radialPath g (m + 5 / 2)) _ (hray _))
      (projected_trans _ _ _ _ (projected_symm Ga _ oGa') (projected_symm R2 _ oR2))
  have hR2s : R2.symm.Homotopic (Lb.symm.trans R1.symm) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 2)).symm
      ((complexBoundaryPath g (m + 1) (m + 2)).symm.trans (complexRadialPath g (m + 1)).symm)
      (projected_symm R2 _ oR2)
      (projected_trans _ _ _ _ (projected_symm Lb _ oLb) (projected_symm R1 _ oR1))
  have hR2 : R2.Homotopic (R1.trans Lb) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 2))
      ((complexRadialPath g (m + 1)).trans (complexBoundaryPath g (m + 1) (m + 2)))
      oR2 (projected_trans R1 Lb _ _ oR1 oLb)
  have hB1 : B1.Homotopic (R2.trans Gb) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 3 / 2))
      ((complexRadialPath g (m + 2)).trans (complexBoundaryPath g (m + 2) (m + 3 / 2)))
      (hray _) (projected_trans R2 Gb _ _ oR2 oGb)
  have hB2 : B2.Homotopic (Gb.symm.trans R3.symm) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 7 / 2)).symm
      ((complexBoundaryPath g (m + 3) (m + 7 / 2)).symm.trans (complexRadialPath g (m + 3)).symm)
      (projected_symm (radialPath g (m + 7 / 2)) _ (hray _))
      (projected_trans _ _ _ _ (projected_symm Gb _ oGb') (projected_symm R3 _ oR3))
  have hR3s : R3.symm.Homotopic (La.trans R2.symm) :=
    projected_paths_homotopic _ _ (complexRadialPath g (m + 3)).symm
      ((complexBoundaryPath g (m + 3) (m + 2)).trans (complexRadialPath g (m + 2)).symm)
      (projected_symm R3 _ oR3) (projected_trans La _ _ _ oLa (projected_symm R2 _ oR2))
  have eA1 := Path.Homotopic.Quotient.eq.mpr hA1
  have eA2 := Path.Homotopic.Quotient.eq.mpr hA2
  have eB1 := Path.Homotopic.Quotient.eq.mpr hB1
  have eB2 := Path.Homotopic.Quotient.eq.mpr hB2
  have eR2 := Path.Homotopic.Quotient.eq.mpr hR2
  have eR2s := Path.Homotopic.Quotient.eq.mpr hR2s
  have eR3s := Path.Homotopic.Quotient.eq.mpr hR3s
  change Path.Homotopic.Quotient.mk (R1.symm.trans ((A1.trans A2).trans R1)) =
      Path.Homotopic.Quotient.mk Lb.symm ∧
    Path.Homotopic.Quotient.mk (R1.symm.trans ((B1.trans B2).trans R1)) =
      Path.Homotopic.Quotient.mk (Lb.trans (La.trans Lb.symm))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    at eA1 eA2 eB1 eB2 eR2 eR2s eR3s ⊢
  constructor
  · rw [eA1, eA2, eR2s]
    simp only [Path.Homotopic.Quotient.trans_assoc, quotient_cancel, quotient_cancel',
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  · rw [eB1, eB2, eR3s, eR2s, eR2]
    simp only [Path.Homotopic.Quotient.trans_assoc, quotient_cancel, quotient_cancel',
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

end LowDimensionalTopology.Geometry.Surfaces.HandleChord
