/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ChartPositiveWindingOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleChordChartInverse

/-! Orientation of the topological polygon comparison from the actual
sense condition of each canonical family. No differentiability of the
polygon inverse or of the side identifications is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open TauCeti Metric HandlePresentation Auxiliary.Analysis LiZhongQC

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {p : X} {q : Y} {hg : 0 < g}

private theorem OriginalOrientedCanonicalCut.center_winding
    (D : OriginalOrientedCanonicalCut R g hg p) (A : OpenPartialHomeomorph ℂ X)
    (ha : A.source = ball 0 1) (hA : ∀ z ∈ ball 0 1, A z = originalCanonicalCutPlane D.polygon z)
    (χ : OpenPartialHomeomorph X ℂ) (hχ : χ ∈ R.toRiemannAtlas.charts)
    (h0 : A 0 ∈ χ.source) :
    HasPositiveLocalWindingAt (A.trans χ) 0 := by
  let F := originalCanonicalCutPlane D.polygon
  let P := A.trans χ
  let U := ball (0 : ℂ) 1 ∩ F ⁻¹' χ.source
  have ho : IsOpen U := isOpen_ball.inter (χ.open_source.preimage F.continuous)
  have hz : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hU : (0 : ℂ) ∈ U := ⟨hz, by
    change originalCanonicalCutPlane D.polygon 0 ∈ χ.source
    rwa [← hA 0 hz]⟩
  have hs : U ⊆ P.source := by
    intro x hx
    exact ⟨show x ∈ A.source by rw [ha]; exact hx.1, show A x ∈ χ.source from (hA x hx.1).symm ▸ hx.2⟩
  have he : EqOn (fun z => χ (F z)) P U := fun x hx => congrArg χ (hA x hx.1).symm
  have hc : ContinuousOn (fun z => χ (F z)) U := (P.continuousOn.mono hs).congr he
  have hi : InjOn (fun z => χ (F z)) U := by
    intro x hx y hy h
    exact P.injOn (hs hx) (hs hy) ((he hx).symm.trans (h.trans (he hy)))
  have hw : HasPositiveLocalWindingAt (fun z => χ (F z)) 0 :=
    rc_hloc_of_sensePreserving ho hc hi (D.positive χ hχ) hU
  exact hw.congr_on ho hU he

private theorem open_sheet_restrict
    (A : OpenPartialHomeomorph ℂ X) {V : Set ℂ} (hV : IsOpen V) (hs : V ⊆ A.source) :
    IsOpenEmbedding (fun z : V => A z.val) := by
  let j : V → A.source := fun z => ⟨z.val, hs z.property⟩
  have hj := IsOpenEmbedding.of_comp j A.open_source.isOpenEmbedding_subtypeVal
    hV.isOpenEmbedding_subtypeVal
  exact A.isOpenEmbedding_restrict.comp hj

set_option backward.isDefEq.respectTransparency false in
private theorem OriginalOrientedCanonicalCut.positive_sheet
    (D : OriginalOrientedCanonicalCut R g hg p) (A : OpenPartialHomeomorph ℂ X)
    (ha : A.source = ball 0 1) (hA : ∀ z ∈ ball 0 1, A z = originalCanonicalCutPlane D.polygon z)
    {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∈ V) (hs : V ⊆ A.source)
    (ht : let := R.toRiemannAtlas.toChartedSpace
      ∀ z ∈ V, A z ∈ (chartAt ℂ (A 0)).source) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let u : V := ⟨0, h0⟩
    (open_sheet_restrict A hV hs).localOrientationEquiv u 2
      ((hV.isOpenEmbedding_subtypeVal.localOrientationEquiv u 2).symm
        (complexStandardLocalOrientation 0)) =
      R.toRiemannSurface.complexHomologicalOrientation (A 0) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let u : V := ⟨0, h0⟩
  let χ := chartAt ℂ (A 0)
  let P := A.trans χ
  have hχ := D.center_winding A ha hA χ (chart_mem_atlas ℂ (A 0)) (ht 0 h0)
  have hsP : V ⊆ P.source := fun z hz => ⟨hs hz, ht z hz⟩
  let o := (hV.isOpenEmbedding_subtypeVal.localOrientationEquiv u 2).symm
    (complexStandardLocalOrientation 0)
  apply localOrientation_of_open_sheet_positive_chart R.toRiemannSurface
    (fun z : V => A z.val) (open_sheet_restrict A hV hs) u o
  refine ⟨open_sheet_restrict P hV hsP, ?_⟩
  have he := partialHomeomorphLocalOrientationEquiv_sheet P Subtype.val
    hV.isOpenEmbedding_subtypeVal (fun z => hsP z.property) u o
  have hv : hV.isOpenEmbedding_subtypeVal.localOrientationEquiv u 2 o =
      complexStandardLocalOrientation 0 := Equiv.apply_symm_apply _ _
  rw [hv] at he
  exact he.symm.trans (partialHomeomorphLocalOrientationEquiv_of_positive_winding P 0 (hsP h0) hχ)

set_option backward.isDefEq.respectTransparency false in
/-- The literal polygon comparison has the positive sign at an actual
common centre. The two markings may use different original complex atlases. -/
theorem OriginalOrientedCanonicalCut.comparison_positive_at_center
    (D : OriginalOrientedCanonicalCut R g hg p) (E : OriginalOrientedCanonicalCut S g hg q) :
    let := R.t2Space
    let := S.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    let f := D.polygon.trans E.polygon.symm
    ∃ x, f.isOpenEmbedding.localOrientationEquiv x 2
      (R.toRiemannSurface.complexHomologicalOrientation x) =
      S.toRiemannSurface.complexHomologicalOrientation (f x) := by
  let := R.t2Space
  let := S.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let f := D.polygon.trans E.polygon.symm
  obtain ⟨e, he, he', _⟩ := HandleChord.exists_chord_chart_germs_with_inverse ⟨0, hg⟩
  let A := e.symm.trans D.polygon.symm.toOpenPartialHomeomorph
  let B := A.trans f.toOpenPartialHomeomorph
  have ha : A.source = ball 0 1 := by simp [A, he]
  have hb : B.source = ball 0 1 := by simp [B, ha]
  have hA (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : A z = originalCanonicalCutPlane D.polygon z :=
    congrArg D.polygon.symm (he' z hz)
  have hB (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : B z = originalCanonicalCutPlane E.polygon z := by
    change E.polygon.symm (D.polygon (D.polygon.symm (e.symm z))) = _
    rw [D.polygon.apply_symm_apply, he' z hz]
    rfl
  let V := (A.trans (chartAt ℂ (A 0))).source ∩ (B.trans (chartAt ℂ (B 0))).source
  have hV : IsOpen V := OpenPartialHomeomorph.open_source _ |>.inter
    (OpenPartialHomeomorph.open_source _)
  have h0 : (0 : ℂ) ∈ V :=
    ⟨⟨show (0 : ℂ) ∈ A.source by rw [ha]; exact mem_ball_self one_pos,
      mem_chart_source ℂ (A 0)⟩,
     ⟨show (0 : ℂ) ∈ B.source by rw [hb]; exact mem_ball_self one_pos,
      mem_chart_source ℂ (B 0)⟩⟩
  have hVA : V ⊆ A.source := fun _ hz => hz.1.1
  have hVB : V ⊆ B.source := fun _ hz => hz.2.1
  have hs := D.positive_sheet A ha hA hV h0 hVA (fun _ hz => hz.1.2)
  have ht := E.positive_sheet B hb hB hV h0 hVB (fun _ hz => hz.2.2)
  let u : V := ⟨0, h0⟩
  let o := (hV.isOpenEmbedding_subtypeVal.localOrientationEquiv u 2).symm
    (complexStandardLocalOrientation 0)
  refine ⟨A 0, ?_⟩
  change f.isOpenEmbedding.localOrientationEquiv (A 0) 2 _ = _
  rw [← hs]
  change ((open_sheet_restrict A hV hVA).localOrientationEquiv u 2 |>.trans
    (f.isOpenEmbedding.localOrientationEquiv (A 0) 2)) o = _
  rw [IsOpenEmbedding.localOrientationEquiv_trans]
  exact ht


end LowDimensionalTopology.Geometry.Surfaces
