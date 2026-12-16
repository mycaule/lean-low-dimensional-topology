/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingDenseLocalWinding
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveAnnularCoordinateCharts
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveAnnularFullTurnShear
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalPositiveDehnTwist
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S24_QuasiFuchsian

/-!
# Orientation of the original positive annular full turn

The actual twist is a positive shear in the given open annular coordinates
and the identity in the exterior. These two open sets are dense together;
the quadrilateral criterion consequently includes both fixed boundary circles.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis LiZhongQC

private theorem annularFullTurn_localWinding_interior
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (hopen : IsOpen (e '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hpos : IsOriginalPositiveAnnularChart R e)
    (a b : OpenPartialHomeomorph X ℂ) (ha : a ∈ R.toRiemannAtlas.charts)
    (hb : b ∈ R.toRiemannAtlas.charts) (z : ℂ) (hz : z ∈ a.target)
    (hy : a.symm z ∈ e '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})
    (hfy : dehnAmbientHomeomorph e he hopen (a.symm z) ∈ b.source) :
    HasPositiveLocalWindingAt (fun w => b (dehnAmbientHomeomorph e he hopen (a.symm w))) z := by
  let f := dehnAmbientHomeomorph e he hopen
  let H := originalAnnularCoordinatePlane e
  let S := originalAnnularFullTurnPlane
  obtain ⟨⟨s, t⟩, ht, hpoint⟩ := hy
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective s
  let w : ℂ := (t : ℝ) + (θ : ℂ) * Complex.I
  have hwre : w.re = (t : ℝ) := by simp [w]
  have hwim : w.im = θ := by simp [w]
  have hHw : H w = a.symm z := by
    rw [← hpoint]
    simp only [H, originalAnnularCoordinatePlane, hwre, hwim, hθ, Set.projIcc_val]
  let C₀ := originalAnnularCoordinateChart e he θ a
  have hw₀ : w ∈ C₀.source := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa only [hwre] using ht.1
    · simpa only [hwre] using ht.2
    · rw [hwim]
      exact isLocalHomeomorph_circleExp.self_mem_localInverseAt_target
    · change H w ∈ a.source
      rw [hHw]
      exact a.map_target hz
  have hC₀w : C₀ w = z := by
    change a (H w) = z
    rw [hHw, a.right_inv hz]
  have hz₀ : z ∈ C₀.target := hC₀w ▸ C₀.map_source hw₀
  have hC₀inv : C₀.symm z = w := by
    rw [← hC₀w]
    exact C₀.left_inv hw₀
  have hHSw : H (S w) = f (a.symm z) := by
    rw [← hHw]
    exact (dehnAmbientHomeomorph_originalAnnularCoordinatePlane e he hopen w
      (by rw [hwre]; exact t.property)).symm
  let C₁ := originalAnnularCoordinateChart e he (S w).im b
  have hw₁ : S w ∈ C₁.source := by
    refine ⟨⟨?_, ?_, isLocalHomeomorph_circleExp.self_mem_localInverseAt_target⟩, ?_⟩
    · simpa only [S, originalAnnularFullTurnPlane_re, hwre] using ht.1
    · simpa only [S, originalAnnularFullTurnPlane_re, hwre] using ht.2
    · change H (S w) ∈ b.source
      rw [hHSw]
      exact hfy
  have hC₀pos : HasPositiveLocalWindingAt C₀ w :=
    originalAnnularCoordinateChart_positiveLocalWinding R e he hpos θ a ha w hw₀
  have hInv : HasPositiveLocalWindingAt C₀.symm z := by
    simpa only [hC₀w] using hC₀pos.localInverse hw₀
  let B : ℂ → ℂ := S ∘ C₀.symm
  have hBpos : HasPositiveLocalWindingAt B z :=
    hInv.comp (by rw [hC₀inv]; exact originalAnnularFullTurnPlane_positiveLocalWinding w)
      C₀.open_target hz₀ C₀.symm.continuousOn C₀.symm.injOn
      isOpen_univ (mem_univ _) originalAnnularFullTurnPlane_continuous.continuousOn
      originalAnnularFullTurnPlane_injective.injOn
  have hBc : ContinuousOn B C₀.target :=
    originalAnnularFullTurnPlane_continuous.comp_continuousOn C₀.symm.continuousOn
  have hBi : InjOn B C₀.target := by
    intro u hu v hv huv
    exact C₀.symm.injOn hu hv (originalAnnularFullTurnPlane_injective huv)
  have hBz : B z = S w := congrArg S hC₀inv
  have hC₁pos : HasPositiveLocalWindingAt C₁ (B z) := by
    rw [hBz]
    exact originalAnnularCoordinateChart_positiveLocalWinding R e he hpos (S w).im b hb
      (S w) hw₁
  have hcomp : HasPositiveLocalWindingAt (C₁ ∘ B) z :=
    hBpos.comp hC₁pos C₀.open_target hz₀ hBc hBi C₁.open_source
      (hBz.symm ▸ hw₁) C₁.continuousOn C₁.injOn
  apply hcomp.congr_on C₀.open_target hz₀
  intro v hv
  have hv₀ : C₀.symm v ∈ C₀.source := C₀.map_target hv
  have hreal : (C₀.symm v).re ∈ Icc (0 : ℝ) 1 := ⟨hv₀.1.1.le, hv₀.1.2.1.le⟩
  have hphys : H (C₀.symm v) = a.symm v := by
    calc
      H (C₀.symm v) = a.symm (a (H (C₀.symm v))) := (a.left_inv hv₀.2).symm
      _ = a.symm v := congrArg a.symm (C₀.right_inv hv)
  change b (H (S (C₀.symm v))) = b (f (a.symm v))
  have hturn : f (H (C₀.symm v)) = H (S (C₀.symm v)) :=
    dehnAmbientHomeomorph_originalAnnularCoordinatePlane e he hopen (C₀.symm v) hreal
  exact congrArg b (hturn.symm.trans (congrArg f hphys))

private theorem annularFullTurn_localWinding_exterior
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (he : Topology.IsClosedEmbedding e)
    (hopen : IsOpen (e '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a b : OpenPartialHomeomorph X ℂ) (ha : a ∈ R.toRiemannAtlas.charts)
    (hb : b ∈ R.toRiemannAtlas.charts) (z : ℂ) (hz : z ∈ a.target)
    (hy : a.symm z ∉ range e)
    (hfy : dehnAmbientHomeomorph e he hopen (a.symm z) ∈ b.source) :
    HasPositiveLocalWindingAt (fun w => b (dehnAmbientHomeomorph e he hopen (a.symm w))) z := by
  let T := a.symm.trans b
  have hEq := dehnAmbientHomeomorph_apply_not_mem e he hopen hy
  have hyb : a.symm z ∈ b.source := hEq ▸ hfy
  have hzT : z ∈ T.source := ⟨hz, hyb⟩
  have hTd : DifferentiableOn ℂ T T.source := fun w hw =>
    ((R.toRiemannAtlas.compatible a ha b hb) w hw).differentiableAt.differentiableWithinAt
  have hK : IsKQC T T.source 1 := isKQC_one_of_conformal T.open_source
    ⟨hTd, T.injOn, T.image_source_eq_target⟩
  have hTpos : HasPositiveLocalWindingAt T z := qcl_r_hloc_of_isKQC hK hzT
  let W := a.target ∩ a.symm ⁻¹' ((range e)ᶜ ∩ b.source)
  have hW : IsOpen W :=
    a.isOpen_inter_preimage_symm (he.isClosed_range.isOpen_compl.inter b.open_source)
  have hzW : z ∈ W := ⟨hz, hy, hyb⟩
  apply hTpos.congr_on hW hzW
  intro w hw
  change b (a.symm w) = b (dehnAmbientHomeomorph e he hopen (a.symm w))
  rw [dehnAmbientHomeomorph_apply_not_mem e he hopen hw.2.1]

/-- The actual full turn of every given positive original annular chart
preserves the original orientation, including both fixed boundary circles. -/
theorem positiveAnnularFullTurnOrientation
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    ∀ (e : Circle × unitInterval → X) (he : Topology.IsClosedEmbedding e)
      (hopen : IsOpen (e '' {p : Circle × unitInterval |
        0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})),
      IsOriginalPositiveAnnularChart R e →
        letI := R.toRiemannAtlas.toChartedSpace
        LiZhongQC.IsOrientationPreservingRS (dehnAmbientHomeomorph e he hopen) := by
  intro e he hopen hpos
  let := R.toRiemannAtlas.toChartedSpace
  intro x
  let f := dehnAmbientHomeomorph e he hopen
  let a := chartAt ℂ x
  let b := chartAt ℂ (f x)
  let F := localMapExpr f x
  let D := localMapDomain f x
  have ha : a ∈ R.toRiemannAtlas.charts := chart_mem_atlas ℂ x
  have hb : b ∈ R.toRiemannAtlas.charts := chart_mem_atlas ℂ (f x)
  have hD : IsOpen D := s23_localMapDomain_isOpen f.continuous x
  have hFc : ContinuousOn F D := b.continuousOn.comp
    (f.continuous.comp_continuousOn (a.symm.continuousOn.mono inter_subset_left))
    (fun _ hz => hz.2)
  have hFi : InjOn F D := by
    intro z hz w hw heq
    exact a.symm.injOn hz.1 hw.1 (f.injective (b.injOn hz.2 hw.2 heq))
  have hdense := originalAnnulusInterior_union_exterior_dense he.continuous
  apply isSensePreserving_of_dense_positiveLocalWinding hD hFc hFi
  intro z hz
  apply _root_.mem_closure_iff.mpr
  intro U hU hzU
  let O := a.source ∩ a ⁻¹' (U ∩ D)
  have hO : IsOpen O := a.isOpen_inter_preimage (hU.inter hD)
  have hyO : a.symm z ∈ O := by
    refine ⟨a.map_target hz.1, ?_⟩
    change a (a.symm z) ∈ U ∩ D
    rw [a.right_inv hz.1]
    exact ⟨hzU, hz⟩
  obtain ⟨y, hy, hygood⟩ := _root_.mem_closure_iff.mp (hdense (a.symm z)) O hO hyO
  refine ⟨a y, hy.2.1, ?_⟩
  rcases hygood with hyin | hyout
  · apply annularFullTurn_localWinding_interior R e he hopen hpos a b ha hb
      (a y) hy.2.2.1 ?_ hy.2.2.2
    simpa only [a.left_inv hy.1] using hyin
  · apply annularFullTurn_localWinding_exterior R e he hopen a b ha hb
      (a y) hy.2.2.1 ?_ hy.2.2.2
    simpa only [a.left_inv hy.1, mem_compl_iff] using hyout

end LowDimensionalTopology.Geometry.Surfaces
