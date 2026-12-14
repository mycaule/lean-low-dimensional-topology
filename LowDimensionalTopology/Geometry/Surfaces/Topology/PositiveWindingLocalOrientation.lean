/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.PositiveWindingGermHomotopy
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OpenPartialLocalOrientation

/-! Positive local winding sends the standard local integral orientation
to the standard one. This applies to arbitrary homeomorphism germs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open TauCeti Auxiliary.Analysis
open scoped unitInterval

set_option backward.isDefEq.respectTransparency false in
private theorem localHomology_positive_iff
    {X : Type} [TopologicalSpace X] [T1Space X]
    (f : C(X, ℂ)) (hf : IsOpenEmbedding f) (x : X) (y : ℂ) (hy : f x = y)
    (o : LocalOrientation X x 2) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
        (S := {x}) (T := {y}) (fun _ h => hf.injective (h.trans hy.symm)) 2 o.val =
      (complexStandardLocalOrientation y).val ↔
      hf.localOrientationEquiv x 2 o = complexStandardLocalOrientation (f x) := by
  subst y
  rw [Subtype.ext_iff, IsOpenEmbedding.coe_localOrientationEquiv,
    localHomologyIsoOfIsOpenEmbedding_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sign on any actual complex chart is determined by the logarithmic
increment of small circles. In particular no differentiability is required. -/
theorem partialHomeomorphLocalOrientationEquiv_of_positive_winding
    (e : OpenPartialHomeomorph ℂ ℂ) (x : ℂ) (hx : x ∈ e.source)
    (hw : HasPositiveLocalWindingAt e x) :
    partialHomeomorphLocalOrientationEquiv e x hx (complexStandardLocalOrientation x) =
      complexStandardLocalOrientation (e x) := by
  obtain ⟨r, hr, hs, H, H0, H1, Hne⟩ :=
    hw.exists_pointed_homotopy e.open_source hx e.continuousOn e.injOn
  let U := Metric.ball x r
  let b : U := ⟨x, Metric.mem_ball_self hr⟩
  let i : U → ℂ := Subtype.val
  have hi : IsOpenEmbedding i := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let o := (hi.localOrientationEquiv b 2).symm (complexStandardLocalOrientation x)
  let q : C(U, ℂ) := ⟨e ∘ i, e.continuousOn.comp_continuous hi.continuous
    (fun z => hs z.property)⟩
  have hq : IsOpenEmbedding q := by
    let j : U → e.source := fun z => ⟨i z, hs z.property⟩
    have hj : IsOpenEmbedding j :=
      IsOpenEmbedding.of_comp j e.open_source.isOpenEmbedding_subtypeVal hi
    exact e.isOpenEmbedding_restrict.comp hj
  have heq := partialHomeomorphLocalOrientationEquiv_sheet e i hi (fun z => hs z.property) b o
  have ho : hi.localOrientationEquiv b 2 o = complexStandardLocalOrientation x :=
    Equiv.apply_symm_apply _ _
  rw [ho] at heq
  refine heq.trans ?_
  let a := e x - x
  let T := Homeomorph.addRight a
  let g : C(U, ℂ) := ⟨T ∘ i, T.continuous.comp hi.continuous⟩
  have hg : IsOpenEmbedding g := T.isOpenEmbedding.comp hi
  have hgb : g b = e x := by change x + (e x - x) = e x; abel
  have hT : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas
      complexPlaneRiemannSurface.toRiemannAtlas (fun z : ℂ => z + a) :=
    riemannAnalyticMap_of_contMDiff_ofManifold (contMDiff_id.add contMDiff_const)
  have ht := analyticOpenEmbedding_localOrientation_complex complexPlaneRiemannSurface
    complexPlaneRiemannSurface (fun z : ℂ => z + a) hT T.isOpenEmbedding x
  rw [complexPlane_complexHomologicalOrientation_eq_standard,
    complexPlane_complexHomologicalOrientation_eq_standard] at ht
  have hgpos : hg.localOrientationEquiv b 2 o = complexStandardLocalOrientation (g b) := by
    change (T.isOpenEmbedding.comp hi).localOrientationEquiv b 2 o = _
    rw [← IsOpenEmbedding.localOrientationEquiv_trans hi T.isOpenEmbedding]
    change T.isOpenEmbedding.localOrientationEquiv (i b) 2 (hi.localOrientationEquiv b 2 o) = _
    rw [ho]
    exact ht
  let HH : g.Homotopy q := ⟨H, H0, H1⟩
  have hh := (localHomology_positive_iff g hg b (e x) hgb o).mpr hgpos
  apply (localHomology_positive_iff q hq b (e x) rfl o).mp
  rw [← localHomologyMap_eq_of_homotopy _ HH
    (S := {b}) (T := {e x}) (fun t z hz h => hz (Subtype.ext (Hne t z h)))
    (fun _ h => hg.injective (h.trans hgb.symm))]
  exact hh


end LowDimensionalTopology.Geometry.Surfaces
