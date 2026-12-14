/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHandleCenterChart
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SmoothComplexOrientationTransport
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.HomeomorphLocalOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology CategoryTheory
open scoped ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
open HandlePresentation

def handleDiscReflection (z : Disc) : Disc :=
  ⟨conj z.val, mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp z.property)⟩

theorem handleDiscReflection_boundary (r : ℝ) :
    handleDiscReflection (handleBoundaryPoint r) = handleBoundaryPoint (1 - r) := by
  apply Subtype.ext
  change conj (Circle.exp (2 * Real.pi * r) : ℂ) = (Circle.exp (2 * Real.pi * (1 - r)) : ℂ)
  have hconj : conj (Circle.exp (2 * Real.pi * r) : ℂ) =
      (Circle.exp (-(2 * Real.pi * r)) : ℂ) := by
    simp only [Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  rw [hconj]
  apply congrArg (fun z : Circle => (z : ℂ))
  apply Circle.exp_eq_exp.mpr
  refine ⟨-1, ?_⟩
  push_cast
  ring

theorem handleDiscReflection_rel {g : ℕ} {z w : Disc}
    (h : CanonicalHandleIdent g z w) :
    projection g (handleDiscReflection z) = projection g (handleDiscReflection w) := by
  cases h with
  | a t i =>
    have hi := i.isLt
    let k : Fin g := ⟨g - 1 - i.val, by omega⟩
    have hik : (k.val : ℝ) = (g : ℝ) - 1 - i.val := by
      have hn : k.val + 1 + i.val = g := by dsimp [k]; omega
      have hreal : (k.val : ℝ) + 1 + i.val = g := by exact_mod_cast hn
      linarith
    rw [handleDiscReflection_boundary, handleDiscReflection_boundary]
    have h1 : 1 - (4 * (i.val : ℝ) + t.val) / (4 * (g : ℝ)) =
        (4 * (k.val : ℝ) + 4 - t.val) / (4 * (g : ℝ)) := by
      rw [hik]
      have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      field_simp
      ring
    have h2 : 1 - (4 * (i.val : ℝ) + 3 - t.val) / (4 * (g : ℝ)) =
        (4 * (k.val : ℝ) + 1 + t.val) / (4 * (g : ℝ)) := by
      rw [hik]
      have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      field_simp
      ring
    rw [h1, h2]
    exact (Quot.sound (CanonicalHandleIdent.b t k)).symm
  | b t i =>
    have hi := i.isLt
    let k : Fin g := ⟨g - 1 - i.val, by omega⟩
    have hik : (k.val : ℝ) = (g : ℝ) - 1 - i.val := by
      have hn : k.val + 1 + i.val = g := by dsimp [k]; omega
      have hreal : (k.val : ℝ) + 1 + i.val = g := by exact_mod_cast hn
      linarith
    rw [handleDiscReflection_boundary, handleDiscReflection_boundary]
    have h1 : 1 - (4 * (i.val : ℝ) + 1 + t.val) / (4 * (g : ℝ)) =
        (4 * (k.val : ℝ) + 3 - t.val) / (4 * (g : ℝ)) := by
      rw [hik]
      have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      field_simp
      ring
    have h2 : 1 - (4 * (i.val : ℝ) + 4 - t.val) / (4 * (g : ℝ)) =
        (4 * (k.val : ℝ) + t.val) / (4 * (g : ℝ)) := by
      rw [hik]
      have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      field_simp
      ring
    rw [h1, h2]
    exact (Quot.sound (CanonicalHandleIdent.a t k)).symm

/-- Reflection of the literal commutator polygon descends to its unchanged
handle quotient. Every paired edge is sent to the reversed paired edge of
the reversed handle, including both endpoints. -/
def handlePolygonReflection (g : ℕ) : PolygonQuotient g ≃ₜ PolygonQuotient g := by
  let f : PolygonQuotient g → PolygonQuotient g :=
    Quot.lift (fun z => projection g (handleDiscReflection z)) (fun _ _ h => handleDiscReflection_rel h)
  have hff (z : PolygonQuotient g) : f (f z) = z := by
    induction z using Quot.ind with | _ z =>
    change projection g (handleDiscReflection (handleDiscReflection z)) = projection g z
    congr 1
    exact Subtype.ext (Complex.conj_conj z.val)
  have hc : Continuous f := continuous_quot_lift _
    ((projection_continuous g).comp ((Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _))
  exact ⟨⟨f, f, hff, hff⟩, hc, hc⟩

@[simp]
theorem handlePolygonReflection_projection (g : ℕ) (z : Disc) :
    handlePolygonReflection g (projection g z) =
      projection g ⟨conj z.val, mem_closedBall_zero_iff.mpr (by
        simpa using mem_closedBall_zero_iff.mp z.property)⟩ := rfl

@[simp]
theorem handlePolygonReflection_center (g : ℕ) : handlePolygonReflection g (center g) = center g := by
  rw [HandlePresentation.center, handlePolygonReflection_projection]
  congr 1
  exact Subtype.ext (by simp [zeroDisc])

open TauCeti

set_option backward.isDefEq.respectTransparency false in
/-- Negative determinant in one actual topological chart prevents a
homeomorphism from preserving a global homological orientation. The chart
need not belong to a smooth atlas. -/
theorem not_preserves_homologicalOrientation_of_fixed_negative_chart
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (o : HomologicalOrientation X ℂ 2) (J : X ≃ₜ X) (x : X) (hx : J x = x)
    (φ : OpenPartialHomeomorph X ℂ) (hxφ : x ∈ φ.source)
    (L : ℂ →L[ℝ] ℂ) (hder : HasFDerivAt (φ ∘ J ∘ φ.symm) L (φ x))
    (hdet : L.det < 0) : o.comap J.isOpenEmbedding ≠ o := by
  intro hor
  let f := ContinuousMap.ofClass J
  have hpre : f ⁻¹' {x} ⊆ {x} := fun z hz => J.injective (hz.trans hx.symm)
  have hm := φ.localHomologyMap_restrict_localOrientationOfOrientedChart
    Complex.basisOneI.orientation Complex.finrank_real_complex φ f hxφ
    (hx.symm ▸ hxφ) isOpen_univ (mem_univ x) (fun _ _ he => J.injective he) hder hdet.ne
  rw [sign_neg hdet, SignType.coe_neg_one, neg_one_zsmul] at hm
  have hexc := isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
    ⟨x, mem_univ x⟩ (φ.localOrientationOfOrientedChart hxφ
      Complex.basisOneI.orientation Complex.finrank_real_complex) (fun _ hz => Subtype.ext hz)
  have hm' : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hpre 2
      (φ.localOrientationOfOrientedChart hxφ Complex.basisOneI.orientation Complex.finrank_real_complex).val =
      -(φ.localOrientationOfOrientedChart hxφ Complex.basisOneI.orientation Complex.finrank_real_complex).val := by
    have hmk : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
        (S := {x}) (T := {J x}) (fun z hz => J.injective hz) 2
        (φ.localOrientationOfOrientedChart hxφ Complex.basisOneI.orientation Complex.finrank_real_complex).val =
        -(φ.localOrientationOfOrientedChart (hx.symm ▸ hxφ)
          Complex.basisOneI.orientation Complex.finrank_real_complex).val := by
      conv_lhs => rw [← hexc, ← ConcreteCategory.comp_apply]
      exact (ConcreteCategory.congr_hom (localHomologyMap_comp _ _ f _ _ 2) _).trans hm
    have hfixed (y : X) (hy : J x = y) :
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
          (S := {x}) (T := {y}) (fun z hz => J.injective (hz.trans hy.symm)) 2
          (φ.localOrientationOfOrientedChart hxφ Complex.basisOneI.orientation Complex.finrank_real_complex).val =
          -(φ.localOrientationOfOrientedChart (hy.symm ▸ (hx.symm ▸ hxφ))
            Complex.basisOneI.orientation Complex.finrank_real_complex).val := by
      subst y
      exact hmk
    exact hfixed x hx
  have hfix := HomologicalOrientation.localOrientationEquiv_comap_apply o J.isOpenEmbedding x
  rw [hor] at hfix
  have hfix' := congrArg Subtype.val hfix
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom] at hfix'
  have ho : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hpre 2 (o x).val = (o x).val := by
    have hfixed (y : X) (hy : J x = y) :
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
          (S := {x}) (T := {y}) (fun z hz => J.injective (hz.trans hy.symm)) 2
          (o x).val = (o y).val := by
      subst y
      exact hfix'
    exact hfixed x hx
  let z := φ.localOrientationOfOrientedChart hxφ Complex.basisOneI.orientation Complex.finrank_real_complex
  have hi := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hxφ
  rw [Complex.finrank_real_complex] at hi
  rcases IsLocalOrientation.eq_or_eq_neg hi z.property (o x).property with hp | hn
  · have hbad := hm'
    change localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hpre 2 z.val = -z.val at hbad
    rw [hp] at ho
    rw [ho] at hbad
    exact IsLocalOrientation.neg_ne hi z.property hbad.symm
  · have hbad := hm'
    change localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f hpre 2 z.val = -z.val at hbad
    rw [hn, map_neg, hbad, neg_neg] at ho
    exact IsLocalOrientation.neg_ne hi z.property ho.symm

/-- Every original positive-genus closed surface admits an actual
orientation-reversing topological reflection, produced from its literal
handle model. No smooth or orientation premise is supplied. -/
theorem ClosedRiemannSurface.exists_orientation_reversing_homeomorph
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 0 < g) (hgenus : R.HasGenus g) :
    ∃ J : X ≃ₜ X,
      let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      R.toRiemannSurface.complexHomologicalOrientation.comap J.isOpenEmbedding ≠
        R.toRiemannSurface.complexHomologicalOrientation := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  have hpoly : Nonempty (X ≃ₜ PolygonQuotient g) := by
    cases g with
    | zero => omega
    | succ k => exact hgenus
  obtain ⟨e⟩ := hpoly
  obtain ⟨c, hct, hc, _hsrc⟩ := HandleChord.exists_center_chart g
  let J := e.trans ((handlePolygonReflection g).trans e.symm)
  let x : X := e.symm (HandlePresentation.center g)
  let φ := e.toOpenPartialHomeomorph.trans c
  have hc0 := hc zeroDisc (by simp [zeroDisc])
  have hx : J x = x := by simp [J, x]
  have hxφ : x ∈ φ.source := by
    change x ∈ univ ∧ e x ∈ c.source
    simp only [mem_univ, true_and, x, e.apply_symm_apply]
    exact hc0.1
  have hφx : φ x = 0 := by
    change c (e (e.symm (HandlePresentation.center g))) = 0
    rw [e.apply_symm_apply]
    exact hc0.2
  have hclamp (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      c.symm w = projection g (HandleCW.closedDiscClamp w) := by
    have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hnorm : ‖(HandleCW.closedDiscClamp w).val‖ < 1 := by
      rw [HandleCW.closedDiscClamp_eq_of_norm_le hn.le]
      exact hn
    have hs := hc (HandleCW.closedDiscClamp w) hnorm
    have hv : c (projection g (HandleCW.closedDiscClamp w)) = w :=
      hs.2.trans (HandleCW.closedDiscClamp_eq_of_norm_le hn.le)
    exact (congrArg c.symm hv.symm).trans (c.left_inv hs.1)
  have hloc : ∀ w ∈ ball (0 : ℂ) 1, (φ ∘ J ∘ φ.symm) w = conj w := by
    intro w hw
    have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    change c (e (e.symm (handlePolygonReflection g (e (e.symm (c.symm w)))))) = conj w
    simp only [e.apply_symm_apply]
    rw [hclamp w hw, handlePolygonReflection_projection]
    have hreflect : ‖conj (HandleCW.closedDiscClamp w).val‖ < 1 := by
      rw [Complex.norm_conj, HandleCW.closedDiscClamp_eq_of_norm_le hn.le]
      exact hn
    exact (hc _ hreflect).2.trans (congrArg conj (HandleCW.closedDiscClamp_eq_of_norm_le hn.le))
  have hder : HasFDerivAt (φ ∘ J ∘ φ.symm) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ x) := by
    rw [hφx]
    apply (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq
    exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hloc
  have hdet : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0 := by
    change LinearMap.det Complex.conjAe.toLinearEquiv.toLinearMap < 0
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Complex.toMatrix_conjAe]
    norm_num [Matrix.det_fin_two]
  exact ⟨J, not_preserves_homologicalOrientation_of_fixed_negative_chart
    R.toRiemannSurface.complexHomologicalOrientation J x hx φ hxφ _ hder hdet⟩

set_option backward.isDefEq.respectTransparency false in
/-- A topological map with reversed canonical homological orientation
cannot be homotopic to a positive smooth equivalence. Compactness is used
only for the actual homotopy-degree invariant. -/
theorem ClosedRiemannSurface.not_homotopic_positive_smooth_of_orientation_reversing
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (J : X ≃ₜ X)
    (hJ : let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      R.toRiemannSurface.complexHomologicalOrientation.comap J.isOpenEmbedding ≠
        R.toRiemannSurface.complexHomologicalOrientation)
    (F : Teichmuller.SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hF : Teichmuller.PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas F.toHomeomorph)
    (hh : ContinuousMap.Homotopic (ContinuousMap.ofClass J) (ContinuousMap.ofClass F.toHomeomorph)) :
    False := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let o := R.toRiemannSurface.complexHomologicalOrientation
  let G := J.trans F.toHomeomorph.symm
  have hG : (ContinuousMap.id X).Homotopic (ContinuousMap.ofClass G) := by
    have H := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass F.toHomeomorph.symm)).comp hh.symm
    have hid : (ContinuousMap.ofClass F.toHomeomorph.symm).comp (ContinuousMap.ofClass F.toHomeomorph) =
        ContinuousMap.id X := by ext x; exact F.toHomeomorph.symm_apply_apply x
    rw [hid] at H
    exact H
  have hdegree : o.degree o Complex.finrank_real_complex (ContinuousMap.ofClass G) = 1 := by
    obtain ⟨H⟩ := hG
    rw [← o.degree_eq_of_homotopy o Complex.finrank_real_complex Complex.finrank_real_complex
      H H.continuous.isProperMap, o.degree_id Complex.finrank_real_complex]
  have hGo := Auxiliary.Topology.homologicalOrientation_comap_eq_of_degree_one
    o Complex.finrank_real_complex G hdegree
  have hFo := F.comap_complexHomologicalOrientation hF
  have hFi := congrArg (fun a : HomologicalOrientation X ℂ 2 => a.comap F.toHomeomorph.symm.isOpenEmbedding) hFo
  rw [HomologicalOrientation.comap_symm_comap] at hFi
  change o.comap (J.trans F.toHomeomorph.symm).isOpenEmbedding = o at hGo
  have hGo' : (o.comap F.toHomeomorph.symm.isOpenEmbedding).comap J.isOpenEmbedding = o := by
    rw [HomologicalOrientation.comap_comap]
    exact hGo
  change o = o.comap F.toHomeomorph.symm.isOpenEmbedding at hFi
  rw [← hFi] at hGo'
  exact hJ hGo'

end LowDimensionalTopology.Geometry.Surfaces
