/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffProjectionLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorProductCover
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-! Actual annular clock comparisons for arbitrary original pants, through
the unchanged own Nielsen extension and its natural ambient projection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

/-- A genuine annular comparison and its actual SL covering square, for the
specified original pants and unchanged chosen-lift Nielsen extension. -/
structure OriginalPantsAnnularClockLift
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P) where
  E : ℝ
  r : ℝ
  x : ℝ
  hE : 1 < E
  hr : 0 < r
  hin : 1 + r < x
  hout : x + r < E
  homeomorph : PantsNielsenExtension M P z ≃ₜ MobiusDomainQuotient
    ((annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData).domain
  analytic : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
    (threeBoundaryQuotientRiemannSurface
      (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData).toRiemannAtlas homeomorph
  kernel_image : homeomorph '' pantsNielsenKernel M P z =
    threeBoundaryOpenCore (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)
  matrix : Matrix.SpecialLinearGroup (Fin 2) ℝ
  cover_square : ∀ u : ℍ,
    (threeBoundaryQuotientModel (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
      (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)).halfPlaneCover (matrix • u) =
        homeomorph ((pantsNielsenExtensionModel M P z).halfPlaneCover u)

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- This is constructed for every actual original pants, without a supplied
annular normalization, comparison map, or regularity of a curve clock. -/
theorem originalPants_exists_annular_clock_lift (hP : IsHyperbolicPairOfPants M P) :
    Nonempty (OriginalPantsAnnularClockLift M P z) := by
  obtain ⟨E, r, x, hE, hr, hin, hout, f, hf, hfk⟩ :=
    originalPants_exists_annular_whole_equivalence M P hP z
  let N := threeBoundaryQuotientModel (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  obtain ⟨A, hA⟩ := (pantsNielsenExtensionModel M P z).exists_analyticHomeomorph_realSL N f hf
  exact ⟨⟨E, r, x, hE, hr, hin, hout, f, hf, hfk, A, hA⟩⟩

namespace OriginalPantsAnnularClockLift
variable {M P z} (T : OriginalPantsAnnularClockLift M P z)

/-- The actual original annular target model carried by the comparison. -/
def model := threeBoundaryQuotientModel
  (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
  (annularPairReflectionDiscGroup_noElliptic T.E T.r T.x T.hE T.hr T.hin T.hout)

/-- The actual annular-to-original map, including the natural original
projection; it need not be injective on different boundary copies. -/
def project : C(MobiusDomainQuotient
    ((annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).domain, X) :=
  (pantsNielsenExtensionProjection M P z).comp ⟨T.homeomorph.symm, T.homeomorph.symm.continuous⟩

theorem project_analytic : RiemannAnalyticMap
    (threeBoundaryQuotientRiemannSurface
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).toRiemannAtlas
    R.toRiemannAtlas T.project :=
  (pantsNielsenExtensionProjection_analytic M P z).comp
    (riemannAnalyticMap_homeomorph_symm T.homeomorph T.analytic)

theorem project_kernel_image (hP : IsHyperbolicPairOfPants M P) :
    T.project '' threeBoundaryOpenCore
      (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
      (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin) = P := by
  rw [← T.kernel_image]
  change ((pantsNielsenExtensionProjection M P z) ∘ T.homeomorph.symm) ''
    (T.homeomorph '' pantsNielsenKernel M P z) = P
  rw [image_comp]
  have himage : T.homeomorph.symm '' (T.homeomorph '' pantsNielsenKernel M P z) = pantsNielsenKernel M P z := by
    rw [image_image]
    simp only [T.homeomorph.symm_apply_apply, Set.image_id']
  rw [himage]
  exact pantsNielsenExtensionProjection_kernel_image M P z hP

/-- Pull an actual annular half-plane point back to the original half-plane. -/
def lift (u : ℍ) : ℍ := T.matrix⁻¹ • u

theorem lift_isometry : Isometry T.lift := isometry_smul ℍ T.matrix⁻¹

/-- The unchanged original covering projection and the actual comparison
map commute at every half-plane point. -/
theorem lift_cover (u : ℍ) : M.halfPlaneCover (T.lift u) = T.project (T.model.halfPlaneCover u) := by
  change M.halfPlaneCover (T.matrix⁻¹ • u) =
    pantsNielsenExtensionProjection M P z (T.homeomorph.symm (T.model.halfPlaneCover u))
  rw [← pantsNielsenExtensionProjection_halfPlaneCover M P z]
  congr 1
  apply T.homeomorph.injective
  rw [T.homeomorph.apply_symm_apply]
  exact (T.cover_square (T.matrix⁻¹ • u)).symm.trans
    (congrArg T.model.halfPlaneCover (smul_inv_smul T.matrix u))

/-- Every complete genuine annular clock pulls back to a complete genuine
original clock, with its entire parameter retained. -/
theorem lift_clock {α : ℝ → ℍ} (hα : IsHGeodesicParam α) :
    IsHGeodesicParam (T.lift ∘ α) := by
  refine ⟨T.lift_isometry.comp hα.1, ?_⟩
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hα.2
  rw [range_comp, ← hL]
  obtain ⟨K, hK⟩ := realGL_image_hLine (Matrix.SpecialLinearGroup.mapGL ℝ T.matrix⁻¹) L
  simpa only [lift, Matrix.SpecialLinearGroup.mapGL_smul] using hK.symm ▸ K.isHLine

/-- All original two-point lift distances are exactly preserved. -/
theorem lift_dist (u v : ℍ) : dist (T.lift u) (T.lift v) = dist u v := T.lift_isometry.dist_eq _ _

/-- This whole-line image identity also applies to the actual reflected
same-cuff line and to both lines of an ordinary seam. -/
theorem lift_projected_image (A : Set ℍ) :
    M.halfPlaneCover '' (T.lift '' A) = T.project '' (T.model.halfPlaneCover '' A) := by
  rw [image_image, image_image]
  congr 1
  funext u
  exact T.lift_cover u

/-- Every literal annular mirror-product deck word gives an actual ambient
original deck transformation through the same true SL conjugation. -/
theorem mirrorProduct_ambient_deck (i j : Fin 3) (u : ℍ) :
    let S := annularPairReflectionMirrors T.E T.r T.x (zero_lt_one.trans T.hE) T.hr
    M.halfPlaneCover ((T.matrix⁻¹ * reflectionProductSL (S i) (S j) * T.matrix) • u) = M.halfPlaneCover u := by
  change M.halfPlaneCover ((T.matrix⁻¹ * reflectionProductSL _ _ * T.matrix) • u) = _
  rw [mul_smul, mul_smul]
  change M.halfPlaneCover (T.lift (reflectionProductSL _ _ • (T.matrix • u))) = _
  rw [T.lift_cover]
  have hc := annularMirrorProduct_original_cover_invariant T.E T.r T.x T.hE T.hr T.hin T.hout i j (T.matrix • u)
  have he := (congrArg T.project hc).trans (T.lift_cover (T.matrix • u)).symm
  simpa only [lift, model, inv_smul_smul] using he

/-- The actual original complete BV length is preserved under the concrete
comparison even when the intrinsic projection has identified boundary copies. -/
theorem project_rectifiable_length
    (q : RiemannSurfaceRectifiableCurvePiece
      (threeBoundaryQuotientRiemannSurface
        (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData))
    (r : RiemannSurfaceRectifiableCurvePiece R)
    (hcurve : ∀ t : unitInterval, r.curve t = T.project (q.curve t)) :
    M.rectifiableCurveLength r = T.model.rectifiableCurveLength q := by
  exact T.model.rectifiableCurveLength_eq_of_realSL_cover_square M T.project T.matrix⁻¹
    (fun u => T.lift_cover u) q r hcurve

end OriginalPantsAnnularClockLift
end LowDimensionalTopology.Geometry.Surfaces
