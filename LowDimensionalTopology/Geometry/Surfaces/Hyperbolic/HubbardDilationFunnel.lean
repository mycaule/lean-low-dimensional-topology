module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardHalfAnnulusOfCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.DilationHalfAnnulusImages
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HorocyclicRegions
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus

/-! The actual dilation fibers and actual open half-plane lift produce the
full metric half-annulus alternative for a cut of the original surface. -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Unproved.Teichmuller

/-- Rewriting an equal radius preserves the specified round-annulus atlas. -/
theorem roundAnnulus_radius_change_analytic
    (r t : ℝ) (hr : 1 < r) (ht : 1 < t) (h : r = t) :
    RiemannAnalyticMap (roundAnnulusSurface r hr).toRiemannAtlas
      (roundAnnulusSurface t ht).toRiemannAtlas
      (Homeomorph.setCongr (congrArg (LiZhongQC.annulus 1) h)) := by
  subst t
  exact RiemannAnalyticMap.id _

/-- A prescribed actual SL coordinate with exactly the dilation fibers
descends to the genuine logarithmic annulus coordinate on the same surface. -/
theorem HyperbolicSurfaceModel.annulusHomeomorph_of_SL_dilation_fibers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (lam : ℝ) (hlam : 1 < lam)
    (hfiber : ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w ↔
      ∃ n : ℤ, ((B • w : ℍ) : ℂ) = ((lam : ℂ) ^ 2) ^ n * ((B • z : ℍ) : ℂ)) :
    ∃ e : X ≃ₜ LiZhongQC.annulus 1 (dilationAnnulusRadius lam),
      RiemannAnalyticMap R.toRiemannAtlas
        (roundAnnulusSurface (dilationAnnulusRadius lam)
          (dilationAnnulusRadius_one_lt hlam)).toRiemannAtlas e ∧
      ∀ z : ℍ, (e (M.halfPlaneCover z)).val = dilationAnnulusCoordinate lam (B • z : ℍ) := by
  let q : ℍ → X := M.halfPlaneCover ∘ (Homeomorph.smul B⁻¹)
  have hq : IsCoveringMap q := M.halfPlaneCover_covering.comp_homeomorph (Homeomorph.smul B⁻¹)
  have hqs : Function.Surjective q := M.halfPlaneCover_surjective.comp (Homeomorph.smul B⁻¹).surjective
  have hqa : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas q :=
    M.halfPlaneCover_analytic.comp (realSL_smul_analytic B⁻¹)
  have hqfiber (z w : ℍ) : q z = q w ↔
      ∃ n : ℤ, (w : ℂ) = ((lam : ℂ) ^ 2) ^ n * (z : ℂ) := by
    change M.halfPlaneCover (B⁻¹ • z) = M.halfPlaneCover (B⁻¹ • w) ↔ _
    rw [hfiber]
    simp only [smul_inv_smul]
  obtain ⟨e, he, hc⟩ := annulusHomeomorph_of_dilation_cover R q hq hqs hqa lam hlam hqfiber
  refine ⟨e, he, fun z => ?_⟩
  simpa only [q, Function.comp_apply, Homeomorph.smul_apply, inv_smul_smul] using hc (B • z)

/-- The true open right half-plane remains convex in any real SL coordinate. -/
theorem hConvex_SL_positive_halfPlane (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    HConvex {z : ℍ | 0 < (B • z).re} := by
  have hright : HConvex {z : ℍ | 0 < z.re} := by
    let m := metricProbe 1 1 zero_lt_one
    have hm : 0 < m.re := by norm_num [m, metricProbe]
    rw [← openHHalfPlane_vertical_gt 0 m hm]
    exact openHHalfPlane_hConvex _ _ hm.ne'
  exact hright.isometry_preimage (hSLIsometry B).isometry

/-- Actual cover fibers and the actual side determine the original cut's
standard funnel, including its closed boundary and full intrinsic metric. -/
theorem hubbardHalfAnnulusAlternative_of_dilation_fibers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hK : (pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s =
      {z : ℍ | 0 < (B • z).re})
    (lam : ℝ) (hlam : 1 < lam)
    (hfiber : ∀ z w : ℍ,
      (pantsNielsenExtensionModel M P s).halfPlaneCover z =
        (pantsNielsenExtensionModel M P s).halfPlaneCover w ↔
      ∃ n : ℤ, ((B • w : ℍ) : ℂ) = ((lam : ℂ) ^ 2) ^ n * ((B • z : ℍ) : ℂ)) :
    HubbardHalfAnnulusAlternative
      (hubbardConvexCutCompletion M P s hP hconn (hK.symm ▸ hConvex_SL_positive_halfPlane B)) := by
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  obtain ⟨e, he, hc⟩ := N.annulusHomeomorph_of_SL_dilation_fibers B lam hlam hfiber
  let ρ := dilationAnnulusCoreRadius lam
  have hρ : 1 < ρ := dilationAnnulusCoreRadius_one_lt hlam
  have hR : dilationAnnulusRadius lam = ρ ^ 2 := (dilationAnnulusCoreRadius_sq lam).symm
  let er := Homeomorph.setCongr (congrArg (LiZhongQC.annulus 1) hR)
  let eρ := e.trans er
  have heρ : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas
      (roundAnnulusSurface (ρ ^ 2) (one_lt_pow₀ hρ (by decide : (2 : ℕ) ≠ 0))).toRiemannAtlas eρ :=
    (roundAnnulus_radius_change_analytic _ _ (dilationAnnulusRadius_one_lt hlam)
      (one_lt_pow₀ hρ (by decide : (2 : ℕ) ≠ 0)) hR).comp he
  have hcoord (z : ℍ) : (eρ (N.halfPlaneCover z)).val =
      dilationAnnulusCoordinate lam (B • z : ℍ) := hc z
  have himages := N.log_coordinate_half_images K B hK lam hlam (ρ ^ 2) eρ hcoord
  exact hubbardHalfAnnulusAlternative_of_coordinate M P s hP hconn
    (hK.symm ▸ hConvex_SL_positive_halfPlane B) ρ hρ eρ heρ himages.2 himages.1

end LowDimensionalTopology.Geometry.Surfaces
