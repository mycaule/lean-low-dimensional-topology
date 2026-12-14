/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticFoliationPair

/-! Regular product charts and alternating prongs for the canonical measured pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


open Complex
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas}

namespace QuadraticLeaf

def quarter : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ I I_ne_zero

theorem swap_smooth : ContDiff ℝ ∞ (fun z : ℂ => Complex.mk z.im z.re) := by
  have h : (fun z : ℂ => Complex.mk z.im z.re) =
      fun z => (z.im : ℂ) + (z.re : ℂ) * I := by
    funext z
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [h]
  exact (ofRealCLM.contDiff.comp imCLM.contDiff).add
    ((ofRealCLM.contDiff.comp reCLM.contDiff).mul contDiff_const)

def swapAxes : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im, z.re⟩
  invFun z := ⟨z.im, z.re⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := swap_smooth.continuous
  continuous_invFun := swap_smooth.continuous

theorem post_smooth {e : OpenPartialHomeomorph X ℂ} (he : IsRealSmoothFoliationChart R e)
    {u : ℂ ≃ₜ ℂ} (hu : ContDiff ℝ ∞ (u : ℂ → ℂ))
    (hu' : ContDiff ℝ ∞ (u.symm : ℂ → ℂ)) :
    IsRealSmoothFoliationChart R (e.transHomeomorph u) := by
  let := R.toRiemannAtlas.toChartedSpace
  exact ⟨hu.contMDiff.comp_contMDiffOn he.1,
    he.2.comp hu'.contMDiff.contMDiffOn (fun _ h => h)⟩

theorem quarter_smooth {e : OpenPartialHomeomorph X ℂ} (he : IsRealSmoothFoliationChart R e) :
    IsRealSmoothFoliationChart R (e.transHomeomorph quarter) :=
  post_smooth he
    (show ContDiff ℝ ∞ (fun z : ℂ => I * z) by fun_prop)
    (show ContDiff ℝ ∞ (fun z : ℂ => I⁻¹ * z) by fun_prop)

theorem turn_sq {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    deriv (fun w => I * g w) z ^ 2 = -deriv g z ^ 2 := by
  rw [deriv_const_mul _ hg, mul_pow, I_sq, neg_one_mul]

theorem quarter_natural {e : OpenPartialHomeomorph X ℂ} (he : IsQuadraticNaturalLeafChart R q e) :
    IsQuadraticNaturalLeafChart R (-q) (e.transHomeomorph quarter) := by
  let := R.toRiemannAtlas.toChartedSpace
  refine ⟨fun _ hx => neg_ne_zero.mpr (he.1 hx), ?_⟩
  intro p hp
  let g := fun z => e ((chartAt ℂ p).symm z) - e p
  have h : (fun z => (e.transHomeomorph quarter) ((chartAt ℂ p).symm z) -
      (e.transHomeomorph quarter) p) = fun z => I * g z := by
    funext z
    exact (mul_sub I _ _).symm
  rw [h]
  obtain ⟨ha, hz, hd, hs⟩ := he.2 p hp
  refine ⟨analyticAt_const.mul ha, congrArg (I * ·) hz |>.trans (mul_zero _), ?_, ?_⟩
  · rw [deriv_const_mul _ ha.differentiableAt]
    exact mul_ne_zero I_ne_zero hd
  · filter_upwards [ha.eventually_analyticAt, hs] with z hza hzs
    exact (turn_sq hza.differentiableAt).trans (congrArg Neg.neg hzs)

theorem quarter_prong {m : ℕ} {a : OpenPartialHomeomorph ℂ ℂ} (ha : IsProngNaturalChart m 1 a) :
    IsProngNaturalChart m (-1) (a.transHomeomorph quarter) := by
  refine ⟨ha.1, fun z hz => analyticAt_const.mul (ha.2.1 z hz), ?_⟩
  intro z hz
  exact (turn_sq (ha.2.1 z hz).differentiableAt).trans (by rw [ha.2.2 z hz, neg_mul])

end QuadraticLeaf

open QuadraticLeaf

theorem transverse_of_full_natural_charts (hq : q ≠ 0)
    (F G : SingularMeasuredFoliation R)
    (hF : IsHorizontalFoliationAtlasOf R q F.atlas)
    (hG : IsHorizontalFoliationAtlasOf R (-q) G.atlas)
    (hFC : F.atlas.charts =
      {e | IsQuadraticNaturalLeafChart R q e ∧ IsRealSmoothFoliationChart R e})
    (hGC : G.atlas.charts =
      {e | IsQuadraticNaturalLeafChart R (-q) e ∧ IsRealSmoothFoliationChart R e}) :
    AreTransverseMeasuredFoliations F G := by
  let := R.toRiemannAtlas.toChartedSpace
  refine ⟨?_, ?_, ?_⟩
  · rw [hF.1, hG.1]
    ext p
    change (¬ (q : X → ℂ → ℂ) p (chartAt ℂ p p) ≠ 0) ↔
      (¬ -(q : X → ℂ → ℂ) p (chartAt ℂ p p) ≠ 0)
    simp
  · intro p hp
    obtain ⟨e, he, he'⟩ := F.atlas.cover p hp
    have hd : e.transHomeomorph quarter ∈ G.atlas.charts := by
      rw [hFC] at he
      rw [hGC]
      exact ⟨quarter_natural he.1, quarter_smooth he.2⟩
    refine ⟨e, he, _, hd, e.transHomeomorph swapAxes,
      post_smooth (F.atlas.chart_smooth e he) swap_smooth swap_smooth,
      he', fun _ hx => ⟨hx, hx⟩, ?_⟩
    intro x _
    change Complex.mk (e x).im (e x).re = Complex.mk (e x).im (I * e x).im
    simp
  · intro p hp
    let D := chooseQuadraticNaturalCoordinateData R q hq p
    let H := D.ordinaryNeighborhood.transHomeomorph
      (Homeomorph.mulLeft₀ (quadraticZeroScaling D.order)
        (quadraticZeroScaling_ne_zero D.order))
    have hz : p ∈ quadraticZeroSet R q := by
      rw [hF.1] at hp
      exact hp
    obtain ⟨hm, hs, hh, hpH, hH0, hbranches⟩ := D.ordinaryNeighborhood_scaledProngBranches hz
    refine ⟨D.order, hm, H, ?_, ?_, hh, hpH, hH0, ?_⟩
    · rw [hF.1]
      exact hs
    · rw [hFC]
      exact (D.ordinaryNeighborhood_scaledProngModel hz).2.2
    · intro x hx hxp
      obtain ⟨a, ha, hxa, hEa, hEs⟩ := hbranches x hx hxp
      let E := (H.trans a).transHomeomorph quarter
      have hEC : E ∈ G.atlas.charts := by
        rw [hGC]
        exact ⟨quarter_natural hEa, quarter_smooth hEs⟩
      exact ⟨E, hEC, _, quarter_prong ha, E.source, E.open_source, hxa,
        fun _ hy => ⟨hy, hy⟩, fun _ _ _ _ => Iff.rfl⟩

/-- The two measured foliations have a common product structure on the
regular set and the same real smooth prong chart at every zero. -/
theorem exists_canonicalQuadraticMeasuredFoliation_transverse_pair_proved (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    ∃ F G : SingularMeasuredFoliation R,
      IsHorizontalFoliationAtlasOf R q F.atlas ∧
        HasCanonicalQuadraticTransverseMeasure R q F.atlas F.transverse ∧
          F.IsNondegenerate ∧
            IsHorizontalFoliationAtlasOf R (-q) G.atlas ∧
              HasCanonicalQuadraticTransverseMeasure R (-q) G.atlas G.transverse ∧
                G.IsNondegenerate ∧ AreTransverseMeasuredFoliations F G := by
  obtain ⟨A, hA, ha⟩ := exists_full_horizontalFoliationAtlasOf R q hq
  obtain ⟨B, hB, hb⟩ := exists_full_horizontalFoliationAtlasOf R (-q) (neg_ne_zero.mpr hq)
  obtain ⟨μ, hμ, hF⟩ := canonicalQuadraticTransverseMeasureExistence_proved R q hq A hA
  obtain ⟨ν, hν, hG⟩ :=
    canonicalQuadraticTransverseMeasureExistence_proved R (-q) (neg_ne_zero.mpr hq) B hB
  exact ⟨⟨A, μ⟩, ⟨B, ν⟩, hA, hμ, hF, hB, hν, hG,
    transverse_of_full_natural_charts hq _ _ hA hB ha hb⟩


end LowDimensionalTopology.Geometry.Teichmuller
