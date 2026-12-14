/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareHalfPlaneAtlas

/-! Literal complex Cayley coordinates transport a genuine local disk
Poincare density equation to the same upper-half-plane equation. Source,
target, analyticity, and both actual inverse formulas are proved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic

def complexCayleyChart : OpenPartialHomeomorph ℂ ℂ :=
  UpperHalfPlane.ofComplex.trans halfPlaneDiscChart

theorem complexCayleyChart_source_iff (z : ℂ) :
    z ∈ complexCayleyChart.source ↔ 0 < z.im := by
  constructor
  · intro hz
    have he := UpperHalfPlane.ofComplex.left_inv hz.1
    change (UpperHalfPlane.ofComplex z : ℂ) = z at he
    rw [← he]
    exact (UpperHalfPlane.ofComplex z).im_pos
  · intro hz
    refine ⟨?_, ?_⟩
    · exact UpperHalfPlane.ofComplex.symm.map_source
        (show (⟨z, hz⟩ : ℍ) ∈ UpperHalfPlane.ofComplex.target from mem_univ _)
    · rw [halfPlaneDiscChart_source]
      exact mem_univ _

theorem complexCayleyChart_apply (z : ℂ) (hz : 0 < z.im) :
    complexCayleyChart z = cayleyFormula z := by
  change halfPlaneDiscChart (UpperHalfPlane.ofComplex z) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, halfPlaneDiscChart_apply]
  rfl

theorem complexCayleyChart_target_iff (z : ℂ) :
    z ∈ complexCayleyChart.target ↔ ‖z‖ < 1 := by
  constructor
  · intro hz
    have hs := complexCayleyChart.map_target hz
    have hp := (complexCayleyChart_source_iff _).mp hs
    have hh := cayley_mem_disc (⟨complexCayleyChart.symm z, hp⟩ : ℍ)
    change ‖cayleyFormula (complexCayleyChart.symm z)‖ < 1 at hh
    rwa [← complexCayleyChart_apply _ hp, complexCayleyChart.right_inv hz] at hh
  · intro hz
    let w : Complex.UnitDisc := Complex.UnitDisc.mk z hz
    let u := discToHalfPlane w
    have hs : (u : ℂ) ∈ complexCayleyChart.source :=
      (complexCayleyChart_source_iff _).mpr u.im_pos
    have he : complexCayleyChart (u : ℂ) = z := by
      rw [complexCayleyChart_apply _ u.im_pos]
      exact congrArg (fun a : Complex.UnitDisc => (a : ℂ)) (halfPlaneToDisc_discToHalfPlane w)
    exact he ▸ complexCayleyChart.map_source hs

theorem complexCayleyChart_symm_apply (z : ℂ) (hz : ‖z‖ < 1) :
    complexCayleyChart.symm z = inverseCayleyFormula z := by
  let w : Complex.UnitDisc := Complex.UnitDisc.mk z hz
  let u := discToHalfPlane w
  have hs : (u : ℂ) ∈ complexCayleyChart.source :=
    (complexCayleyChart_source_iff _).mpr u.im_pos
  have he : complexCayleyChart (u : ℂ) = z := by
    rw [complexCayleyChart_apply _ u.im_pos]
    exact congrArg (fun a : Complex.UnitDisc => (a : ℂ)) (halfPlaneToDisc_discToHalfPlane w)
  calc
    complexCayleyChart.symm z = (u : ℂ) := by rw [← he, complexCayleyChart.left_inv hs]
    _ = inverseCayleyFormula z := rfl

theorem complexCayleyChart_hasDerivAt (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt complexCayleyChart ((2 * Complex.I) / (z + Complex.I) ^ 2) z := by
  apply (hasDerivAt_cayleyFormula (⟨z, hz⟩ : ℍ)).congr_of_eventuallyEq
  filter_upwards [complexCayleyChart.open_source.mem_nhds
    ((complexCayleyChart_source_iff z).mpr hz)] with w hw
  exact complexCayleyChart_apply w ((complexCayleyChart_source_iff w).mp hw)

theorem complexCayleyChart_symm_hasDerivAt (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt complexCayleyChart.symm ((2 * Complex.I) / (1 - z) ^ 2) z := by
  apply (hasDerivAt_inverseCayleyFormula (Complex.UnitDisc.mk z hz)).congr_of_eventuallyEq
  filter_upwards [complexCayleyChart.open_target.mem_nhds
    ((complexCayleyChart_target_iff z).mpr hz)] with w hw
  exact complexCayleyChart_symm_apply w ((complexCayleyChart_target_iff w).mp hw)

theorem complexCayleyChart_analytic : AnalyticOnNhd ℂ complexCayleyChart complexCayleyChart.source := by
  have hd : DifferentiableOn ℂ complexCayleyChart complexCayleyChart.source :=
    fun z hz => (complexCayleyChart_hasDerivAt z
      ((complexCayleyChart_source_iff z).mp hz)).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd complexCayleyChart.open_source

theorem complexCayleyChart_symm_analytic :
    AnalyticOnNhd ℂ complexCayleyChart.symm complexCayleyChart.target := by
  have hd : DifferentiableOn ℂ complexCayleyChart.symm complexCayleyChart.target :=
    fun z hz => (complexCayleyChart_symm_hasDerivAt z
      ((complexCayleyChart_target_iff z).mp hz)).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd complexCayleyChart.open_target

/-- The actual local disk map in literal upper-half-plane coordinates. -/
def halfPlaneConjugate (F : OpenPartialHomeomorph ℂ ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  complexCayleyChart.trans (F.trans complexCayleyChart.symm)

theorem halfPlaneConjugate_source_pos (F : OpenPartialHomeomorph ℂ ℂ)
    (z : ℂ) (hz : z ∈ (halfPlaneConjugate F).source) : 0 < z.im :=
  (complexCayleyChart_source_iff z).mp hz.1

theorem halfPlaneConjugate_target_pos (F : OpenPartialHomeomorph ℂ ℂ)
    (z : ℂ) (hz : z ∈ (halfPlaneConjugate F).target) : 0 < z.im :=
  (complexCayleyChart_source_iff z).mp hz.1.1

theorem halfPlaneConjugate_analytic (F : OpenPartialHomeomorph ℂ ℂ)
    (hF : AnalyticOnNhd ℂ F F.source) :
    AnalyticOnNhd ℂ (halfPlaneConjugate F) (halfPlaneConjugate F).source := by
  intro z hz
  have hi : AnalyticAt ℂ ((F : ℂ → ℂ) ∘ complexCayleyChart) z :=
    (hF _ hz.2.1).comp (complexCayleyChart_analytic _ hz.1)
  exact (complexCayleyChart_symm_analytic _ hz.2.2).comp
    (f := (F : ℂ → ℂ) ∘ complexCayleyChart) (x := z) hi

/-- The actual disk density equality gives the native upper-half-plane
scalar derivative equation, with no inverse or second metric certificate. -/
theorem halfPlaneConjugate_density
    (F : OpenPartialHomeomorph ℂ ℂ) (hF : AnalyticOnNhd ℂ F F.source)
    (hρ : ∀ z ∈ F.source,
      localPoincarePullbackDensity F z = poincareLengthDensity z ^ 2) :
    ∀ z ∈ (halfPlaneConjugate F).source,
      ‖deriv (halfPlaneConjugate F) z‖ / (halfPlaneConjugate F z).im = 1 / z.im := by
  intro z hz
  let u := complexCayleyChart z
  let w := F u
  let dc := (2 * Complex.I) / (z + Complex.I) ^ 2
  let di := (2 * Complex.I) / (1 - w) ^ 2
  have hzp := halfPlaneConjugate_source_pos F z hz
  have hu : u ∈ F.source := hz.2.1
  have hud : ‖u‖ < 1 := (complexCayleyChart_target_iff u).mp
    (complexCayleyChart.map_source hz.1)
  have hwd : ‖w‖ < 1 := (complexCayleyChart_target_iff w).mp hz.2.2
  have hnorm : poincareLengthDensity w * ‖deriv F u‖ = poincareLengthDensity u := by
    apply (sq_eq_sq₀
      (mul_nonneg (poincareLengthDensity_pos hwd).le (norm_nonneg _))
      (poincareLengthDensity_pos hud).le).mp
    simpa only [localPoincarePullbackDensity, w, mul_pow] using hρ u hu
  have hder : deriv (halfPlaneConjugate F) z = di * (deriv F u * dc) := by
    have hd : HasDerivAt ((complexCayleyChart.symm : ℂ → ℂ) ∘
        ((F : ℂ → ℂ) ∘ complexCayleyChart)) (di * (deriv F u * dc)) z :=
      (complexCayleyChart_symm_hasDerivAt w hwd).comp z
        ((hF u hu).differentiableAt.hasDerivAt.comp z (complexCayleyChart_hasDerivAt z hzp))
    exact hd.deriv
  have hval : halfPlaneConjugate F z = inverseCayleyFormula w :=
    complexCayleyChart_symm_apply w hwd
  have hc : poincareLengthDensity u * ‖dc‖ = 1 / z.im := by
    have hh := cayley_weighted_tangent_norm (⟨z, hzp⟩ : ℍ) (1 : ℂ)
    rw [mul_one, norm_one] at hh
    dsimp only [u, dc, poincareLengthDensity]
    rw [complexCayleyChart_apply z hzp, div_mul_eq_mul_div]
    exact hh
  have hi := inverseCayley_weighted_tangent_norm (Complex.UnitDisc.mk w hwd) (deriv F u * dc)
  change ‖di * (deriv F u * dc)‖ / (inverseCayleyFormula w).im =
    2 * ‖deriv F u * dc‖ / (1 - ‖w‖ ^ 2) at hi
  calc
    ‖deriv (halfPlaneConjugate F) z‖ / (halfPlaneConjugate F z).im =
        ‖di * (deriv F u * dc)‖ / (inverseCayleyFormula w).im := by rw [hder, hval]
    _ = poincareLengthDensity w * (‖deriv F u‖ * ‖dc‖) := by
      rw [hi]
      unfold poincareLengthDensity
      rw [norm_mul]
      ring
    _ = poincareLengthDensity u * ‖dc‖ := by rw [← mul_assoc, hnorm]
    _ = 1 / z.im := hc

theorem halfPlaneConjugate_mem_source (F : OpenPartialHomeomorph ℂ ℂ)
    (hT : ∀ w ∈ F.target, ‖w‖ < 1) (z : ℍ)
    (hz : complexCayleyChart (z : ℂ) ∈ F.source) :
    (z : ℂ) ∈ (halfPlaneConjugate F).source :=
  ⟨(complexCayleyChart_source_iff _).mpr z.im_pos, hz,
    (complexCayleyChart_target_iff _).mpr (hT _ (F.map_source hz))⟩

theorem halfPlaneConjugate_apply (F : OpenPartialHomeomorph ℂ ℂ)
    (z : ℂ) (hz : z ∈ (halfPlaneConjugate F).source) :
    halfPlaneConjugate F z = inverseCayleyFormula (F (cayleyFormula z)) := by
  change complexCayleyChart.symm (F (complexCayleyChart z)) = _
  have hw : ‖F (complexCayleyChart z)‖ < 1 := (complexCayleyChart_target_iff _).mp hz.2.2
  rw [complexCayleyChart_symm_apply (F (complexCayleyChart z)) hw,
    complexCayleyChart_apply z (halfPlaneConjugate_source_pos F z hz)]

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
