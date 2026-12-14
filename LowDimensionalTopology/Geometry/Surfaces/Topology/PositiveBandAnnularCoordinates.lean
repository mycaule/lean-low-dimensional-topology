/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticHalfPlaneWindingTransport
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveAnnularCoordinateCharts
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBandFullTurn
public import LowDimensionalTopology.External.PaperLib.Topology.Circle.MapDegree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Positive actual angular-band coordinates with any original core clock

A circle homeomorphism has an increasing or decreasing continuous real lift.
Selecting the transverse direction accordingly gives opposite monotonicities
in the crossed logarithmic coordinates. Positive winding then survives the
complex exponential and the actual analytic covering projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller.AngularTwist Auxiliary.Analysis

def annularHeightHomeomorph (flip : Bool) : I ≃ₜ I :=
  if flip then unitInterval.symmHomeomorph else Homeomorph.refl I

private def annularHeightReal (flip : Bool) (u : ℝ) : ℝ :=
  if flip then 1 - u else u

private theorem annularHeightHomeomorph_val (flip : Bool) (u : I) :
    (annularHeightHomeomorph flip u : ℝ) = annularHeightReal flip u := by
  cases flip <;> rfl

private theorem annularHeightHomeomorph_middle (flip : Bool) :
    annularHeightHomeomorph flip angularCoreHeight = angularCoreHeight := by
  cases flip
  · rfl
  · apply Subtype.ext
    change 1 - 1 / (2 : ℝ) = 1 / 2
    norm_num

private theorem annularHeightHomeomorph_interior (flip : Bool) (u : I) :
    (0 < (annularHeightHomeomorph flip u : ℝ) ∧
      (annularHeightHomeomorph flip u : ℝ) < 1) ↔ 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
  rw [annularHeightHomeomorph_val]
  cases flip
  · rfl
  · change (0 < 1 - (u : ℝ) ∧ 1 - (u : ℝ) < 1) ↔ 0 < (u : ℝ) ∧ (u : ℝ) < 1
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Reparametrize the original angular clock and optionally reverse the
transverse coordinate, fixing the actual middle level in either case. -/
def bandAnnulusReparam {X : Type} (B : Circle × I → X) (k : Circle ≃ₜ Circle)
    (flip : Bool) : Circle × I → X :=
  fun p => B (k p.1, annularHeightHomeomorph flip p.2)

theorem bandAnnulusReparam_closedEmbedding
    {X : Type} [TopologicalSpace X] (B : Circle × I → X)
    (hB : Topology.IsClosedEmbedding B) (k : Circle ≃ₜ Circle) (flip : Bool) :
    Topology.IsClosedEmbedding (bandAnnulusReparam B k flip) :=
  hB.comp (k.prodCongr (annularHeightHomeomorph flip)).isClosedEmbedding

theorem bandAnnulusReparam_openInterior
    {X : Type} [TopologicalSpace X] (B : Circle × I → X)
    (ho : IsOpen (B '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (k : Circle ≃ₜ Circle) (flip : Bool) :
    IsOpen (bandAnnulusReparam B k flip '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
  have he : bandAnnulusReparam B k flip '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
      B '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    ext x
    constructor
    · rintro ⟨⟨z, u⟩, hu, rfl⟩
      exact ⟨(k z, annularHeightHomeomorph flip u),
        (annularHeightHomeomorph_interior flip u).mpr hu, rfl⟩
    · rintro ⟨⟨z, u⟩, hu, rfl⟩
      refine ⟨(k.symm z, (annularHeightHomeomorph flip).symm u), ?_, ?_⟩
      · apply (annularHeightHomeomorph_interior flip _).mp
        rwa [Homeomorph.apply_symm_apply]
      · change B (k (k.symm z), annularHeightHomeomorph flip
          ((annularHeightHomeomorph flip).symm u)) = B (z, u)
        rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rwa [he]

theorem bandAnnulusReparam_core {X : Type} (B : Circle × I → X)
    (k : Circle ≃ₜ Circle) (flip : Bool) (z : Circle) :
    bandAnnulusReparam B k flip (z, angularCoreHeight) = B (k z, angularCoreHeight) := by
  unfold bandAnnulusReparam
  rw [annularHeightHomeomorph_middle]

private def bandClockPoint (θ : Ioo (0 : ℝ) (Real.pi / 2)) (s : ℝ)
    (L : ℝ → ℝ) (flip : Bool) (z : ℂ) : ℍ :=
  bandPoint θ s (L z.im) (annularHeightHomeomorph flip (projIcc 0 1 zero_le_one z.re))

private def bandClockLog (θ : Ioo (0 : ℝ) (Real.pi / 2)) (s : ℝ)
    (L : ℝ → ℝ) (flip : Bool) : ℂ → ℂ :=
  crossedCoordinates (fun r => s / Real.pi * L r)
    (fun u => Real.pi / 2 - θ + 2 * θ * annularHeightReal flip u)

private theorem bandClockPoint_continuous (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (L : ℝ → ℝ) (hL : Continuous L) (flip : Bool) :
    Continuous (bandClockPoint θ s L flip) :=
  (continuous_bandPoint θ s).comp ((hL.comp Complex.continuous_im).prodMk
    ((annularHeightHomeomorph flip).continuous.comp
      (continuous_projIcc.comp Complex.continuous_re)))

private theorem bandClockLog_geometry (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (hs : 0 < s) (L : ℝ → ℝ) (hL : Continuous L) (flip : Bool)
    (hmono : if flip then StrictMono L else StrictAnti L) :
    Continuous (bandClockLog θ s L flip) ∧ Function.Injective (bandClockLog θ s L flip) ∧
      ∀ z : ℂ, HasPositiveLocalWindingAt (bandClockLog θ s L flip) z := by
  let g : ℝ → ℝ := fun r => s / Real.pi * L r
  let h : ℝ → ℝ := fun u => Real.pi / 2 - θ + 2 * θ * annularHeightReal flip u
  have hg : Continuous g := continuous_const.mul hL
  have hh : Continuous h := by
    cases flip
    · change Continuous (fun u : ℝ => Real.pi / 2 - θ + 2 * θ * u)
      fun_prop
    · change Continuous (fun u : ℝ => Real.pi / 2 - θ + 2 * θ * (1 - u))
      fun_prop
  have hsp : 0 < s / Real.pi := div_pos hs Real.pi_pos
  have hcross : (StrictMono g ∧ StrictAnti h) ∨ (StrictAnti g ∧ StrictMono h) := by
    cases flip
    · right
      change StrictAnti L at hmono
      constructor
      · intro x y hxy
        exact mul_lt_mul_of_pos_left (hmono hxy) hsp
      · intro x y hxy
        change Real.pi / 2 - θ + 2 * θ * x < Real.pi / 2 - θ + 2 * θ * y
        nlinarith [θ.property.1]
    · left
      change StrictMono L at hmono
      constructor
      · intro x y hxy
        exact mul_lt_mul_of_pos_left (hmono hxy) hsp
      · intro x y hxy
        change Real.pi / 2 - θ + 2 * θ * (1 - y) < Real.pi / 2 - θ + 2 * θ * (1 - x)
        nlinarith [θ.property.1]
  have hi : Function.Injective (crossedCoordinates g h) := by
    rcases hcross with ⟨hgm, hha⟩ | ⟨hga, hhm⟩
    · exact crossedCoordinates_injective hgm.injective hha.injective
    · exact crossedCoordinates_injective hga.injective hhm.injective
  exact ⟨crossedCoordinates_continuous hg hh, hi,
    crossedCoordinates_positiveLocalWinding g h hg hh hcross⟩

private theorem bandClockPoint_eq_exp (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (L : ℝ → ℝ) (flip : Bool) (z : ℂ) (hz : z.re ∈ Icc (0 : ℝ) 1) :
    (bandClockPoint θ s L flip z : ℂ) = Complex.exp (bandClockLog θ s L flip z) := by
  change (Real.exp (s / Real.pi * L z.im) : ℂ) *
    Complex.exp ((bandArg θ (annularHeightHomeomorph flip
      (projIcc 0 1 zero_le_one z.re)) : ℂ) * Complex.I) = _
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  apply Complex.ext
  · simp [bandClockLog, crossedCoordinates]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
      bandClockLog, crossedCoordinates, annularHeightHomeomorph_val,
      bandArg, Set.projIcc_of_mem zero_le_one hz]

private theorem bandClockPoint_injOn (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (hs : 0 < s) (L : ℝ → ℝ) (hL : Function.Injective L) (flip : Bool) :
    InjOn (fun z : ℂ => (bandClockPoint θ s L flip z : ℂ))
      {z : ℂ | 0 < z.re ∧ z.re < 1} := by
  intro z hz w hw he
  obtain ⟨him, hu⟩ := bandPoint_injective θ hs (UpperHalfPlane.ext he)
  have hi : z.im = w.im := hL him
  have hp := (annularHeightHomeomorph flip).injective hu
  have hr := congrArg (fun t : I => (t : ℝ)) hp
  simp only [Set.projIcc_of_mem zero_le_one ⟨hz.1.le, hz.2.le⟩,
    Set.projIcc_of_mem zero_le_one ⟨hw.1.le, hw.2.le⟩] at hr
  exact Complex.ext hr hi

private theorem bandClockPoint_positiveLocalWinding (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (hs : 0 < s) (L : ℝ → ℝ) (hL : Continuous L) (flip : Bool)
    (hmono : if flip then StrictMono L else StrictAnti L)
    (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) :
    HasPositiveLocalWindingAt (fun w : ℂ => (bandClockPoint θ s L flip w : ℂ)) z := by
  obtain ⟨hc, hi, hw⟩ := bandClockLog_geometry θ s hs L hL flip hmono
  have hpost := (hw z).postcomp_holomorphic isOpen_univ (mem_univ z)
    hc.continuousOn hi.injOn isOpen_univ (mem_univ (bandClockLog θ s L flip z))
    Complex.differentiable_exp.differentiableOn (by simp [Complex.exp_ne_zero])
  apply hpost.congr_on ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)) hz
  intro w hw'
  exact (bandClockPoint_eq_exp θ s L flip w ⟨hw'.1.le, hw'.2.le⟩).symm

private theorem bandAnnulusReparam_coordinate
    {X : Type} (p : ℍ → X) (θ : Ioo (0 : ℝ) (Real.pi / 2)) (s : ℝ)
    (B : Circle × I → X)
    (hB : ∀ r u, B (Circle.exp r, u) = p (bandPoint θ s r u))
    (k : Circle ≃ₜ Circle) (L : ℝ → ℝ)
    (hL : (k : C(Circle, Circle)).IsCircleLift L) (flip : Bool) (z : ℂ) :
    originalAnnularCoordinatePlane (bandAnnulusReparam B k flip) z =
      p (bandClockPoint θ s L flip z) := by
  change B (k (Circle.exp z.im), annularHeightHomeomorph flip
    (projIcc 0 1 zero_le_one z.re)) = _
  have hk := hL.exp_eq z.im
  change Circle.exp (L z.im) = k (Circle.exp z.im) at hk
  rw [← hk]
  exact hB _ _

/-- The appropriate transverse direction makes the actual band positive
in every original complex chart, while retaining the chosen circle clock. -/
theorem bandAnnulusReparam_positive_of_lift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)
    (hp : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas p)
    (hl : IsLocalHomeomorph p) (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (hs : 0 < s) (B : Circle × I → X)
    (he : Topology.IsClosedEmbedding B)
    (hB : ∀ r u, B (Circle.exp r, u) = p (bandPoint θ s r u))
    (k : Circle ≃ₜ Circle) (L : ℝ → ℝ)
    (hL : (k : C(Circle, Circle)).IsCircleLift L) (flip : Bool)
    (hmono : if flip then StrictMono L else StrictAnti L) :
    IsOriginalPositiveAnnularChart R (bandAnnulusReparam B k flip) := by
  let e := bandAnnulusReparam B k flip
  have he' := bandAnnulusReparam_closedEmbedding B he k flip
  let f := bandClockPoint θ s L flip
  have hfc : Continuous f := bandClockPoint_continuous θ s L hL.continuous flip
  have hfi := bandClockPoint_injOn θ s hs L (k.injective_of_isCircleLift hL) flip
  have hstrip : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  intro a
  dsimp only
  intro χ hχ
  let P := originalAnnularCoordinateChart e he' a χ
  change LiZhongQC.IsSensePreserving P P.source
  apply isSensePreserving_of_positiveLocalWinding P.open_source P.continuousOn P.injOn
  intro z hz
  change z ∈ originalAnnularCoordinateDomain a ∩
    originalAnnularCoordinatePlane e ⁻¹' χ.source at hz
  have hzstrip : 0 < z.re ∧ z.re < 1 := ⟨hz.1.1, hz.1.2.1⟩
  have hw := bandClockPoint_positiveLocalWinding θ s hs L hL.continuous flip hmono z hzstrip
  have hzχ : p (f z) ∈ χ.source := by
    rw [← bandAnnulusReparam_coordinate p θ s B hB k L hL flip z]
    exact hz.2
  have hpost := positiveLocalWinding_comp_analytic_halfPlane_localHomeomorph
    R.toRiemannAtlas p hp hl f hfc hstrip hfi hzstrip hw χ hχ hzχ
  convert hpost using 1
  funext w
  change χ (originalAnnularCoordinatePlane e w) = χ (p (f w))
  rw [bandAnnulusReparam_coordinate p θ s B hB k L hL flip w]

/-- One of the two actual transverse directions is positive for every
circle reparametrization of an analytic projected band. -/
theorem exists_positive_bandAnnulusReparam
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (p : ℍ → X)
    (hp : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas p)
    (hl : IsLocalHomeomorph p) (θ : Ioo (0 : ℝ) (Real.pi / 2))
    (s : ℝ) (hs : 0 < s) (B : Circle × I → X)
    (he : Topology.IsClosedEmbedding B)
    (hB : ∀ r u, B (Circle.exp r, u) = p (bandPoint θ s r u))
    (k : Circle ≃ₜ Circle) :
    ∃ flip : Bool, IsOriginalPositiveAnnularChart R (bandAnnulusReparam B k flip) := by
  obtain ⟨L, hL⟩ := (k : C(Circle, Circle)).exists_isCircleLift
  rcases k.strictMono_or_strictAnti_of_isCircleLift hL with hm | ha
  · exact ⟨true, bandAnnulusReparam_positive_of_lift R p hp hl θ s hs B he hB
      k L hL true hm⟩
  · exact ⟨false, bandAnnulusReparam_positive_of_lift R p hp hl θ s hs B he hB
      k L hL false ha⟩

end LowDimensionalTopology.Geometry.Surfaces
