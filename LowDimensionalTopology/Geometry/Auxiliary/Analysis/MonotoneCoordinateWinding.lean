/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.OpenIsotopyLocalWinding
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-!
# Positive winding for monotone real coordinate changes

The affine interpolation of two increasing real coordinate maps remains
injective throughout. The existing open-isotopy winding theorem therefore
applies even to singular continuous clocks. Rotating those coordinates
gives the crossed transverse-angular form needed for annular parameters.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

private theorem continuous_complex_mk {T : Type} [TopologicalSpace T]
    (f g : T → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : T => (⟨f x, g x⟩ : ℂ)) := by
  have h : Continuous (fun x : T => (f x : ℂ) + (g x : ℂ) * Complex.I) := by fun_prop
  exact h.congr (fun x => Complex.ext (by simp) (by simp))

/-- Positive winding is retained by a holomorphic postcomposition with
nonzero derivative, on the actual local source domain. -/
theorem HasPositiveLocalWindingAt.postcomp_holomorphic
    {f A : ℂ → ℂ} {D U : Set ℂ} {p : ℂ}
    (hw : HasPositiveLocalWindingAt f p) (hD : IsOpen D) (hp : p ∈ D)
    (hf : ContinuousOn f D) (hi : InjOn f D)
    (hU : IsOpen U) (hfp : f p ∈ U) (hA : DifferentiableOn ℂ A U)
    (hderiv : deriv A (f p) ≠ 0) : HasPositiveLocalWindingAt (A ∘ f) p := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD p hp
  exact qcl_r_transport_conformal hr (hf.mono hrD)
    (fun z hz hne he => hne (hi (hrD hz) hp he)) hw hU hfp hA hderiv

private theorem strictMono_affine_interpolation (f : ℝ → ℝ) (hf : StrictMono f)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono (fun x : ℝ => (1 - s) * x + s * f x) := by
  intro x y hxy
  by_cases hs0 : s = 0
  · simpa only [hs0, sub_zero, one_mul, zero_mul, add_zero] using hxy
  · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₁ := mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr hs.2)
    have h₂ := mul_lt_mul_of_pos_left (hf hxy) hsp
    linarith

/-- Independent increasing continuous coordinate maps have positive local
winding, without any differentiability assumption. -/
theorem monotone_coordinates_positiveLocalWinding (g h : ℝ → ℝ)
    (hg : Continuous g) (hh : Continuous h) (hgm : StrictMono g) (hhm : StrictMono h)
    (p : ℂ) : HasPositiveLocalWindingAt (fun z : ℂ => ⟨g z.re, h z.im⟩) p := by
  let H : ℝ → ℂ → ℂ := fun s z =>
    ⟨(1 - s) * z.re + s * g z.re, (1 - s) * z.im + s * h z.im⟩
  have hc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ univ) := by
    apply Continuous.continuousOn
    dsimp only [H, Function.uncurry_def]
    apply continuous_complex_mk <;> fun_prop
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (H s) univ := by
    intro s hs z _ w _ he
    apply Complex.ext
    · exact (strictMono_affine_interpolation g hgm s hs).injective (congrArg Complex.re he)
    · exact (strictMono_affine_interpolation h hhm s hs).injective (congrArg Complex.im he)
  have h0 : ∀ z ∈ (univ : Set ℂ), H 0 z = z := by
    intro z _
    apply Complex.ext <;> simp [H]
  have hw := hasPositiveLocalWindingAt_of_open_isotopy isOpen_univ (mem_univ p) H hc hi h0
  simpa only [H, sub_self, zero_mul, one_mul, zero_add] using hw

/-- The actual crossed real coordinates. -/
def crossedCoordinates (g h : ℝ → ℝ) (z : ℂ) : ℂ := ⟨g z.im, h z.re⟩

theorem crossedCoordinates_continuous {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) : Continuous (crossedCoordinates g h) := by
  unfold crossedCoordinates
  apply continuous_complex_mk <;> fun_prop

theorem crossedCoordinates_injective {g h : ℝ → ℝ}
    (hg : Function.Injective g) (hh : Function.Injective h) :
    Function.Injective (crossedCoordinates g h) := by
  intro z w he
  exact Complex.ext (hh (congrArg Complex.im he)) (hg (congrArg Complex.re he))

/-- Opposite monotonicities in crossed coordinates give positive winding.
This includes either orientation of a singular continuous circle clock. -/
theorem crossedCoordinates_positiveLocalWinding (g h : ℝ → ℝ)
    (hg : Continuous g) (hh : Continuous h)
    (hmono : (StrictMono g ∧ StrictAnti h) ∨ (StrictAnti g ∧ StrictMono h))
    (p : ℂ) : HasPositiveLocalWindingAt (crossedCoordinates g h) p := by
  rcases hmono with ⟨hgm, hha⟩ | ⟨hga, hhm⟩
  · let F : ℂ → ℂ := fun z => ⟨-h z.re, g z.im⟩
    have hw : HasPositiveLocalWindingAt F p := monotone_coordinates_positiveLocalWinding
      (fun x => -h x) g hh.neg hg (fun _ _ he => neg_lt_neg (hha he)) hgm p
    have hFc : Continuous F := by
      apply continuous_complex_mk <;> fun_prop
    have hFi : Function.Injective F := by
      intro z w he
      apply Complex.ext
      · exact hha.injective (neg_injective (congrArg Complex.re he))
      · exact hgm.injective (congrArg Complex.im he)
    have hpost := hw.postcomp_holomorphic isOpen_univ (mem_univ p)
      hFc.continuousOn hFi.injOn isOpen_univ (mem_univ (F p))
      (show DifferentiableOn ℂ (fun z : ℂ => -Complex.I * z) univ by fun_prop)
      (show deriv (fun z : ℂ => -Complex.I * z) (F p) ≠ 0 by simp)
    convert hpost using 1
    ext z
    apply Complex.ext <;> simp [crossedCoordinates, F]
  · let F : ℂ → ℂ := fun z => ⟨h z.re, -g z.im⟩
    have hw : HasPositiveLocalWindingAt F p := monotone_coordinates_positiveLocalWinding
      h (fun x => -g x) hh hg.neg hhm (fun _ _ he => neg_lt_neg (hga he)) p
    have hFc : Continuous F := by
      apply continuous_complex_mk <;> fun_prop
    have hFi : Function.Injective F := by
      intro z w he
      apply Complex.ext
      · exact hhm.injective (congrArg Complex.re he)
      · exact hga.injective (neg_injective (congrArg Complex.im he))
    have hpost := hw.postcomp_holomorphic isOpen_univ (mem_univ p)
      hFc.continuousOn hFi.injOn isOpen_univ (mem_univ (F p))
      (show DifferentiableOn ℂ (fun z : ℂ => Complex.I * z) univ by fun_prop)
      (show deriv (fun z : ℂ => Complex.I * z) (F p) ≠ 0 by simp)
    convert hpost using 1
    ext z
    apply Complex.ext <;> simp [crossedCoordinates, F]

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
