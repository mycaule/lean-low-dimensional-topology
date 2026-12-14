/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCutPlaneGerms
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification

/-! Parameterize every translated cut line by its original clock.
The raw developing map takes each such line onto a real SL axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


open Filter

/-- The complete oriented clock on a lift of the cuff. -/
def stripClock (B : Deck) (r : ℝ) : ℍ := B • imaginaryAxisParam r

theorem stripClock_iff (B : Deck) (z : ℍ) : z ∈ range (stripClock B) ↔ (B⁻¹ • z).re = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [stripClock, inv_smul_smul]
    rfl
  · intro hz
    have he : imaginaryAxisParam (Real.log (B⁻¹ • z).im) = B⁻¹ • z := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact hz.symm
      · exact Real.exp_log (B⁻¹ • z).im_pos
    exact ⟨_, (congrArg (B • ·) he).trans (smul_inv_smul _ _)⟩

theorem stripClock_isHGeodesicParam (B : Deck) : IsHGeodesicParam (stripClock B) := by
  refine ⟨(isometry_smul ℍ B).comp imaginaryAxisParam_isometry, ?_⟩
  have hr : range (stripClock B) = {z : ℍ | (Matrix.SpecialLinearGroup.toGL B⁻¹ • z).re = 0} := by
    ext z
    rw [stripClock_iff, mem_ofPred_eq, Matrix.SpecialLinearGroup.toGL_smul]
  rw [hr]
  exact realGL_axis_preimage_isHLine _

theorem imaginaryAxisParam_mem_strip (s u : ℝ) :
    imaginaryAxisParam u ∈ hCanonicalRegion (hLogDilationSL s) := by
  rw [hCanonicalRegion_logDilation]
  change |Real.sinh s * (imaginaryAxisParam u).re| < (imaginaryAxisParam u).im
  simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re, mul_zero, abs_zero]
    using (imaginaryAxisParam u).im_pos

variable {X : Type} {p : ℍ → X} {s : ℝ} {hs : 0 < s} {t : ℝ} {F : ℍ ≃ₜ ℍ}

/-- At the middle of the sector, the uncorrected marking changes the
real clock by half the deformation time. -/
theorem IsAngularPlaneLift.stripClock_shift (hF : IsAngularPlaneLift p s hs t F)
    (B : Deck) (hB : ∀ w : ℍ, p (B • w) = p w) :
    ∃ C : Deck, ∀ r, F (stripClock B r) = stripClock C (r - t / 2) := by
  obtain ⟨C, hC⟩ := hF.strip B hB
  refine ⟨C, fun r => ?_⟩
  have he := hC _ (imaginaryAxisParam_mem_strip s (r - t / 2))
  rw [elementaryMap_imaginaryAxisParam, show r - t / 2 - -t / 2 = r by ring] at he
  exact he.symm

theorem IsAngularPlaneLift.stripClock_image (hF : IsAngularPlaneLift p s hs t F)
    (B : Deck) (hB : ∀ w : ℍ, p (B • w) = p w) : IsHalfPlaneHLine (F '' range (stripClock B)) := by
  obtain ⟨C, hC⟩ := hF.stripClock_shift B hB
  have he : F '' range (stripClock B) = range (stripClock C) := by
    rw [← range_comp]
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, (hC r).symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r + t / 2, (hC _).trans (by rw [add_sub_cancel_right])⟩
  rw [he]
  exact (stripClock_isHGeodesicParam C).2

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
