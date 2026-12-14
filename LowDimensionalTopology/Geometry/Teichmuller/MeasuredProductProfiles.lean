/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredBandProfiles

/-! Independent transverse coordinates of a measured pair in a common product region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


variable {G : SingularMeasuredFoliation R} {d : ℝ} {D : Set ℂ} {E : X → ℂ} {φ : ℂ → X}

def flip (z : ℂ) := Complex.mk z.im z.re

@[simp] theorem flip_flip (z : ℂ) : flip (flip z) = z := rfl

theorem continuous_flip : Continuous flip :=
  continuous_complex_mk Complex.continuous_im Complex.continuous_re

structure Box (d : ℝ) (D : Set ℂ) : Prop where
  vertical : ∃ b, VerticalBand d b D
  horizontal : ∃ a, VerticalBand d a (flip ⁻¹' D)

theorem Box.re (h : Box d D) {z : ℂ} (hz : z ∈ D) : z.re ∈ Icc (-d) d :=
  h.vertical.choose_spec.bound _ hz

theorem Box.im (h : Box d D) {z : ℂ} (hz : z ∈ D) : z.im ∈ Icc (-d) d :=
  h.horizontal.choose_spec.bound (flip z) hz

def pair (P Q : Profile d) (w : ℂ) : ℂ := ⟨P w.re, Q w.im⟩

theorem Frame.flip (h : Frame D E φ) :
    Frame (Measured.flip ⁻¹' D) (Measured.flip ∘ E) (φ ∘ Measured.flip) := by
  refine ⟨?_, h.continuous.comp continuous_flip.continuousOn (fun _ hz => hz),
    continuous_flip.comp_continuousOn (h.reverse.mono ?_)⟩
  · intro z hz
    simp only [Function.comp_apply, h.inverse (show Measured.flip z ∈ D from hz), flip_flip]
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨Measured.flip w, hw, rfl⟩

theorem Frame.calibrate (hF : F.IsNondegenerate) (hG : G.IsNondegenerate)
    (hd : 0 < d) (h : Frame D E φ) (hb : Box d D)
    (hr : PlaqueKey F (fun x => (E x).re) (φ '' D))
    (hi : PlaqueKey G (fun x => (E x).im) (φ '' D)) :
    ∃ P Q : Profile d, Calibrated F (fun x => P (E x).re) (φ '' D) ∧
      Calibrated G (fun x => Q (E x).im) (φ '' D) := by
  have heq : (φ ∘ Measured.flip) '' (Measured.flip ⁻¹' D) = φ '' D := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Measured.flip z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Measured.flip z, hz, rfl⟩
  obtain ⟨P, hP⟩ := h.profile hF hd hb.vertical.choose_spec hr
  rw [← heq] at hi
  obtain ⟨Q, hQ⟩ := h.flip.profile hG hd hb.horizontal.choose_spec hi
  rw [heq] at hQ
  exact ⟨P, Q, hP, hQ⟩

def square (d : ℝ) := {z : ℂ | z.re ∈ Icc (-d) d ∧ z.im ∈ Icc (-d) d}

theorem square_box (hd : 0 < d) : Box d (square d) := by
  have hv : VerticalBand d 0 (square d) :=
    ⟨fun _ hx => ⟨hx, ⟨by linarith, hd.le⟩⟩, fun _ hx => hx.1,
      fun _ hx t => ⟨hx.1, interpolation_mem hx.2 ⟨by linarith, hd.le⟩ t⟩⟩
  have he : flip ⁻¹' square d = square d := by ext z; exact and_comm
  exact ⟨⟨0, hv⟩, ⟨0, he.symm ▸ hv⟩⟩

theorem continuousOn_pair (P Q : Profile d) : ContinuousOn (pair P Q) (square d) := by
  have hC : Continuous (fun x : ℝ × ℝ => Complex.mk x.1 x.2) :=
    continuous_complex_mk continuous_fst continuous_snd
  exact hC.comp_continuousOn
    ((P.continuous.comp Complex.continuous_re.continuousOn (fun _ (hx : _ ∈ square d) => hx.1)).prodMk
      (Q.continuous.comp Complex.continuous_im.continuousOn (fun _ (hx : _ ∈ square d) => hx.2)))

theorem injOn_pair (P Q : Profile d) : InjOn (pair P Q) (square d) :=
  fun _ hx _ hy h => Complex.ext
    (P.mono.injOn hx.1 hy.1 (congrArg Complex.re h))
    (Q.mono.injOn hx.2 hy.2 (congrArg Complex.im h))


end LowDimensionalTopology.Geometry.Teichmuller.Measured
