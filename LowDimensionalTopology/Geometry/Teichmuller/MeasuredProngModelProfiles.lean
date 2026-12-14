/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProngDomains

/-! Reading both actual transverse measures over every sheet of a smooth prong chart. -/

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


open Complex
namespace Sheet

variable {m : ℕ} {p : X} {d : ℝ} {h : OpenPartialHomeomorph X ℂ}
    {G : SingularMeasuredFoliation R} (A : Sheet m)

def Fits {m : ℕ} (h : OpenPartialHomeomorph X ℂ) (d : ℝ) :=
  ∀ z : ℂ, ∀ w ∈ square d, z ^ (m + 2) = w ^ 2 → z ∈ h.target

def read (h : OpenPartialHomeomorph X ℂ) : X → ℂ := A.chart.symm ∘ h
def back (h : OpenPartialHomeomorph X ℂ) : ℂ → X := h.symm ∘ A.map

theorem fits {w : ℂ} (hd : Fits (m := m) h d) (hw : w ∈ A.domain d) : A.map w ∈ h.target :=
  hd _ w hw.1 (A.pow (A.sector_ne hw.2))

theorem frame (hd : Fits (m := m) h d) : Frame (A.domain d) (A.read h) (A.back h) := by
  refine ⟨?_, h.continuousOn_symm.comp
    (A.analytic.continuousOn.mono (inter_subset_right.trans A.sector_slit))
    (fun _ hw => A.fits hd hw), ?_⟩
  · intro w hw
    change A.chart.symm (h (h.symm (A.map w))) = w
    rw [h.right_inv (A.fits hd hw), ← A.coe_chart,
      A.chart.left_inv (A.domain_source hw)]
  · have hs : A.back h '' A.domain d ⊆ (h.trans A.chart.symm).source := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨h.map_target (A.fits hd hw), ?_⟩
      change h (h.symm (A.map w)) ∈ A.chart.target
      rw [h.right_inv (A.fits hd hw), ← A.coe_chart]
      exact A.chart.map_source (A.domain_source hw)
    exact (h.trans A.chart.symm).continuousOn.mono hs

theorem plaques (hd : Fits (m := m) h d) {b : ℂ} (hb : b ≠ 0)
    (hp : MatchesProngModel R F.atlas.charts m (b ^ 2) h p) :
    PlaqueKey F (fun x => (b * A.read h x).im) (A.back h '' A.domain d) := by
  rintro _ ⟨w, hw, rfl⟩
  let x := A.back h w
  have hx : x ∈ h.source := h.map_target (A.fits hd hw)
  have hch : h x ∈ A.chart.target := by
    change h (h.symm (A.map w)) ∈ A.chart.target
    rw [h.right_inv (A.fits hd hw), ← A.coe_chart]
    exact A.chart.map_source (A.domain_source hw)
  have hx' : x ≠ p := fun e => A.target_ne hch (e ▸ hp.2.2.1)
  obtain ⟨e, he, a, ha, V, hv, hvx, hv', hl⟩ := hp.2.2.2 x hx hx'
  obtain ⟨W, hW, hkey⟩ := A.prong_key hb ha hch (hv' hvx).2.2
  have hn : V ∩ h ⁻¹' W ∈ 𝓝 x :=
    inter_mem (hv.mem_nhds hvx) ((h.continuousAt hx).preimage_mem_nhds hW)
  exact ⟨e, he, _, mem_nhdsWithin_of_mem_nhds hn, fun _ hy => (hv' hy.1).1,
    fun _ hy _ hz => (hl _ hy.1 _ hz.1).trans (hkey _ hy.2 _ hz.2)⟩

theorem profiles (hd : 0 < d) (hfit : Fits (m := m) h d)
    (hF : F.IsNondegenerate) (hG : G.IsNondegenerate)
    (hf : MatchesProngModel R F.atlas.charts m 1 h p)
    (hg : MatchesProngModel R G.atlas.charts m (-1) h p) :
    ∃ P Q : Profile d,
      Calibrated G (fun x => P (A.read h x).re) (A.back h '' A.domain d) ∧
      Calibrated F (fun x => Q (A.read h x).im) (A.back h '' A.domain d) := by
  apply (A.frame hfit).calibrate hG hF hd (A.box hd)
  · have hr := A.plaques (F := G) (p := p) hfit I_ne_zero (by simpa only [I_sq] using hg)
    simpa only [I_mul_im] using hr
  · have hi := A.plaques (F := F) (p := p) hfit one_ne_zero (by simpa only [one_pow] using hf)
    simpa only [one_mul] using hi

end Sheet

end LowDimensionalTopology.Geometry.Teichmuller.Measured
