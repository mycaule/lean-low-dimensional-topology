/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBookCopyCorrection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicSmallTwistCollar
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicSmallTwistCollar

/-! The actual inward half of a full canonical strip is entirely contained
in the source open kernel. Actual frontier isolation and convexity prove
this coverage; a pointwise inward germ is not substituted for it. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The full logarithmic canonical strip is genuinely hyperbolically convex. -/
theorem canonical_log_strip_hConvex (s : ℝ) (hs : 0 < s) :
    HConvex (hCanonicalRegion (hLogDilationSL s)) := by
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  let θ : Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨Real.arctan (1 / Real.sinh s), Real.arctan_pos.mpr (one_div_pos.mpr hsinh),
      Real.arctan_lt_pi_div_two _⟩
  have he : hCanonicalRegion (hLogDilationSL s) = hypercyclicStrip (θ : ℝ) := by
    rw [smallTwist_strip_eq_logarithmic θ]
    have ht : Real.tan (θ : ℝ) = 1 / Real.sinh s := Real.tan_arctan _
    rw [ht, hCanonicalRegion_logDilation]
    ext z
    change |Real.sinh s * z.re| < z.im ↔
      -(1 / Real.sinh s) < z.re / z.im ∧ z.re / z.im < 1 / Real.sinh s
    rw [← abs_lt, abs_mul, abs_of_pos hsinh, abs_div, abs_of_pos z.im_pos,
      div_lt_div_iff₀ z.im_pos hsinh]
    simp only [one_mul]
    exact mul_comm (Real.sinh s) |z.re| ▸ Iff.rfl
  rw [he]
  exact hypercyclicStrip_hConvex (θ : ℝ) θ.property.1 θ.property.2

set_option backward.isDefEq.respectTransparency false in
/-- Actual half strips on either strict physical side are connected. -/
theorem canonical_log_halfstrip_isPreconnected (s : ℝ) (hs : 0 < s) (side : Fin 2) :
    IsPreconnected (hCanonicalRegion (hLogDilationSL s) ∩
      {z : ℍ | if side = 0 then z.re < 0 else 0 < z.re}) := by
  have hS := canonical_log_strip_hConvex s hs
  have hn : HConvex {z : ℍ | z.re < 0} := hReCutLt_hConvex 0
  have hp : HConvex {z : ℍ | 0 < z.re} := by
    let m := metricProbe 1 1 zero_lt_one
    have hm : 0 < m.re := by norm_num [m, metricProbe]
    rw [← openHHalfPlane_vertical_gt 0 m hm]
    exact openHHalfPlane_hConvex _ _ hm.ne'
  apply HConvex.isPreconnected
  intro z hz w hw u hu
  refine ⟨hS z hz.1 w hw.1 hu, ?_⟩
  by_cases h : side = 0
  · simp only [h, ite_true] at hz hw ⊢
    exact hn z hz.2 w hw.2 hu
  · simp only [h, ite_false] at hz hw ⊢
    exact hp z hz.2 w hw.2 hu

set_option backward.isDefEq.respectTransparency false in
/-- A real isolated frontier axis bounds the entire source half strip.
The conclusion identifies ALL points of the strip, not just seam points. -/
theorem isolated_canonical_strip_fills_inward_side
    (s : ℝ) (hs : 0 < s) (V : Set ℍ) (hV : IsOpen V)
    (hfront : hCanonicalRegion (hLogDilationSL s) ∩ frontier V =
      (HalfPlaneLine.vertical 0).carrier)
    (side : Fin 2) (hside : ∀ z ∈ V, if side = 0 then z.re < 0 else 0 < z.re) :
    ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      z ∈ V ↔ if side = 0 then z.re < 0 else 0 < z.re := by
  let S := hCanonicalRegion (hLogDilationSL s)
  let U := S ∩ {z : ℍ | if side = 0 then z.re < 0 else 0 < z.re}
  have hS : IsOpen S := by
    change IsOpen (hCanonicalRegion (hLogDilationSL s))
    rw [hCanonicalRegion_logDilation]
    exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
  have hIF : UpperHalfPlane.I ∈ S ∩ frontier V := by
    rw [hfront]
    exact UpperHalfPlane.I_re
  obtain ⟨w, hwS, hwV⟩ := mem_closure_iff.mp (frontier_subset_closure hIF.2) S hS hIF.1
  have hwU : w ∈ U := ⟨hwS, hside w hwV⟩
  have hUF : Disjoint U (frontier V) := by
    apply disjoint_left.mpr
    intro z hz hzF
    have he : z ∈ (HalfPlaneLine.vertical 0).carrier := hfront ▸ ⟨hz.1, hzF⟩
    change z.re = 0 at he
    have hh := hz.2
    change (if side = 0 then z.re < 0 else 0 < z.re) at hh
    by_cases h : side = 0 <;> simp only [h, ite_true, ite_false] at hh <;> linarith
  have hsub : U ⊆ V ∪ (closure V)ᶜ := by
    intro z hz
    by_cases hv : z ∈ V
    · exact Or.inl hv
    · right
      intro hc
      exact disjoint_left.mp hUF hz (hV.frontier_eq ▸ ⟨hc, hv⟩)
  have hUV : U ⊆ V := by
    rcases (canonical_log_halfstrip_isPreconnected s hs side).subset_or_subset hV
      isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun z hz hz' => hz' (subset_closure hz)) hsub with h | h
    · exact h
    · exact False.elim (h hwU (subset_closure hwV))
  intro z hz
  exact ⟨hside z, fun hzside => hUV ⟨hz, hzside⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
