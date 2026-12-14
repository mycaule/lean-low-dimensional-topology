/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredProductProfiles
public import LowDimensionalTopology.External.LiZhongQC.LiZhongExternal.Topology.InvarianceOfDomain

/-! Product charts normalized by the two actual transverse measures. -/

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


theorem local_chart_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ (e : ℂ → ℂ) = f := by
  have ho : IsOpenMap (U.domRestrict f) := by
    intro V hV
    have hsub : Subtype.val '' V ⊆ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    rw [show U.domRestrict f = f ∘ Subtype.val from rfl, Set.image_comp]
    exact LiZhongExternal.Topology.invariance_of_domain_finiteDimensional _ _
      (hU.isOpenMap_subtype_val V hV) (hc.mono hsub) (hi.mono hsub)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv f U) hc ho hU, rfl, rfl⟩

theorem exists_square {D : Set ℂ} (h : D ∈ 𝓝 (0 : ℂ)) :
    ∃ d : ℝ, 0 < d ∧ square d ⊆ D := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r / 3, by positivity, ?_⟩
  intro z hz
  apply hs
  rw [Metric.mem_ball, dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z, abs_le.mpr hz.1, abs_le.mpr hz.2]

theorem square_mem {d : ℝ} (hd : 0 < d) : square d ∈ 𝓝 (0 : ℂ) := by
  refine mem_of_superset (Metric.ball_mem_nhds _ hd) ?_
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le),
    abs_le.mp ((Complex.abs_im_le_norm z).trans hz.le)⟩

theorem PlaqueKey.of_chart {r : X → ℝ} {U : Set X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ F.atlas.charts) (hs : U ⊆ e.source)
    (h : ∀ x ∈ U, ∀ y ∈ U, (e x).im = (e y).im ↔ r x = r y) :
    PlaqueKey F r U :=
  fun _ _ => ⟨e, he, U, self_mem_nhdsWithin, hs, h⟩

variable {G : SingularMeasuredFoliation R}

theorem exists_measured_product_chart (hF : F.IsNondegenerate) (hG : G.IsNondegenerate)
    (ht : AreTransverseMeasuredFoliations F G)
    {p : X} (hp : p ∉ F.atlas.singular) :
    ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧ e p = 0 ∧ e.source ⊆ F.atlas.singularᶜ ∧
      Calibrated F (fun x => (e x).re) e.source ∧ Calibrated G (fun x => (e x).im) e.source := by
  obtain ⟨e, he, f, hf, c, _, hc, hs, hcf⟩ := ht.2.1 p hp
  let E := c.transHomeomorph (Homeomorph.subRight (c p))
  have hE0 : E p = 0 := sub_self _
  have hp0 : (0 : ℂ) ∈ E.target := hE0 ▸ E.map_source (show p ∈ E.source from hc)
  obtain ⟨d, hd, hsq⟩ := exists_square (E.open_target.mem_nhds hp0)
  let U := E.symm '' square d
  have hU : U ⊆ E.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact E.map_target (hsq hz)
  have hframe : Frame (square d) E E.symm :=
    ⟨fun _ hz => E.right_inv (hsq hz), E.continuousOn_symm.mono hsq, E.continuousOn.mono hU⟩
  have h₁ : PlaqueKey F (fun x => (E x).re) U := by
    apply PlaqueKey.of_chart he (fun _ hx => (hs (hU hx)).1)
    intro x hx y hy
    change _ ↔ (c x - c p).re = (c y - c p).re
    rw [Complex.sub_re, Complex.sub_re, sub_left_inj, hcf x (hU hx), hcf y (hU hy)]
  have h₂ : PlaqueKey G (fun x => (E x).im) U := by
    apply PlaqueKey.of_chart hf (fun _ hx => (hs (hU hx)).2)
    intro x hx y hy
    change _ ↔ (c x - c p).im = (c y - c p).im
    rw [Complex.sub_im, Complex.sub_im, sub_left_inj, hcf x (hU hx), hcf y (hU hy)]
  obtain ⟨P, Q, hP, hQ⟩ := hframe.calibrate hF hG hd (square_box hd) h₁ h₂
  obtain ⟨g, hg, heq⟩ := local_chart_of_injOn isOpen_interior
    ((continuousOn_pair P Q).mono interior_subset) ((injOn_pair P Q).mono interior_subset)
  let A := E.trans g
  have ha : A.source ⊆ U := fun x hx =>
    ⟨E x, interior_subset (hg ▸ (show E x ∈ g.source from hx.2)), E.left_inv hx.1⟩
  refine ⟨A, ⟨hc, ?_⟩, ?_, fun x hx => F.atlas.chart_regular _ he (hs (hU (ha hx))).1, ?_⟩
  · change E p ∈ g.source
    rw [hg, hE0]
    exact mem_interior_iff_mem_nhds.mpr (square_mem hd)
  · change g (E p) = 0
    rw [heq, hE0]
    exact Complex.ext P.zero Q.zero
  · change Calibrated F (fun x => (g (E x)).re) A.source ∧
      Calibrated G (fun x => (g (E x)).im) A.source
    rw [heq]
    exact ⟨hP.restrict ha, hQ.restrict ha⟩


end LowDimensionalTopology.Geometry.Teichmuller.Measured
