/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNoncompactUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorCuffs
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller LiZhongQC

private theorem simple_circle_parameter
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c : C(Circle, X), Function.Injective c ∧ range c = range q.curve ∧
      ∀ t : I, c (Circle.expLoop t) = q.curve t := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun z => q.periodic.lift (e.symm z), hcont.comp e.symm.continuous⟩
  refine ⟨c, hq.comp e.symm.injective, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hmem (w : AddCircle (1 : ℝ)) : q.periodic.lift w ∈ range q.curve := by
        induction w using QuotientAddGroup.induction_on with
        | H t => exact ⟨t, rfl⟩
      exact hmem (e.symm z)
    · rintro ⟨t, rfl⟩
      refine ⟨e (t : AddCircle (1 : ℝ)), ?_⟩
      change q.periodic.lift (e.symm (e (t : AddCircle (1 : ℝ)))) = q.curve t
      simpa only [e.symm_apply_apply] using q.periodic.lift_coe t
  · intro t
    have hexp : e ((t : ℝ) : AddCircle (1 : ℝ)) = Circle.expLoop t := by
      dsimp only [e]
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.expLoop_apply]
      simp only [div_one]
    change q.periodic.lift (e.symm (Circle.expLoop t)) = q.curve (t : ℝ)
    simpa only [← hexp, e.symm_apply_apply] using q.periodic.lift_coe (t : ℝ)

private theorem circle_maps_homotopic_or_reverse_of_same_range
    {X : Type} [TopologicalSpace X] [T2Space X]
    (c d : C(Circle, X)) (hc : Function.Injective c) (hd : Function.Injective d)
    (h : range c = range d) : c.Homotopic d ∨ c.Homotopic (d.comp circleReversal) := by
  let ec : Circle ≃ₜ range c := c.continuous.isClosedEmbedding hc |>.isEmbedding.toHomeomorph
  let ed : Circle ≃ₜ range d := d.continuous.isClosedEmbedding hd |>.isEmbedding.toHomeomorph
  let e : Circle ≃ₜ Circle := ec.trans ((Homeomorph.setCongr h).trans ed.symm)
  have hcomp : d.comp (ContinuousMap.ofClass e) = c := by
    ext z
    exact congrArg Subtype.val (ed.apply_symm_apply ((Homeomorph.setCongr h) (ec z)))
  rcases Auxiliary.Topology.circleHomeomorphHomotopyDichotomy e with he | he
  · left
    simpa only [hcomp, ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl d).comp he
  · right
    simpa only [hcomp] using (ContinuousMap.Homotopic.refl d).comp he

/-- On any original hyperbolic surface, including a noncompact own pants
extension, a homeomorphism homotopic to the identity cannot carry one
simple original closed-geodesic trace to a different such trace. Neither
compactness nor an essential-circle certificate is assumed. -/
theorem OriginalClosedGeodesic.trace_eq_of_homotopic_id_image
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X))
    (himage : h '' range q.curve = range r.curve) : range q.curve = range r.curve := by
  let := R.t2Space
  obtain ⟨c, hc, hcRange, hcPoint⟩ := simple_circle_parameter q hq
  obtain ⟨d, hd, hdRange, hdPoint⟩ := simple_circle_parameter r hr
  let c' : C(Circle, X) := (ContinuousMap.ofClass h).comp c
  have hc' : Function.Injective c' := h.injective.comp hc
  have hRange : range c' = range d := by
    change range (h ∘ c) = range d
    rw [range_comp, hcRange, hdRange]
    exact himage
  have hmc : c.Homotopic c' := by
    simpa only [ContinuousMap.id_comp] using hhom.symm.comp (ContinuousMap.Homotopic.refl c)
  have hqc : FreelyHomotopic q.toLoop (circleRepresentativeLoop c) :=
    s30b_fh_symm (s30b_fh_of_eq hcPoint)
  have hdr : FreelyHomotopic (circleRepresentativeLoop d) r.toLoop := s30b_fh_of_eq hdPoint
  rcases circle_maps_homotopic_or_reverse_of_same_range c' d hc' hd hRange with H | H
  · exact q.trace_eq_of_freelyHomotopic_general r
      (s30b_fh_trans hqc (s30b_fh_trans (circleRepresentativeLoop_homotopic (hmc.trans H)) hdr))
  · have hrev : FreelyHomotopic
        ⟨(circleRepresentativeLoop d).1, (circleRepresentativeLoop d).2.symm⟩
        ⟨r.toLoop.1, r.toLoop.2.symm⟩ := by
      apply s30b_fh_of_eq
      intro t
      exact hdPoint (unitInterval.symm t)
    have hqr : FreelyHomotopic q.toLoop ⟨r.toLoop.1, r.toLoop.2.symm⟩ :=
      s30b_fh_trans hqc (s30b_fh_trans (circleRepresentativeLoop_homotopic (hmc.trans H))
        (s30b_fh_trans (circleRepresentativeLoop_reverse d) hrev))
    obtain ⟨r', _hr', hpoint, _hlen, hfree⟩ := r.exists_actual_parametric_reverse hr
    have hqr' := q.trace_eq_of_freelyHomotopic_general r' (s30b_fh_trans hqr (s30b_fh_symm hfree))
    apply hqr'.trans
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, (hpoint t).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨-t, ?_⟩
      rw [hpoint, neg_neg]

end LowDimensionalTopology.Geometry.Surfaces
