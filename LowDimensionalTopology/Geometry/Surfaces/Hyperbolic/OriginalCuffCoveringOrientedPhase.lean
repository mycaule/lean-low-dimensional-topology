/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffOrientedFreeClass
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport

/-! A genuine covering-isometry square need only be injective on the
specified cuff. Its oriented projected full free class then fixes the
actual target BV phase, even if the whole projection identifies points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

/-- A real covering-isometry square and the oriented full free class
transport the prescribed simple cuff length and all actual foot phases.
Only the cuff restriction must be injective; the whole map need not be a
homeomorphism. No target clock, length, or phase equation is assumed. -/
theorem originalCuffTwistPhase_of_covering_isometry_freeClass
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (F : X → Y) (hFc : Continuous F) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z, N.halfPlaneCover (ι z) = F (M.halfPlaneCover z))
    (hFi : InjOn F (range q.curve))
    (hfree : FreelyHomotopic ⟨F q.toLoop.1, q.toLoop.2.map hFc⟩ r.toLoop) :
    r.length = q.length ∧ ∃ c : range q.curve → range r.curve,
      (∀ a, (c a).val = F a.val) ∧
      ∀ a b, originalCuffTwistPhase r hr (c a) (c b) =
        originalCuffTwistPhase q hq a b := by
  obtain ⟨u, hpoint, _hprefix, hlength⟩ :=
    M.exists_image_original_closed_geodesic N F ι hcover q
  have hu : Function.Injective (u.periodic.lift : AddCircle (1 : ℝ) → Y) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply hq
    change q.curve s = q.curve t
    apply hFi (mem_range_self s) (mem_range_self t)
    exact (hpoint s).symm.trans (hst.trans (hpoint t))
  have huq : FreelyHomotopic u.toLoop ⟨F q.toLoop.1, q.toLoop.2.map hFc⟩ :=
    s30b_fh_of_eq (fun a => hpoint a)
  have hur := s30b_fh_trans huq hfree
  have htrace := u.trace_eq_of_freelyHomotopic_general r hur
  let c (a : range q.curve) := originalCuffSameTraceFoot u r htrace
    (originalCuffMappedFoot q u F hpoint a)
  refine ⟨(u.length_eq_of_simple_trace_eq r hu hr htrace).symm.trans hlength,
    c, fun _ => rfl, ?_⟩
  intro a b
  have htransport := (originalCuffTwistPhase_of_covering_isometry q u hq hu F
    ι hcover hpoint).2 a b
  have hphase := u.phase_eq_of_freelyHomotopic r hu hr hur
    (originalCuffMappedFoot q u F hpoint a) (originalCuffMappedFoot q u F hpoint b)
  exact hphase.symm.trans htransport

end LowDimensionalTopology.Geometry.Surfaces
