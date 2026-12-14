module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsWholeModelEquivalence

/-! A genuine native covering isometry transports the original simple
cuffs and the unchanged original pair-of-pants predicate in either orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}

/-- Actual simple full-period geodesics are transported with their whole
original clock, trace and full BV length under either orientation. -/
theorem OriginalClosedGeodesic.exists_simple_image_of_covering_isometry
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (e : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u)) :
    ∃ r : OriginalClosedGeodesic N,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      (∀ t, r.curve t = e (q.curve t)) ∧
      range r.curve = e '' range q.curve ∧ r.length = q.length := by
  obtain ⟨r, hr, _hprefix, hlen⟩ := M.exists_image_original_closed_geodesic N e ι hcover q
  refine ⟨r, ?_, hr, ?_, hlen⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply hq
    change q.curve s = q.curve t
    apply e.injective
    rw [← hr s, ← hr t]
    exact hst
  · calc
      range r.curve = range ((e : X → Y) ∘ q.curve) := congrArg range (funext hr)
      _ = e '' range q.curve := range_comp e q.curve

/-- The original open pants, compact closure, true planar topology and
all actual simple frontier geodesics survive a genuine covering isometry. -/
theorem IsHyperbolicPairOfPants.map_covering_isometry
    {P : Set X} (hP : IsHyperbolicPairOfPants M P)
    (e : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (ι u) = e (M.halfPlaneCover u)) :
    IsHyperbolicPairOfPants N (e '' P) := by
  obtain ⟨hop, hcompact, ⟨φ⟩, hboundary⟩ := hP
  refine ⟨e.isOpenMap P hop, ?_, ⟨(e.image P).symm.trans φ⟩, ?_⟩
  · rw [← e.image_closure]
    exact hcompact.image e.continuous
  · intro y hy
    rw [← e.image_frontier] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨q, hq, htrace⟩ := hboundary x hx
    obtain ⟨r, hr, _hpoint, hrtrace, _hlen⟩ :=
      q.exists_simple_image_of_covering_isometry hq e ι hcover
    refine ⟨r, hr, ?_⟩
    rw [hrtrace, htrace, e.image_connectedComponentIn hx, e.image_frontier]

end LowDimensionalTopology.Geometry.Surfaces
