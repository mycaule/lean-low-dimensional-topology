/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTracePhase
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringIsometryRectifiableTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport

/-! A whole covering isometry compares all original full cuff phases
with one common sign, even when the target cuff has an independently
chosen original clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Comparing actual full cuff traces through a given covering isometry
preserves every phase or inverts every phase. The parametrization of the
specified target cuff is retained. -/
theorem originalCuffTwistPhase_covering_trace_eq_or_inv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (F : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, N.halfPlaneCover (ι u) = F (M.halfPlaneCover u))
    (htrace : F '' range q.curve = range r.curve) :
    let B : range q.curve ≃ₜ range r.curve :=
      (F.image (range q.curve)).trans (Homeomorph.setCongr htrace)
    (∀ a b, originalCuffTwistPhase q hq a b = originalCuffTwistPhase r hr (B a) (B b)) ∨
    (∀ a b, originalCuffTwistPhase q hq a b = (originalCuffTwistPhase r hr (B a) (B b))⁻¹) := by
  obtain ⟨s, hs, hpoint, hstrace, _hlen⟩ :=
    q.exists_simple_image_of_covering_isometry hq F ι hcover
  have hsr : range s.curve = range r.curve := hstrace.trans htrace
  have hp := (originalCuffTwistPhase_of_covering_isometry q s hq hs F ι hcover hpoint).2
  let B : range q.curve ≃ₜ range r.curve :=
    (F.image (range q.curve)).trans (Homeomorph.setCongr htrace)
  have hfoot (a : range q.curve) :
      originalCuffSameTraceFoot s r hsr (originalCuffMappedFoot q s F hpoint a) = B a :=
    Subtype.ext rfl
  rcases s.phase_eq_or_inv_of_simple_trace_eq r hs hr hsr with h | h
  · left
    intro a b
    exact (hp a b).symm.trans (by rw [h, hfoot a, hfoot b])
  · right
    intro a b
    exact (hp a b).symm.trans (by rw [h, hfoot a, hfoot b])

/-- Inversion of every phase survives either common sign in the same
actual cuff comparison. -/
theorem circlePhase_inversion_of_signed_comparison
    {A B : Type*} (p : A → A → Circle) (q : B → B → Circle)
    (F : A → B) (J : A → A) (K : B → B)
    (hcompare : (∀ a b, p a b = q (F a) (F b)) ∨
      (∀ a b, p a b = (q (F a) (F b))⁻¹))
    (hcomm : ∀ a, F (J a) = K (F a))
    (hK : ∀ a b, q (K a) (K b) = (q a b)⁻¹) :
    ∀ a b, p (J a) (J b) = (p a b)⁻¹ := by
  rcases hcompare with h | h
  · intro a b
    simp only [h, hcomm, hK]
  · intro a b
    simp only [h, hcomm, hK, inv_inv]

end LowDimensionalTopology.Geometry.Surfaces
