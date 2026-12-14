/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffParametricReversal
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport

/-! A genuine same-carrier covering isometry transports the full original BV
phase of the specified curves and actual ordered feet. Literal clock
reversal inverts this phase, using the original parametric reversal theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R S : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}

/-- A genuine same-carrier covering isometry preserves the full original
BV phase when the two specified cuff curves have the same actual clock. -/
theorem originalCuffTwistPhase_of_same_curve_covering_isometry
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u)
    (hcurve : ∀ t : ℝ, r.curve t = q.curve t)
    (a₀ a₁ : range q.curve) (b₀ b₁ : range r.curve)
    (h₀ : b₀.val = a₀.val) (h₁ : b₁.val = a₁.val) :
    originalCuffTwistPhase r hr b₀ b₁ = originalCuffTwistPhase q hq a₀ a₁ := by
  have hphase := (originalCuffTwistPhase_of_covering_isometry q r hq hr id ι hcover hcurve).2 a₀ a₁
  have hfoot₀ : originalCuffMappedFoot q r id hcurve a₀ = b₀ := Subtype.ext h₀.symm
  have hfoot₁ : originalCuffMappedFoot q r id hcurve a₁ = b₁ := Subtype.ext h₁.symm
  rwa [hfoot₀, hfoot₁] at hphase

/-- Literal parameter reversal in the actual mirror model inverts the
full original BV phase, through the genuine whole covering isometry.
Both specified original curves and both actual ordered feet are retained. -/
theorem originalCuffTwistPhase_of_reverse_curve_covering_isometry
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u)
    (hcurve : ∀ t : ℝ, r.curve t = q.curve (-t))
    (a₀ a₁ : range q.curve) (b₀ b₁ : range r.curve)
    (h₀ : b₀.val = a₀.val) (h₁ : b₁.val = a₁.val) :
    originalCuffTwistPhase r hr b₀ b₁ = (originalCuffTwistPhase q hq a₀ a₁)⁻¹ := by
  obtain ⟨s, hs, hspoint, _hstrace, _hslen⟩ :=
    q.exists_simple_image_of_covering_isometry hq (Homeomorph.refl X) ι hcover
  have hrev (t : ℝ) : r.curve t = s.curve (-t) := (hcurve t).trans (hspoint (-t)).symm
  let c₀ := originalCuffMappedFoot q s id hspoint a₀
  let c₁ := originalCuffMappedFoot q s id hspoint a₁
  have hphase := (originalCuffTwistPhase_of_covering_isometry q s hq hs id ι hcover hspoint).2 a₀ a₁
  have hreverse := (originalCuffTwistPhase_of_parametric_reversal s r hs hr hrev).2 c₀ c₁
  have hfoot₀ : originalCuffReversalFoot s r hrev c₀ = b₀ := Subtype.ext h₀.symm
  have hfoot₁ : originalCuffReversalFoot s r hrev c₁ = b₁ := Subtype.ext h₁.symm
  rw [hfoot₀, hfoot₁] at hreverse
  exact hreverse.trans (congrArg (fun z : Circle => z⁻¹) hphase)

end LowDimensionalTopology.Geometry.Surfaces
