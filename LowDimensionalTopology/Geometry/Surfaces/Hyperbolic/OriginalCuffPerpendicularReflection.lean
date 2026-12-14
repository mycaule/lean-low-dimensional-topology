module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffReflectionClock
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.NativeLineReflections
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.CommonPerpendicularInvariance

/-!
# Actual cuff phase under a given perpendicular mirror lift

The genuine mirror preserves its perpendicular line and fixes only their
intersection on that line. Its action on the actual unit-speed parameter
is therefore reflection about the intersection time. The original cuff
clock and BV phase are transported by the preceding concrete interfaces.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A genuine perpendicular mirror reflects the same given unit-speed
parameter about its actual intersection time. -/
theorem HalfPlaneLine.reflection_geodesic_parameter_of_orthogonalAt
    (L K : HalfPlaneLine) {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (hrange : range γ = K.carrier) (t₀ : ℝ) (horth : L.OrthogonalAt K (γ t₀))
    (s : ℝ) : L.reflection (γ s) = γ (2 * t₀ - s) := by
  have hfixed : L.reflection (γ t₀) = γ t₀ :=
    (L.reflection_fixed_iff _).mpr horth.1
  by_cases hs : s = t₀
  · rw [hs, hfixed, show 2 * t₀ - t₀ = t₀ by ring]
  · have hsK : γ s ∈ K.carrier := hrange ▸ mem_range_self s
    have hmove := L.reflection_ne_of_perpendicular K (γ t₀) (γ s) horth hsK
      (hγ.1.injective.ne hs)
    have himage := L.reflection_image_of_orthogonalAt K (γ t₀) horth
    have hpoint : L.reflection (γ s) ∈ range γ := by
      rw [hrange]
      exact himage ▸ mem_image_of_mem L.reflection hsK
    obtain ⟨u, hu⟩ := hpoint
    have hd : dist (γ u) (γ t₀) = dist (γ s) (γ t₀) := by
      calc
        _ = dist (L.reflection (γ s)) (L.reflection (γ t₀)) := by rw [hu, hfixed]
        _ = _ := L.reflection_isometry.dist_eq _ _
    rw [hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq, abs_eq_abs] at hd
    rcases hd with hsame | hopp
    · have hus : u = s := by linarith
      exact (hmove (hu.symm.trans (congrArg γ hus))).elim
    · have huvalue : u = 2 * t₀ - s := by linarith
      exact hu.symm.trans (congrArg γ huvalue)

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

/-- The specified map's actual perpendicular mirror lift inverts the
original BV phase of the same two ordered cuff feet. The existence of
this mirror lift for the given original pants geometry is an explicit input. -/
theorem originalCuffTwistPhase_of_perpendicular_reflection
    {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    {B : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (J : Y ≃ₜ Y) (hJcuff : J '' range q.curve = range q.curve)
    (L K : HalfPlaneLine)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (L.reflection z) = J (B.halfPlaneCover z))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (hrange : range γ = K.carrier) (t₀ : ℝ) (horth : L.OrthogonalAt K (γ t₀))
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
        (originalCuffReflectionFoot q J hJcuff c₁) =
      (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  exact originalCuffTwistPhase_of_axis_reflection q hq J hJcuff
    (halfPlaneLineReflectionIsometry L) hcover hγ hκcont hκmono hproj hperiod (2 * t₀)
    (L.reflection_geodesic_parameter_of_orthogonalAt K hγ hrange t₀ horth) c₀ c₁

end LowDimensionalTopology.Geometry.Surfaces
