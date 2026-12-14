module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisSideOrientation
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.FullDisplacementDetermination
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffReflectionClock

/-!
# Actual cuff phase from a negative lift preserving the same physical side

The actual matrix preserves the cuff's normalized axis, as checked at two
points, and sends one genuine right-side point back to that side. Negative
orientation then derives the full reversed axis parameter. The preceding
original-clock theorem produces the reversed original clock and inverts the
actual BV phase. No phase or axis-reversal law is assumed.

Constructing this same-side geometry from the given original pants/copy
incidence is a later step; this is not the complete marked FN reflection law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

/-- Same-side preservation derives the normalized-axis reversal and its full
original BV cuff phase law. All hypotheses concern actual points and maps. -/
theorem originalCuffTwistPhase_of_side_preserving_negative_lift
    {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    {B : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (J : Y ≃ₜ Y) (hJcuff : J '' range q.curve = range q.curve)
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (g • z) = J (B.halfPlaneCover z))
    (h1 : (g • metricProbe 0 1 (by norm_num)).re = 0)
    (h2 : (g • metricProbe 0 2 (by norm_num)).re = 0)
    (z : ℍ) (hz : 0 < z.re) (hgz : 0 < (g • z).re)
    {κ : ℝ → ℝ} (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (imaginaryAxisParam (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
        (originalCuffReflectionFoot q J hJcuff c₁) =
      (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  obtain ⟨c, haxis⟩ := negative_realGL_vertical_axis_reversal_of_same_side g hneg h1 h2 z hz hgz
  have hγ : IsHGeodesicParam imaginaryAxisParam := by
    refine ⟨imaginaryAxisParam_isometry, ?_⟩
    have hrange : range imaginaryAxisParam = (HalfPlaneLine.vertical 0).carrier := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        change (imaginaryAxisParam t).re = 0
        have he := congrArg Complex.re (imaginaryAxisParam_coe t)
        simpa [UpperHalfPlane.coe_re] using he
      · intro hw
        change w.re = 0 at hw
        refine ⟨Real.log w.im, ?_⟩
        apply UpperHalfPlane.ext
        rw [imaginaryAxisParam_coe, Real.exp_log w.im_pos]
        apply Complex.ext <;> simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hw]
    exact hrange.symm ▸ (HalfPlaneLine.vertical 0).isHLine
  exact originalCuffTwistPhase_of_axis_reflection q hq J hJcuff
    (hGLIsometry g) hcover hγ hκcont hκmono hproj hperiod c haxis c₀ c₁

end LowDimensionalTopology.Geometry.Surfaces
