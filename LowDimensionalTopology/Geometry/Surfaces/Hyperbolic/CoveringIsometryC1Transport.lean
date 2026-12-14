module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalGeodesicLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification

/-! Actual native isometries transport C1 pieces, including their one-sided
endpoint derivatives and complete weighted lengths. The covering construction
keeps the given original surface parametrization, in either orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ComplexConjugate
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Reflect the actual curve and its actual velocity in the imaginary axis. -/
def C1CurvePiece.mapAxisReflection (c : C1CurvePiece) : C1CurvePiece where
  a := c.a
  b := c.b
  ordered := c.ordered
  curve t := UpperHalfPlane.J • c.curve t
  velocity t := -conj (c.velocity t)
  continuous_curve := (continuous_const_smul UpperHalfPlane.J).comp_continuousOn c.continuous_curve
  continuous_velocity := (Complex.continuous_conj.comp_continuousOn c.continuous_velocity).neg
  hasDerivWithin t ht := by
    have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t
      (c.hasDerivWithin t ht)).neg
    convert h using 1 <;>
      simp only [Function.comp_def, UpperHalfPlane.coe_J_smul,
        Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe]
    rfl

theorem C1CurvePiece.mapAxisReflection_length (c : C1CurvePiece) :
    c.mapAxisReflection.length = c.length := by
  apply intervalIntegral.integral_congr
  intro t _
  change ‖-conj (c.velocity t)‖ / (UpperHalfPlane.J • c.curve t).im = _
  have hi : (UpperHalfPlane.J • c.curve t).im = (c.curve t).im := by
    change (((UpperHalfPlane.J • c.curve t : ℍ) : ℂ)).im = _
    rw [UpperHalfPlane.coe_J_smul]
    simp
  simp only [hi, norm_neg, Complex.norm_conj, weightedSpeed]

/-- Every actual half-plane isometry preserves the original C1 clock and
length; the orientation-reversing case is built from the true reflection. -/
theorem C1CurvePiece.exists_isometry_image (c : C1CurvePiece)
    (f : ℍ → ℍ) (hf : Isometry f) :
    ∃ d : C1CurvePiece, d.a = c.a ∧ d.b = c.b ∧
      (∀ t : ℝ, d.curve t = f (c.curve t)) ∧ d.length = c.length := by
  obtain ⟨A, hA | hA⟩ := isometry_exists_sl2_or_reflected hf
  · refine ⟨c.mapSL2 A, rfl, rfl, ?_, c.mapSL2_length A⟩
    intro t
    rw [hA]
    rfl
  · refine ⟨c.mapAxisReflection.mapSL2 A, rfl, rfl, ?_, ?_⟩
    · intro t
      rw [hA]
      rfl
    · rw [C1CurvePiece.mapSL2_length, c.mapAxisReflection_length]

end LowDimensionalTopology.Geometry.Hyperbolic
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A genuine native covering square transports the actual surface C1
record with its entire original clock and complete length. No analyticity
or orientation choice is imposed on the underlying surface map. -/
theorem HyperbolicSurfaceModel.exists_c1_image_of_covering_isometry
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X → Y) (f : ℍ → ℍ) (hf : Isometry f)
    (hcover : ∀ u : ℍ, N.halfPlaneCover (f u) = e (M.halfPlaneCover u))
    (q : HyperbolicSurfaceC1CurvePiece M) :
    ∃ r : HyperbolicSurfaceC1CurvePiece N,
      (∀ t : I, r.curve t = e (q.curve t)) ∧ r.length = q.length := by
  let d := q.toQuotient.lift
  have ha : d.toHalfPlane.a = 0 := q.toQuotient.lift_spec.1
  have hb : d.toHalfPlane.b = 1 := q.toQuotient.lift_spec.2.1
  have hd (t : I) : M.halfPlaneCover (d.toHalfPlane.curve t) = q.curve t := by
    change M.discCover (discFiniteHomeomorph.symm
      (halfPlaneToDisc (discToHalfPlane (d.curve t)))) = q.curve t
    rw [halfPlaneToDisc_discToHalfPlane]
    change M.homeomorph.symm (discQuotientProjection M.invariant (d.curve t)) = q.curve t
    rw [q.toQuotient.lift_spec.2.2 t]
    exact M.homeomorph.symm_apply_apply _
  obtain ⟨c, hca, hcb, hc, hlen⟩ := d.toHalfPlane.exists_isometry_image f hf
  have h0 : c.toDisc.a = 0 := hca.trans ha
  have h1 : c.toDisc.b = 1 := hcb.trans hb
  refine ⟨N.projectDiscC1Piece c.toDisc h0 h1, ?_, ?_⟩
  · intro t
    change N.halfPlaneCover (c.curve t) = e (q.curve t)
    rw [hc, hcover, hd]
  · rw [N.projectDiscC1Piece_length, c.toDisc_length, hlen]
    exact d.toHalfPlane_length

end LowDimensionalTopology.Geometry.Surfaces
