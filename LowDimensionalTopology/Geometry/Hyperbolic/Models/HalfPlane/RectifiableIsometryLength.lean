module
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RectifiableMobiusLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation

/-! Full weighted BV arclength is invariant under every actual half-plane
isometry. Reflection preserves the actual Euclidean variation clock; no
regularity assumption is added to the original curve parametrization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate ENNReal
namespace LowDimensionalTopology.Geometry.RectifiableCurve
open Hyperbolic

/-- The genuine axis reflection in the original ambient complex coordinates. -/
def mapHalfPlaneAxisReflection (c : RectifiableCurve) : RectifiableCurve where
  a := c.a
  b := c.b
  ordered := c.ordered
  curve t := -conj (c.curve t)
  continuous := (Complex.continuous_conj.comp_continuousOn c.continuous).neg
  boundedVariation := by
    have hi : Isometry (fun z : ℂ => -conj z) := isometry_neg.comp Complex.isometry_conj
    exact hi.lipschitzWith.comp_boundedVariationOn c.boundedVariation

theorem mapHalfPlaneAxisReflection_clock (c : RectifiableCurve) (t : ℝ) :
    c.mapHalfPlaneAxisReflection.clock t = c.clock t := by
  have hv (s : Set ℝ) : eVariationOn c.mapHalfPlaneAxisReflection.curve s =
      eVariationOn c.curve s := by
    apply Auxiliary.Topology.eVariationOn_eq_of_pair_edist_eq
    intro x _ y _
    exact (isometry_neg.comp Complex.isometry_conj).edist_eq _ _
  change (if c.a ≤ t then
    (eVariationOn c.mapHalfPlaneAxisReflection.curve (Icc c.a c.b ∩ Icc c.a t)).toReal
    else -(eVariationOn c.mapHalfPlaneAxisReflection.curve (Icc c.a c.b ∩ Icc t c.a)).toReal) = _
  rw [hv, hv]
  rfl

/-- Reflection preserves the full weighted integral by preserving its
actual variation parameter and the Poincaré density pointwise. -/
theorem mapHalfPlaneAxisReflection_weightedLength (c : RectifiableCurve) :
    c.mapHalfPlaneAxisReflection.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) =
      c.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) := by
  have hfactor : EqOn c.mapHalfPlaneAxisReflection.curve
      ((fun t => -conj (c.arclengthFactor t)) ∘ c.mapHalfPlaneAxisReflection.clock)
      (Icc c.mapHalfPlaneAxisReflection.a c.mapHalfPlaneAxisReflection.b) := by
    intro t ht
    change -conj (c.curve t) = -conj (c.arclengthFactor (c.mapHalfPlaneAxisReflection.clock t))
    rw [c.mapHalfPlaneAxisReflection_clock]
    exact congrArg (fun z : ℂ => -conj z) (c.arclengthFactor_spec.2.1 ht)
  rw [c.mapHalfPlaneAxisReflection.weightedLength_eq_of_factor _ hfactor]
  have hlen : c.mapHalfPlaneAxisReflection.euclideanLength = c.euclideanLength :=
    c.mapHalfPlaneAxisReflection_clock c.b
  rw [hlen, weightedLength]
  apply lintegral_congr
  intro t
  simp

/-- The genuine full isometry classification gives an actual transformed
continuous BV curve with the same original parameter and full weighted length. -/
theorem exists_halfPlane_isometry_image (c : RectifiableCurve)
    (hpos : ∀ t ∈ Icc c.a c.b, 0 < (c.curve t).im)
    (f : ℍ → ℍ) (hf : Isometry f) :
    ∃ d : RectifiableCurve, d.a = c.a ∧ d.b = c.b ∧
      (∃ _hdpos : ∀ t ∈ Icc d.a d.b, 0 < (d.curve t).im,
        ∀ t (ht : t ∈ Icc c.a c.b),
          d.curve t = ((f ⟨c.curve t, hpos t ht⟩ : ℍ) : ℂ)) ∧
      d.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) =
        c.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) := by
  obtain ⟨A, hA | hA⟩ := isometry_exists_sl2_or_reflected hf
  · refine ⟨c.mapHalfPlaneSL2 A hpos, rfl, rfl, ?_, c.mapHalfPlaneSL2_weightedLength A hpos⟩
    refine ⟨fun t _ => (A • UpperHalfPlane.ofComplex (c.curve t)).im_pos, ?_⟩
    intro t ht
    rw [hA]
    change ((A • UpperHalfPlane.ofComplex ((⟨c.curve t, hpos t ht⟩ : ℍ) : ℂ) : ℍ) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply]
  · have hcpos : ∀ t ∈ Icc c.mapHalfPlaneAxisReflection.a c.mapHalfPlaneAxisReflection.b,
        0 < (c.mapHalfPlaneAxisReflection.curve t).im := by
      intro t ht
      simpa only [mapHalfPlaneAxisReflection, Complex.neg_im, Complex.conj_im, neg_neg] using hpos t ht
    refine ⟨c.mapHalfPlaneAxisReflection.mapHalfPlaneSL2 A hcpos, rfl, rfl, ?_, ?_⟩
    · refine ⟨fun t _ => (A • UpperHalfPlane.ofComplex (c.mapHalfPlaneAxisReflection.curve t)).im_pos, ?_⟩
      intro t ht
      rw [hA]
      change ((A • UpperHalfPlane.ofComplex (-conj (c.curve t)) : ℍ) : ℂ) = _
      rw [← UpperHalfPlane.coe_J_smul (⟨c.curve t, hpos t ht⟩ : ℍ), UpperHalfPlane.ofComplex_apply]
      rfl
    · rw [mapHalfPlaneSL2_weightedLength, mapHalfPlaneAxisReflection_weightedLength]

end LowDimensionalTopology.Geometry.RectifiableCurve
