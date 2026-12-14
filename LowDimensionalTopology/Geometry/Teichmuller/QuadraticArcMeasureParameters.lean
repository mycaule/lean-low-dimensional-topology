module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticArcMeasures

/-! Canonical arc measures commute with every actual embedded change of interval parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas}
  {A : SingularFoliationAtlas R}

theorem quadraticCoordinatePatch_image_parameter (α β : A.TransverseArc)
    (σ : C(unitInterval, unitInterval)) (hσ : Function.Injective σ)
    (hcurve : ∀ t, β.curve t = α.curve (σ t))
    (P : QuadraticTransverseCoordinatePatch (q := q) A β) :
    ∃ Q : QuadraticTransverseCoordinatePatch (q := q) A α,
      Q.interval = σ '' P.interval ∧
        |Q.height Q.right - Q.height Q.left| = |P.height P.right - P.height P.left| := by
  have build (a b : unitInterval) (hab : a ≤ b)
      (himage : σ '' P.interval = Icc a b)
      (habs : |(P.chart (α.curve b)).im - (P.chart (α.curve a)).im| =
        |P.height P.right - P.height P.left|) :
      ∃ Q : QuadraticTransverseCoordinatePatch (q := q) A α,
        Q.interval = σ '' P.interval ∧
          |Q.height Q.right - Q.height Q.left| = |P.height P.right - P.height P.left| := by
    have hsource : ∀ t ∈ Icc a b, α.curve t ∈ P.chart.source := by
      intro t ht
      rw [← himage] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      rw [← hcurve u]
      exact P.source u hu
    have hcont : ContinuousOn (fun t => (P.chart (α.curve t)).im) (Icc a b) :=
      Complex.continuous_im.comp_continuousOn
        (P.chart.continuousOn.comp α.curve.continuous.continuousOn hsource)
    have hinj : (Icc a b).InjOn (fun t => (P.chart (α.curve t)).im) := by
      intro x hx y hy hxy
      rw [← himage] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      have heq : P.height u = P.height v := by
        simpa only [QuadraticTransverseCoordinatePatch.height, hcurve] using hxy
      apply congrArg σ
      rcases P.monotone with hm | hm
      · exact hm.injOn hu hv heq
      · exact hm.injOn hu hv heq
    exact ⟨⟨P.chart, P.natural, a, b, hab, hsource,
      hcont.strictMonoOn_of_injOn_Icc' hab hinj⟩, himage.symm, habs⟩
  rcases σ.continuous.strictMono_of_inj hσ with hm | hm
  · apply build (σ P.left) (σ P.right) (hm.monotone P.left_le_right)
    · exact σ.continuous.continuousOn.image_Icc_of_monotoneOn P.left_le_right (hm.monotone.monotoneOn _)
    · simp only [← hcurve]
  · apply build (σ P.right) (σ P.left) (hm.antitone P.left_le_right)
    · exact σ.continuous.continuousOn.image_Icc_of_antitoneOn P.left_le_right (hm.antitone.antitoneOn _)
    · simp only [← hcurve]
      exact abs_sub_comm _ _

/-- Pullback along an interval embedding preserves the actual natural-coordinate law. -/
theorem quadraticArcMeasureLaw_comap (α β : A.TransverseArc)
    (σ : C(unitInterval, unitInterval)) (hσ : Function.Injective σ)
    (hcurve : ∀ t, β.curve t = α.curve (σ t))
    (μ : Measure unitInterval) (hμ : HasQuadraticArcMeasureLaw (q := q) α μ) :
    HasQuadraticArcMeasureLaw (q := q) β (Measure.comap (σ : unitInterval → unitInterval) μ) := by
  have hemb := (σ.continuous.isClosedEmbedding hσ).measurableEmbedding
  intro P
  obtain ⟨Q, hQinterval, hQheight⟩ := quadraticCoordinatePatch_image_parameter α β σ hσ hcurve P
  rw [hemb.comap_apply, ← hQinterval, hμ Q, hQheight]

/-- The same measure is retained, with precisely the image interval as support. -/
theorem canonicalQuadraticArcMeasure_map_embedding
    (hA : IsHorizontalFoliationAtlasOf R q A) (α β : A.TransverseArc)
    (σ : C(unitInterval, unitInterval)) (hσ : Function.Injective σ)
    (hcurve : ∀ t, β.curve t = α.curve (σ t)) :
    Measure.map (σ : unitInterval → unitInterval) (canonicalQuadraticArcMeasure (q := q) β) =
      (canonicalQuadraticArcMeasure (q := q) α).restrict (range σ) := by
  have hemb := (σ.continuous.isClosedEmbedding hσ).measurableEmbedding
  have hcomap := quadraticArcMeasureLaw_unique hA β
    (Measure.comap (σ : unitInterval → unitInterval) (canonicalQuadraticArcMeasure (q := q) α))
    (canonicalQuadraticArcMeasure (q := q) β)
    (quadraticArcMeasureLaw_comap α β σ hσ hcurve _ (canonicalQuadraticArcMeasure_law hA α))
    (canonicalQuadraticArcMeasure_law hA β)
  rw [← hcomap, hemb.map_comap]

/-- Equality of the actual parameterized curves gives equality of their canonical measures. -/
theorem canonicalQuadraticArcMeasure_eq_of_curve_eq
    (hA : IsHorizontalFoliationAtlasOf R q A) (α β : A.TransverseArc)
    (hcurve : ∀ t, β.curve t = α.curve t) :
    canonicalQuadraticArcMeasure (q := q) α = canonicalQuadraticArcMeasure (q := q) β := by
  have heq := canonicalQuadraticArcMeasure_map_embedding hA α β (ContinuousMap.id _) Function.injective_id hcurve
  simpa only [ContinuousMap.coe_id, Measure.map_id, range_id, Measure.restrict_univ] using heq.symm

end LowDimensionalTopology.Geometry.Teichmuller
