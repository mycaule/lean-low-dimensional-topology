/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBandFullTurn
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCollarDescent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsBoundaryStrip
public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnnularCoreReparametrization

/-!
# An actual closed annulus retaining the original geodesic clock

The full-period canonical strip descends to a closed embedded annulus.
Its actual middle core has the unchanged original trace; reparametrizing
only the circle factor retains the given period-circle map pointwise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller.AngularTwist

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- The literal original full-period circle map in unit-circle coordinates. -/
def OriginalClosedGeodesic.circleParam (q : OriginalClosedGeodesic M) : Circle → X :=
  fun z => q.periodic.lift ((AddCircle.homeomorphCircle one_ne_zero).symm z)

theorem OriginalClosedGeodesic.circleParam_continuous (q : OriginalClosedGeodesic M) :
    Continuous q.circleParam := by
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  change Continuous ((q.periodic.lift : AddCircle (1 : ℝ) → X) ∘
    (AddCircle.homeomorphCircle one_ne_zero).symm)
  exact hcont.comp
    (AddCircle.homeomorphCircle one_ne_zero).symm.continuous

theorem OriginalClosedGeodesic.circleParam_range (q : OriginalClosedGeodesic M) :
    range q.circleParam = range q.curve := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hmem (t : AddCircle (1 : ℝ)) : q.periodic.lift t ∈ range q.curve := by
      induction t using QuotientAddGroup.induction_on with
      | H t => exact ⟨t, rfl⟩
    exact hmem _
  · rintro ⟨t, rfl⟩
    refine ⟨AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)), ?_⟩
    change q.periodic.lift ((AddCircle.homeomorphCircle one_ne_zero).symm
      (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ)))) = q.curve t
    rw [Homeomorph.symm_apply_apply]
    exact q.periodic.lift_coe t

theorem OriginalClosedGeodesic.circleParam_isEmbedding (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    Topology.IsEmbedding q.circleParam := by
  let := R.t2Space
  exact (q.circleParam_continuous.isClosedEmbedding
    (hq.comp (AddCircle.homeomorphCircle one_ne_zero).symm.injective)).isEmbedding

/-- A simple original full-period geodesic has an actual closed embedded
annulus with open interior and its same literal circle clock at the middle. -/
theorem OriginalClosedGeodesic.exists_closed_annulus_circleParam
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ e : Circle × I → X, Topology.IsClosedEmbedding e ∧
      IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∧
      ∀ z : Circle, e (z, angularCoreHeight) = q.circleParam z := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨B, hB, ho, hpoint⟩ := exists_full_period_annulus p s hs
    hpQ.1.continuous hpQ.1.isLocalHomeomorph.isOpenMap
    (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA)
  have hcore : range (fun z : Circle => B (z, angularCoreHeight)) = range q.curve :=
    (full_period_annulus_core p s hs B hpoint).trans
      (originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA).symm
  exact exists_annulus_with_prescribed_core_clock B hB ho q.circleParam
    (q.circleParam_isEmbedding hq) angularCoreHeight (q.circleParam_range.trans hcore.symm)

/-- The same annulus retains the original period-circle lift itself. -/
theorem OriginalClosedGeodesic.exists_closed_annulus_periodic_lift
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ e : Circle × I → X, Topology.IsClosedEmbedding e ∧
      IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∧
      ∀ z : AddCircle (1 : ℝ),
        e (AddCircle.homeomorphCircle one_ne_zero z, angularCoreHeight) = q.periodic.lift z := by
  obtain ⟨e, he, ho, hcore⟩ := q.exists_closed_annulus_circleParam hq
  refine ⟨e, he, ho, ?_⟩
  intro z
  simpa only [OriginalClosedGeodesic.circleParam, Homeomorph.symm_apply_apply] using
    hcore (AddCircle.homeomorphCircle one_ne_zero z)

end LowDimensionalTopology.Geometry.Surfaces
