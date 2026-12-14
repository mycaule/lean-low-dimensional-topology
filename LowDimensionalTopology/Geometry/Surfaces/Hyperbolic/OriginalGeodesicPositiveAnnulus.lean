/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicClosedAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveBandAnnularCoordinates

/-!
# Positive annular neighborhoods of actual simple closed geodesics

The annulus is constructed from the original full-period canonical strip.
An actual circle homeomorphism retains any given parametrization of its
geodesic core. Its continuous angle lift selects the positive transverse
direction; no regularity of the original circle clock is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller.AngularTwist

/-- Any original embedded circle with the same trace as an actual simple
closed geodesic has a positive closed annular neighborhood retaining the
given circle pointwise as its middle level. -/
theorem OriginalClosedGeodesic.nonempty_positiveAnnularNeighborhood_of_trace
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (c : Circle → X) (hc : Topology.IsEmbedding c) (htrace : range c = range q.curve) :
    Nonempty (OriginalPositiveAnnularNeighborhood R c) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hpa : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) R.toRiemannAtlas p :=
    M.halfPlaneCover_analytic.comp
      (riemannAnalyticMap_of_contMDiff_ofManifold
        (LiZhongQC.k22u_mdifferentiable_contMDiff (LiZhongQC.s27t_mdifferentiable_smul Q⁻¹)))
  let θ := canonicalBandWidth s hs
  obtain ⟨B, hB, ho, hpoint⟩ := exists_full_period_annulus p s hs
    hpQ.1.continuous hpQ.1.isLocalHomeomorph.isOpenMap
    (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA)
  let b : Circle → X := fun z => B (z, angularCoreHeight)
  have hbrange : range b = range c :=
    ((full_period_annulus_core p s hs B hpoint).trans
      (originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA).symm).trans htrace.symm
  have hbc : Continuous b := hB.continuous.comp (continuous_id.prodMk continuous_const)
  have hbi : Function.Injective b := by
    intro z w he
    exact congrArg Prod.fst (hB.isEmbedding.injective he)
  let eb : Circle ≃ₜ range b := (hbc.isClosedEmbedding hbi).isEmbedding.toHomeomorph
  let ec : Circle ≃ₜ range c := hc.toHomeomorph
  let k : Circle ≃ₜ Circle := ec.trans ((Homeomorph.setCongr hbrange.symm).trans eb.symm)
  have hk (z : Circle) : B (k z, angularCoreHeight) = c z := by
    change (eb (eb.symm ((Homeomorph.setCongr hbrange.symm) (ec z)))).val = c z
    rw [eb.apply_symm_apply]
    rfl
  obtain ⟨flip, hpositive⟩ := exists_positive_bandAnnulusReparam R p hpa
    hpQ.1.isLocalHomeomorph θ s hs B hB hpoint k
  exact ⟨{
    map := bandAnnulusReparam B k flip
    closedEmbedding := bandAnnulusReparam_closedEmbedding B hB k flip
    openInterior := bandAnnulusReparam_openInterior B ho k flip
    coreHeight := angularCoreHeight
    coreHeight_mem := by change 0 < 1 / (2 : ℝ) ∧ 1 / (2 : ℝ) < 1; constructor <;> norm_num
    core_eq := fun z => (bandAnnulusReparam_core B k flip z).trans (hk z)
    positive := hpositive }⟩

/-- The actual original period-circle parametrization itself has a
positive closed annular neighborhood in the unchanged original surface. -/
theorem OriginalClosedGeodesic.nonempty_positiveAnnularNeighborhood
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    Nonempty (OriginalPositiveAnnularNeighborhood R q.circleParam) :=
  q.nonempty_positiveAnnularNeighborhood_of_trace R hq q.circleParam
    (q.circleParam_isEmbedding hq) q.circleParam_range

end LowDimensionalTopology.Geometry.Surfaces
