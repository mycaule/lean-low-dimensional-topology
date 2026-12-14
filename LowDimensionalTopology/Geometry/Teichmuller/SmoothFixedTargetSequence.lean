module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothAhlforsWeillRealization
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFixedTargetCorrection
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceChange
public import LowDimensionalTopology.Geometry.Teichmuller.NativeBersAEConvergence

/-!
# Quantitative smooth correction of an actual coefficient sequence

Convergence in the original weighted Bers space gives convergence for the
actual QC metric. Changing the reference to the fixed target is an isometry.
The resulting small Bers values have smooth Ahlfors-Weill realizations in
exactly those marked classes. Correcting the two smooth realizations therefore
returns maps into the original target in the original homotopy class.

The actual marked quotient and coefficient realization interfaces reuse
Wu Xiaobin's Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces LiZhongQC GammaMeasurableBeltrami NormalizedCoefficientTransport

universe u

/-- The actual reference change preserves the original full-log QC distance. -/
theorem referenceChangeEquiv_isometry_fromQC
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (hS : S.HasGenus g)
    (e : X ≃ₜ Y)
    (he : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsQCRS e) :
    letI := fromQCMetricSpace R hg hR (canonicalHandleGroupPresentation g)
    letI := fromQCMetricSpace S hg hS (canonicalHandleGroupPresentation g)
    Isometry (referenceChangeEquiv R S hg hR hS e he) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := fromQCMetricSpace R hg hR (canonicalHandleGroupPresentation g)
  let := fromQCMetricSpace S hg hS (canonicalHandleGroupPresentation g)
  apply isometry_iff_dist_eq.mpr
  intro a b
  change QCBookMetric.bookDistance
      (toSource S (referenceChangeEquiv R S hg hR hS e he a))
      (toSource S (referenceChangeEquiv R S hg hR hS e he b)) =
    QCBookMetric.bookDistance (toSource R a) (toSource R b)
  rw [toSource_referenceChangeEquiv, toSource_referenceChangeEquiv,
    QCBookMetric.bookDistance_eq_two_mul, QCBookMetric.bookDistance_eq_two_mul,
    SourceReferenceChange.teichDistance_quotientMap]

variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

/-- The weighted Bers embedding remembers every original marked class. -/
theorem weightedBersEmbedding_injective :
    Function.Injective (weightedBersEmbedding R hg hR hΓ hfree hp) := by
  intro a b hab
  apply bersCoordinates_injective R hg hR (canonicalHandleGroupPresentation g) hΓ hfree hp
  exact (weightedLinearBersCoordinates R hg hR
    (canonicalHandleGroupPresentation g) hΓ hp).symm.injective hab

/-- Actual weighted Bers convergence gives convergence in the original QC metric. -/
theorem tendsto_fromQC_of_weightedBers
    {ι : Type*} {l : Filter ι} {a : ι → TeichmullerSpace.{u,u} R}
    {b : TeichmullerSpace.{u,u} R}
    (hab : Tendsto (fun i => weightedBersEmbedding R hg hR hΓ hfree hp (a i)) l
      (𝓝 (weightedBersEmbedding R hg hR hΓ hfree hp b))) :
    letI mR := fromQCMetricSpace R hg hR (canonicalHandleGroupPresentation g)
    letI : TopologicalSpace (TeichmullerSpace.{u,u} R) :=
      mR.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Tendsto a l (𝓝 b) := by
  let mR := fromQCMetricSpace R hg hR (canonicalHandleGroupPresentation g)
  let : TopologicalSpace (TeichmullerSpace.{u,u} R) :=
    mR.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let H := fromQCBersCoordinateHomeomorph R hg hR
    (canonicalHandleGroupPresentation g) hΓ hfree hp
  have hcoords : Tendsto
      (fun i => bersCoordinates R hg hR (canonicalHandleGroupPresentation g) hΓ hfree hp (a i))
      l (𝓝 (bersCoordinates R hg hR (canonicalHandleGroupPresentation g) hΓ hfree hp b)) := by
    have ht := (weightedLinearBersCoordinates R hg hR
      (canonicalHandleGroupPresentation g) hΓ hp).continuous.continuousAt.tendsto.comp hab
    simpa only [Function.comp_def, weightedBersEmbedding,
      ContinuousLinearEquiv.apply_symm_apply] using ht
  have hsub : Tendsto (fun i => H (a i)) l (𝓝 (H b)) :=
    tendsto_subtype_rng.mpr hcoords
  have ht := H.symm.continuous.continuousAt.tendsto.comp hsub
  simpa only [Function.comp_def, H.symm_apply_apply] using ht

/-- A small original Bers value is the exact class of its literal section coefficient. -/
theorem coefficientProjectionBall_ahlforsWeill_weightedBers
    (a : TeichmullerSpace.{u,u} R)
    (ha : ‖weightedBersEmbedding R hg hR hΓ hfree hp a‖ < 1 / 2) :
    coefficientProjectionBall R hg hR (canonicalHandleGroupPresentation g) hΓ hfree hp
      (ahlforsWeillBall (weightedBersEmbedding R hg hR hΓ hfree hp a) ha) = a := by
  apply weightedBersEmbedding_injective R hg hR hΓ hfree hp
  rw [weightedBersEmbedding_coefficientProjectionBall]
  exact BersWeighted.automorphicProjection_ahlforsWeill hΓ _ ha

/-- A smooth uniformly bounded coefficient sequence converging in its actual
Bers norm yields quantitative smooth representatives into the fixed target.
Its limiting coefficient must represent the supplied original map itself. -/
theorem exists_smooth_fixedTarget_of_coefficient_sequence
    {Y : Type u} [TopologicalSpace Y] (S : ClosedRiemannSurface Y)
    (hS : S.HasGenus g) (e : X ≃ₜ Y)
    (he : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsQCRS e)
    {Δ : Subgroup Deck} (hΔ : IsFuchsian Δ) (hfreeΔ : ActsFreely Δ)
    {pS : ℍ → Y}
    (hpS : letI := S.toRiemannAtlas.toChartedSpace; IsUniformization Δ pS)
    (μn : ℕ → Ball Γ) (μ : Ball Γ) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hbound : ∀ n, ‖(μn n).val‖ ≤ k)
    (σ : ℕ → ℂ → ℂ)
    (hsmooth : ∀ n, ContDiffOn ℝ ∞ (σ n) upperHalf)
    (hσbound : ∀ n z, z ∈ upperHalf → ‖σ n z‖ ≤ k)
    (hrep : ∀ n, planeRepresentative (μn n).val.val =ᵐ[volume.restrict upperHalf] σ n)
    (hconv : Tendsto (fun n => BersWeighted.automorphicProjection hΓ (μn n).val)
      atTop (𝓝 (BersWeighted.automorphicProjection hΓ μ.val)))
    (hlimit : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace
      toSource R (coefficientProjectionBall R hg hR (canonicalHandleGroupPresentation g)
        hΓ hfree hp μ) = Quot.mk _ ({ X := S.toSourceClosedRS, marking := e, qc := he } : MarkedRS X))
    {ε : ℝ} (hε : 0 < ε) :
    letI := R.compactSpace
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
      (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
        (ContinuousMap.ofClass e) ∧ (F.beltrami hF).supNorm ≤ k + ε := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := R.compactSpace
  let mR := fromQCMetricSpace R hg hR (canonicalHandleGroupPresentation g)
  let mS := fromQCMetricSpace S hg hS (canonicalHandleGroupPresentation g)
  let : TopologicalSpace (TeichmullerSpace.{u,u} R) :=
    mR.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : TopologicalSpace (TeichmullerSpace.{u,u} S) :=
    mS.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let β := coefficientProjectionBall R hg hR (canonicalHandleGroupPresentation g) hΓ hfree hp
  let E := referenceChangeEquiv R S hg hR hS e he
  let φ : ℕ → BersWeighted.Automorphic Δ := fun n =>
    weightedBersEmbedding S hg hS hΔ hfreeΔ hpS (E (β (μn n)))
  have hbase : E (β μ) = basePoint S := by
    apply toSource_injective S
    rw [toSource_referenceChangeEquiv, hlimit, toSource_basePoint]
    apply Quot.sound
    refine ⟨Homeomorph.refl Y, isBiholomorphic_id, ?_⟩
    change ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((e.symm.trans e).trans (Homeomorph.refl Y)))
      (ContinuousMap.ofClass (Homeomorph.refl Y))
    have heq : ContinuousMap.ofClass ((e.symm.trans e).trans (Homeomorph.refl Y)) =
        ContinuousMap.ofClass (Homeomorph.refl Y) := by
      ext y
      exact e.apply_symm_apply y
    rw [heq]
  have hβ : Tendsto (fun n => β (μn n)) atTop (𝓝 (β μ)) := by
    apply tendsto_fromQC_of_weightedBers R hg hR hΓ hfree hp
    simpa only [β, weightedBersEmbedding_coefficientProjectionBall] using hconv
  have hE : Tendsto (fun n => E (β (μn n))) atTop (𝓝 (basePoint S)) := by
    rw [← hbase]
    exact (referenceChangeEquiv_isometry_fromQC R S hg hR hS e he).continuous.continuousAt.tendsto.comp hβ
  have hφ0 : Tendsto φ atTop (𝓝 0) := by
    have hLzero : (weightedLinearBersCoordinates S hg hS
        (canonicalHandleGroupPresentation g) hΔ hpS).symm
        (0 : Fin (3 * g - 3) → ℂ) = (0 : BersWeighted.Automorphic Δ) :=
      map_zero (weightedLinearBersCoordinates S hg hS
        (canonicalHandleGroupPresentation g) hΔ hpS).symm
    have hbasevalue : weightedBersEmbedding S hg hS hΔ hfreeΔ hpS (basePoint S) = 0 := by
      unfold weightedBersEmbedding
      rw [bersCoordinates_basePoint]
      exact hLzero
    have ht := (continuous_weightedBersEmbedding_fromQC S hg hS hΔ hfreeΔ hpS).continuousAt.tendsto.comp hE
    simpa only [Function.comp_def, hbasevalue] using ht
  have hsmall : ∀ᶠ n in atTop, ‖φ n‖ < min (1 / 2) (ε / 2) := by
    have ht := hφ0.norm
    rw [norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (lt_min (by norm_num) (by linarith)))
  obtain ⟨n, hn⟩ := hsmall.exists
  have hnHalf : ‖φ n‖ < 1 / 2 := lt_of_lt_of_le hn (min_le_left _ _)
  have hnε : 2 * ‖φ n‖ < ε := by
    have := lt_of_lt_of_le hn (min_le_right _ _)
    linarith
  obtain ⟨m, M, hM, hMpos, hMqc, _, hMclass⟩ :=
    exists_smooth_coefficientProjectionBall_realization R hg hR
      (canonicalHandleGroupPresentation g) hΓ hfree hp (μn n)
      hk0 hk1 (hsmooth n) (hσbound n) (hrep n)
  obtain ⟨a, A, hA, hApos, hAqc, _, hAclass⟩ :=
    exists_smooth_ahlforsWeill_realization S hg hS
      (canonicalHandleGroupPresentation g) hΔ hfreeΔ hpS (φ n) hnHalf
  have hclass : SourceReferenceChange.quotientMap e he (Quot.mk _ m) = Quot.mk _ a := by
    rw [← hMclass, ← toSource_referenceChangeEquiv, ← hAclass,
      coefficientProjectionBall_ahlforsWeill_weightedBers S hg hS hΔ hfreeΔ hpS]
  have hr1 : ‖(BersWeighted.ahlforsWeill (φ n)).val‖ < 1 :=
    Ball.norm_lt_one (ahlforsWeillBall (φ n) hnHalf)
  obtain ⟨F, hF, hFhom, hFnorm⟩ := exists_smooth_fixedTarget_correction R S e he
    m a M A hM hA hMpos hApos (norm_nonneg _) (Ball.norm_lt_one (μn n))
    (norm_nonneg _) hr1 hMqc hAqc hclass
  refine ⟨F, hF, hFhom, hFnorm.trans ?_⟩
  exact add_le_add (hbound n) ((BersWeighted.norm_ahlforsWeill_le (φ n)).trans hnε.le)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
