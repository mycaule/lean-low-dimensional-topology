/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLengthUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! Equal ordered full intrinsic cuff lengths give an actual comparison of
the two specified whole pants extensions. The records' own uniformizations
are retained in the resulting covering isometry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- The canonical uniformization of the same actual extension carries the
three specified intrinsic cuffs with their entire original parameter clocks,
traces and full BV lengths. The intrinsic record is unchanged. -/
theorem OriginalFNIntrinsicPants.exists_canonical_cuffs_with_full_lengths
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) :
    ∃ b : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M C D.seed),
      (∀ i, Function.Injective ((b i).periodic.lift : AddCircle (1 : ℝ) → D.Extension)) ∧
      (∀ i t, (b i).curve t = (D.cuff i).curve t) ∧
      (∀ i, range (b i).curve = range (D.cuff i).curve) ∧
      ∀ i, (b i).length = (D.cuff i).length := by
  classical
  obtain ⟨A, hA⟩ := D.model.exists_analyticHomeomorph_realSL
    (pantsNielsenExtensionModel M C D.seed) (Homeomorph.refl D.Extension)
    (RiemannAnalyticMap.id D.riemannSurface.toRiemannAtlas)
  have hc (i : Fin 3) :
      ∃ b : OriginalClosedGeodesic (pantsNielsenExtensionModel M C D.seed),
        Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → D.Extension) ∧
        (∀ t, b.curve t = (D.cuff i).curve t) ∧
        range b.curve = range (D.cuff i).curve ∧ b.length = (D.cuff i).length := by
    obtain ⟨b, hb, hpoint, _htrace, hlength⟩ :=
      (D.cuff i).exists_simple_image_of_covering_isometry (D.simple i)
        (Homeomorph.refl D.Extension) (hSLIsometry A) hA
    refine ⟨b, hb, hpoint, ?_, hlength⟩
    exact congrArg range (funext hpoint)
  choose b hb using hc
  exact ⟨b, fun i => (hb i).1, fun i => (hb i).2.1,
    fun i => (hb i).2.2.1, fun i => (hb i).2.2.2⟩

/-- Three equal ordered intrinsic full cuff lengths produce a whole
analytic homeomorphism preserving both actual kernels and every intrinsic
boundary label. Its native covering isometry uses the two given models. -/
theorem OriginalFNIntrinsicPants.exists_analytic_comparison_of_cuff_lengths
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {C : Set X} {U : Set Y}
    {globalM : Fin 3 → OriginalClosedGeodesic M}
    {globalN : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C globalM) (E : OriginalFNIntrinsicPants N U globalN)
    (hlength : ∀ i, (D.cuff i).length = (E.cuff i).length) :
    ∃ F : D.Extension ≃ₜ E.Extension,
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas F ∧
      F '' D.kernel = E.kernel ∧ F '' closure D.kernel = closure E.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (E.cuff i).curve) ∧
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ u, E.model.halfPlaneCover (A • u) = F (D.model.halfPlaneCover u)) ∧
        ∀ x y, E.model.distance (F x) (F y) = D.model.distance x y := by
  obtain ⟨b, hb, _hpointb, htraceb, hlengthb⟩ := D.exists_canonical_cuffs_with_full_lengths
  obtain ⟨c, hc, _hpointc, htracec, hlengthc⟩ := E.exists_canonical_cuffs_with_full_lengths
  obtain ⟨_hconformal, F, hF, hK, hlabel⟩ :=
    originalPants_equivalence_of_intrinsic_cuff_lengths_proved M N C U D.pants E.pants
      D.seed E.seed (fun i => range (D.cuff i).curve) (fun i => range (E.cuff i).curve)
      D.distinct E.distinct D.frontier_census E.frontier_census
      ⟨b, c, fun i => ⟨hb i, htraceb i⟩, fun i => ⟨hc i, htracec i⟩,
        fun i => (hlengthb i).trans ((hlength i).trans (hlengthc i).symm)⟩
  obtain ⟨A, hA⟩ := D.model.exists_analyticHomeomorph_realSL E.model F hF
  refine ⟨F, hF, hK, ?_, hlabel, A, hA, D.model.analyticHomeomorph_distance E.model F hF⟩
  rw [F.image_closure, hK]

end LowDimensionalTopology.Geometry.Teichmuller
