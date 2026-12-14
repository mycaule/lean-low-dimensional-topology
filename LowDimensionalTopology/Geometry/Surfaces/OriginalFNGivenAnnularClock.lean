module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnnularClockLift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicIdentityComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnnularModel
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPermutationIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTargetIntrinsicComparison
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularSignedSeamClocks

/-! An arbitrary given annular clock lift of an original FN component is
compared to its unchanged intrinsic pants, including a different seed.
Its three literal half-periods are actual original cuff half-lengths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

set_option backward.isDefEq.respectTransparency false in
/-- A specified annular comparison, with any seed, agrees at every actual
ambient point with the original intrinsic pants projection. -/
theorem OriginalFNIntrinsicPants.exists_given_annular_clock_comparison
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (z : M.discCover ⁻¹' C)
    (T : OriginalPantsAnnularClockLift M C z) :
    ∃ f : D.Extension ≃ₜ MobiusDomainQuotient
      ((annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).domain,
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas
        (threeBoundaryQuotientRiemannSurface
          (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData).toRiemannAtlas f ∧
      f '' D.kernel = threeBoundaryOpenCore
        (annularPairReflectionHalfPlaneData T.E T.r T.x T.hE T.hr T.hin T.hout).cayleyData
        (annularPairReflectionDiscGroup_nonElementary T.E T.r T.x T.hE T.hr T.hin) ∧
      ∀ x, T.project (f x) = D.projection x := by
  obtain ⟨F, hF, hp, hK, _hcl, _A, _hA, _hmetric⟩ :=
    pantsNielsenSeedChange_exists_analytic_isometry M C D.pants.isPathConnected D.seed z
  refine ⟨F.trans T.homeomorph, T.analytic.comp hF, ?_, ?_⟩
  · change (T.homeomorph ∘ F) '' D.kernel = _
    rw [image_comp, hK]
    exact T.kernel_image
  · intro x
    change pantsNielsenExtensionProjection M C z
      (T.homeomorph.symm (T.homeomorph (F x))) = D.projection x
    rw [T.homeomorph.symm_apply_apply]
    exact (hp x).trans (D.projection_eq_canonical x).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- All three literal annular half-periods are half of actual original
global cuff lengths. The original incidence and the label permutation are
retained even when two copies project to the same ambient cuff. -/
theorem OriginalFNRealization.given_annular_half_cuff_lengths
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (z : M.discCover ⁻¹' (D.component a).val)
    (T : OriginalPantsAnnularClockLift M (D.component a).val z) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
      annularHalfCuffLength T.E T.r T.x T.hE T.hr i =
        (D.cuff (inc.copy.symm (a, σ i)).1).length.toReal / 2 := by
  obtain ⟨f, hf, hK, _hp⟩ := (D.pants a).exists_given_annular_clock_comparison z T
  obtain ⟨q, hq, hcov, _hinj, hall, _c₀, _c₁, _hfeet⟩ :=
    annularPair_original_cuff_exact_fixed_points T.E T.r T.x T.hE T.hr T.hin T.hout
  obtain ⟨ρ, hρ⟩ := frontier_component_labels_permutation f (D.pants a).kernel _ hK
    (fun i => range ((D.pants a).cuff i).curve) (fun i => range (q i).curve)
    (D.pants a).distinct (D.pants a).frontier_census hall
  refine ⟨ρ.symm, fun i => ?_⟩
  have htrace : f '' range ((D.pants a).cuff (ρ.symm i)).curve = range (q i).curve := by
    simpa only [ρ.apply_symm_apply] using hρ (ρ.symm i)
  have hlen := ((D.pants a).cuff (ρ.symm i)).length_eq_of_analytic_comparison_trace
    (q i) ((D.pants a).simple (ρ.symm i)) (hq i) f hf htrace
  have hglobal := (D.pants a).cuff_length_eq_global
    (fun k => D.simple (inc.copy.symm (a, k)).1) (ρ.symm i)
  have hperiod := (annularOriginalCuff_length_of_covers T.E T.r T.x T.hE T.hr T.hin T.hout
    i (q i) (hcov i)).2
  unfold annularHalfCuffLength
  rw [← hperiod, hlen, hglobal]

end LowDimensionalTopology.Geometry.Teichmuller
