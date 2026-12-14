module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHyperbolicSelfTeichmuller
public import LowDimensionalTopology.Geometry.Teichmuller.SelfTeichmullerPseudoAnosov
public import LowDimensionalTopology.Geometry.Teichmuller.PseudoAnosovChangeStructure

/-! The original hyperbolic modular class contains a genuine pseudo-Anosov map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC NativeMinimizers
variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The actual positive identity transfer also preserves topological orientation
for every quasiconformal self map of the changed complex structure. -/
theorem PositiveComplexStructure.orientation_of_qc
    (σ : PositiveComplexStructure R) {f : X ≃ₜ X} (hf : σ.IsQC f) :
    let := R.toRiemannAtlas.toChartedSpace
    IsOrientationPreservingRS f := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.compactSpace
  have he := σ.identity.isQCRS_of_compact σ.orientation_preserving
  have hfirst := @s28q_isQCRS_trans X X X _ R.toRiemannAtlas.toChartedSpace
    R.toRiemannAtlas.isManifold _ σ.surface.toRiemannAtlas.toChartedSpace
    σ.surface.toRiemannAtlas.isManifold _ σ.surface.toRiemannAtlas.toChartedSpace
    σ.surface.toRiemannAtlas.isManifold _ _ he hf
  have hinverse := @s28q_isQCRS_symm X X _ R.toRiemannAtlas.toChartedSpace
    _ σ.surface.toRiemannAtlas.toChartedSpace _ he
  have hqc := @s28q_isQCRS_trans X X X _ R.toRiemannAtlas.toChartedSpace
    R.toRiemannAtlas.isManifold _ σ.surface.toRiemannAtlas.toChartedSpace
    σ.surface.toRiemannAtlas.isManifold _ R.toRiemannAtlas.toChartedSpace
    R.toRiemannAtlas.isManifold _ _ hfirst hinverse
  rw [σ.identity_map] at hqc
  have heq : ((Homeomorph.refl X).trans f).trans (Homeomorph.refl X).symm = f := by
    ext x
    rfl
  rw [heq] at hqc
  exact s28q_isOrientationPreservingRS_of_isQCRS hqc

/-- Hyperbolicity in the original full QC-marked quotient supplies a genuine
pseudo-Anosov representative in the original smooth oriented homotopy class. -/
theorem exists_pseudoAnosov_of_isHyperbolic
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X) (a : SourceQCModular.Aut X),
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (SourceQCModular.continuousMap a) →
      IsHyperbolic R (SourceQCModular.mk a) →
      ∃ h : X ≃ₜ X, IsPseudoAnosov R h ∧
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro f a hfa hhyper
  obtain ⟨σ, h, q, k, hk, hh, hha⟩ :=
    exists_normalized_self_teichmuller_of_isHyperbolic R hg hgenus a hhyper
  have hpa : IsPseudoAnosov σ.surface h := selfTeichmuller_isPseudoAnosov σ.surface q hh hk
  have hhqc : σ.IsQC h := by
    let := σ.surface.toRiemannAtlas.toChartedSpace
    exact hh.qc
  have hpos := PositiveComplexStructure.orientation_of_qc R σ hhqc
  exact ⟨h, isPseudoAnosov_of_smooth_id σ.identity σ.identity_map hpos hpa,
    hfa.trans hha.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
