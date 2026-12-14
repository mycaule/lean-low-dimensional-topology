module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartOrientationAt
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalQuasiconformalSmoothing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHomologicalPositiveRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.SourceQCModularAction

/-! A genuine QC homotopy class fixes the original homological orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces LiZhongQC TauCeti

theorem preservesHomologicalOrientationAt_of_homotopic_qc
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ (γ : SourceQCModular.Aut X) (h : X ≃ₜ X),
      ContinuousMap.Homotopic (ContinuousMap.ofClass h) (SourceQCModular.continuousMap γ) →
      ∀ p, PreservesHomologicalOrientationAt R h p := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  dsimp only
  intro γ h hhom
  obtain ⟨K, hK⟩ := γ.property
  obtain ⟨F, hF, hFhom, _⟩ := quasiconformalSmoothing_proved R R γ.val K hK.1 hK 1 zero_lt_one
  have hhomF : ContinuousMap.Homotopic (ContinuousMap.ofClass h)
      (ContinuousMap.ofClass F.toHomeomorph) := hhom.trans hFhom.symm
  have hsame := homologicalOrientation_comap_eq_of_homotopic_homeomorphs
    R.toRiemannSurface.complexHomologicalOrientation h F.toHomeomorph hhomF
  have hFco := SmoothSurfaceEquiv.comap_complexHomologicalOrientation
    (R := R.toRiemannSurface) (S := R.toRiemannSurface) F hF
  have hco := hsame.trans hFco
  intro p
  have hh := HomologicalOrientation.localOrientationEquiv_comap_apply
    R.toRiemannSurface.complexHomologicalOrientation h.isOpenEmbedding p
  rw [hco] at hh
  exact hh

end LowDimensionalTopology.Geometry.Teichmuller.Measured
