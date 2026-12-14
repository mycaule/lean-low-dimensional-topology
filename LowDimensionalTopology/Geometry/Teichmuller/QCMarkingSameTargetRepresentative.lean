/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarkingSurjectivity
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleGenusBridge

/-! A raw QC marking has a smooth native representative on the SAME target
carrier and complex atlas. The actual homotopy is retained for full marked
pants transport, while the raw marking remains available for coefficient
and geometric calculations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Produce a native smooth marking on the unchanged QC target, together
with its actual homotopy and equality of the original QC marked class. -/
theorem exists_same_target_native_marking
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    ∀ μ : LiZhongQC.MarkedRS X,
      ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface μ.X.toNative.toRiemannSurface)
        (hF : PreservesComplexOrientation R.toRiemannAtlas μ.X.toNative.toRiemannAtlas F.toHomeomorph),
        ContinuousMap.Homotopic (ContinuousMap.ofClass μ.marking)
          (ContinuousMap.ofClass F.toHomeomorph) ∧
        Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X))
          (MarkedRiemannSurface.ofSourceRepresentative (R := R) μ F hF).toSource =
            Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := X)) μ := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  dsimp only
  intro μ
  have hX := R.hasSourceGenus hgenus
  have hY : LiZhongQC.HasGenus μ.X.carrier g := by
    refine ⟨inferInstance, fun y => ?_⟩
    obtain ⟨e⟩ := hX.2 (μ.marking.symm y)
    exact ⟨(fundamentalGroupHomeomorphMulEquiv μ.marking.symm y).trans e⟩
  have hμ : LiZhongQC.IsOrientationPreservingRS μ.marking := by
    obtain ⟨K, _hK, hc⟩ := μ.qc
    exact fun x => (hc x).isSensePreserving
  obtain ⟨F, hF, hhom⟩ := exists_smooth_in_homotopy_class_ofManifold hg hX hY μ.marking hμ
  exact ⟨F, hF, hhom, Quot.sound
    (MarkedRiemannSurface.source_equiv_ofSourceRepresentative (R := R) μ F hF hhom.symm)⟩

end LowDimensionalTopology.Geometry.Teichmuller
