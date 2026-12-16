/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedExistence
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQuasiconformalKnownGenus
public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarking

/-! # Quantitative smoothing on all original closed Riemann surfaces

The original surface now supplies its actual native genus witness. The
proved smoothing constructions for all genera therefore give the full
original statement, retaining both original atlases, the specified map's
homotopy class, and its intrinsic uniform coefficient estimate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

universe u

/-- The full original quantitative quasiconformal smoothing proposition,
with its unchanged carrier-universe range and distortion bound. -/
theorem quasiconformalSmoothing_proved :
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
      (f : X ≃ₜ Y) (K : ℝ), 1 ≤ K →
      (let := R.toRiemannAtlas.toChartedSpace
       let := S.toRiemannAtlas.toChartedSpace
       LiZhongQC.IsKQCRS f K) →
      let := R.compactSpace
      ∀ ε : ℝ, 0 < ε →
        ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
          (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
          ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
            (ContinuousMap.ofClass f) ∧
          (F.beltrami hF).supNorm ≤ (K - 1) / (K + 1) + ε := by
  intro X Y _ _ R S f K hK hf
  dsimp only
  intro ε hε
  obtain ⟨g, hR⟩ := R.exists_hasGenus
  exact quasiconformalSmoothing_of_hasGenus R S hR f hK hf hε

end LowDimensionalTopology.Geometry.Teichmuller
