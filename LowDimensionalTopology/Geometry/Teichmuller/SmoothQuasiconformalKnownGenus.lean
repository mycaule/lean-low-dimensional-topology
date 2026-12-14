module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQuasiconformalGenus
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQuasiconformalGenusZero
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQuasiconformalGenusOne

/-!
# Quantitative smoothing with an actual original genus witness

The three geometric constructions cover every natural genus. Their common
conclusion retains the given closed surfaces, their original atlases, the
specified free homotopy class and the sharp intrinsic coefficient estimate.
The genus witness is explicit: this theorem does not supply the classification
of every closed Riemann surface by a topological handle model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

universe u

/-- The original quantitative smoothing conclusion, for every actual native
genus witness, including genera zero and one. -/
theorem quasiconformalSmoothing_of_hasGenus
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hR : R.HasGenus g) (f : X ≃ₜ Y) {K : ℝ} (hK : 1 ≤ K)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsKQCRS f K)
    {ε : ℝ} (hε : 0 < ε) :
    letI := R.compactSpace
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
      (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
        (ContinuousMap.ofClass f) ∧
      (F.beltrami hF).supNorm ≤ (K - 1) / (K + 1) + ε := by
  by_cases hg0 : g = 0
  · subst g
    exact quasiconformalSmoothing_of_genus_zero R S hR f hK hf hε
  by_cases hg1 : g = 1
  · subst g
    exact quasiconformalSmoothing_of_genus_one R S hR f hf hε
  exact quasiconformalSmoothing_of_genus_gt_one R S (by omega) hR f hK hf hε

end LowDimensionalTopology.Geometry.Teichmuller
