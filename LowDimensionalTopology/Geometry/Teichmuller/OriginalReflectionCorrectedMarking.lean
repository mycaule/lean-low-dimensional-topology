/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHomologicalPositiveRepresentative

/-! An actual reference reflection corrects the sign of any given
topological marking. The positive smooth representative is constructed
in one of the two explicitly retained original homotopy classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

/-- Keep the given original target and choose either the given marking
or its composite with the supplied actual negative reference map, then
smooth in that same homotopy class. No target genus or positive marking
is an input, and the reflection is not silently replaced. -/
theorem exists_positive_smooth_in_original_or_reflected_homotopy_class
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (f : X ≃ₜ Y) (J : X ≃ₜ X)
    (hJ : let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      R.toRiemannSurface.complexHomologicalOrientation.comap J.isOpenEmbedding ≠
        R.toRiemannSurface.complexHomologicalOrientation) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph ∧
      (ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass F.toHomeomorph) ∨
        ContinuousMap.Homotopic (ContinuousMap.ofClass (J.trans f))
          (ContinuousMap.ofClass F.toHomeomorph)) := by
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let o := R.toRiemannSurface.complexHomologicalOrientation
  let p := S.toRiemannSurface.complexHomologicalOrientation
  rcases HomologicalOrientation.eq_or_eq_neg Complex.finrank_real_complex
    o (p.comap f.isOpenEmbedding) with hpos | hneg
  · obtain ⟨F, hF, hh⟩ := exists_positive_smooth_in_homotopy_class_of_homologicalOrientation
      R S hg hR f hpos
    exact ⟨F, hF, Or.inl hh⟩
  · have hJo : o.comap J.isOpenEmbedding = -o :=
      (HomologicalOrientation.eq_or_eq_neg Complex.finrank_real_complex
        o (o.comap J.isOpenEmbedding)).resolve_left hJ
    have hpos : p.comap (J.trans f).isOpenEmbedding = o := by
      calc
        p.comap (J.trans f).isOpenEmbedding = (p.comap f.isOpenEmbedding).comap J.isOpenEmbedding := by
          rw [HomologicalOrientation.comap_comap]
          apply p.comap_congr
          rfl
        _ = o := by rw [hneg, HomologicalOrientation.comap_neg, hJo, neg_neg]
    obtain ⟨F, hF, hh⟩ := exists_positive_smooth_in_homotopy_class_of_homologicalOrientation
      R S hg hR (J.trans f) hpos
    exact ⟨F, hF, Or.inr hh⟩

end LowDimensionalTopology.Geometry.Teichmuller
