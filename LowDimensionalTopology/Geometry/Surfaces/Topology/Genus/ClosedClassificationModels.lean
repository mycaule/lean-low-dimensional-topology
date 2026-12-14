/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ClosedModels
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel

/-! # Native handle genus of the actual orientable classification models

The three actual homeomorphism targets of the orientable classification
have the native handle-model genus. The hyperbolic case uses the existing
explicit homeomorphism between the two original polygon realizations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- The actual regular-polygon hyperbolic model has its native handle
genus, through the already constructed original-model homeomorphism. -/
theorem paperLibHyperbolicSurface_hasTopologicalGenus
    (g : ℕ) (hg : 2 ≤ g) :
    HasTopologicalGenus (TopologicalSpace.HyperbolicSurface g hg) g := by
  let E := originalHomeomorphPaperLibGeodesicSurface
    (closedRiemannSurfaceOfGenus g) hg (closedRiemannSurfaceOfGenus_hasGenus g)
  exact ⟨E.symm.trans (genusSurfaceHomeomorph g)⟩

/-- Actual homeomorphisms to any of the three orientable classification
models produce a native handle genus on the unchanged original carrier. -/
theorem exists_hasTopologicalGenus_of_orientable_classification
    {X : Type*} [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      Nonempty (X ≃ₜ Circle × Circle) ∨
      ∃ (g : ℕ) (hg : 2 ≤ g), Nonempty (X ≃ₜ TopologicalSpace.HyperbolicSurface g hg)) :
    ∃ g : ℕ, HasTopologicalGenus X g := by
  rcases h with hsphere | htorus | ⟨g, hg, ⟨e⟩⟩
  · exact ⟨0, hasTopologicalGenus_zero_iff.mpr hsphere⟩
  · obtain ⟨e⟩ := htorus
    let E : Circle ≃ₜ AddCircle (1 : ℝ) :=
      (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm
    exact ⟨1, hasTopologicalGenus_one_iff.mpr ⟨e.trans (Homeomorph.prodCongr E E)⟩⟩
  · exact ⟨g, ⟨e.trans (Classical.choice (paperLibHyperbolicSurface_hasTopologicalGenus g hg))⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
