module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCollars
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips

/-! The true whole-period axis of an original frontier cuff is the only
lifted frontier inside its own canonical strip. The strip and period come
from the unchanged original covering, not a supplied boundary model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {P : Set X}

/-- A simple original frontier cuff produces an actual whole-period matrix
whose original canonical strip contains exactly its own lifted frontier axis. -/
theorem IsHyperbolicPairOfPants.exists_boundary_canonical_strip
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      (∀ u : ℍ, M.halfPlaneCover (A • u) = M.halfPlaneCover u) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      IsOpen (hCanonicalRegion A) ∧
      (hHyperbolicAxis A hA ht).carrier ⊆ hCanonicalRegion A ∧
      hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' frontier P = (hHyperbolicAxis A hA ht).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, haxis, hO, hLO, htraceO⟩ :=
    q.exists_canonical_trace_strip hp hq
  refine ⟨A, hA, ht, (hΓ A).mp hAΓ, hcov, haxis, hO, hLO, ?_⟩
  apply subset_antisymm
  · rintro u ⟨hu, huf⟩
    have hqtube : M.halfPlaneCover u ∈ q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
      rw [q.tubularNeighborhood_collarHalfWidth_eq_canonical_image hp A hAΓ ht hcov]
      exact ⟨u, hu, rfl⟩
    have hqu : M.halfPlaneCover u ∈ range q.curve := by
      rw [← hP.frontier_inter_cuff_tube q hq hx htrace]
      exact ⟨huf, hqtube⟩
    exact htraceO ▸ (show u ∈ hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' range q.curve from ⟨hu, hqu⟩)
  · intro u hu
    refine ⟨hLO hu, ?_⟩
    apply connectedComponentIn_subset (frontier P) x
    rw [← htrace, haxis]
    exact ⟨u, hu, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
