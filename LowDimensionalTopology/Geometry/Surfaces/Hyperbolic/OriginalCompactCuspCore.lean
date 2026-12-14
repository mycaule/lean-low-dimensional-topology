/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelCoreAreaCriterion
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.CappedSurface
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenFiniteCorePolygon
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.CofiniteSignatures
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.FinitePolygonParabolicClasses

/-! Fill exactly the parabolic ends of a finitely generated original model inside a larger analytic surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian MeasureTheory

local instance originalCompactCuspCoreInst1 : MeasurableSpace ExtendedComplex := borel _
local instance originalCompactCuspCoreInst2 : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance originalCompactCuspCoreInst3 : MeasurableSpace extendedUnitDisc := borel _
local instance originalCompactCuspCoreInst4 : BorelSpace extendedUnitDisc := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The clipped compact polygon maps onto the closed core together with
its actual cusp points. This remains true when there are boundary ends. -/
theorem isCompact_nielsenCompletedCoreSet {H : Subgroup complexMobiusGroup}
    (P : UnitDiscFuchsianGroup H) (hNE : DiscreteGroups.IsNonElementary H) (hFG : H.FG) :
    IsCompact (nielsenCompletedCoreSet P hNE) ∧
      Finite (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic) := by
  obtain ⟨w, hw, hwN, n, T, hr, _⟩ := finitelyGenerated_nielsenCore_polygon P hNE hFG
  have hD := dirichletDomain_isConvexFuchsianPolygon P w hw
  refine ⟨?_, finite_sided_polygon_parabolic_classes_finite hD
    (finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw)⟩
  rw [← nielsenCoreClosedModelCompletionMap_range hD hNE hFG T hr w
    (dirichletDomain_center_mem P w hw) hwN]
  let K := discClosedModelClosure
    (P.finiteCoordinate '' (dirichletDomain P w ∩ fuchsianNielsenCore P hNE))
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_discClosedModelClosure _)
  exact isCompact_range (continuous_nielsenCoreClosedModelCompletionMap hD hNE hFG T hr)

set_option backward.isDefEq.respectTransparency false in
/-- The unchanged model embeds analytically in its cusp completion.
The filled core is compact, and all the new points are interior to it. -/
theorem HyperbolicSurfaceModel.exists_compact_cusp_filled_core
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (hNE : DiscreteGroups.IsNonElementary M.group)
    (hFG : M.group.FG) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (T : RiemannSurface Y) (j : X → Y),
      IsOpenEmbedding j ∧ RiemannAnalyticMap R.toRiemannAtlas T.toRiemannAtlas j ∧
      (range j)ᶜ.Finite ∧
      IsCompact (j '' originalModelConvexCore M hNE ∪ (range j)ᶜ) ∧
      (range j)ᶜ ⊆ interior (j '' originalModelConvexCore M hNE ∪ (range j)ᶜ) := by
  let P := originalHyperbolicDiscGroup M
  let D := P.asFuchsianDisc
  let j := fuchsianCuspCompletionOld D ∘ M.homeomorph
  obtain ⟨hk, hf⟩ := isCompact_nielsenCompletedCoreSet P hNE hFG
  have hnew : (range j)ᶜ = range (fuchsianCuspCompletionPoint D) := by
    rw [show j = _ from rfl, range_comp, M.homeomorph.surjective.range_eq, image_univ]
    ext y
    constructor
    · intro hy
      obtain ⟨c, hc⟩ := (fuchsianCuspCompletion_old_or_cusp D y).resolve_left hy
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      exact fuchsianCuspCompletionPoint_not_mem_old D c
  have hset : j '' originalModelConvexCore M hNE ∪ (range j)ᶜ = nielsenCompletedCoreSet P hNE := by
    rw [hnew, ← M.discCover_surjective.image_preimage (originalModelConvexCore M hNE),
      M.preimage_modelConvexCore, image_image]
    have he : (fun z => j (M.discCover z)) =
        (fun z => fuchsianCuspCompletionOld D (mobiusDomainProjection P.domain z)) := by
      funext z
      exact congrArg (fuchsianCuspCompletionOld D) (M.homeomorph.apply_symm_apply _)
    rw [he, nielsenCompletedCoreSet, image_image]
  refine ⟨_, _, fuchsianCuspCompletionRiemannSurface D, j,
    (fuchsianCuspCompletionOld_isOpenEmbedding D).comp M.homeomorph.isOpenEmbedding,
    (fuchsianCuspCompletionOld_analytic D).comp M.analytic, ?_, hset.symm ▸ hk, ?_⟩
  · rw [hnew]
    exact finite_range _
  · rw [hset, hnew]
    rintro _ ⟨c, rfl⟩
    exact nielsenCompletedCoreSet_cusp_mem_interior P hNE c


end LowDimensionalTopology.Geometry.Surfaces
