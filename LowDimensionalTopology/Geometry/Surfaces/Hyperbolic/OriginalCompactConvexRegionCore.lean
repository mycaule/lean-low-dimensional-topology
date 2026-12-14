/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteAreaGeodesicRegionCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSurfaceAreaLocalFiniteness

/-! A genuine invariant regular closed convex region with compact
quotient and actual geodesic frontier in the same core is that whole
closed core. Compactness excludes retaining any infinite-area ordinary
end component. No pants topology or boundary multicurve is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Pointwise

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R)

local instance compactCoreDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance compactCoreDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- The actual finite-area quotient region is precisely the closed Nielsen
core once its genuine frontier lies in that same core. -/
theorem HyperbolicSurfaceModel.finite_area_convex_region_eq_closedCore
    (hNE : IsNonElementary M.group) (K : Set extendedUnitDisc)
    (hreg : closure (interior K) = K) (hne : (interior K).Nonempty)
    (hinv : ∀ (g : M.group) (z : extendedUnitDisc), z ∈ K → g • z ∈ K)
    (hconv : (originalHyperbolicDiscGroup M).asFuchsianDisc.HyperbolicallyConvex
      (Subtype.val '' interior K))
    (hfront : frontier K ⊆ closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE))
    (ha : letI : MeasurableSpace X := borel X
      letI : BorelSpace X := ⟨rfl⟩
      M.areaMeasure (M.discCover '' K) < ⊤) :
    K = closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE) := by
  let D := originalHyperbolicDiscGroup M
  let C : Set extendedUnitDisc := closure (fuchsianNielsenCore D hNE)
  have hclosed : IsClosed K := hreg ▸ isClosed_closure
  have hI (g : M.group) : g • interior K = interior K := by
    have hK : g • K = K := by
      apply subset_antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact hinv g z hz
      · intro z hz
        exact ⟨g⁻¹ • z, hinv g⁻¹ z hz, smul_inv_smul g z⟩
    exact ((Homeomorph.smul g).image_interior K).trans (congrArg interior hK)
  have hcore : fuchsianNielsenCore D hNE ⊆ interior K := by
    have hmin : D.asFuchsianDisc.nielsenRegion hNE ⊆ Subtype.val '' interior K := by
      apply (D.asFuchsianDisc.nielsenRegion_isLeast_nonempty_open_invariant_convex hNE).2
      refine ⟨?_, hne.image _, ?_, hconv, ?_⟩
      · rintro _ ⟨z, _hz, rfl⟩
        exact z.property
      · exact D.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
      · rintro g _ ⟨z, hz, rfl⟩
        refine ⟨g • z, ?_, rfl⟩
        rw [← hI g]
        exact mem_image_of_mem _ hz
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hmin hz
    exact (Subtype.ext hwz : w = z) ▸ hw
  have hCK : C ⊆ K := (closure_mono hcore).trans_eq hreg
  apply subset_antisymm _ hCK
  intro x hx
  by_contra hxC
  have hsub : connectedComponentIn Cᶜ x ⊆ interior K := by
    have hcover : connectedComponentIn Cᶜ x ⊆ interior K ∪ Kᶜ := by
      intro y hy
      have hyn : y ∉ C := connectedComponentIn_subset Cᶜ x hy
      by_cases hyK : y ∈ K
      · exact Or.inl ((mem_interior_iff_notMem_frontier hyK).mpr
          (fun hyF => hyn (hfront hyF)))
      · exact Or.inr hyK
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior hclosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) hcover with h | h
    · exact h
    · exact False.elim (h (mem_connectedComponentIn hxC) hx)
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hfinite : M.areaMeasure (M.discCover '' connectedComponentIn Cᶜ x) < ⊤ :=
    (measure_mono (image_mono (hsub.trans interior_subset))).trans_lt ha
  have hinfinite : M.areaMeasure (M.discCover '' connectedComponentIn Cᶜ x) = ⊤ :=
    M.offCoreComponent_area_eq_top hNE x hxC
  rw [hinfinite] at hfinite
  exact lt_irrefl _ hfinite

/-- The actual compact quotient region is precisely the closed Nielsen
core once its genuine frontier lies in that same core. -/
theorem HyperbolicSurfaceModel.compact_convex_region_eq_closedCore
    (hNE : IsNonElementary M.group) (K : Set extendedUnitDisc)
    (hreg : closure (interior K) = K) (hne : (interior K).Nonempty)
    (hinv : ∀ (g : M.group) (z : extendedUnitDisc), z ∈ K → g • z ∈ K)
    (hconv : (originalHyperbolicDiscGroup M).asFuchsianDisc.HyperbolicallyConvex
      (Subtype.val '' interior K))
    (hfront : frontier K ⊆ closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE))
    (hcompact : IsCompact (M.discCover '' K)) :
    K = closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact M.finite_area_convex_region_eq_closedCore hNE K hreg hne hinv hconv hfront
    (M.areaMeasure_compact_lt_top hcompact)

end LowDimensionalTopology.Geometry.Surfaces
