/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelConvexCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringAreaBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompactFuchsianQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import LowDimensionalTopology.Geometry.Fuchsian.Covolume.CompactCuspArea
public import LowDimensionalTopology.Geometry.Fuchsian.TriangleGroup.TriangleSupergroups

/-!
# A uniform area bound from the original closed handle genus

The actual whole uniformizing group has no elliptic or parabolic classes.
Its cusp completion is therefore the original quotient. The proved
signature area formula identifies the area of an actual Dirichlet domain,
and the actual quotient-image measure bound controls the supplied surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian Mobius DiscreteGroups.Action

local instance closedGenusAreaMeasurableSphere : MeasurableSpace ExtendedComplex := borel _
local instance closedGenusAreaBorelSphere : BorelSpace ExtendedComplex := ⟨rfl⟩
local instance closedGenusAreaMeasurableDisc : MeasurableSpace extendedUnitDisc := borel _
local instance closedGenusAreaBorelDisc : BorelSpace extendedUnitDisc := ⟨rfl⟩

set_option maxHeartbeats 800000 in
/-- The original density-defined area of any hyperbolic model of a closed
genus `g` surface is bounded by the genuine Gauss--Bonnet value. -/
theorem HyperbolicSurfaceModel.areaMeasure_univ_le_genus
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : ClosedRiemannSurface X) {g : ℕ} (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    M.areaMeasure univ ≤ ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
  let := R.compactSpace
  let P := originalHyperbolicDiscGroup M
  let D := P.asFuchsianDisc
  let : CompactSpace (MobiusDomainQuotient D.domain) := M.homeomorph.compactSpace
  let : IsEmpty (FuchsianCyclicConjugacyClasses D .parabolic) :=
    compactCusps_classes_isEmpty_of_compact_quotient D
  let : IsEmpty (FuchsianCyclicConjugacyClasses D .elliptic) :=
    (fuchsianCyclicConjugacyClasses_isEmpty_iff D .elliptic).mpr
      (fun f hf he => M.no_elliptic f hf he.1 he)
  have hsurj : Function.Surjective (fuchsianCuspCompletionOld D) := by
    intro x
    rcases fuchsianCuspCompletion_old_or_cusp D x with hx | ⟨c, _⟩
    · exact hx
    · exact isEmptyElim c
  let E := (fuchsianCuspCompletionOld_isOpenEmbedding D).isEmbedding.toHomeomorphOfSurjective hsurj
  let : CompactSpace (FuchsianCuspCompletion D) := E.compactSpace
  obtain ⟨eG⟩ := (ClosedRiemannSurface.hasGenus_iff R g).mp hgenus
  have hcompletion : HasTopologicalGenus (FuchsianCuspCompletion D) g :=
    ⟨E.symm.trans (M.homeomorph.symm.trans eG)⟩
  obtain ⟨w, hw⟩ := finite_area_exists_dirichlet_center P
  let F : Set extendedUnitDisc := dirichletDomain P w
  have hF : IsFuchsianFundamentalDomain P F := dirichletDomain_fundamental P w hw
  have hfinite : P.area F ≠ ⊤ := compact_cuspCompletion_unitDisc_fundamental_area_ne_top P hF
  obtain ⟨s, hb, hs, ha⟩ := finite_area_unitDisc_signature_area P F hF hfinite
  have hsg : s.genus = g := hasTopologicalGenus_unique hs.topologicalGenus hcompletion
  have hso : s.ellipticOrders = [] := List.length_eq_zero_iff.mp (by
    simpa using hs.orders_length)
  have hsp : s.parabolicEnds = 0 := by
    simpa using hs.cuspCount
  have harea : (P.area F).toReal = 4 * Real.pi * ((g : ℝ) - 1) := by
    rw [FuchsianSignature.deficit, hsg, hso, hsp, hb] at ha
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, add_zero] at ha
    linarith
  have hvalue : P.area F = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
    rw [← harea, ENNReal.ofReal_toReal hfinite]
  obtain ⟨B, hB, _hFB, hBF⟩ := hF.exists_fundamentalSet
  have hImage : M.discCover '' closure F = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := M.discCover_surjective y
    obtain ⟨x, ⟨hxB, hxz⟩, _⟩ := hB z
    exact ⟨x, hBF hxB, (congrArg M.homeomorph.symm hxz).trans hz⟩
  calc
    M.areaMeasure univ = M.areaMeasure (M.discCover '' closure F) :=
      congrArg M.areaMeasure hImage.symm
    _ ≤ discHyperbolicArea (discFiniteHomeomorph '' closure F) :=
      M.areaMeasure_discCover_image_le (closure F) isClosed_closure.measurableSet
    _ = P.area (closure F) := (P.area_apply (closure F) isClosed_closure.measurableSet).symm
    _ = P.area F := (hF.area_between subset_closure Subset.rfl).symm
    _ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := hvalue

end LowDimensionalTopology.Geometry.Surfaces
