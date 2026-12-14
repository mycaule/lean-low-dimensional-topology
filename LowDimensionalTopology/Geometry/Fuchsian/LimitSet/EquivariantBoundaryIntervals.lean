/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.DiscreteGroups.LimitSet.EquivariantLimitSet
public import LowDimensionalTopology.Geometry.Fuchsian.CyclicClass.BoundaryHyperbolic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Actual ordinary boundary intervals under equivariant homeomorphisms

The same sphere map transports the original invariant-disc boundary, its
ordinary set and its maximal connected components. This applies to genuine
reflection normalizers as well as conformal maps. A fixed ordinary point
therefore forces its entire original interval to be preserved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set

namespace LowDimensionalTopology.Geometry.Fuchsian

open DiscreteGroups

/-- For a non-elementary original group, every ordinary boundary point
belongs to a genuine interval of discontinuity, rather than the whole circle. -/
theorem isFuchsianIntervalOfDiscontinuity_component
    {H : Subgroup Mobius.complexMobiusGroup} (D : FuchsianDisc H)
    (hH : IsNonElementary H) {p : Mobius.ExtendedComplex}
    (hp : p ∈ fuchsianBoundaryOrdinarySet D) :
    IsFuchsianIntervalOfDiscontinuity D
      (connectedComponentIn (fuchsianBoundaryOrdinarySet D) p) := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  intro heq
  obtain ⟨z, hz⟩ := mobiusLimitSet_nonempty H hH
  have hz' : z ∈ fuchsianLimitSet H := by
    rwa [fuchsianLimitSet_eq_nonElementary H hH]
  have hcomp : z ∈ connectedComponentIn (fuchsianBoundaryOrdinarySet D) p := by
    rw [heq]
    exact D.limitSet_subset_frontier hz'
  exact (connectedComponentIn_subset _ _ hcomp).2 hz'

/-- Transport the actual ordinary boundary set, retaining both the given
invariant discs and the original non-elementary group actions. -/
theorem fuchsianBoundaryOrdinarySet_image_of_equivariant
    {H K : Subgroup Mobius.complexMobiusGroup}
    (D : FuchsianDisc H) (E : FuchsianDisc K)
    (hH : IsNonElementary H) (hK : IsNonElementary K)
    (e : Mobius.ExtendedComplex ≃ₜ Mobius.ExtendedComplex) (σ : H ≃ K)
    (he : ∀ (g : H) (z : Mobius.ExtendedComplex), e (g • z) = σ g • e z)
    (hcarrier : e '' D.carrier = E.carrier) :
    e '' fuchsianBoundaryOrdinarySet D = fuchsianBoundaryOrdinarySet E := by
  rw [fuchsianBoundaryOrdinarySet, fuchsianBoundaryOrdinarySet,
    fuchsianLimitSet_eq_nonElementary H hH, fuchsianLimitSet_eq_nonElementary K hK,
    image_sdiff e.injective, e.image_frontier, hcarrier,
    mobiusLimitSet_image_of_equivariant hH hK e σ he]

/-- Genuine maximal intervals of discontinuity are transported by the same
equivariant sphere map; no newly chosen model interval replaces them. -/
theorem IsFuchsianIntervalOfDiscontinuity.image_of_equivariant
    {H K : Subgroup Mobius.complexMobiusGroup}
    {D : FuchsianDisc H} {E : FuchsianDisc K}
    (hH : IsNonElementary H) (hK : IsNonElementary K)
    (e : Mobius.ExtendedComplex ≃ₜ Mobius.ExtendedComplex) (σ : H ≃ K)
    (he : ∀ (g : H) (z : Mobius.ExtendedComplex), e (g • z) = σ g • e z)
    (hcarrier : e '' D.carrier = E.carrier)
    {I : Set Mobius.ExtendedComplex} (hI : IsFuchsianIntervalOfDiscontinuity D I) :
    IsFuchsianIntervalOfDiscontinuity E (e '' I) := by
  have hord := fuchsianBoundaryOrdinarySet_image_of_equivariant D E hH hK e σ he hcarrier
  constructor
  · obtain ⟨p, hp, hIp⟩ := hI.1
    refine ⟨e p, ?_, ?_⟩
    · rw [← hord]
      exact mem_image_of_mem e hp
    · rw [hIp, e.image_connectedComponentIn hp, hord]
  · intro heq
    apply hI.2
    apply e.injective.image_injective
    rw [heq, e.image_frontier, hcarrier]

/-- A normalizing homeomorphism preserves the entire maximal ordinary
component whenever the image of one point remains in that same component. -/
theorem ordinaryComponent_image_of_equivariant
    {H : Subgroup Mobius.complexMobiusGroup} (D : FuchsianDisc H)
    (hH : IsNonElementary H)
    (e : Mobius.ExtendedComplex ≃ₜ Mobius.ExtendedComplex) (σ : H ≃ H)
    (he : ∀ (g : H) (z : Mobius.ExtendedComplex), e (g • z) = σ g • e z)
    (hcarrier : e '' D.carrier = D.carrier)
    {p : Mobius.ExtendedComplex} (hp : p ∈ fuchsianBoundaryOrdinarySet D)
    (hep : e p ∈ connectedComponentIn (fuchsianBoundaryOrdinarySet D) p) :
    e '' connectedComponentIn (fuchsianBoundaryOrdinarySet D) p =
      connectedComponentIn (fuchsianBoundaryOrdinarySet D) p := by
  rw [e.image_connectedComponentIn hp,
    fuchsianBoundaryOrdinarySet_image_of_equivariant D D hH hH e σ he hcarrier]
  exact (connectedComponentIn_eq hep).symm

/-- In particular, an actual fixed ordinary point determines a preserved
maximal ordinary boundary component. -/
theorem ordinaryComponent_image_of_equivariant_fixed
    {H : Subgroup Mobius.complexMobiusGroup} (D : FuchsianDisc H)
    (hH : IsNonElementary H)
    (e : Mobius.ExtendedComplex ≃ₜ Mobius.ExtendedComplex) (σ : H ≃ H)
    (he : ∀ (g : H) (z : Mobius.ExtendedComplex), e (g • z) = σ g • e z)
    (hcarrier : e '' D.carrier = D.carrier)
    {p : Mobius.ExtendedComplex} (hp : p ∈ fuchsianBoundaryOrdinarySet D)
    (hfix : e p = p) :
    e '' connectedComponentIn (fuchsianBoundaryOrdinarySet D) p =
      connectedComponentIn (fuchsianBoundaryOrdinarySet D) p := by
  apply ordinaryComponent_image_of_equivariant D hH e σ he hcarrier hp
  rw [hfix]
  exact mem_connectedComponentIn hp

end LowDimensionalTopology.Geometry.Fuchsian
