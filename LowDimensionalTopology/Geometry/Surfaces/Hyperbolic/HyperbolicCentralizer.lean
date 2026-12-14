/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Mobius.Classification.MobiusTypes
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.QuotientMetric

/-! Nonidentity elements of the original surface group commuting with a
genuine hyperbolic element are hyperbolic. The unique parabolic fixed point
and the existing actual fixed-set classification exclude the parabolic case;
the given surface model supplies elliptic exclusion and its invariant disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Mobius

/-- A parabolic transformation cannot commute with a loxodromic transformation.
The statement concerns the actual Möbius maps, without an axis certificate. -/
theorem MobiusLoxodromic.not_parabolic_of_commute
    {f g : complexMobiusGroup} (hf : MobiusLoxodromic f) (hcomm : Commute f g) :
    ¬ MobiusParabolic g := by
  intro hg
  obtain ⟨a, ha⟩ := hg.2
  have hga : g.val a = a := (ha a).mpr rfl
  have hfa : f.val a = a := by
    apply (ha _).mp
    have he := congrArg (fun k : complexMobiusGroup => k.val a) hcomm.eq
    change f.val (g.val a) = g.val (f.val a) at he
    rw [hga] at he
    exact he.symm
  have hsame : MobiusSameFixedPoints f g := by
    rcases mobius_commonFixedPoint_commutator_dichotomy f g hf.1 hg.1
      ⟨a, hfa, hga⟩ with ⟨_, _, hs⟩ | ⟨_, hn, _⟩
    · exact hs
    · exact False.elim (hn hcomm)
  exact hf.not_parabolic ⟨hf.1, a, fun z => (hsame z).trans (ha z)⟩

end LowDimensionalTopology.Geometry.Mobius

namespace LowDimensionalTopology.Geometry.Surfaces
open Mobius Hyperbolic DiscreteGroups

/-- The original model's nontrivial commuting deck element is itself hyperbolic.
No finite-area, compactness, primitivity or axis datum is assumed. -/
theorem HyperbolicSurfaceModel.hyperbolic_of_commute_hyperbolic
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) {f g : complexMobiusGroup}
    (hf : MobiusHyperbolic f) (hg : g ∈ M.group) (hne : g ≠ 1)
    (hcomm : Commute f g) : MobiusHyperbolic g := by
  rcases mobius_nonidentity_type_trichotomy g hne with hp | hl | he
  · exact False.elim (hf.1.not_parabolic_of_commute hcomm hp)
  · refine ⟨hl, extendedUnitDisc, extendedUnitDisc_isComplexOpenDisc, ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact M.invariant ⟨g, hg⟩ z hz
    · intro z hz
      refine ⟨g⁻¹ • z, M.invariant ⟨g⁻¹, M.group.inv_mem hg⟩ z hz, ?_⟩
      exact smul_inv_smul g z
  · exact False.elim (M.no_elliptic g hg hne he)

end LowDimensionalTopology.Geometry.Surfaces
