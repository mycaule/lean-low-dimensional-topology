/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualPantsQuotientEuler
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedEulerCharacteristic

/-! The same literal prescribed annular finite quotient has the original
native genus as soon as its actual closed complex surface atlas is built.
No target-genus, target decomposition or marking is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- An actual closed complex structure on the literal finite annular
pants quotient has the original genus. Its orientation is supplied by that
actual complex structure, so arbitrary nonorientable cuff identifications
are not silently classified as orientable surfaces. -/
theorem originalAnnularPantsGluing_hasGenus
    {g : ℕ} (hg : 1 < g) (inc : OriginalFNCuffIncidence g)
    (E r x : Fin (2 * g - 2) → ℝ)
    (hE : ∀ a, 1 < E a) (hr : ∀ a, 0 < r a)
    (hin : ∀ a, 1 + r a < x a) (hout : ∀ a, x a + r a < E a) :
    let N := fun a => originalFiniteAnnularPantsModel (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
    let U := fun a => originalFiniteAnnularPantsCore (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
    ∀ (q : ∀ a, Fin 3 → OriginalClosedGeodesic (N a))
      (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
      (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → _))
      (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
      (_hcensus : ∀ a, range (fun i => range (q a i).curve) =
        {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
      (H : ∀ j : Fin (3 * g - 3),
        range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
          range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
      (S : ClosedRiemannSurface
        (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q ht hs hd H))),
      S.HasGenus g := by
  dsimp only
  intro q ht hs hd hcensus H S
  let := S.finiteCWType_all_genus
  have hχ := originalAnnularPantsGluing_eulerChar inc E r x hE hr hin hout q ht hs hd hcensus H
    (S.finiteCWType_all_genus)
  apply S.hasGenus_of_eulerChar g
  omega

end LowDimensionalTopology.Geometry.Teichmuller
