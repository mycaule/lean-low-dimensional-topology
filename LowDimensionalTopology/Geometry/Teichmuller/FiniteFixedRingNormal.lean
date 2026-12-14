/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors: The PaperLib contributors
Adaptation by the gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.

The fraction-field normality argument is adapted from
google-deepmind/formal-papers, PaperLib/RingTheory/Invariant/GoingDown.lean,
`FixedPoints.instIsIntegrallyClosedSubring` (Apache 2.0).
The original mathematical source is the standard fixed-ring normality proof
in invariant theory; see Bourbaki, Commutative Algebra, Chapter V, Section 2.
-/
module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.HasGoingUp

/-! Actual normality and integrality of finite fixed subrings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

theorem fixedRing_isInvariant (G S : Type*) [Group G] [CommRing S]
    [MulSemiringAction G S] : Algebra.IsInvariant (FixedPoints.subring S G) S G :=
  ⟨fun s hs => ⟨⟨s, hs⟩, rfl⟩⟩

/-- Finite-group fixed rings give an actual integral ring extension. -/
theorem finiteFixedRing_isIntegral (G S : Type*) [Group G] [Finite G] [CommRing S]
    [MulSemiringAction G S] : Algebra.IsIntegral (FixedPoints.subring S G) S := by
  let := fixedRing_isInvariant G S
  exact Algebra.IsInvariant.isIntegral (FixedPoints.subring S G) S G

/-- Fixed rings of normal domains are normal; finiteness of the group and
invertibility of its order are unnecessary for this part. -/
theorem fixedRing_isIntegrallyClosed (G S : Type*) [Group G] [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] [MulSemiringAction G S] :
    IsIntegrallyClosed (FixedPoints.subring S G) := by
  let : Algebra (FractionRing (FixedPoints.subring S G)) (FractionRing S) :=
    FractionRing.liftAlgebra (FixedPoints.subring S G) (FractionRing S)
  let : MulSemiringAction G (FractionRing S) :=
    IsFractionRing.mulSemiringAction G S (FractionRing S)
  have : SMulCommClass G (FractionRing (FixedPoints.subring S G)) (FractionRing S) :=
    IsFractionRing.smulCommClass G (FixedPoints.subring S G) S
      (FractionRing (FixedPoints.subring S G)) (FractionRing S)
  refine (isIntegrallyClosed_iff (FractionRing (FixedPoints.subring S G))).mpr fun {z} hz => ?_
  have hzL : IsIntegral S
      (algebraMap (FractionRing (FixedPoints.subring S G)) (FractionRing S) z) :=
    (hz.map (IsScalarTower.toAlgHom (FixedPoints.subring S G)
      (FractionRing (FixedPoints.subring S G)) (FractionRing S))).tower_top
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hzL
  have hsG : s ∈ FixedPoints.subring S G := fun g =>
    IsFractionRing.injective S (FractionRing S) (by
      rw [algebraMap.smul' g s (FractionRing S), hs, smul_algebraMap])
  refine ⟨⟨s, hsG⟩,
    (algebraMap (FractionRing (FixedPoints.subring S G)) (FractionRing S)).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply (FixedPoints.subring S G)
    (FractionRing (FixedPoints.subring S G)) (FractionRing S),
    IsScalarTower.algebraMap_apply (FixedPoints.subring S G) S (FractionRing S)]
  exact hs

end LowDimensionalTopology.Geometry.Teichmuller
