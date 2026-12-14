/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Authors: The PaperLib contributors
Adaptation by the gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.

The unit-transfer and ideal-chain descent arguments adapt
google-deepmind/formal-papers, PaperLib/RingTheory/Invariant/Reynolds.lean,
`Algebra.IsInvariant.isUnit_natCard_iff` and
`RingHom.IsCyclicallyPure.isNoetherianRing` (Apache 2.0).
The averaging and Noetherian descent are the classical Reynolds argument.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteFixedRingDimension
public import Mathlib.RingTheory.Noetherian.Basic

/-! Reynolds averaging and Noetherian descent for the actual finite fixed ring. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

private theorem noetherian_of_linear_retraction
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing B]
    (rho : B →ₗ[A] A) (hrho : ∀ a : A, rho (algebraMap A B a) = a) :
    IsNoetherianRing A := by
  have hcontract (I : Ideal A) : Ideal.comap (algebraMap A B) (Ideal.map (algebraMap A B) I) = I := by
    apply le_antisymm
    · intro a ha
      have hspan : ∀ y ∈ Ideal.map (algebraMap A B) I, ∀ s : B, rho (s * y) ∈ I := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro y ⟨x, hx, rfl⟩ s
          rw [mul_comm s, ← Algebra.smul_def, map_smul]
          simpa only [smul_eq_mul, mul_comm] using I.mul_mem_left (rho s) hx
        · intro s
          simpa only [mul_zero, map_zero] using I.zero_mem
        · intro x y _hx _hy hx hy s
          simpa only [mul_add, map_add] using I.add_mem (hx s) (hy s)
        · intro r x _hx hx s
          change rho (s * (r * x)) ∈ I
          rw [← mul_assoc]
          exact hx (s * r)
      have h := hspan (algebraMap A B a) ha 1
      simpa only [one_mul, hrho] using h
    · exact Ideal.le_comap_map
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro I
  let J : ℕ →o Ideal B :=
    ⟨fun n => Ideal.map (algebraMap A B) (I n),
      fun _ _ hmn => Ideal.map_mono (I.monotone hmn)⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian B B)) J
  refine ⟨N, fun n hn => ?_⟩
  have h : Ideal.map (algebraMap A B) (I N) = Ideal.map (algebraMap A B) (I n) := hN n hn
  rw [← hcontract (I N), ← hcontract (I n), h]

/-- Invertibility of the group order descends to the actual fixed ring. -/
theorem finiteFixedRing_isUnit_natCard (G S : Type*) [Group G] [CommRing S]
    [MulSemiringAction G S] (hG : IsUnit (Nat.card G : S)) :
    IsUnit (Nat.card G : FixedPoints.subring S G) := by
  obtain ⟨u, hu⟩ := hG
  have huinv (g : G) : g • ((u⁻¹ : Sˣ) : S) = ((u⁻¹ : Sˣ) : S) := by
    apply (Units.mul_right_inj u).mp
    have hgu : g • (u : S) = (u : S) := by
      rw [hu]
      exact map_natCast (MulSemiringAction.toRingHom G S g) (Nat.card G)
    calc
      (u : S) * (g • ((u⁻¹ : Sˣ) : S)) = g • ((u : S) * ((u⁻¹ : Sˣ) : S)) := by
        rw [smul_mul', hgu]
      _ = 1 := by rw [Units.mul_inv, smul_one]
      _ = (u : S) * ((u⁻¹ : Sˣ) : S) := (Units.mul_inv u).symm
  let a : FixedPoints.subring S G := ⟨((u⁻¹ : Sˣ) : S), huinv⟩
  apply IsUnit.of_mul_eq_one a
  apply Subtype.ext
  change (Nat.card G : S) * ((u⁻¹ : Sˣ) : S) = 1
  rw [← hu, Units.mul_inv]

/-- A finite group of invertible order acting on a Noetherian commutative
ring has a Noetherian actual fixed subring. -/
theorem finiteFixedRing_isNoetherian (G S : Type*) [Group G] [Finite G] [CommRing S]
    [MulSemiringAction G S] [IsNoetherianRing S] (hG : IsUnit (Nat.card G : S)) :
    IsNoetherianRing (FixedPoints.subring S G) := by
  classical
  let := Fintype.ofFinite G
  let A := FixedPoints.subring S G
  let tr : S →ₗ[A] A :=
    { toFun := fun s => ⟨∑ g : G, g • s, fun h => by
        simp_rw [Finset.smul_sum, ← mul_smul]
        exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change (∑ g : G, g • (x + y)) = (∑ g : G, g • x) + ∑ g : G, g • y
        simp_rw [smul_add]
        exact Finset.sum_add_distrib
      map_smul' := by
        intro a s
        apply Subtype.ext
        change (∑ g : G, g • ((a : S) * s)) = (a : S) * ∑ g : G, g • s
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _hg
        exact (smul_mul' g (a : S) s).trans
          (congrArg (fun z : S => z * (g • s)) (a.property g)) }
  have hunit : IsUnit (Nat.card G : A) := finiteFixedRing_isUnit_natCard G S hG
  let rho : S →ₗ[A] A := (((hunit.unit⁻¹ : Aˣ) : A)) • tr
  have htrone : tr 1 = (Nat.card G : A) := by
    apply Subtype.ext
    change (∑ g : G, g • (1 : S)) = (Nat.card G : S)
    simp only [smul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.card_eq_fintype_card]
  have hrhoone : rho 1 = 1 := by
    change ((hunit.unit⁻¹ : Aˣ) : A) • tr 1 = 1
    rw [htrone, smul_eq_mul]
    simpa only [hunit.unit_spec] using Units.inv_mul hunit.unit
  apply noetherian_of_linear_retraction A S rho
  intro a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hrhoone, smul_eq_mul, mul_one]

/-- The complete finite fixed-ring algebra package used for the original
quotient germ ring, with invertible order as its only extra hypothesis. -/
theorem finiteFixedRing_noetherian_normal_dimension
    (G S : Type*) [Group G] [Finite G] [CommRing S] [IsDomain S]
    [MulSemiringAction G S] [IsNoetherianRing S] [IsIntegrallyClosed S]
    (hG : IsUnit (Nat.card G : S)) :
    IsNoetherianRing (FixedPoints.subring S G) ∧
      IsIntegrallyClosed (FixedPoints.subring S G) ∧
        ringKrullDim (FixedPoints.subring S G) = ringKrullDim S :=
  ⟨finiteFixedRing_isNoetherian G S hG, fixedRing_isIntegrallyClosed G S,
    finiteFixedRing_ringKrullDim G S⟩

end LowDimensionalTopology.Geometry.Teichmuller
