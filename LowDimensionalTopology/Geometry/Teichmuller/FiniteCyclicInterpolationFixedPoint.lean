/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ContinuousInterpolationFixedSets
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Commute.Defs

/-! Prime-factor induction on the actual finite period. At each step the
previous fixed set retains finite real coordinates and the chosen paths;
its newly obtained point supplies the center of a contraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

universe u

/-- Finite period is sufficient for a fixed point once the prime-order
theorem is available. The original space and homeomorphism are retained. -/
theorem finiteOrder_fixedPoint_of_primeOrder
    (hPrime : PrimeOrderFiniteDimensionalFixedPoint.{u}) (n : ℕ) :
    ∀ (Y : Type u) [TopologicalSpace Y] (C : ContinuousInterpolation Y)
      (_y₀ : Y), HasFiniteEuclideanInjection Y →
      ∀ f : Y ≃ₜ Y, C.Equivariant f → 0 < n → f ^ n = 1 → ∃ y, f y = y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ C y₀ hY f hf hn hfn
    by_cases hn1 : n = 1
    · subst n
      have hf1 : f = 1 := by simpa using hfn
      exact ⟨y₀, by rw [hf1]; rfl⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨m, hnm⟩ := hpn
    have hmpos : 0 < m := by nlinarith [hp.two_le]
    have hmn : m < n := by nlinarith [hp.two_le]
    have hfm : (f ^ p) ^ m = 1 := by
      rw [← pow_mul, ← hnm]
      exact hfn
    obtain ⟨y, hy⟩ := ih m hmn Y C y₀ hY (f ^ p)
      (C.equivariant_pow f hf p) hmpos hfm
    let S : Set Y := {z | (f ^ p) z = z}
    let CS := C.subtype S (C.fixedSet_closed (f ^ p) (C.equivariant_pow f hf p))
    let yS : S := ⟨y, hy⟩
    let : ContractibleSpace S := CS.contractibleSpace yS
    have hcomm (z : Y) : (f ^ p) (f z) = f ((f ^ p) z) :=
      congrArg (fun h : Y ≃ₜ Y => h z) (Commute.pow_self f p).eq
    let fS : S ≃ₜ S := f.subtype (fun z => by
      constructor
      · intro hz
        change (f ^ p) (f z) = f z
        rw [hcomm z, hz]
      · intro hz
        apply f.injective
        exact (hcomm z).symm.trans hz)
    have hpow (k : ℕ) (z : S) : ((fS ^ k) z).val = (f ^ k) z.val := by
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [pow_succ', Homeomorph.mul_apply]
        change f (((fS ^ k) z).val) = f ((f ^ k) z.val)
        rw [ihk]
    have hfSp : fS ^ p = 1 := by
      apply Homeomorph.ext
      intro z
      apply Subtype.ext
      change ((fS ^ p) z).val = z.val
      rw [hpow]
      exact z.property
    obtain ⟨z, hz⟩ := hPrime S (hY.subtype S) p hp fS hfSp
    exact ⟨z.val, congrArg Subtype.val hz⟩

private theorem fixedPoint_zpow {Y : Type u} [TopologicalSpace Y]
    (f : Y ≃ₜ Y) {y : Y} (hy : f y = y) (k : ℤ) : (f ^ k) y = y := by
  have hinv : f⁻¹ y = y := by
    apply f.injective
    simpa using hy.symm
  have hnat (g : Y ≃ₜ Y) (hg : g y = y) (n : ℕ) : (g ^ n) y = y := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [pow_succ', Homeomorph.mul_apply, ih] using hg
  cases k with
  | ofNat n => exact hnat f hy n
  | negSucc n => simpa only [zpow_negSucc, ← inv_pow] using hnat f⁻¹ hinv (n + 1)

/-- An entire finite cyclic action fixes the same point. Only the
prime-order fixed-point input is left abstract. -/
theorem finiteCyclic_commonFixedPoint_of_primeOrder
    (hPrime : PrimeOrderFiniteDimensionalFixedPoint.{u})
    {Y : Type u} [TopologicalSpace Y] (C : ContinuousInterpolation Y)
    (y₀ : Y) (hY : HasFiniteEuclideanInjection Y)
    {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (ρ : G →* (Y ≃ₜ Y)) (hρ : ∀ g, C.Equivariant (ρ g)) :
    ∃ y : Y, ∀ g : G, ρ g y = y := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨n, hn, hgn⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  have hρn : (ρ g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
  obtain ⟨y, hy⟩ := finiteOrder_fixedPoint_of_primeOrder hPrime n
    Y C y₀ hY (ρ g) (hρ g) hn hρn
  refine ⟨y, ?_⟩
  intro k
  obtain ⟨r, hr⟩ := hg k
  rw [← hr, map_zpow]
  exact fixedPoint_zpow (ρ g) hy r

end LowDimensionalTopology.Geometry.Teichmuller
