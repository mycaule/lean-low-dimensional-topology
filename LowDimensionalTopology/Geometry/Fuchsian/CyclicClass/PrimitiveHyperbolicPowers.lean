/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Fuchsian.CyclicClass.PowerConjugacy
public import Mathlib.Algebra.Group.Int.Units

/-!
# Primitive original hyperbolic periods have only unit root exponents

Genuine geometric loxodromics have injective integer powers, by their actual
standard-form orbit. If a primitive geometric hyperbolic full period is an
integer power of a member of the same group, a fixed point of the root and the
primitive fixed-stabilizer theorem put that root in the powers of the original
period. Injectivity forces the two integer exponents to multiply to one.
The same conclusion holds after any actual conjugation inside that group.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Mobius

/-- Genuine geometric loxodromics have injective integer powers. -/
theorem MobiusLoxodromic.zpow_injective {f : complexMobiusGroup} (hf : MobiusLoxodromic f) :
    Function.Injective (fun n : ℤ => f ^ n) := by
  obtain ⟨d, hd, hc⟩ := (mobiusLoxodromic_iff_conjugate_standard f).mp hf
  obtain ⟨q, hq⟩ := isConj_iff.mp hc
  intro m n hmn
  change f ^ m = f ^ n at hmn
  apply mobius_standard_loxodromic_orbit_injective d hd (1 : ℂ) one_ne_zero
  have he : mobiusStandardElement d ^ m = mobiusStandardElement d ^ n := by
    rw [← hq, conj_zpow, conj_zpow, hmn]
  exact congrArg (fun g : complexMobiusGroup => (g : Equiv.Perm ExtendedComplex) (1 : ℂ)) he

end LowDimensionalTopology.Geometry.Mobius
namespace LowDimensionalTopology.Geometry.Fuchsian
open Mobius DiscreteGroups

/-- A primitive geometric hyperbolic full period cannot be a proper integer
power of any member of the same actual group. -/
theorem IsPrimitive.zpow_eq_hyperbolic_exponent
    {H : Subgroup complexMobiusGroup} {f g : complexMobiusGroup}
    (hp : IsPrimitive H f) (hf : MobiusHyperbolic f) (hg : g ∈ H)
    (n : ℤ) (he : g ^ n = f) : n = 1 ∨ n = -1 := by
  have hg0 : g ≠ 1 := by intro h; rw [h, one_zpow] at he; exact hp.ne_one he.symm
  obtain ⟨p, hgp⟩ := mobius_nonidentity_has_boundary_fixed g hg0
  have hfp : f.val p = p := by rw [← he]; exact mobius_zpow_fixed hgp n
  have hgm : g ∈ Subgroup.zpowers f := by
    rw [hp.generates p hfp, mem_mobiusBoundaryStabilizer]
    exact ⟨hg, hgp⟩
  obtain ⟨m, hm⟩ := hgm
  change f ^ m = g at hm
  have hmn : m * n = 1 := by
    apply hf.1.zpow_injective
    change f ^ (m * n) = f ^ (1 : ℤ)
    rw [zpow_mul, hm, he, zpow_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using hmn)

/-- The exponent conclusion survives an actual conjugation inside the same
group, without choosing an orientation for the primitive full period. -/
theorem IsPrimitive.conjugate_zpow_hyperbolic_exponent
    {H : Subgroup complexMobiusGroup} {f : complexMobiusGroup}
    (hp : IsPrimitive H f) (hf : MobiusHyperbolic f) (g q : H)
    (n : ℤ) (he : (g.val) ^ n = q.val * f * q.val⁻¹) : n = 1 ∨ n = -1 := by
  have hconj : (q.val⁻¹ * g.val * q.val) ^ n = q.val⁻¹ * (g.val ^ n) * q.val := by
    simpa only [inv_inv] using (conj_zpow (i := n) (a := q.val⁻¹) (b := g.val))
  apply hp.zpow_eq_hyperbolic_exponent hf (H.mul_mem (H.mul_mem (H.inv_mem q.property) g.property) q.property) n
  rw [hconj, he]
  group

end LowDimensionalTopology.Geometry.Fuchsian
