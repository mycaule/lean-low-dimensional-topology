/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Fuchsian.CyclicClass.PrimitiveHyperbolicPowers
public import LowDimensionalTopology.Geometry.Fuchsian.Basic.FuchsianSimplicity
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Fuchsian
open Mobius DiscreteGroups

/-- A primitive full boundary period in the larger group, lying in the
actual smaller group and fixing the same ends, proves that the smaller
primitive period is primitive in the whole larger group. -/
theorem IsPrimitive.enlarge_of_primitive_same_fixedPoints
    {H K : Subgroup complexMobiusGroup} {f g : complexMobiusGroup}
    (hf : IsPrimitive K f) (hKH : K ≤ H) (hg : IsPrimitive H g) (hgK : g ∈ K)
    (hsame : MobiusSameFixedPoints f g) (hhyp : MobiusHyperbolic f) : IsPrimitive H f := by
  refine (primitive_iff_of_hyperbolic hhyp).mpr ⟨hKH hf.mem, ?_⟩
  intro p hfp
  have hgp : g.val p = p := (hsame p).mp hfp
  have hgpow : g ∈ Subgroup.zpowers f := by
    rw [hf.generates p hfp]
    exact (mem_mobiusBoundaryStabilizer K p g).mpr ⟨hgK, hgp⟩
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr ((mem_mobiusBoundaryStabilizer H p f).mpr ⟨hKH hf.mem, hfp⟩)
  · rw [← hg.generates p hgp]
    exact Subgroup.zpowers_le.mpr hgpow

/-- Axis simplicity depends only on the actual two fixed ends and
membership in the same whole group. -/
theorem IsSimple.of_same_fixedPoints
    {H : Subgroup complexMobiusGroup} {f g : complexMobiusGroup}
    (hf : IsSimple H f) (hgH : g ∈ H) (hgh : MobiusHyperbolic g)
    (hsame : MobiusSameFixedPoints f g) : IsSimple H g := by
  have haxis := mobiusGeodesicAxis_eq_of_same_fixedPoints f g hsame
  refine ⟨hgH, hgh, ?_⟩
  rw [← haxis]
  exact hf.2.2

/-- Two primitive hyperbolic periods with the same ends in the same
original group differ only by their actual orientation. -/
theorem IsPrimitive.eq_or_inv_of_same_fixedPoints
    {H : Subgroup complexMobiusGroup} {f g : complexMobiusGroup}
    (hf : IsPrimitive H f) (hg : IsPrimitive H g)
    (hfh : MobiusHyperbolic f)
    (hsame : MobiusSameFixedPoints f g) : f = g ∨ f = g⁻¹ := by
  obtain ⟨p, hp⟩ := mobius_nonidentity_has_boundary_fixed f hf.ne_one
  have hgp : g.val p = p := (hsame p).mp hp
  have hfpower : f ∈ Subgroup.zpowers g := by
    rw [hg.generates p hgp]
    exact (mem_mobiusBoundaryStabilizer H p f).mpr ⟨hf.mem, hp⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hfpower
  obtain h | h := hf.zpow_eq_hyperbolic_exponent hfh hg.mem n hn
  · left
    simpa only [h, zpow_one] using hn.symm
  · right
    simpa only [h, zpow_neg_one] using hn.symm

end LowDimensionalTopology.Geometry.Fuchsian
