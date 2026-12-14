/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnnulusRotationDisplacement
public import Mathlib.Topology.Order.IntermediateValue

/-! Two actual core traces in annular coordinates determine a genuine
circle homeomorphism, without any speed convention. Its degree is a unit,
and the same degree is retained at every annular height. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- For an injective annular chart whose specified core has the horizontal
core trace, the target core height occurs at exactly the source core height. -/
theorem annulus_core_height_iff
    (k : C(Circle × I, Circle × I)) (hk : Function.Injective k) (a b : I)
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    ∀ p, (k p).2 = b ↔ p.2 = a := by
  have hcoreheight (s : Circle) : (k (s, a)).2 = b := by
    have hm : k (s, a) ∈ range (fun s : Circle => (s, b)) := hcore ▸ mem_range_self s
    obtain ⟨z, hz⟩ := hm
    exact (congrArg Prod.snd hz).symm
  intro p
  constructor
  · intro hp
    have hm : k p ∈ range (fun s : Circle => (s, b)) :=
      ⟨(k p).1, Prod.ext rfl hp.symm⟩
    rw [← hcore] at hm
    obtain ⟨s, hs⟩ := hm
    exact (congrArg Prod.snd (hk hs)).symm
  · rcases p with ⟨s, u⟩
    intro hu
    change u = a at hu
    subst u
    exact hcoreheight s

/-- The actual parametrizations of the same core trace differ by a circle
homeomorphism, with no arclength or orientation premise. -/
theorem exists_annulus_core_circle_homeomorph
    (k : C(Circle × I, Circle × I)) (hk : Function.Injective k) (a b : I)
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    ∃ h : Circle ≃ₜ Circle, ∀ s, k (s, a) = (h s, b) := by
  let f : Circle → Circle := fun s => (k (s, a)).1
  have hf : Continuous f := by fun_prop
  have hheight (s : Circle) : (k (s, a)).2 = b :=
    (annulus_core_height_iff k hk a b hcore (s, a)).mpr rfl
  have hinj : Function.Injective f := by
    intro s t hst
    exact congrArg Prod.fst (hk (Prod.ext hst ((hheight s).trans (hheight t).symm)))
  have hsurj : Function.Surjective f := by
    intro z
    have hm : (z, b) ∈ range (fun s => k (s, a)) := hcore.symm ▸ mem_range_self z
    obtain ⟨s, hs⟩ := hm
    exact ⟨s, congrArg Prod.fst hs⟩
  let h : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf
  exact ⟨h, fun s => Prod.ext rfl (hheight s)⟩

/-- Every annular horizontal circle has the same degree as the actual
common core parametrization, hence precisely one of the two unit signs. -/
theorem annulus_top_circle_degree_eq_one_or_neg_one
    (k : C(Circle × I, Circle × I)) (hk : Function.Injective k) (a b : I)
    (hcore : range (fun s => k (s, a)) = range (fun s : Circle => (s, b))) :
    let f : C(Circle, Circle) := ⟨fun s => (k (s, 1)).1, by fun_prop⟩
    f.circleDegree = 1 ∨ f.circleDegree = -1 := by
  obtain ⟨h, hh⟩ := exists_annulus_core_circle_homeomorph k hk a b hcore
  let f : C(Circle, Circle) := ⟨fun s => (k (s, 1)).1, by fun_prop⟩
  let u : C(I, I) :=
    ⟨fun t => ⟨1 - (t : ℝ) + (t : ℝ) * (a : ℝ), by
      constructor
      · exact add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 a.property.1)
      · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr a.property.2)]⟩, by fun_prop⟩
  let H : C(I × Circle, Circle) := ⟨fun p => (k (p.2, u p.1)).1, by fun_prop⟩
  have hhom : ContinuousMap.Homotopic f (ContinuousMap.ofClass h) := by
    refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro s
      change (k (s, u 0)).1 = (k (s, 1)).1
      have hu : u 0 = 1 := by apply Subtype.ext; simp [u]
      rw [hu]
    · intro s
      change (k (s, u 1)).1 = h s
      have hu : u 1 = a := by apply Subtype.ext; simp [u]
      rw [hu, hh]
  have hdeg : f.circleDegree = (ContinuousMap.ofClass h).circleDegree :=
    ContinuousMap.circleDegree_eq_of_homotopic hhom
  change f.circleDegree = 1 ∨ f.circleDegree = -1
  rw [hdeg]
  exact h.circleDegree_eq_one_or_neg_one

end LowDimensionalTopology.Geometry.Surfaces
