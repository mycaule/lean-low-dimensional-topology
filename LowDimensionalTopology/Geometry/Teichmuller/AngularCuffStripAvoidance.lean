/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AngularAdjacentAxisNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularOnCutHolonomy

/-! The actual canonical fibre law excludes every other full cuff lift from
the original embedded collar, without assuming global generator membership. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Every distinct complete lift of the same actual cuff avoids the full
canonical collar of the central lift. -/
theorem normalized_cuff_line_avoids_canonicalRegion
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : ℍ → X} {Γ : Subgroup Deck} (hp : LiZhongQC.IsUniformization Γ p)
    (s : ℝ)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)
    (A B : Deck) (hA : A ∈ Γ)
    (htrace : p '' range (stripClock B) = p '' (HalfPlaneLine.vertical 0).carrier)
    (hdis : Disjoint (range (stripClock A)) (range (stripClock B))) :
    Disjoint ((A⁻¹ • · : ℍ → ℍ) '' range (stripClock B))
      (hCanonicalRegion (hLogDilationSL s)) := by
  apply disjoint_left.mpr
  rintro z ⟨w, hw, hwz⟩ hz
  change A⁻¹ • w = z at hwz
  have hpz : p z ∈ p '' (HalfPlaneLine.vertical 0).carrier := by
    rw [← hwz, LiZhongQC.s30a_p_smul hp (Γ.inv_mem hA)]
    exact htrace.subset (mem_image_of_mem p hw)
  obtain ⟨u, hu, hpu⟩ := hpz
  obtain ⟨r, hr⟩ := imaginaryAxisParam_range.symm.subset hu
  have huS : u ∈ hCanonicalRegion (hLogDilationSL s) :=
    hr ▸ imaginaryAxisParam_mem_strip s r
  obtain ⟨k, hk⟩ := (hf u huS z hz).mp hpu
  have hz0 : z.re = 0 := by
    rw [hk]
    change (((hLogDilationSL (k * s) • u : ℍ) : ℂ)).re = 0
    rw [hLogDilationSL_coe]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re, show u.re = 0 from hu, mul_zero]
  have hwA : w ∈ range (stripClock A) := (stripClock_iff A w).mpr (by rw [hwz]; exact hz0)
  exact disjoint_left.mp hdis hwA hw

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
