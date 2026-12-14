/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBandAnnulus
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularHalfCollarConformal
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectionSupport

/-! An exact full period of the elementary angular correction gives
the literal annular Dehn twist, including both boundary rays. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


def angularCoreHeight : I := ⟨1 / (2 : ℝ), by constructor <;> norm_num⟩

theorem bandPoint_full_turn (θ : Width) (s r : ℝ) (u : I) :
    elementaryMap θ (-(2 * s)) (bandPoint θ s r u) =
      bandPoint θ s (r + 2 * Real.pi * (u : ℝ)) u := by
  obtain ⟨hl, hu⟩ := bandArg_mem θ u
  change Real.pi / 2 - (θ : ℝ) ≤ bandArg θ u at hl
  change bandArg θ u ≤ Real.pi / 2 + (θ : ℝ) at hu
  apply UpperHalfPlane.ext
  rw [coe_elementaryMap, bandPoint_arg, ite_eq_right (not_lt.mpr hl), ite_eq_left hu]
  change ((Real.exp _ : ℂ) * _) * (Real.exp _ : ℂ) = (Real.exp _ : ℂ) * _
  have he : s / Real.pi * (r + 2 * Real.pi * (u : ℝ)) =
      s / Real.pi * r + shear θ (-(2 * s)) * (bandArg θ u - Real.pi / 2 + θ) := by
    have hθ := θ.property.1
    unfold shear bandArg
    field_simp
    ring
  rw [he, Real.exp_add, Complex.ofReal_mul, mul_right_comm]

variable {X : Type} [TopologicalSpace X] (p : ℍ → X) (s : ℝ) (hs : 0 < s)
    (B : Circle × I → X) (he : IsClosedEmbedding B)
    (ho : IsOpen (B '' {x | 0 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1}))
    (hB : ∀ r u, B (Circle.exp r, u) = p (bandPoint (canonicalBandWidth s hs) s r u))

local notation "θ" => canonicalBandWidth s hs
local notation "S" => hCanonicalRegion (hLogDilationSL s)
local notation "C" => dehnAmbientHomeomorph B he ho

omit [TopologicalSpace X] in
include hB in
theorem full_period_annulus_core :
    range (fun a => B (a, angularCoreHeight)) = p '' (HalfPlaneLine.vertical 0).carrier := by
  have hm : bandArg θ angularCoreHeight = Real.pi / 2 := by
    unfold bandArg angularCoreHeight
    dsimp only
    ring
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨r, rfl⟩ := Circle.exp_surjective a
    refine ⟨_, ?_, (hB r angularCoreHeight).symm⟩
    exact (Complex.arg_eq_pi_div_two_iff.mp ((bandPoint_arg θ s r _).trans hm)).1
  · rintro ⟨z, hz, rfl⟩
    have ha : Complex.arg (z : ℂ) = Real.pi / 2 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hz, z.im_pos⟩
    have hmem : z ∈ closedAngularBand θ := by
      rw [mem_closedAngularBand_iff, ha, sub_self, abs_zero]
      exact (θ).property.1.le
    obtain ⟨r, u, rfl⟩ := exists_bandPoint θ hs z hmem
    rw [bandPoint_arg] at ha
    have hu := bandArg_injective θ (ha.trans hm.symm)
    subst u
    exact ⟨Circle.exp r, hB r angularCoreHeight⟩

include hB in
theorem full_period_annulus_off (x : X) (hx : x ∉ p '' closedCanonicalSlopeBand s) : C x = x := by
  apply dehnAmbientHomeomorph_apply_not_mem
  rintro ⟨⟨a, u⟩, rfl⟩
  obtain ⟨r, rfl⟩ := Circle.exp_surjective a
  exact hx ⟨_, closedAngularBand_subset_closedCanonicalSlopeBand s hs
    (bandPoint_mem θ s r u), (hB r u).symm⟩

include hB in
theorem full_period_annulus_collar
    (hf : ∀ z ∈ S, ∀ w ∈ S, p z = p w ↔ ∃ n : ℤ, w = hLogDilationSL (n * s) • z)
    (z : ℍ) (hz : z ∈ S) :
    C (p z) = p (elementaryMap θ (-(2 * s)) z) := by
  by_cases h : z ∈ closedAngularBand θ
  · obtain ⟨r, u, rfl⟩ := exists_bandPoint θ hs z h
    rw [← hB r u, dehnAmbientHomeomorph_apply_image, ← Circle.exp_add, hB, bandPoint_full_turn]
  have hoff : p z ∉ range B := by
    rintro ⟨⟨a, u⟩, heq⟩
    obtain ⟨r, rfl⟩ := Circle.exp_surjective a
    rw [hB] at heq
    have hm := bandPoint_mem θ s r u
    obtain ⟨n, rfl⟩ := (hf _ (closedAngularBand_canonicalBandWidth_subset_hCanonicalRegion s hs hm)
      z hz).mp heq
    apply h
    rw [mem_closedAngularBand_iff, hLogDilationSL_coe, Complex.arg_real_mul _ (Real.exp_pos _)]
    exact (mem_closedAngularBand_iff _ _).mp hm
  rw [dehnAmbientHomeomorph_apply_not_mem B he ho hoff]
  apply (hf _ hz _ ((elementaryMap_mem_canonical_strip_iff θ _ s z).mpr hz)).mpr
  have hnot : ¬ (Real.pi / 2 - (θ : ℝ) ≤ Complex.arg (z : ℂ) ∧
      Complex.arg (z : ℂ) ≤ Real.pi / 2 + (θ : ℝ)) := h
  by_cases hl : Complex.arg (z : ℂ) < Real.pi / 2 - (θ : ℝ)
  · refine ⟨0, UpperHalfPlane.ext ?_⟩
    rw [coe_elementaryMap, ite_eq_left hl, hLogDilationSL_coe]
    simp
  · refine ⟨1, UpperHalfPlane.ext ?_⟩
    rw [coe_elementaryMap, ite_eq_right hl, ite_eq_right (fun hu => hnot ⟨not_lt.mp hl, hu⟩),
      hLogDilationSL_coe, neg_neg, Int.cast_one, one_mul, mul_comm]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
