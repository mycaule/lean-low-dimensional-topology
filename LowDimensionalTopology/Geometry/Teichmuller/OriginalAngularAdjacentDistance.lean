/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCrossingSpeed

/-! Compute the exact length of a cut segment at time t using the two
oppositely shifted original clocks. No minimizer or convexity premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


open Filter
variable {X : Type} [TopologicalSpace X] (p : ℍ → X) (s : ℝ)
local notation "S" => hCanonicalRegion (hLogDilationSL s)

variable (hl : IsLocalHomeomorph p)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s), p z = p w ↔ ∃ n : ℤ, w = hLogDilationSL (n * s) • z)

variable (hs : 0 < s) (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
local notation "U" => unfoldedAngularCorrection p s hs t

theorem stripClock_nhds (B : Deck) (γ : ℝ → ℍ) (hc : Continuous γ)
    {a : ℝ} (ha : γ a ∈ range (stripClock B)) :
    ∀ᶠ r in 𝓝 a, B⁻¹ • γ r ∈ S := by
  have h : B⁻¹ • γ a ∈ S := by
    obtain ⟨u, hu⟩ := ha
    rw [← hu, stripClock, inv_smul_smul]
    exact imaginaryAxisParam_mem_strip s _
  exact (((continuous_const_smul B⁻¹).comp hc).tendsto a).eventually
    ((angular_strip_open s).mem_nhds h)

include hl hf hF in
set_option backward.isDefEq.respectTransparency false in
/-- When the intervening trace does not meet any lift of the cuff, the
same real SL action gives the length law for all endpoint parameters. -/
theorem IsAngularPlaneLift.adjacent_distance
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hdeck : ∀ u v : ℍ, p u = p v → ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B • u = v)
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) {x y : ℝ} (hxy : x < y)
    (B D : Deck) (hB : ∀ w : ℍ, p (B • w) = p w) (hD : ∀ w : ℍ, p (D • w) = p w)
    (hx : γ x ∈ range (stripClock B)) (hy : γ y ∈ range (stripClock D))
    (hxne : range γ ≠ range (stripClock B)) (hyne : range γ ≠ range (stripClock D))
    (hoff : ∀ r ∈ Ioo x y, p (γ r) ∉ p '' (HalfPlaneLine.vertical 0).carrier)
    (u v : ℝ) :
    dist (F (stripClock B u)) (F (stripClock D v)) =
      dist (stripClock B (u - crossingSpeed γ B x * t)) (stripClock D (v + crossingSpeed γ D y * t)) := by
  have hc := hγ.1.continuous
  obtain ⟨C, hC⟩ := hF.corrected_connected p s hl hf hs t F ho hdeck
    ((isConnected_Ioo hxy).image γ hc.continuousOn) (by
      rintro _ ⟨r, hr, rfl⟩
      exact hoff r hr)
  have h₁ : x ∈ closure (Ioo x y) := by rw [closure_Ioo hxy.ne]; exact left_mem_Icc.mpr hxy.le
  have h₂ : y ∈ closure (Ioo x y) := by rw [closure_Ioo hxy.ne]; exact right_mem_Icc.mpr hxy.le
  obtain ⟨a, ha, ha'⟩ := mem_closure_iff_nhds.mp h₁ _ (stripClock_nhds s B γ hc hx)
  obtain ⟨b, hb, hb'⟩ := mem_closure_iff_nhds.mp h₂ _ (stripClock_nhds s D γ hc hy)
  have hleft := hF.clock_of_germ p s hl hf hs t F B C hB (γ a) ha
    (strip_crossing_ne hγ B hx hxne ha'.1.ne') (hC _ (mem_image_of_mem _ ha')) u
  have hright := hF.clock_of_germ p s hl hf hs t F D C hD (γ b) hb
    (strip_crossing_ne hγ D hy hyne hb'.2.ne) (hC _ (mem_image_of_mem _ hb')) v
  rw [strip_crossing_outgoing hγ B hx hxne ha'.1] at hleft
  rw [strip_crossing_incoming hγ D hy hyne hb'.2, neg_mul, sub_neg_eq_add] at hright
  rw [hleft, hright]
  exact (isometry_smul ℍ C).dist_eq _ _

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
