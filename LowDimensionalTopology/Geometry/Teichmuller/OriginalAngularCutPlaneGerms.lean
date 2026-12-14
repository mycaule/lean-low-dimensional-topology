/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPlaneLift

/-! The corrected developing map has real SL germs on the complement
of the lifted axes. A single action therefore works on each connected trace. -/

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

variable (hs : 0 < s) (t : ℝ) (F : ℍ ≃ₜ ℍ)
    (hF : IsAngularPlaneLift p s hs t F)
local notation "U" => unfoldedAngularCorrection p s hs t

theorem stripSide_eventuallyEq {z : ℍ} (hz : z.re ≠ 0) :
    stripSide =ᶠ[𝓝 z] fun _ => stripSide z := by
  rcases hz.lt_or_gt with hn | hp
  · filter_upwards [(isOpen_lt UpperHalfPlane.continuous_re continuous_const).mem_nhds hn] with w hw
    exact (ite_eq_left (show w.re < 0 from hw)).trans (ite_eq_left hn).symm
  · filter_upwards [(isOpen_lt continuous_const UpperHalfPlane.continuous_re).mem_nhds hp] with w hw
    exact (ite_eq_right (show ¬ w.re < 0 from not_lt.mpr (le_of_lt hw))).trans
      (ite_eq_right (not_lt.mpr hp.le)).symm

include hl hf in
theorem unfoldedAngularCorrection_strip_germ
    (B C : Deck) (hB : ∀ w : ℍ, p (B • w) = p w)
    (hC : ∀ z ∈ S, C • z = F (B • elementaryMap (canonicalBandWidth s hs) (-t) z))
    (x : ℍ) (hx : B⁻¹ • x ∈ S) (hn : (B⁻¹ • x).re ≠ 0) :
    (fun w : ℍ => (C * (angularBookChartTransition t 0 (stripSide (B⁻¹ • x)) * B⁻¹)) • w)
      =ᶠ[𝓝 x] (F ∘ U) := by
  have hc : Continuous (fun w : ℍ => B⁻¹ • w) := continuous_const_smul _
  filter_upwards [hc.continuousAt.eventually ((angular_strip_open s).mem_nhds hx),
    (stripSide_eventuallyEq hn).comp_tendsto (hc.tendsto x)] with w hw he
  change stripSide (B⁻¹ • w) = stripSide (B⁻¹ • x) at he
  have H := unfoldedAngularCorrection_strip p s hl hf hs t B hB _ hw
  simp only [smul_inv_smul] at H
  rw [Function.comp_apply, H, bookAngularHalfCorrection_eq_raw_parameter, he, mul_smul, mul_smul]
  exact hC _ ((angular_transition_strip s t _ _).mpr hw)

include hl hf hF in
theorem IsAngularPlaneLift.corrected_germs
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hdeck : ∀ u v : ℍ, p u = p v → ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B • u = v)
    (x : ℍ) (hx : p x ∉ p '' (HalfPlaneLine.vertical 0).carrier) :
    ∃ C : Deck, (fun w : ℍ => C • w) =ᶠ[𝓝 x] (F ∘ U) := by
  by_cases h : p x ∈ p '' closedCanonicalSlopeBand s
  · obtain ⟨u, hu, he⟩ := h
    obtain ⟨B, hB, rfl⟩ := hdeck u x he
    obtain ⟨C, hC⟩ := hF.strip B hB
    refine ⟨_, unfoldedAngularCorrection_strip_germ p s hl hf hs t F B C hB hC _ ?_ ?_⟩
    · rw [inv_smul_smul]
      exact closedCanonicalSlopeBand_subset_strip s hu
    · rw [inv_smul_smul]
      exact fun hzero => hx ⟨u, hzero, he⟩
  · obtain ⟨C, hC⟩ := hF.exterior x h
    refine ⟨C, hC.trans ?_⟩
    filter_upwards [ho.mem_nhds (show x ∈ p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ from h)]
      with z hz
    exact congrArg F (unfoldedAngularCorrection_exterior p s hs t z hz).symm

include hl hf hF in
/-- The common local action continues along an arbitrary connected trace
avoiding the cuff, without choosing a finite atlas cover of that trace. -/
theorem IsAngularPlaneLift.corrected_connected
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hdeck : ∀ u v : ℍ, p u = p v → ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B • u = v)
    {V : Set ℍ} (hc : IsConnected V)
    (hoff : ∀ x ∈ V, p x ∉ p '' (HalfPlaneLine.vertical 0).carrier) :
    ∃ C : Deck, ∀ x ∈ V, (fun w : ℍ => C • w) =ᶠ[𝓝 x] (F ∘ U) := by
  let W := p ⁻¹' (p '' (HalfPlaneLine.vertical 0).carrier)ᶜ
  have hg : ∀ x ∈ W, ∃ D : Deck, (fun w : ℍ => D • w) =ᶠ[𝓝 x] (F ∘ U) :=
    fun x hx => hF.corrected_germs p s hl hf hs t F ho hdeck x hx
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨C, hC⟩ := hg x (hoff x hx)
  let E := {y | (fun w : ℍ => C • w) =ᶠ[𝓝 y] (F ∘ U)}
  refine ⟨C, ?_⟩
  have hopen : IsOpen E := isOpen_setOfPred_eventually_nhds
  have he : V ⊆ E ∪ (closure E)ᶜ := by
    intro y hy
    by_cases h : y ∈ closure E
    · obtain ⟨D, hD⟩ := hg y (hoff y hy)
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.mp h
        {z | (fun u : ℍ => D • u) =ᶠ[𝓝 z] (F ∘ U)} isOpen_setOfPred_eventually_nhds hD
      have hh := realSL_eqOn_of_germs isPreconnected_univ (fun z : ℍ => D • z)
        (fun _ _ => ⟨D, EventuallyEq.rfl⟩) (mem_univ w) C (EventuallyEq.trans hw' (EventuallyEq.symm hw))
      exact Or.inl (EventuallyEq.trans (Eventually.of_forall fun a => hh (mem_univ a)) hD)
    exact Or.inr h
  exact hc.isPreconnected.subset_left_of_subset_union hopen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) he ⟨x, hx, hC⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
