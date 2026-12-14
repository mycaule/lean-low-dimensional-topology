/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularStripClock

/-! Extend the common comparison along the cut trace to the complete
clock of each incident cuff, with the actual signed half-time displacement. -/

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

/-- The bank on the right of the positively oriented axis has positive
half-speed, and the opposite bank has negative half-speed. -/
def stripSpeed (c : Fin 2) : ℝ := if c = 0 then -(1/2) else 1/2

theorem stripSpeed_ne_zero (c : Fin 2) : stripSpeed c ≠ 0 := by
  unfold stripSpeed
  split <;> norm_num

theorem corrected_axis_clock (θ : Width) (c : Fin 2) (u : ℝ) :
    bookAngularHalfCollarCorrection θ t 0 c (imaginaryAxisParam (u - stripSpeed c * t)) =
      imaginaryAxisParam u := by
  unfold bookAngularHalfCollarCorrection stripSpeed
  split
  · rw [leftAngularHalfCollarCorrection_axis_clock]
    congr 1
    ring
  · rw [rightAngularHalfCollarCorrection_axis_clock]
    congr 1
    ring

include hl hf hF in
/-- A single germ inside a half-strip determines the continued isometry
at every point of the full adjacent line. -/
theorem IsAngularPlaneLift.clock_of_germ
    (B C : Deck) (hB : ∀ w : ℍ, p (B • w) = p w)
    (x : ℍ) (hx : B⁻¹ • x ∈ S) (hn : (B⁻¹ • x).re ≠ 0)
    (hC : (fun w : ℍ => C • w) =ᶠ[𝓝 x] (F ∘ U)) (u : ℝ) :
    F (stripClock B u) =
      C • stripClock B (u - stripSpeed (stripSide (B⁻¹ • x)) * t) := by
  let c := stripSide (B⁻¹ • x)
  obtain ⟨D, hD⟩ := hF.strip B hB
  let A := D * (angularBookChartTransition t 0 c * B⁻¹)
  have hA : (fun w : ℍ => A • w) =ᶠ[𝓝 x] (F ∘ U) :=
    unfoldedAngularCorrection_strip_germ p s hl hf hs t F B D hB hD x hx hn
  have he := realSL_eqOn_of_germs isPreconnected_univ (fun w : ℍ => A • w)
    (fun _ _ => ⟨A, EventuallyEq.rfl⟩) (mem_univ x) C (hC.trans hA.symm)
  let z := imaginaryAxisParam (u - stripSpeed c * t)
  have hz : z ∈ S := imaginaryAxisParam_mem_strip s _
  have hz' : angularBookChartTransition t 0 c • z ∈ S := (angular_transition_strip s t c z).mpr hz
  have he' : C • (B • z) = D • (angularBookChartTransition t 0 c • z) := by
    have he₀ : C • (B • z) = A • (B • z) := he (mem_univ (B • z))
    unfold A at he₀
    rwa [mul_smul, mul_smul, inv_smul_smul] at he₀
  change F (B • imaginaryAxisParam u) = C • (B • z)
  rw [he', hD _ hz', ← bookAngularHalfCorrection_eq_raw_parameter]
  exact congrArg (fun w => F (B • w)) (corrected_axis_clock t (canonicalBandWidth s hs) c u).symm

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
