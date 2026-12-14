/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPeriodicHolonomy

/-! Derive the exact period holonomy from the actual angular plane lift and
an ordered complete crossing list. No comparison matrices are assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The signed bank speed is unchanged by a true period deck transformation. -/
theorem crossingSpeed_period (γ : ℝ → ℍ) (D B : Deck) (d r : ℝ)
    (hperiod : ∀ u, γ (u + d) = D • γ u) :
    crossingSpeed γ (D * B) (r + d) = crossingSpeed γ B r := by
  simp only [crossingSpeed, show r + d + 1 = (r + 1) + d by ring, hperiod,
    mul_inv_rev, mul_smul, inv_smul_smul]

/-- Every genuine angular deformation has precisely the ordered crossing
word as its period holonomy, up to one genuine real projective conjugation. -/
theorem IsAngularPlaneLift.actual_periodic_holonomy
    {X : Type} [TopologicalSpace X] (p : ℍ → X) (s : ℝ)
    (hl : IsLocalHomeomorph p)
    (hf : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        p z = p w ↔ ∃ k : ℤ, w = hLogDilationSL (k * s) • z)
    (hs : 0 < s) (t : ℝ) (F : ℍ ≃ₜ ℍ) (hF : IsAngularPlaneLift p s hs t F)
    (ho : IsOpen (p ⁻¹' (p '' closedCanonicalSlopeBand s)ᶜ))
    (hdeck : ∀ u v : ℍ, p u = p v →
      ∃ B : Deck, (∀ w : ℍ, p (B • w) = p w) ∧ B • u = v)
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ) (A : ℕ → Deck)
    (hinc : ∀ i < n, x i < x (i + 1))
    (hcov : ∀ i ≤ n, ∀ w : ℍ, p (A i • w) = p w)
    (hcross : ∀ i ≤ n, γ (x i) ∈ range (stripClock (A i)))
    (htrans : ∀ i ≤ n, range γ ≠ range (stripClock (A i)))
    (hoff : ∀ i < n, ∀ r ∈ Ioo (x i) (x (i + 1)),
      p (γ r) ∉ p '' (HalfPlaneLine.vertical 0).carrier)
    (D D' : Deck) (d : ℝ) (hx : x n = x 0 + d)
    (hA : A n = D * A 0) (hperiod : ∀ r, γ (r + d) = D • γ r)
    (hequiv : ∀ z : ℍ, F (D • z) = D' • F z) :
    ∃ C : Deck, realSLMobius D' = realSLMobius C *
      realSLMobius (crossingTwistProduct A (fun i => crossingSpeed γ (A i) (x i)) t n * D) *
      (realSLMobius C)⁻¹ := by
  classical
  let v := fun i => crossingSpeed γ (A i) (x i)
  have hex (i : ℕ) : ∃ C : Deck, i < n →
      (∀ u : ℝ, F (stripClock (A i) u) = C • stripClock (A i) (u - v i * t)) ∧
      (∀ u : ℝ, F (stripClock (A (i + 1)) u) =
        C • stripClock (A (i + 1)) (u + v (i + 1) * t)) := by
    by_cases hi : i < n
    · obtain ⟨C, hC⟩ := hF.adjacent_clocks p s hl hf hs t F ho hdeck hγ (hinc i hi)
        (A i) (A (i + 1)) (hcov i (by omega)) (hcov (i + 1) (by omega))
        (hcross i (by omega)) (hcross (i + 1) (by omega))
        (htrans i (by omega)) (htrans (i + 1) (by omega)) (hoff i hi)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨1, fun h => (hi h).elim⟩
  choose C hC using hex
  have hv : v n = v 0 := by
    dsimp only [v]
    rw [hA, hx]
    exact crossingSpeed_period γ D (A 0) d (x 0) hperiod
  refine ⟨C 0, ?_⟩
  simpa only [map_mul, map_inv] using realSLMobius_periodic_clock_holonomy
    n hn F D D' A C v t hC hA hv hequiv

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
