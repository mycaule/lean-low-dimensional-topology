/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCrossingSpeed
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicLiftFiniteCrossings
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftDisjointness

/-! Choose all cuff lifts along one genuine axis period. The last lift is
the deck translate of the first, with exactly the same signed speed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)


variable {X : Type} [TopologicalSpace X] {p : ℍ → X} {Γ : Subgroup Deck}

omit [TopologicalSpace X] in
theorem stripClock_projected_trace (B : Deck) (hB : ∀ w : ℍ, p (B • w) = p w) :
    p '' range (stripClock B) = p '' (HalfPlaneLine.vertical 0).carrier := by
  ext x
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨imaginaryAxisParam u, rfl, (hB _).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨B • z, (stripClock_iff _ _).mpr ?_, hB z⟩
    rwa [inv_smul_smul]

theorem choose_periodic_strip_clocks [ChartedSpace ℂ X]
    (hp : LiZhongQC.IsUniformization Γ p)
    (D B : Deck) (hD : D ∈ Γ) (hB : B ∈ Γ) (γ : ℝ → ℍ) (d : ℝ) (hd : 0 < d)
    (hperiod : ∀ r, γ (r + d) = D • γ r)
    (hbase : γ 0 ∈ range (stripClock B)) :
    ∃ A : ℝ → Deck, A 0 = B ∧ A d = D * B ∧
      (∀ r, A r ∈ Γ) ∧
      (∀ r, p (γ r) ∈ p '' (HalfPlaneLine.vertical 0).carrier → γ r ∈ range (stripClock (A r))) ∧
      crossingSpeed γ (A 0) 0 = crossingSpeed γ (A d) d := by
  classical
  have ex (r : ℝ) : ∃ C : Deck, C ∈ Γ ∧
      (p (γ r) ∈ p '' (HalfPlaneLine.vertical 0).carrier → γ r ∈ range (stripClock C)) := by
    by_cases h : p (γ r) ∈ p '' (HalfPlaneLine.vertical 0).carrier
    · obtain ⟨w, hw, he⟩ := h
      obtain ⟨C, hC, hc⟩ := (hp.2.2.2 w (γ r)).mp he
      refine ⟨C, hC, fun _ => (stripClock_iff _ _).mpr ?_⟩
      rwa [← hc, inv_smul_smul]
    exact ⟨B, hB, fun h' => (h h').elim⟩
  choose C hC hC' using ex
  let A := fun r => if r = 0 then B else if r = d then D * B else C r
  have ha : A 0 = B := by simp [A]
  have hb : A d = D * B := by simp [A, hd.ne']
  refine ⟨A, ha, hb, ?_, ?_, ?_⟩
  · intro r
    dsimp only [A]
    split
    · exact hB
    split
    · exact Γ.mul_mem hD hB
    exact hC r
  · intro r hr
    by_cases hr₀ : r = 0
    · rwa [hr₀, ha]
    by_cases hrd : r = d
    · rw [hrd, hb, ← zero_add d, hperiod]
      obtain ⟨u, hu⟩ := hbase
      exact ⟨u, (mul_smul D B (imaginaryAxisParam u)).trans (congrArg (D • ·) hu)⟩
    simpa only [A, ite_eq_right hr₀, ite_eq_right hrd] using hC' r hr
  · rw [ha, hb, crossingSpeed, crossingSpeed, zero_add, add_comm d, hperiod,
      mul_inv_rev, mul_smul, inv_smul_smul]

/-- Distinct crossing parameters cannot select the same lift. The
completeness of both lines here excludes accidental coincidences. -/
theorem transverse_stripClocks_ne {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (B D : Deck) (hne : range γ ≠ range (stripClock B))
    {x y : ℝ} (hx : γ x ∈ range (stripClock B)) (hy : γ y ∈ range (stripClock D))
    (hxy : x ≠ y) : range (stripClock B) ≠ range (stripClock D) := by
  intro h
  exact hne (isHLine_eq_of_two_points hγ.2 (stripClock_isHGeodesicParam B).2
    (hγ.1.injective.ne hxy) (mem_range_self _) (mem_range_self _) hx (h.symm ▸ hy))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
