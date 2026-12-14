/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffArclength

/-!
# Reversing an actual original cuff parametrization inverts its BV phase

The two inputs are actual original closed geodesics and their pointwise
parameter reversal is explicit. The same two points remain the same ordered
feet. The full original BV length and the phase law follow from actual
covering arclength coordinates, including a foot at the period origin.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

variable {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
variable {B : HyperbolicSurfaceModel R}

/-- The same actual point on the pointwise reversed original cuff. -/
def originalCuffReversalFoot (q r : OriginalClosedGeodesic B)
    (hrev : ∀ t : ℝ, r.curve t = q.curve (-t)) (c : range q.curve) : range r.curve :=
  ⟨c.val, by
    obtain ⟨t, ht⟩ := c.property
    exact ⟨-t, by rw [hrev, neg_neg]; exact ht⟩⟩

/-- Actual parameter reversal preserves the full original BV length and
inverts the phase of the same ordered pair of actual feet. -/
theorem originalCuffTwistPhase_of_parametric_reversal
    (q r : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hrev : ∀ t : ℝ, r.curve t = q.curve (-t)) :
    r.length = q.length ∧ ∀ c₀ c₁ : range q.curve,
      originalCuffTwistPhase r hr (originalCuffReversalFoot q r hrev c₀)
        (originalCuffReversalFoot q r hrev c₁) =
          (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod⟩ :=
    q.exists_actual_arclength_coordinate
  let δ : ℝ → ℍ := fun t => γ (-t)
  let ν : ℝ → ℝ := fun t => -κ (-t)
  have hrange : range δ = range γ := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by change γ (- -t) = γ t; rw [neg_neg]⟩
  have hδ : IsHGeodesicParam δ :=
    ⟨hγ.1.comp (show Isometry (fun t : ℝ => -t) from isometry_neg),
      hrange.symm ▸ hγ.2⟩
  have hνcont : Continuous ν := (hκcont.comp continuous_neg).neg
  have hνmono : StrictMono ν := by
    intro s t hst
    exact neg_lt_neg (hκmono (neg_lt_neg hst))
  have hprojr (t : ℝ) : B.halfPlaneCover (δ (ν t)) = r.curve t := by
    dsimp only [δ, ν]
    rw [neg_neg, hproj, hrev]
  have hperiod_sub (t : ℝ) : κ (t - 1) = κ t - q.length.toReal := by
    have hh := hperiod (t - 1)
    rw [sub_add_cancel] at hh
    linarith
  have hlength : r.length = q.length := by
    have hh := originalCuffPrefixPiece_length_of_arclength_coordinate
      r hδ hνcont hνmono hprojr 1
    rw [originalCuffPrefixPiece_one_length] at hh
    have hvalue : ν 1 - ν 0 = q.length.toReal := by
      dsimp only [ν]
      rw [neg_zero]
      have hp := hperiod_sub 0
      simp only [zero_sub] at hp
      linarith
    rw [Set.Icc.coe_one, hvalue] at hh
    have hfinite : q.length ≠ ∞ := by
      rw [← originalCuffPrefixPiece_one_length q]
      exact originalCuffPrefixPiece_length_ne_top q 1
    exact hh.trans (ENNReal.ofReal_toReal hfinite)
  have hcoordinate (c : range q.curve) :
      ((originalCuffLengthCoordinate r hr (originalCuffReversalFoot q r hrev c) : ℝ) :
        AddCircle q.length.toReal) =
      -((originalCuffLengthCoordinate q hq c : ℝ) : AddCircle q.length.toReal) := by
    let u := originalCuffPointTime q hq c
    let d := originalCuffReversalFoot q r hrev c
    have hpoint : q.curve u = c.val := originalCuffPointTime_spec q hq c
    have hqcoord := originalCuffLengthCoordinate_of_arclength_coordinate
      q hq hγ hκcont hκmono hproj c
    have hrcoord := originalCuffLengthCoordinate_of_arclength_coordinate
      r hr hδ hνcont hνmono hprojr d
    by_cases hu : (u : ℝ) = 0
    · let v : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
      have hv : r.curve v = d.val := by
        change r.curve 0 = c.val
        rw [hrev, neg_zero]
        simpa only [hu] using hpoint
      have htime : originalCuffPointTime r hr d = v :=
        ((originalCuffPointTime_existsUnique r hr d).choose_spec.2 v hv).symm
      rw [hrcoord, hqcoord, htime]
      change ((ν 0 - ν 0 : ℝ) : AddCircle q.length.toReal) =
        -((κ u - κ 0 : ℝ) : AddCircle q.length.toReal)
      simp only [hu, sub_self, AddCircle.coe_zero, neg_zero]
    · have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hu)
      let v : Ico (0 : ℝ) 1 := ⟨1 - (u : ℝ), by
        constructor
        · linarith [u.property.2]
        · linarith⟩
      have hv : r.curve v = d.val := by
        change r.curve (1 - (u : ℝ)) = c.val
        rw [hrev, show -(1 - (u : ℝ)) = (u : ℝ) - 1 by ring, q.periodic.sub_eq]
        exact hpoint
      have htime : originalCuffPointTime r hr d = v :=
        ((originalCuffPointTime_existsUnique r hr d).choose_spec.2 v hv).symm
      have hvalue : ν v - ν 0 = q.length.toReal - (κ u - κ 0) := by
        change -κ (-(1 - (u : ℝ))) - -κ (-0) = q.length.toReal - (κ u - κ 0)
        rw [neg_zero, show -(1 - (u : ℝ)) = (u : ℝ) - 1 by ring, hperiod_sub]
        ring
      rw [hrcoord, hqcoord, htime, hvalue]
      simp only [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, u]
  refine ⟨hlength, ?_⟩
  intro c₀ c₁
  unfold originalCuffTwistPhase originalCuffSignedDisplacement
  rw [hlength]
  simp only [AddCircle.coe_sub]
  rw [hcoordinate c₁, hcoordinate c₀]
  rw [show
    -((originalCuffLengthCoordinate q hq c₁ : ℝ) : AddCircle q.length.toReal) -
        -((originalCuffLengthCoordinate q hq c₀ : ℝ) : AddCircle q.length.toReal) =
      -(((originalCuffLengthCoordinate q hq c₁ : ℝ) : AddCircle q.length.toReal) -
        ((originalCuffLengthCoordinate q hq c₀ : ℝ) : AddCircle q.length.toReal)) by abel]
  exact AddCircle.toCircle_neg _

end LowDimensionalTopology.Geometry.Surfaces
