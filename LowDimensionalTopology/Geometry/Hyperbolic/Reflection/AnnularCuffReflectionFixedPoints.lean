/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionPhase

/-!
# Exactly two fixed seam feet on every original annular cuff

The genuine original BV phase separates points of a simple cuff. Its actual
reflection therefore has only the two phases `1` and `-1` at fixed points.
These are exactly the two original half-period seam feet already constructed
from the six-foot geometry. The same classification holds on the original
period-one circle, without choosing a new parametrization or a new surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- The normalized original BV phase, with one actual foot fixed as origin,
separates actual points on the same simple cuff, even for singular clocks. -/
theorem originalCuffTwistPhase_injective_right
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (c₀ : range q.curve) : Function.Injective (originalCuffTwistPhase q hq c₀) := by
  intro c₁ c₂ he
  have hd := AddCircle.injective_toCircle q.length_toReal_pos.ne' he
  unfold originalCuffSignedDisplacement at hd
  rw [AddCircle.coe_sub, AddCircle.coe_sub] at hd
  have hc : ((originalCuffLengthCoordinate q hq c₁ : ℝ) : AddCircle q.length.toReal) =
      ((originalCuffLengthCoordinate q hq c₂ : ℝ) : AddCircle q.length.toReal) :=
    sub_left_inj.mp hd
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod⟩ := q.exists_actual_arclength_coordinate
  rw [originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj,
    originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj] at hc
  have hb (c : range q.curve) : κ (originalCuffPointTime q hq c) - κ 0 ∈
      Ico (0 : ℝ) (0 + q.length.toReal) := by
    have hl := hκmono.monotone (originalCuffPointTime q hq c).property.1
    have hu := hκmono (originalCuffPointTime q hq c).property.2
    have hstep := hperiod 0
    simp only [zero_add] at hstep
    constructor <;> linarith
  let : Fact (0 < q.length.toReal) := ⟨q.length_toReal_pos⟩
  have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hb c₁) (hb c₂)).mp hc
  have ht : (originalCuffPointTime q hq c₁ : ℝ) = originalCuffPointTime q hq c₂ :=
    hκmono.injective (sub_left_inj.mp hh)
  apply Subtype.ext
  calc
    c₁.val = q.curve (originalCuffPointTime q hq c₁) :=
      (originalCuffPointTime_spec q hq c₁).symm
    _ = q.curve (originalCuffPointTime q hq c₂) := congrArg q.curve ht
    _ = c₂.val := originalCuffPointTime_spec q hq c₂

/-- An actual phase-inverting cuff reflection with the two specified fixed
half-period feet has exactly those two fixed points on the original cuff. -/
theorem originalCuffReflection_fixed_iff_two_half_period_feet
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJcuff : J '' range q.curve = range q.curve)
    (hphase : ∀ a b : range q.curve,
      originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff a)
        (originalCuffReflectionFoot q J hJcuff b) =
          (originalCuffTwistPhase q hq a b)⁻¹)
    (c₀ c₁ : range q.curve) (hfix₀ : J c₀.val = c₀.val) (hfix₁ : J c₁.val = c₁.val)
    (hhalf : originalCuffTwistPhase q hq c₀ c₁ = -1) (c : range q.curve) :
    J c.val = c.val ↔ c = c₀ ∨ c = c₁ := by
  constructor
  · intro hfix
    have he₀ : originalCuffReflectionFoot q J hJcuff c₀ = c₀ := Subtype.ext hfix₀
    have he : originalCuffReflectionFoot q J hJcuff c = c := Subtype.ext hfix
    have hi := hphase c₀ c
    rw [he₀, he] at hi
    have hs : (originalCuffTwistPhase q hq c₀ c : ℂ) ^ 2 = 1 := by
      have hm := congrArg (fun z : Circle => (z * originalCuffTwistPhase q hq c₀ c : Circle)) hi
      rw [inv_mul_cancel] at hm
      have hc := congrArg (fun z : Circle => (z : ℂ)) hm
      simpa only [Circle.coe_mul, Circle.coe_one, pow_two] using hc
    rcases sq_eq_one_iff.mp hs with hone | hneg
    · left
      apply originalCuffTwistPhase_injective_right q hq c₀
      rw [originalCuffTwistPhase_self]
      exact Subtype.ext hone
    · right
      apply originalCuffTwistPhase_injective_right q hq c₀
      rw [hhalf]
      exact Subtype.ext hneg
  · rintro (rfl | rfl)
    · exact hfix₀
    · exact hfix₁

/-- The exact two fixed cuff points are exact two fixed points on the
original period-one circle, using the actual original parametrization. -/
theorem originalCuffPeriodCircle_exact_two_fixed_points
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (c₀ c₁ : range q.curve) (hne : c₀ ≠ c₁)
    (hfixed : ∀ c : range q.curve, J c.val = c.val ↔ c = c₀ ∨ c = c₁) :
    ∃ a b : AddCircle (1 : ℝ), a ≠ b ∧
      q.periodic.lift a = c₀.val ∧ q.periodic.lift b = c₁.val ∧
      ∀ u : AddCircle (1 : ℝ), J (q.periodic.lift u) = q.periodic.lift u ↔ u = a ∨ u = b := by
  let a : AddCircle (1 : ℝ) := ((originalCuffPointTime q hq c₀ : ℝ) : AddCircle (1 : ℝ))
  let b : AddCircle (1 : ℝ) := ((originalCuffPointTime q hq c₁ : ℝ) : AddCircle (1 : ℝ))
  have ha : q.periodic.lift a = c₀.val :=
    (q.periodic.lift_coe _).trans (originalCuffPointTime_spec q hq c₀)
  have hb : q.periodic.lift b = c₁.val :=
    (q.periodic.lift_coe _).trans (originalCuffPointTime_spec q hq c₁)
  have hmem (u : AddCircle (1 : ℝ)) : q.periodic.lift u ∈ range q.curve := by
    induction u using QuotientAddGroup.induction_on with
    | _ t => rw [q.periodic.lift_coe]; exact mem_range_self t
  refine ⟨a, b, ?_, ha, hb, ?_⟩
  · intro he
    apply hne
    apply Subtype.ext
    exact ha.symm.trans ((congrArg q.periodic.lift he).trans hb)
  · intro u
    let c : range q.curve := ⟨q.periodic.lift u, hmem u⟩
    constructor
    · intro hu
      rcases (hfixed c).mp hu with hc | hc
      · left
        apply hq
        exact (congrArg Subtype.val hc).trans ha.symm
      · right
        apply hq
        exact (congrArg Subtype.val hc).trans hb.symm
    · rintro (rfl | rfl)
      · rw [ha]
        exact (hfixed c₀).mpr (Or.inl rfl)
      · rw [hb]
        exact (hfixed c₁).mpr (Or.inr rfl)

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr

/-- The original annular reflection has exactly two fixed points on each
of all three actual cuffs and on its actual original period circle. They
are the half-period seam feet produced by the same original geometry. -/
theorem annularPair_original_cuff_exact_fixed_points :
    ∃ q : Fin 3 → OriginalClosedGeodesic M,
      ∃ hq : ∀ i, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain),
      (∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier (threeBoundaryOpenCore D
          (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)),
          connectedComponentIn (frontier (threeBoundaryOpenCore D
            (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin))) z = T} ∧
      ∃ c₀ c₁ : (i : Fin 3) → range (q i).curve,
        ∀ i, c₀ i ≠ c₁ i ∧
          originalCuffSignedDisplacement (q i) (hq i) (c₀ i) (c₁ i) =
            (((q i).length.toReal / 2 : ℝ) : AddCircle (q i).length.toReal) ∧
          originalCuffTwistPhase (q i) (hq i) (c₀ i) (c₁ i) = -1 ∧
          (∀ c : range (q i).curve, J c.val = c.val ↔ c = c₀ i ∨ c = c₁ i) ∧
          ∃ a b : AddCircle (1 : ℝ), a ≠ b ∧
            (q i).periodic.lift a = (c₀ i).val ∧ (q i).periodic.lift b = (c₁ i).val ∧
            ∀ u : AddCircle (1 : ℝ),
              J ((q i).periodic.lift u) = (q i).periodic.lift u ↔ u = a ∨ u = b := by
  obtain ⟨q, hq, hcov, hinj, hall, c₀, c₁, hfeet, _hclock, hphase⟩ :=
    annularPair_original_cuff_reflection_phases E r x hE hr hin hout
  refine ⟨q, hq, hcov, hinj, hall, c₀, c₁, ?_⟩
  intro i
  obtain ⟨hfix₀, hfix₁, hne, hd, hhalf⟩ := hfeet i
  obtain ⟨hJcuff, hi⟩ := hphase i
  have hf := originalCuffReflection_fixed_iff_two_half_period_feet
    (q i) (hq i) J hJcuff hi (c₀ i) (c₁ i) hfix₀ hfix₁ hhalf
  exact ⟨hne, hd, hhalf, hf,
    originalCuffPeriodCircle_exact_two_fixed_points (q i) (hq i) J (c₀ i) (c₁ i) hne hf⟩

end LowDimensionalTopology.Geometry.Hyperbolic
