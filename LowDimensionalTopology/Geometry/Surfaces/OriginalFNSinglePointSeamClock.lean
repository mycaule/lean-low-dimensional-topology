module

public import LowDimensionalTopology.Geometry.Surfaces.HalfPeriodClockRigidity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPhaseComposition
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPositiveClock
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffNativeFootPhase
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamFootComparison

/-! Single-point exact seam clock identities, without any global choice of
words or labels. One orientation sign works for every pair of feet on the
given complete unit clock, and arbitrary integral windings are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Any specified complete unit clock on a cuff lift differs from the
original positive arclength clock by one fixed orientation sign. The sign
is uniform for all lifted points, including arbitrary winding choices. -/
theorem OriginalClosedGeodesic.exists_unit_clock_phase_orientation
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (htrace : range q.curve = M.halfPlaneCover '' range γ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (c₀ c₁ : range q.curve) (a b : ℝ),
        M.halfPlaneCover (γ a) = c₀.val → M.halfPlaneCover (γ b) = c₁.val →
        originalCuffTwistPhase q hq c₀ c₁ =
          Circle.exp (2 * Real.pi / q.length.toReal * ((ε : ℝ) * (b - a))) := by
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  have haxis : range q.curve = M.halfPlaneCover '' L.carrier := by rwa [hL]
  obtain ⟨η, κ, hη, hηrange, hκc, hκm, hproj, hperiod⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L haxis
  have hchoice (t : ℝ) : ∃ s, η s = γ t := by
    have hm : γ t ∈ range η := by
      rw [hηrange, hL]
      exact mem_range_self t
    exact hm
  choose f hfpoint using hchoice
  have hf : Isometry f := Isometry.of_dist_eq (fun s t => by
    rw [← hη.1.dist_eq, hfpoint, hfpoint, hγ.1.dist_eq])
  have hphase (c₀ c₁ : range q.curve) (a b : ℝ)
      (h₀ : M.halfPlaneCover (γ a) = c₀.val) (h₁ : M.halfPlaneCover (γ b) = c₁.val) :
      originalCuffTwistPhase q hq c₀ c₁ =
        Circle.exp (2 * Real.pi / q.length.toReal * (f b - f a)) :=
    originalCuffTwistPhase_of_native_arclength_feet q hq hη hκc hκm hproj hperiod c₀ c₁
      (f a) (f b) (by rw [hfpoint]; exact h₀) (by rw [hfpoint]; exact h₁)
  rcases real_isometry_affine_cases f hf with hplus | hminus
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro c₀ c₁ a b h₀ h₁
    rw [hphase c₀ c₁ a b h₀ h₁, hplus b, hplus a]
    congr 1
    norm_num
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro c₀ c₁ a b h₀ h₁
    rw [hphase c₀ c₁ a b h₀ h₁, hminus b, hminus a]
    congr 1
    norm_num

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

/-- The difference of the two incident-copy labels, with its actual sign. -/
def originalFNSeamSideDifference (s₀ s₁ : Fin 2) : ℤ := (s₁.val : ℤ) - s₀.val

theorem originalFNSeamSideDifference_mem (s₀ s₁ : Fin 2) :
    originalFNSeamSideDifference s₀ s₁ = -1 ∨
      originalFNSeamSideDifference s₀ s₁ = 0 ∨ originalFNSeamSideDifference s₀ s₁ = 1 := by
  fin_cases s₀ <;> fin_cases s₁ <;> norm_num [originalFNSeamSideDifference]

/-- The original selected-foot phase at one point determines the phase for
every ordered pair of incident copies, including two feet on the same side. -/
theorem OriginalFNRealization.selected_phase_eq_of_real_twist
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (τ : ℝ)
    (hτ : Circle.exp (2 * Real.pi / (D.cuff j).length.toReal * τ) = D.phase j)
    (s₀ s₁ : Fin 2) :
    originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s₀)) (D.foot (j, s₁)) =
      Circle.exp (2 * Real.pi / (D.cuff j).length.toReal *
        ((originalFNSeamSideDifference s₀ s₁ : ℝ) * τ)) := by
  fin_cases s₀ <;> fin_cases s₁
  · simpa [originalFNSeamSideDifference] using
      originalCuffTwistPhase_self (D.cuff j) (D.simple j) (D.foot (j, 0))
  · simpa [originalFNSeamSideDifference, OriginalFNRealization.phase] using hτ.symm
  · rw [originalCuffTwistPhase_reverse]
    change (D.phase j)⁻¹ = _
    rw [← hτ, ← Circle.exp_neg]
    congr 1
    norm_num [originalFNSeamSideDifference]
  · simpa [originalFNSeamSideDifference] using
      originalCuffTwistPhase_self (D.cuff j) (D.simple j) (D.foot (j, 1))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- One fixed orientation sign for the complete clock gives exact signed
linear formulas for all actual seam feet. Only the single-point FN phase
equation is used; the same-side coefficient is zero and the cross-side
coefficient is the signed difference of the incident-copy labels. -/
theorem OriginalFNRealization.exists_unit_clock_half_seam_formula
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (τ : ℝ)
    (hτ : Circle.exp (2 * Real.pi / (D.cuff j).length.toReal * τ) = D.phase j)
    (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (htrace : range (D.cuff j).curve = M.halfPlaneCover '' range γ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (c₀ c₁ : range (D.cuff j).curve) (s₀ s₁ : Fin 2) (a b : ℝ),
        M.halfPlaneCover (γ a) = c₀.val → M.halfPlaneCover (γ b) = c₁.val →
        originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s₀)) c₀ ^ 2 = 1 →
        originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s₁)) c₁ ^ 2 = 1 →
        ∃ n : ℤ, b - a = ((ε * originalFNSeamSideDifference s₀ s₁ : ℤ) : ℝ) * τ +
          (n : ℝ) / 2 * (D.cuff j).length.toReal := by
  obtain ⟨ε, hε, hclock⟩ := (D.cuff j).exists_unit_clock_phase_orientation (D.simple j) γ hγ htrace
  refine ⟨ε, hε, ?_⟩
  intro c₀ c₁ s₀ s₁ a b ha hb h₀ h₁
  have hsq := originalCuffTwistPhase_sq_eq_of_endpoint_halfperiods (D.cuff j) (D.simple j)
    (D.foot (j, s₀)) (D.foot (j, s₁)) c₀ c₁ h₀ h₁
  rw [hclock c₀ c₁ a b ha hb, D.selected_phase_eq_of_real_twist j τ hτ s₀ s₁] at hsq
  have he : Circle.exp (2 * Real.pi / (D.cuff j).length.toReal *
      ((ε : ℝ) * (b - a) - (originalFNSeamSideDifference s₀ s₁ : ℝ) * τ)) ^ 2 = 1 := by
    rw [mul_sub, Circle.exp_sub, div_pow, hsq, div_self']
  obtain ⟨n, hn⟩ := exists_int_half_period_of_exp_sq_eq_one _ _ (D.cuff j).length_toReal_pos he
  rcases hε with rfl | rfl
  · refine ⟨n, ?_⟩
    norm_num at hn ⊢
    linarith only [hn]
  · refine ⟨-n, ?_⟩
    push_cast
    norm_num at hn ⊢
    linarith only [hn]

/-- A flexible single-pair form: arbitrary actual shortest-seam half-phases
and arbitrary lifted winding choices give `ετ + (n/2)ℓ`, with ε in {-1,0,1}. -/
theorem OriginalFNRealization.unit_clock_difference_of_seam_half_phases
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (τ : ℝ)
    (hτ : Circle.exp (2 * Real.pi / (D.cuff j).length.toReal * τ) = D.phase j)
    (γ : ℝ → ℍ) (hγ : IsHGeodesicParam γ)
    (htrace : range (D.cuff j).curve = M.halfPlaneCover '' range γ)
    (c₀ c₁ : range (D.cuff j).curve) (s₀ s₁ : Fin 2) (a b : ℝ)
    (ha : M.halfPlaneCover (γ a) = c₀.val) (hb : M.halfPlaneCover (γ b) = c₁.val)
    (h₀ : originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s₀)) c₀ ^ 2 = 1)
    (h₁ : originalCuffTwistPhase (D.cuff j) (D.simple j) (D.foot (j, s₁)) c₁ ^ 2 = 1) :
    ∃ ε n : ℤ, (ε = -1 ∨ ε = 0 ∨ ε = 1) ∧
      b - a = (ε : ℝ) * τ + (n : ℝ) / 2 * (D.cuff j).length.toReal := by
  obtain ⟨ε, hε, h⟩ := D.exists_unit_clock_half_seam_formula j τ hτ γ hγ htrace
  obtain ⟨n, hn⟩ := h c₀ c₁ s₀ s₁ a b ha hb h₀ h₁
  refine ⟨ε * originalFNSeamSideDifference s₀ s₁, n, ?_, hn⟩
  rcases hε with rfl | rfl <;> fin_cases s₀ <;> fin_cases s₁ <;>
    norm_num [originalFNSeamSideDifference]

end LowDimensionalTopology.Geometry.Teichmuller
