module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffFreeHomotopyClock
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints

/-! The actual full BV phase law determines the same original cuff's
free homotopy direction. No covering lift or orientation certificate for
the given homeomorphism is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- Phase preservation or inversion forces a continuous degree `+1` or
`-1` clock for the same actual image of every original point. The chosen
sign is retained throughout; an arbitrary offset at the original zero
parameter is allowed. -/
theorem OriginalClosedGeodesic.exists_clock_of_phase_law
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJ : J '' range q.curve = range q.curve) (reverse : Bool)
    (hphase : ∀ a b : range q.curve,
      originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJ a)
        (originalCuffReflectionFoot q J hJ b) =
      if reverse then (originalCuffTwistPhase q hq a b)⁻¹
      else originalCuffTwistPhase q hq a b) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧
      (∀ t, τ (t + 1) = if reverse then τ t - 1 else τ t + 1) ∧
      ∀ t, J (q.curve t) = q.curve (τ t) := by
  obtain ⟨γ, κ, hγ, hκc, hκm, hproj, hκp⟩ := q.exists_actual_arclength_coordinate
  have hsurj := positive_periodic_clock_surjective κ hκc hκm
    q.length.toReal q.length_toReal_pos hκp
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ hκm hsurj
  let foot (t : ℝ) : range q.curve := ⟨q.curve t, mem_range_self t⟩
  let anchor := originalCuffReflectionFoot q J hJ (foot 0)
  let s : ℝ := originalCuffPointTime q hq anchor
  have hs : q.curve s = anchor.val := originalCuffPointTime_spec q hq anchor
  let τ : ℝ → ℝ := fun t => K.symm
    (if reverse then κ s - (κ t - κ 0) else κ s + (κ t - κ 0))
  have hτc : Continuous τ := by
    cases reverse
    · exact K.symm.continuous.comp (by
        simp only [Bool.false_eq_true, ite_false]
        fun_prop)
    · exact K.symm.continuous.comp (by
        simp only [ite_true]
        fun_prop)
  have hcoord (t : ℝ) : κ (τ t) =
      if reverse then κ s - (κ t - κ 0) else κ s + (κ t - κ 0) :=
    K.apply_symm_apply _
  have hdegree (t : ℝ) : τ (t + 1) = if reverse then τ t - 1 else τ t + 1 := by
    apply hκm.injective
    cases reverse
    · change κ (τ (t + 1)) = κ (τ t + 1)
      rw [hcoord, hκp, hκp, hcoord]
      simp only [Bool.false_eq_true, ite_false]
      ring
    · change κ (τ (t + 1)) = κ (τ t - 1)
      have hm := hκp (τ t - 1)
      rw [sub_add_cancel] at hm
      rw [hcoord, hκp]
      simp only [ite_true]
      have hc := hcoord t
      simp only [ite_true] at hc
      linarith
  have hvalue (a b : range q.curve) (u v : ℝ)
      (hu : q.curve u = a.val) (hv : q.curve v = b.val) :
      originalCuffTwistPhase q hq a b =
        AddCircle.toCircle ((κ v - κ u : ℝ) : AddCircle q.length.toReal) := by
    unfold originalCuffTwistPhase originalCuffSignedDisplacement
    simp only [AddCircle.coe_sub]
    rw [originalCuffLengthCoordinate_coe_of_arclength_parameter q hq
      hγ hκc hκm hproj hκp b v hv,
      originalCuffLengthCoordinate_coe_of_arclength_parameter q hq
      hγ hκc hκm hproj hκp a u hu]
    congr 1
    rw [← AddCircle.coe_sub]
    congr 1
    ring
  refine ⟨τ, hτc, hdegree, ?_⟩
  intro t
  have htarget : originalCuffTwistPhase q hq anchor (foot (τ t)) =
      if reverse then (originalCuffTwistPhase q hq (foot 0) (foot t))⁻¹
      else originalCuffTwistPhase q hq (foot 0) (foot t) := by
    rw [hvalue anchor (foot (τ t)) s (τ t) hs rfl,
      hvalue (foot 0) (foot t) 0 t rfl rfl, hcoord]
    cases reverse
    · simp only [Bool.false_eq_true, ite_false]
      congr 2
      ring
    · simp only [ite_true]
      rw [show κ s - (κ t - κ 0) - κ s = -(κ t - κ 0) by ring,
        AddCircle.coe_neg, AddCircle.toCircle_neg]
  have hfeet : originalCuffReflectionFoot q J hJ (foot t) = foot (τ t) :=
    originalCuffTwistPhase_injective_right q hq anchor
      ((hphase (foot 0) (foot t)).trans htarget.symm)
  exact congrArg Subtype.val hfeet

/-- The complete original phase-preserving law gives a genuine free
homotopy of the mapped original loop to that same original oriented loop. -/
theorem OriginalClosedGeodesic.mappedLoop_free_of_phase_preserving
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJ : J '' range q.curve = range q.curve)
    (hphase : ∀ a b : range q.curve,
      originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJ a)
        (originalCuffReflectionFoot q J hJ b) = originalCuffTwistPhase q hq a b) :
    LiZhongQC.FreelyHomotopic ⟨J q.toLoop.1, q.toLoop.2.map J.continuous⟩ q.toLoop := by
  obtain ⟨τ, hτ, hp, ht⟩ := q.exists_clock_of_phase_law hq J hJ false hphase
  exact q.mappedLoop_freelyHomotopic_of_positive_clock J τ hτ hp ht

/-- The complete original phase-inverting law gives a genuine free
homotopy to the reverse of the same original loop, with no new clock
or replacement geodesic in the statement. -/
theorem OriginalClosedGeodesic.mappedLoop_free_of_phase_inverting
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJ : J '' range q.curve = range q.curve)
    (hphase : ∀ a b : range q.curve,
      originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJ a)
        (originalCuffReflectionFoot q J hJ b) = (originalCuffTwistPhase q hq a b)⁻¹) :
    LiZhongQC.FreelyHomotopic ⟨J q.toLoop.1, q.toLoop.2.map J.continuous⟩
      ⟨q.toLoop.1, q.toLoop.2.symm⟩ := by
  obtain ⟨τ, hτ, hp, ht⟩ := q.exists_clock_of_phase_law hq J hJ true hphase
  exact q.mappedLoop_freelyHomotopic_of_negative_clock J τ hτ hp ht

end LowDimensionalTopology.Geometry.Surfaces
