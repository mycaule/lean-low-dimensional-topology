module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceClock

/-! The full original BV phase of a simple geodesic depends on its
oriented trace: a change of original parametrization preserves every phase
or inverts every phase. In particular the half-period condition is intrinsic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- The same actual point in two equal full geodesic traces. -/
def originalCuffSameTraceFoot (q r : OriginalClosedGeodesic M)
    (htrace : range q.curve = range r.curve) (c : range q.curve) : range r.curve :=
  ⟨c.val, htrace ▸ c.property⟩

/-- The same whole trace and two actual original full clocks determine
one common orientation sign for all pairs of actual feet. All BV lengths
are the original weighted ones, including singular continuous clocks. -/
theorem OriginalClosedGeodesic.phase_eq_or_inv_of_simple_trace_eq
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : range q.curve = range r.curve) :
    (∀ c₀ c₁ : range q.curve, originalCuffTwistPhase q hq c₀ c₁ =
      originalCuffTwistPhase r hr (originalCuffSameTraceFoot q r htrace c₀)
        (originalCuffSameTraceFoot q r htrace c₁)) ∨
    (∀ c₀ c₁ : range q.curve, originalCuffTwistPhase q hq c₀ c₁ =
      (originalCuffTwistPhase r hr (originalCuffSameTraceFoot q r htrace c₀)
        (originalCuffSameTraceFoot q r htrace c₁))⁻¹) := by
  classical
  have hlen := q.length_eq_of_simple_trace_eq r hq hr htrace
  obtain ⟨γ, κ, hγ, hκc, hκm, hqproj, hκp⟩ := q.exists_actual_arclength_coordinate
  have hκsurj := positive_periodic_clock_surjective κ hκc hκm q.length.toReal q.length_toReal_pos hκp
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ hκm hκsurj
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  have hqaxis : range q.curve = M.halfPlaneCover '' L.carrier := by
    rw [hL]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨γ (κ t), mem_range_self _, hqproj t⟩
    · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
      obtain ⟨t, ht⟩ := hκsurj s
      exact ⟨t, by rw [← ht, hqproj]⟩
  obtain ⟨δ, ν, hδ, hδrange, hνc, hνm, hrproj, _hνp⟩ :=
    r.exists_arclength_coordinate_on_covering_line hr L (htrace.symm.trans hqaxis)
  have hchoice (t : ℝ) : ∃ s, γ s = δ t := by
    have hm : δ t ∈ range γ := hL ▸ (hδrange ▸ mem_range_self t)
    exact hm
  choose a ha using hchoice
  have hai : Isometry a := Isometry.of_dist_eq (fun s t => by
    rw [← hγ.1.dist_eq, ha, ha, hδ.1.dist_eq])
  let foot := originalCuffSameTraceFoot q r htrace
  let time : range q.curve → ℝ := fun p => originalCuffPointTime r hr (foot p)
  have hcoordinate (p : range q.curve) :
      ((originalCuffLengthCoordinate q hq p : ℝ) : AddCircle q.length.toReal) =
        ((a (ν (time p)) - κ 0 : ℝ) : AddCircle q.length.toReal) := by
    let u := K.symm (a (ν (time p)))
    have hu : κ u = a (ν (time p)) := K.apply_symm_apply _
    have hpoint : q.curve u = p.val := by
      rw [← hqproj, hu, ha, hrproj]
      exact originalCuffPointTime_spec r hr (foot p)
    have h := originalCuffLengthCoordinate_coe_of_arclength_parameter q hq hγ hκc hκm
      hqproj hκp p u hpoint
    simpa only [hu] using h
  have hphaseq (c₀ c₁ : range q.curve) : originalCuffTwistPhase q hq c₀ c₁ =
      AddCircle.toCircle ((a (ν (time c₁)) - a (ν (time c₀)) : ℝ) : AddCircle q.length.toReal) := by
    unfold originalCuffTwistPhase originalCuffSignedDisplacement
    simp only [AddCircle.coe_sub]
    rw [hcoordinate c₁, hcoordinate c₀]
    congr 1
    rw [← AddCircle.coe_sub]
    congr 1
    ring
  have hphaser (c₀ c₁ : range q.curve) : originalCuffTwistPhase r hr (foot c₀) (foot c₁) =
      AddCircle.toCircle ((ν (time c₁) - ν (time c₀) : ℝ) : AddCircle q.length.toReal) := by
    unfold originalCuffTwistPhase
    rw [originalCuffSignedDisplacement_of_arclength_coordinate r hr hδ hνc hνm hrproj]
    rw [hlen]
  rcases real_isometry_affine_cases a hai with hplus | hminus
  · left
    intro c₀ c₁
    rw [hphaseq, hphaser, hplus (ν (time c₁)), hplus (ν (time c₀))]
    congr 2
    ring
  · right
    intro c₀ c₁
    rw [hphaseq, hphaser, hminus (ν (time c₁)), hminus (ν (time c₀))]
    rw [show (a 0 - ν (time c₁)) - (a 0 - ν (time c₀)) =
      -(ν (time c₁) - ν (time c₀)) by ring, AddCircle.coe_neg, AddCircle.toCircle_neg]

/-- Half-period differences of actual feet do not depend on any choice
of simple original full-period parametrization of the same complete trace. -/
theorem OriginalClosedGeodesic.phase_sq_eq_one_iff_of_simple_trace_eq
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : range q.curve = range r.curve) (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq c₀ c₁ ^ 2 = 1 ↔
      originalCuffTwistPhase r hr (originalCuffSameTraceFoot q r htrace c₀)
        (originalCuffSameTraceFoot q r htrace c₁) ^ 2 = 1 := by
  rcases q.phase_eq_or_inv_of_simple_trace_eq r hq hr htrace with hp | hp
  · rw [hp]
  · rw [hp, inv_pow, inv_eq_one]

end LowDimensionalTopology.Geometry.Surfaces
