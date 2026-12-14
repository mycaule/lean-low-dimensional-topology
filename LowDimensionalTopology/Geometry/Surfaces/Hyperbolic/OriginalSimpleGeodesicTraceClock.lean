module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPositiveClock

/-! Two actual simple full-period geodesics with the same entire original
trace differ by a genuine continuous degree +1 or -1 clock. Their clocks may
be singular; no differentiability or arclength parametrization is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A continuous increasing clock with positive full-period increment is
onto the whole real axis, by Mathlib's actual degree-one circle lift theorem. -/
theorem positive_periodic_clock_surjective
    (κ : ℝ → ℝ) (hκ : Continuous κ) (hm : StrictMono κ)
    (L : ℝ) (hL : 0 < L) (hp : ∀ t, κ (t + 1) = κ t + L) :
    Function.Surjective κ := by
  let F : CircleDeg1Lift :=
    { toOrderHom := ⟨fun t => κ t / L, fun _ _ h => div_le_div_of_nonneg_right (hm.monotone h) hL.le⟩
      map_add_one' := fun t => by
        change κ (t + 1) / L = κ t / L + 1
        rw [hp, add_div, div_self hL.ne'] }
  intro y
  obtain ⟨t, ht⟩ := F.continuous_iff_surjective.mp (hκ.div_const L) (y / L)
  exact ⟨t, (div_left_inj₀ hL.ne').mp ht⟩

/-- The actual original parametrizations agree through a continuous
strictly monotone or strictly antitone full-period clock, with precisely
integer degree +1 or -1. Both complete original traces and clocks are retained. -/
theorem OriginalClosedGeodesic.exists_clock_of_simple_trace_eq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : range q.curve = range r.curve) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ t, r.curve t = q.curve (τ t)) ∧
      ((StrictMono τ ∧ ∀ t, τ (t + 1) = τ t + 1) ∨
       (StrictAnti τ ∧ ∀ t, τ (t + 1) = τ t - 1)) := by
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
  obtain ⟨δ, ν, hδ, hδrange, hνc, hνm, hrproj, hνp⟩ :=
    r.exists_arclength_coordinate_on_covering_line hr L (htrace.symm.trans hqaxis)
  have hchoice (t : ℝ) : ∃ s, γ s = δ t := by
    have hm : δ t ∈ range γ := hL ▸ (hδrange ▸ mem_range_self t)
    exact hm
  choose a ha using hchoice
  have hai : Isometry a := Isometry.of_dist_eq (fun s t => by
    rw [← hγ.1.dist_eq, ha, ha, hδ.1.dist_eq])
  have hpminus (t : ℝ) : κ (t - 1) = κ t - q.length.toReal := by
    have h := hκp (t - 1)
    rw [sub_add_cancel] at h
    linarith
  rcases real_isometry_affine_cases a hai with hplus | hminus
  · let τ : ℝ → ℝ := fun t => K.symm (a 0 + ν t)
    have hτ (t : ℝ) : κ (τ t) = a 0 + ν t := K.apply_symm_apply _
    refine ⟨τ, K.symm.continuous.comp (continuous_const.add hνc), ?_, Or.inl ⟨?_, ?_⟩⟩
    · intro t
      rw [← hrproj, ← hqproj, hτ, ← hplus, ha]
    · intro s t hst
      apply K.symm.strictMono
      linarith [hνm hst]
    · intro t
      apply hκm.injective
      rw [hτ, hκp, hτ, hνp, ← hlen]
      ring
  · let τ : ℝ → ℝ := fun t => K.symm (a 0 - ν t)
    have hτ (t : ℝ) : κ (τ t) = a 0 - ν t := K.apply_symm_apply _
    refine ⟨τ, K.symm.continuous.comp (continuous_const.sub hνc), ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro t
      rw [← hrproj, ← hqproj, hτ, ← hminus, ha]
    · intro s t hst
      exact K.symm.strictMono (sub_lt_sub_left (hνm hst) _)
    · intro t
      apply hκm.injective
      rw [hτ, hpminus, hτ, hνp, ← hlen]
      ring

end LowDimensionalTopology.Geometry.Surfaces
