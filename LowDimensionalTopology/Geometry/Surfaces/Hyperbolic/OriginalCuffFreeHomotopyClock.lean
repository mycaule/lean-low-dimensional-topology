/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPositiveClock
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceClock

/-! Genuine free homotopies from the complete original clock. The same-trace
consumer keeps both possible orientations and the full given parametrization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

theorem OriginalClosedGeodesic.exists_translation_clock
    (q : OriginalClosedGeodesic M) {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (ι : ℍ ≃ᵢ ℍ) (c : ℝ) (hline : ∀ s, ι (γ s) = γ (c + s)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧
      (∀ t, τ (t + 1) = τ t + 1) ∧
      (∀ t, κ (τ t) = c + κ t) ∧
      ∀ t, ι (γ (κ t)) = γ (κ (τ t)) := by
  let L := q.length.toReal
  have hL : 0 < L := q.length_toReal_pos
  let F : CircleDeg1Lift :=
    { toOrderHom := ⟨fun t => κ t / L, fun _ _ h =>
        div_le_div_of_nonneg_right (hκmono.monotone h) hL.le⟩
      map_add_one' := fun t => by
        change κ (t + 1) / L = κ t / L + 1
        rw [hperiod, add_div, div_self hL.ne'] }
  have hsurj : Function.Surjective κ := by
    intro y
    obtain ⟨t, ht⟩ := F.continuous_iff_surjective.mp (hκcont.div_const L) (y / L)
    exact ⟨t, (div_left_inj₀ hL.ne').mp ht⟩
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ hκmono hsurj
  let τ : ℝ → ℝ := fun t => K.symm (c + κ t)
  have hcoord (t : ℝ) : κ (τ t) = c + κ t := K.apply_symm_apply _
  refine ⟨τ, K.symm.continuous.comp (continuous_const.add hκcont), ?_, ?_, hcoord, ?_⟩
  · intro s t hst
    exact K.symm.strictMono (by linarith [hκmono hst])
  · intro t
    apply hκmono.injective
    rw [hcoord, hperiod, hperiod, hcoord]
    ring
  · intro t
    rw [hline, hcoord]

theorem OriginalClosedGeodesic.loop_freelyHomotopic_of_positive_reparam
    (q : OriginalClosedGeodesic M) (α : LiZhongQC.Loop X) (τ : ℝ → ℝ)
    (hτ : Continuous τ) (hperiod : ∀ t, τ (t + 1) = τ t + 1)
    (hpoint : ∀ t : I, α.2 t = q.curve (τ t)) :
    LiZhongQC.FreelyHomotopic
      α q.toLoop := by
  let H : C(I × I, X) :=
    ⟨fun x => q.curve ((1 - (x.1 : ℝ)) * τ (x.2 : ℝ) + (x.1 : ℝ) * (x.2 : ℝ)), by
      apply q.continuous.comp
      fun_prop⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t
    change q.curve ((1 - (0 : ℝ)) * τ (t : ℝ) + (0 : ℝ) * (t : ℝ)) = α.2 t
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using (hpoint t).symm
  · intro t
    change q.curve ((1 - (1 : ℝ)) * τ (t : ℝ) + (1 : ℝ) * (t : ℝ)) = q.curve t
    simp only [sub_self, zero_mul, one_mul, zero_add]
  · intro s
    change q.curve ((1 - (s : ℝ)) * τ 0 + (s : ℝ) * 0) =
      q.curve ((1 - (s : ℝ)) * τ 1 + (s : ℝ) * 1)
    have ht := hperiod 0
    rw [zero_add] at ht
    rw [ht]
    have he : (1 - (s : ℝ)) * (τ 0 + 1) + (s : ℝ) * 1 =
        ((1 - (s : ℝ)) * τ 0 + (s : ℝ) * 0) + 1 := by ring
    rw [he]
    exact (q.periodic _).symm

theorem OriginalClosedGeodesic.loop_freelyHomotopic_of_negative_reparam
    (q : OriginalClosedGeodesic M) (α : LiZhongQC.Loop X) (τ : ℝ → ℝ)
    (hτ : Continuous τ) (hperiod : ∀ t, τ (t + 1) = τ t - 1)
    (hpoint : ∀ t : I, α.2 t = q.curve (τ t)) :
    LiZhongQC.FreelyHomotopic
      α ⟨q.toLoop.1, q.toLoop.2.symm⟩ := by
  let H : C(I × I, X) :=
    ⟨fun x => q.curve ((1 - (x.1 : ℝ)) * τ (x.2 : ℝ) + (x.1 : ℝ) * (1 - (x.2 : ℝ))), by
      apply q.continuous.comp
      fun_prop⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t
    change q.curve ((1 - (0 : ℝ)) * τ (t : ℝ) + (0 : ℝ) * (1 - (t : ℝ))) = α.2 t
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using (hpoint t).symm
  · intro t
    change q.curve ((1 - (1 : ℝ)) * τ (t : ℝ) + (1 : ℝ) * (1 - (t : ℝ))) = q.curve (1 - (t : ℝ))
    simp only [sub_self, zero_mul, one_mul, zero_add]
  · intro s
    change q.curve ((1 - (s : ℝ)) * τ 0 + (s : ℝ) * (1 - 0)) =
      q.curve ((1 - (s : ℝ)) * τ 1 + (s : ℝ) * (1 - 1))
    have ht := hperiod 0
    rw [zero_add] at ht
    rw [ht]
    have he : (1 - (s : ℝ)) * τ 0 + (s : ℝ) * (1 - 0) =
        ((1 - (s : ℝ)) * (τ 0 - 1) + (s : ℝ) * (1 - 1)) + 1 := by ring
    rw [he]
    exact q.periodic _
theorem OriginalClosedGeodesic.mappedLoop_freelyHomotopic_of_positive_clock
    (q : OriginalClosedGeodesic M) (J : X ≃ₜ X) (τ : ℝ → ℝ)
    (hτ : Continuous τ) (hperiod : ∀ t, τ (t + 1) = τ t + 1)
    (hpoint : ∀ t, J (q.curve t) = q.curve (τ t)) :
    LiZhongQC.FreelyHomotopic ⟨J q.toLoop.1, q.toLoop.2.map J.continuous⟩ q.toLoop :=
  q.loop_freelyHomotopic_of_positive_reparam _ τ hτ hperiod (fun t => hpoint t)

theorem OriginalClosedGeodesic.mappedLoop_freelyHomotopic_of_negative_clock
    (q : OriginalClosedGeodesic M) (J : X ≃ₜ X) (τ : ℝ → ℝ)
    (hτ : Continuous τ) (hperiod : ∀ t, τ (t + 1) = τ t - 1)
    (hpoint : ∀ t, J (q.curve t) = q.curve (τ t)) :
    LiZhongQC.FreelyHomotopic ⟨J q.toLoop.1, q.toLoop.2.map J.continuous⟩
      ⟨q.toLoop.1, q.toLoop.2.symm⟩ :=
  q.loop_freelyHomotopic_of_negative_reparam _ τ hτ hperiod (fun t => hpoint t)

theorem OriginalClosedGeodesic.mappedLoop_free_of_axis_translation
    (q : OriginalClosedGeodesic M) (J : X ≃ₜ X) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, M.halfPlaneCover (ι u) = J (M.halfPlaneCover u))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t, M.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (c : ℝ) (hline : ∀ t, ι (γ t) = γ (c + t)) :
    LiZhongQC.FreelyHomotopic ⟨J q.toLoop.1, q.toLoop.2.map J.continuous⟩ q.toLoop := by
  obtain ⟨τ, hτ, _hτmono, hτperiod, _hτcoord, hτpoint⟩ :=
    q.exists_translation_clock hκcont hκmono hperiod ι c hline
  apply q.mappedLoop_freelyHomotopic_of_positive_clock J τ hτ hτperiod
  intro t
  calc
    J (q.curve t) = J (M.halfPlaneCover (γ (κ t))) := congrArg J (hproj t).symm
    _ = M.halfPlaneCover (ι (γ (κ t))) := (hcover _).symm
    _ = M.halfPlaneCover (γ (κ (τ t))) := congrArg M.halfPlaneCover (hτpoint t)
    _ = q.curve (τ t) := hproj _

theorem OriginalClosedGeodesic.mappedLoop_free_of_axis_reflection
    (q : OriginalClosedGeodesic M) (J : X ≃ₜ X) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, M.halfPlaneCover (ι u) = J (M.halfPlaneCover u))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t, M.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (c : ℝ) (hline : ∀ t, ι (γ t) = γ (c - t)) :
    LiZhongQC.FreelyHomotopic ⟨J q.toLoop.1, q.toLoop.2.map J.continuous⟩
      ⟨q.toLoop.1, q.toLoop.2.symm⟩ := by
  obtain ⟨τ, hτ, _hτanti, hτperiod, hτpoint⟩ :=
    q.exists_reflection_clock hκcont hκmono hperiod ι c hline
  apply q.mappedLoop_freelyHomotopic_of_negative_clock J τ hτ hτperiod
  intro t
  calc
    J (q.curve t) = J (M.halfPlaneCover (γ (κ t))) := congrArg J (hproj t).symm
    _ = M.halfPlaneCover (ι (γ (κ t))) := (hcover _).symm
    _ = M.halfPlaneCover (γ (κ (τ t))) := congrArg M.halfPlaneCover (hτpoint t)
    _ = q.curve (τ t) := hproj _

/-- The actual same-trace clock gives a genuine free homotopy, in one of
its two possible orientations, for the full original parametrized loops. -/
theorem OriginalClosedGeodesic.free_or_reverse_of_simple_trace_eq
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : range q.curve = range r.curve) :
    LiZhongQC.FreelyHomotopic r.toLoop q.toLoop ∨
      LiZhongQC.FreelyHomotopic r.toLoop ⟨q.toLoop.1, q.toLoop.2.symm⟩ := by
  obtain ⟨τ, hτ, hpoint, hcases⟩ := q.exists_clock_of_simple_trace_eq r hq hr htrace
  rcases hcases with ⟨_hmono, hp⟩ | ⟨_hanti, hp⟩
  · exact Or.inl (q.loop_freelyHomotopic_of_positive_reparam r.toLoop τ hτ hp
      (fun t => hpoint t))
  · exact Or.inr (q.loop_freelyHomotopic_of_negative_reparam r.toLoop τ hτ hp
      (fun t => hpoint t))

end LowDimensionalTopology.Geometry.Surfaces
