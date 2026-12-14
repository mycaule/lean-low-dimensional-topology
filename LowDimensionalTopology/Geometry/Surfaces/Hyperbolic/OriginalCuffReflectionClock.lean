module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricReflection
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The actual original clock induced by a covering-axis reflection

The original increasing clock is onto by its positive full-period law.
Conjugating a given affine reflection by its actual order isomorphism
constructs the reversed parameter map. No smoothness of the original clock
is needed. The given covering isometry and its axis action remain explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

variable {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    {B : HyperbolicSurfaceModel R}

/-- A given reflection of the covering axis induces a genuine continuous
decreasing change of the original parameter and reverses its full period. -/
theorem OriginalClosedGeodesic.exists_reflection_clock
    (q : OriginalClosedGeodesic B) {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (ι : ℍ ≃ᵢ ℍ) (c : ℝ) (hline : ∀ s : ℝ, ι (γ s) = γ (c - s)) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ StrictAnti σ ∧
      (∀ t : ℝ, σ (t + 1) = σ t - 1) ∧
      ∀ t : ℝ, ι (γ (κ t)) = γ (κ (σ t)) := by
  let L := q.length.toReal
  have hL : 0 < L := q.length_toReal_pos
  let F : CircleDeg1Lift :=
    { toOrderHom := ⟨fun t => κ t / L, fun _ _ h =>
        div_le_div_of_nonneg_right (hκmono.monotone h) hL.le⟩
      map_add_one' := fun t => by
        change κ (t + 1) / L = κ t / L + 1
        rw [hperiod, add_div, div_self hL.ne'] }
  have hκsurj : Function.Surjective κ := by
    intro y
    obtain ⟨t, ht⟩ := F.continuous_iff_surjective.mp (hκcont.div_const L) (y / L)
    exact ⟨t, (div_left_inj₀ hL.ne').mp ht⟩
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ hκmono hκsurj
  let σ : ℝ → ℝ := fun t => K.symm (c - κ t)
  have hcoord (t : ℝ) : κ (σ t) = c - κ t := K.apply_symm_apply _
  have hσcont : Continuous σ := K.symm.continuous.comp (continuous_const.sub hκcont)
  have hσanti : StrictAnti σ := by
    intro s t hst
    exact K.symm.strictMono (sub_lt_sub_left (hκmono hst) c)
  refine ⟨σ, hσcont, hσanti, ?_, ?_⟩
  · intro t
    apply hκmono.injective
    have hsub : κ (σ t - 1) = κ (σ t) - L := by
      have hh := hperiod (σ t - 1)
      rw [sub_add_cancel] at hh
      linarith
    rw [hcoord, hperiod, hsub, hcoord]
    ring
  · intro t
    rw [hline, hcoord]

/-- A given actual covering-axis reflection inverts the same two ordered
cuff feet's BV phase; its reversed original clock is constructed here. -/
theorem originalCuffTwistPhase_of_axis_reflection
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (J : Y ≃ₜ Y) (hJcuff : J '' range q.curve = range q.curve)
    (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (c : ℝ) (hline : ∀ s : ℝ, ι (γ s) = γ (c - s))
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
        (originalCuffReflectionFoot q J hJcuff c₁) =
      (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  obtain ⟨σ, _hσcont, hσanti, _hσperiod, hlift⟩ :=
    q.exists_reflection_clock hκcont hκmono hperiod ι c hline
  exact originalCuffTwistPhase_of_reversing_covering_isometry q hq J hJcuff
    ι hcover hγ hκcont hκmono hproj hperiod hσanti hlift c₀ c₁

end LowDimensionalTopology.Geometry.Surfaces
