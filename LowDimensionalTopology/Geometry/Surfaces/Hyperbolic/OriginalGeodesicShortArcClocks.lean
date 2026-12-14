/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicFiniteIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTwistPhase
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionPhase
public import Mathlib.Data.Finset.Sort

/-! Ordered actual intersection clocks, retaining the original curve parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

/-- A simple original geodesic has an injective actual half-open period clock. -/
theorem OriginalClosedGeodesic.injOn_halfOpen_clock (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    InjOn q.curve (Ico (0 : ℝ) 1) := by
  intro s hs t ht he
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
    (by simpa only [zero_add] using hs) (by simpa only [zero_add] using ht)).mp
  apply hq
  simpa only [q.periodic.lift_coe] using he

/-- A complete actual covering line and increasing arclength clock for the
same original curve and full original BV period. -/
theorem OriginalClosedGeodesic.exists_full_line_clock (q : OriginalClosedGeodesic M) :
    ∃ (L : HalfPlaneLine) (η : ℝ → ℍ) (κ : ℝ → ℝ),
      Isometry η ∧ range η = L.carrier ∧
      range q.curve = M.halfPlaneCover '' L.carrier ∧
      Continuous κ ∧ StrictMono κ ∧
      (∀ t, M.halfPlaneCover (η (κ t)) = q.curve t) ∧
      ∀ t, κ (t + 1) = κ t + q.length.toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨η, κ, hη, hηrange, hκc, hκm, hproj, hperiod⟩ :=
    q.exists_arclength_coordinate_of_covers hp A hAΓ hA ht hcov
  exact ⟨hHyperbolicAxis A hA ht, η, κ, hη.1, hηrange,
    q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov, hκc, hκm, hproj, hperiod⟩

/-- Enumerate the actual finite intersections in the second curve's order,
with their unique matching times on the first original curve. -/
theorem OriginalClosedGeodesic.exists_ordered_intersection_clocks
    (α γ : OriginalClosedGeodesic M)
    (hα : Function.Injective (α.periodic.lift : AddCircle (1 : ℝ) → X))
    (hγ : Function.Injective (γ.periodic.lift : AddCircle (1 : ℝ) → X))
    (hne : range α.curve ≠ range γ.curve) :
    let N := (range α.curve ∩ range γ.curve).ncard
    ∃ (a u : Fin N → ℝ),
      Function.Injective a ∧ StrictMono u ∧
      (∀ i, a i ∈ Ico 0 1 ∧ u i ∈ Ico 0 1 ∧ α.curve (a i) = γ.curve (u i)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ.curve t ∈ range α.curve → ∃ i, u i = t) := by
  classical
  let Cross := range α.curve ∩ range γ.curve
  have hCross : Cross.Finite := α.finite_inter_of_trace_ne γ hne
  let := hCross.fintype
  let time : Cross → ℝ := fun c => originalCuffPointTime γ hγ ⟨c.val, c.property.2⟩
  have htime (c : Cross) : γ.curve (time c) = c.val := originalCuffPointTime_spec γ hγ _
  have htimeinj : Function.Injective time := by
    intro c d he
    apply Subtype.ext
    exact (htime c).symm.trans ((congrArg γ.curve he).trans (htime d))
  let S := Finset.univ.image time
  have hScard : S.card = Cross.ncard := by
    rw [Finset.card_image_of_injective _ htimeinj, Finset.card_univ]
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let u := S.orderEmbOfFin hScard
  have hu (i : Fin Cross.ncard) : ∃ c : Cross, time c = u i := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hScard i)
    exact ⟨c, hc⟩
  choose c hc using hu
  let a : Fin Cross.ncard → ℝ := fun i => originalCuffPointTime α hα ⟨(c i).val, (c i).property.1⟩
  have ha (i : Fin Cross.ncard) : α.curve (a i) = (c i).val := originalCuffPointTime_spec α hα _
  have hpoint (i : Fin Cross.ncard) : α.curve (a i) = γ.curve (u i) :=
    (ha i).trans ((htime (c i)).symm.trans (congrArg γ.curve (hc i)))
  refine ⟨a, u, ?_, u.strictMono, ?_, ?_⟩
  · intro i j he
    apply u.injective
    apply γ.injOn_halfOpen_clock hγ ?_ ?_
      ((hpoint i).symm.trans ((congrArg α.curve he).trans (hpoint j)))
    · rw [← hc i]; exact (originalCuffPointTime γ hγ _).property
    · rw [← hc j]; exact (originalCuffPointTime γ hγ _).property
  · intro i
    refine ⟨(originalCuffPointTime α hα _).property, ?_, hpoint i⟩
    rw [← hc i]
    exact (originalCuffPointTime γ hγ _).property
  · intro t ht hta
    let x : Cross := ⟨γ.curve t, hta, mem_range_self t⟩
    have htx : time x = t := γ.injOn_halfOpen_clock hγ
      (originalCuffPointTime γ hγ _).property ht (htime x)
    have htS : t ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, htx⟩
    have htr : t ∈ range u := by rw [Finset.range_orderEmbOfFin]; exact htS
    exact htr

end LowDimensionalTopology.Geometry.Surfaces
