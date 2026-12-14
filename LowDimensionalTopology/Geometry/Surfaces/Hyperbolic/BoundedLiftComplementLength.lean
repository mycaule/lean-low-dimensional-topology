module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteCutDistance
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import Mathlib.Data.Set.Card

/-!
A genuine bound on every actual lifted complementary chamber controls the
full length of a simple original closed geodesic by its actual intersections.
Its original clock need not be smooth or have unit speed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Uniform diameter bound on the actual complementary chambers of the
given original cut in the original half-plane covering. -/
def UniformLiftComplementBound
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (Z : Set X) (D : ℝ) : Prop :=
  ∀ z ∈ (M.halfPlaneCover ⁻¹' Z)ᶜ,
    ∀ u ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' Z)ᶜ z,
    ∀ v ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' Z)ᶜ z, dist u v ≤ D

/-- The original period circle is injective on every open real period. -/
theorem OriginalClosedGeodesic.injOn_open_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    InjOn q.curve (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  have he : (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
    apply hq
    simpa only [q.periodic.lift_coe] using hst
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
    ⟨hs.1.le, by simpa only [zero_add] using hs.2⟩
    ⟨ht.1.le, by simpa only [zero_add] using ht.2⟩).mp he

/-- Every actual finitely intersecting simple geodesic has its full original
length bounded by the true number of cut points plus one. -/
theorem OriginalClosedGeodesic.length_le_of_uniform_lift_complement_bound
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (Z : Set X) (hfinite : (range q.curve ∩ Z).Finite)
    (D : ℝ) (hD : 0 ≤ D) (hbound : UniformLiftComplementBound M Z D) :
    q.length.toReal ≤ D * ((range q.curve ∩ Z).ncard + 1) := by
  classical
  obtain ⟨gamma, kappa, hgamma, hkappa, hmono, hproj, hperiod⟩ :=
    q.exists_actual_arclength_coordinate
  let f : ℝ → ℍ := gamma ∘ kappa
  have hf : Continuous f := hgamma.1.continuous.comp hkappa
  let E : Set ℝ := Ioo (0 : ℝ) 1 ∩ q.curve ⁻¹' Z
  have hinj : InjOn q.curve E := (q.injOn_open_period hq).mono inter_subset_left
  have hmaps : MapsTo q.curve E (range q.curve ∩ Z) := fun t ht =>
    ⟨mem_range_self t, ht.2⟩
  have hE : E.Finite :=
    (Set.finite_image_iff hinj).mp (hfinite.subset hmaps.image_subset)
  have hcard : E.ncard ≤ (range q.curve ∩ Z).ncard :=
    Set.ncard_le_ncard_of_injOn q.curve hmaps hinj hfinite
  have hgap (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
      (hnone : ∀ t ∈ hE.toFinset, t ∉ Ioo x y) : dist (f x) (f y) ≤ D := by
    apply dist_endpoints_le_of_uniform_complement_bound
      (M.halfPlaneCover ⁻¹' Z) D hD hbound f hf x y hxy
    intro t ht hcut
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩
    have htZ : q.curve t ∈ Z := by
      change M.halfPlaneCover (gamma (kappa t)) ∈ Z at hcut
      rwa [hproj] at hcut
    exact hnone t (hE.mem_toFinset.mpr ⟨ht01, htZ⟩) ht
  have hdist := dist_le_of_finite_real_cut f hE.toFinset 0 1 D zero_le_one
    (fun t ht => (hE.mem_toFinset.mp ht).1) hgap
  have hend : dist (f 0) (f 1) = q.length.toReal := by
    change dist (gamma (kappa 0)) (gamma (kappa 1)) = _
    rw [hgamma.1.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmono (by norm_num)).le)]
    have hp := hperiod 0
    simp only [zero_add] at hp
    linarith
  rw [hend, ← Set.ncard_eq_toFinset_card E hE] at hdist
  apply hdist.trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hcard 1) hD

end LowDimensionalTopology.Geometry.Surfaces
