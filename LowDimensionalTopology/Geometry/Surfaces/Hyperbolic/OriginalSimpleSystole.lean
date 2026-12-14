/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSystole
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicDeckGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDiscPeriodPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompactFuchsianQuotient

/-! A systolic closed geodesic on the original compact surface traverses
a simple circle exactly once. Every nontrivial covering displacement bounds
such a simple length from above. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius
open scoped UpperHalfPlane

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)

/-- The transformation between any two distinct lifts gives a closed
geodesic whose full length does not exceed their distance. -/
theorem HyperbolicSurfaceModel.exists_closed_geodesic_le_dist_of_fiber
    (z w : ℍ) (he : M.halfPlaneCover z = M.halfPlaneCover w) (hne : z ≠ w) :
    ∃ q : OriginalClosedGeodesic M, q.length.toReal ≤ dist z w := by
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, ha⟩ := (hp.2.2.2 z w).mp he
  have hA : realSLMobius A ≠ 1 := by
    intro h
    apply hne
    rw [← ha]
    simpa [h] using realSLMobius_action A z
  have hdeck := (hΓ A).mp hAΓ
  have hmem := (M.cayley_conjugate_mem_group_iff_deck A).mpr hdeck
  have hne' : cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ≠ 1 := by
    intro h
    apply hA
    have h' := congrArg (fun a => cayleyMobius⁻¹ * a * cayleyMobius) h
    simpa [mul_assoc] using h'
  have hh := (mobiusHyperbolic_conjugation _ _).mp (M.hyperbolic_of_compact _ hmem hne')
  have ht := (realSLMobius_hyperbolic_iff A hA).mp hh
  obtain ⟨q, hq, _⟩ := M.exists_original_closed_geodesic_of_hyperbolic_deck A hdeck hA ht
  refine ⟨q, ?_⟩
  obtain ⟨_, _, _, hpos, _⟩ := exists_unitSpeed_axis_with_actual_period A hA ht
  rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hq, ENNReal.toReal_ofReal hpos.le]
  have hb : BddBelow (range (hDisplacement (hSLIsometry A))) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
  rw [← ha]
  exact csInf_le hb (mem_range_self z)

/-- A shortest full period cannot have two distinct times with the same
image: their lifted subsegment would give a shorter closed geodesic. -/
theorem OriginalClosedGeodesic.simple_of_le_all
    (q : OriginalClosedGeodesic M)
    (hmin : ∀ r : OriginalClosedGeodesic M, q.length.toReal ≤ r.length.toReal) :
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
  obtain ⟨γ, κ, hγ, _, hk, hproj, hper⟩ := q.exists_actual_arclength_coordinate
  have hno (a b : ℝ) (hab : a < b) (hba : b < a + 1) (he : q.curve a = q.curve b) :
      False := by
    have hdist : dist (γ (κ a)) (γ (κ b)) = κ b - κ a := by
      rw [hγ.1.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (hk hab))]
      ring
    obtain ⟨r, hr⟩ := M.exists_closed_geodesic_le_dist_of_fiber R (γ (κ a)) (γ (κ b))
      (by rw [hproj, hproj, he]) (fun h => (hk hab).ne (hγ.1.injective h))
    have hlt := hk hba
    rw [hper] at hlt
    linarith [hmin r]
  intro s t he
  let a := AddCircle.equivIco (1 : ℝ) 0 s
  let b := AddCircle.equivIco (1 : ℝ) 0 t
  have hs : (a.val : AddCircle (1 : ℝ)) = s := AddCircle.coe_equivIco
  have ht : (b.val : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIco
  rw [← hs, ← ht, q.periodic.lift_coe, q.periodic.lift_coe] at he
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact (hno _ _ h (by linarith [b.property.2, a.property.1]) he).elim
  · rw [← hs, ← ht, h]
  · exact (hno _ _ h (by linarith [a.property.2, b.property.1]) he.symm).elim

/-- The intrinsic simple length lower bound controls *all* nontrivial
deck displacements at every point of the covering plane. -/
theorem HyperbolicSurfaceModel.fiber_separated_of_simple_length_bound
    {δ : ℝ} (hs : ∀ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) → δ ≤ q.length.toReal)
    (z w : ℍ) (he : M.halfPlaneCover z = M.halfPlaneCover w) (hne : z ≠ w) :
    δ ≤ dist z w := by
  obtain ⟨r, hr⟩ := M.exists_closed_geodesic_le_dist_of_fiber R z w he hne
  obtain ⟨_, q, _, hq, hmin⟩ := R.originalHyperbolicSystole_pos_attained M ⟨r⟩
  have hi := q.simple_of_le_all R M (fun v => hq.trans_le (hmin v))
  exact (hs q hi).trans (hq.trans_le ((hmin r).trans hr))


end LowDimensionalTopology.Geometry.Surfaces
