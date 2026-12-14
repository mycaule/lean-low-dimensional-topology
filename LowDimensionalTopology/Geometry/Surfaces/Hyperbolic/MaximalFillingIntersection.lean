/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteSmallIntersectionTest
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicGeometricIntersection

/-! A single crossing count controls the length, with a uniformly bounded reference geodesic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
variable (M : HyperbolicSurfaceModel R.toRiemannSurface)
local notation "G₀" => OriginalClosedGeodesic M

include hg hR in
theorem choose_simple_representative (a : A₀) :
    ∃ (q : G₀) (c : C₀), Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range c.val = range q.curve ∧ c.freeClass = a := by
  let := R.compactSpace
  obtain ⟨b, hb⟩ := Quotient.exists_rep a
  obtain ⟨q, hfree, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hR b
  obtain ⟨c, _, hc, hf⟩ := q.exists_essentialSimpleCircle_parameter hq
  refine ⟨q, c, hq, hc, Eq.trans ?_ hb⟩
  exact (c.freeClass_eq_iff b).mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
    (LiZhongQC.s30b_fh_trans hf (LiZhongQC.s30b_fh_symm hfree))))

theorem exists_maximal_filling_intersection (F : Finset (C₀))
    (hgeo : ∀ b ∈ F, ∃ r : G₀,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = range b.val)
    (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ q : G₀, Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : C₀, range c.val = range q.curve →
        q.length.toReal ≤ D * ((∑ b ∈ F, ι c.freeClass b.freeClass : ℕ) : ℝ)) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (q : G₀), Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : C₀, range c.val = range q.curve →
        ∃ b ∈ F, ∃ r : G₀, Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
          range r.curve = range b.val ∧ r.length.toReal ≤ B ∧
          q.length.toReal ≤ C * (ι c.freeClass b.freeClass : ℝ) := by
  classical
  choose r hr he using fun b : F => hgeo b.val b.property
  obtain ⟨B, hB⟩ := (finite_range fun b => (r b).length.toReal).bddAbove
  refine ⟨D * F.card, max B 0, by positivity, le_max_right _ _, ?_⟩
  intro q hq c hc
  have hb := hbound q hq c hc
  have hne : F.Nonempty := by
    by_contra h
    have h0 := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [h0, Finset.sum_empty, Nat.cast_zero, mul_zero] at hb
    exact q.length_toReal_pos.not_ge hb
  obtain ⟨b, hfb, hm⟩ := F.exists_max_image (fun t => ι c.freeClass t.freeClass) hne
  let i : F := ⟨b, hfb⟩
  refine ⟨b, hfb, r i, hr i, he i, (hB (mem_range_self i)).trans (le_max_left _ _), hb.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  have hu : ∑ t ∈ F, ι c.freeClass t.freeClass ≤ F.card * ι c.freeClass b.freeClass := by
    simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hm
  exact_mod_cast hu

end LowDimensionalTopology.Geometry.Surfaces
