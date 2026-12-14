/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CrossingInduction
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ZeroIntersectionDehnFixed
public import LowDimensionalTopology.Geometry.Surfaces.Uniformization.ClosedCircleAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.GeometricIntersectionHomeomorph

/-! Twist growth propagates positive crossing partners along a connected filling graph. -/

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


/-- A nonzero spectrum with eventual twist positivity sees a curve crossing
every prescribed class. When the known partner misses the next class, twist
the preceding class about the partner. This preserves their intersection. -/
theorem hasPositiveCrossingPartners_of_dehnGrowth
    (f : NonzeroNonnegativeSpectrum X)
    (hgrowth : PositiveBoundaryDehnGrowth R hg hR hGeom f) :
    HasPositiveCrossingPartners R hg hR hGeom f := by
  let := R.t2Space
  let M := (R.hyperbolicOfGenusGeTwo hg hR).model
  apply simple_class_crossing_induction R hg hR hGeom M
    (fun a => ∃ c : A₀, 0 < (f.val c : ℝ) ∧ 0 < ι c a)
  · obtain ⟨c, hc⟩ : ∃ c, 0 < (f.val c : ℝ) := by
      by_contra! h
      exact f.property (funext fun c => NNReal.eq (le_antisymm (h c) (f.val c).property))
    obtain ⟨a, ha⟩ := exists_geometricIntersectionNumber_pos R hg hR hGeom c
    exact ⟨a, c, hc, ha⟩
  rintro a b ⟨c, hfc, hca⟩ hab
  rcases Nat.eq_zero_or_pos (ι c b) with hcb | hcb
  · obtain ⟨p, hp⟩ := Quotient.exists_rep c
    change p.freeClass = c at hp
    subst c
    obtain ⟨A, hA, ho, t, ht, hpt⟩ := R.hasClosedCircleAnnulus
      (p.val.continuous.isClosedEmbedding p.property.1).isEmbedding
    have hcore : range (fun z => A (z, t)) = range p.val := congrArg range (funext hpt)
    obtain ⟨N, _, hN⟩ := hgrowth p A hA ho t ht hcore a hca hfc
    let T := dehnAmbientHomeomorph A hA ho ^ N
    refine ⟨essentialSimpleFreeClassEquiv T a, hN N le_rfl, ?_⟩
    have hb : essentialSimpleFreeClassEquiv T b = b :=
      zeroIntersectionDehnClassesFixed R hg hR hGeom p A hA ho t ht hcore b hcb N
    have h := geometricIntersectionNumber_homeomorph R R hg hR hR hGeom hGeom T a b
    rw [hb] at h
    rwa [h]
  · exact ⟨c, hfc, hcb⟩

end LowDimensionalTopology.Geometry.Surfaces
