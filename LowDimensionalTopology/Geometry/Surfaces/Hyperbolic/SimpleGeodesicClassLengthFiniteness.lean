module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedLengthSpectrum
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional

/-! Bounded actual original geodesic length gives finitely many original simple classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

/-- An actual length bound leaves finitely many original unoriented simple
free classes. All circle parameters with a given geodesic trace represent
the same class, so no multiplicity or parameterization is counted. -/
theorem ClosedRiemannSurface.bounded_simpleGeodesicFreeClasses_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (T : ℝ) :
    {a : EssentialSimpleFreeClass X | ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      q.length.toReal ≤ T ∧ ∃ c : EssentialSimpleCircle X,
        range c.val = range q.curve ∧ c.freeClass = a}.Finite := by
  classical
  let := R.t2Space
  let := R.compactSpace
  let D : Set (Set X × ℝ≥0∞) :=
    {v ∈ originalClosedGeodesicData M | v.2 ≤ ENNReal.ofReal T}
  have hD : D.Finite := R.bounded_originalClosedGeodesicData_finite M T
  let F : Set X × ℝ≥0∞ → Set (EssentialSimpleFreeClass X) := fun v =>
    {a | ∃ c : EssentialSimpleCircle X, range c.val = v.1 ∧ c.freeClass = a}
  have hF (v : Set X × ℝ≥0∞) : (F v).Subsingleton := by
    rintro a ⟨c, hc, ha⟩ b ⟨d, hd, hb⟩
    exact ha.symm.trans ((c.freeClass_eq_of_range_eq d (hc.trans hd.symm)).trans hb)
  apply (hD.biUnion (fun v _ => (hF v).finite)).subset
  rintro a ⟨q, _hq, hlen, c, hc, hca⟩
  have hq : q.length ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_toReal q.length_pos_and_ne_top.2]
    exact ENNReal.ofReal_le_ofReal hlen
  exact mem_biUnion ⟨⟨q, rfl⟩, hq⟩ ⟨c, hc, hca⟩

end LowDimensionalTopology.Geometry.Surfaces
