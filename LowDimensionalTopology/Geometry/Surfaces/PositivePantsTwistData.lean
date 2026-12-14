module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteSimultaneousDehnPositivity

/-! Separate topological and growth interfaces used to construct a positive
geodesic pants system. None asserts an unproved geometric input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

/-- Every two original essential simple free classes have a common
crossing partner, with positive geometric intersection in both cases. -/
def HasCommonCrossingPartners : Prop :=
  ∀ c a : EssentialSimpleFreeClass X, ∃ b : EssentialSimpleFreeClass X,
    0 < geometricIntersectionNumber R hg hR hGeom c b ∧
    0 < geometricIntersectionNumber R hg hR hGeom a b

/-- Every original simple class crosses a class at which the prescribed
nonzero boundary representative is positive. -/
def HasPositiveCrossingPartners (f : NonzeroNonnegativeSpectrum X) : Prop :=
  ∀ a : EssentialSimpleFreeClass X, ∃ c : EssentialSimpleFreeClass X,
    0 < (f.val c : ℝ) ∧ 0 < geometricIntersectionNumber R hg hR hGeom c a

/-- An actual ambient annular twist fixes every free class with zero
geometric intersection with its actual core, for every positive power. -/
def ZeroIntersectionDehnClassesFixed : Prop :=
  ∀ (c : EssentialSimpleCircle X) (A : Circle × I → X)
    (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (_ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (_hcore : range (fun z => A (z, a)) = range c.val)
    (b : EssentialSimpleFreeClass X),
    geometricIntersectionNumber R hg hR hGeom c.freeClass b = 0 →
    ∀ n : ℕ, essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n) b = b

/-- Sufficiently high positive powers of a positive core make every
crossing original class positive, using the same fixed actual annulus. -/
def PositiveBoundaryDehnGrowth (f : NonzeroNonnegativeSpectrum X) : Prop :=
  ∀ (c : EssentialSimpleCircle X) (A : Circle × I → X)
    (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (_ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (_hcore : range (fun z => A (z, a)) = range c.val)
    (b : EssentialSimpleFreeClass X),
    0 < geometricIntersectionNumber R hg hR hGeom c.freeClass b →
    0 < (f.val c.freeClass : ℝ) →
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      0 < (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n) b) : ℝ)

end LowDimensionalTopology.Geometry.Surfaces
