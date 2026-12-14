module

public import LowDimensionalTopology.Geometry.Surfaces.MarkedOneIntersectionDehnLength
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumMaxInequality
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistIntersectionLimit

/-! One- or two-intersection full turns give actual inequalities on both the marked
length closure and the original intersection boundary. Positive coordinates
therefore propagate to one of three fixed original simple classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (c d : EssentialSimpleCircle X)
    (hi : geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 1 ∨
      geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass = 2)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)

local notation "T" => dehnAmbientHomeomorph A hA hAo
local notation "b₊" => essentialSimpleFreeClassEquiv T d.freeClass
local notation "b₋" => essentialSimpleFreeClassEquiv (Homeomorph.symm (dehnAmbientHomeomorph A hA hAo)) d.freeClass
local notation "ι" => geometricIntersectionNumber R hg hR hGeom

include hi ha hcore

/-- The same fixed-coordinate maximum inequality holds for every
representative of a ray in the full marked-length projective closure. -/
theorem markedLengthClosure_le_add_max_dehn_of_small_intersection
    (a₀ : EssentialSimpleFreeClass X) (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ markedLengthSpectrumProjectiveClosure R hg hR a₀) :
    (f.val c.freeClass : ℝ) ≤ (f.val d.freeClass : ℝ) + max (f.val b₊ : ℝ) (f.val b₋ : ℝ) := by
  apply spectrum_le_add_max_of_mem_projective_closure
    (nonzeroMarkedLengthSpectrum R hg hR a₀) c.freeClass d.freeClass b₊ b₋ _ f hf
  intro t
  exact markedLengthSpectrum_le_add_max_dehn_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore t

/-- The actual one- or two-crossing twist estimate also gives a genuine geometric intersection
inequality, by the already constructed simultaneous marked twist limit. -/
theorem geometricIntersectionNumber_le_add_max_dehn_of_small_intersection
    (x : EssentialSimpleFreeClass X) :
    (ι x c.freeClass : ℝ) ≤ (ι x d.freeClass : ℝ) + max (ι x b₊ : ℝ) (ι x b₋ : ℝ) := by
  obtain ⟨S, hS⟩ := exists_marked_twist_intersection_limit R hg hR hGeom x
  have hbound : ∀ᶠ t : ℝ in atTop,
      (markedLengthSpectrum R hg hR (S t) c.freeClass : ℝ) / t ≤
        (markedLengthSpectrum R hg hR (S t) d.freeClass : ℝ) / t + max
          ((markedLengthSpectrum R hg hR (S t) b₊ : ℝ) / t)
          ((markedLengthSpectrum R hg hR (S t) b₋ : ℝ) / t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := div_le_div_of_nonneg_right
      (markedLengthSpectrum_le_add_max_dehn_of_small_intersection
        R hg hR hGeom c d hi A hA hAo a ha hcore (S t)) ht.le
    simpa only [add_div, max_div_div_right ht.le] using h
  exact le_of_tendsto_of_tendsto (hS c.freeClass)
    ((hS d.freeClass).add ((hS b₊).max (hS b₋))) hbound

/-- No additional finite-dimensional, compactness or normalization premise
is needed on the original projective intersection boundary. -/
theorem originalThurstonBoundary_le_add_max_dehn_of_small_intersection
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom) :
    (f.val c.freeClass : ℝ) ≤ (f.val d.freeClass : ℝ) + max (f.val b₊ : ℝ) (f.val b₋ : ℝ) := by
  apply spectrum_le_add_max_of_mem_projective_closure
    (intersectionSpectrum R hg hR hGeom) c.freeClass d.freeClass b₊ b₋ _ f hf
  intro x
  exact geometricIntersectionNumber_le_add_max_dehn_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore x

/-- A positive boundary coordinate forces positivity of the crossing
curve or of one of its two fixed original full twists. -/
theorem originalThurstonBoundary_twist_positive_of_small_intersection
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom)
    (hc : 0 < (f.val c.freeClass : ℝ)) :
    0 < (f.val d.freeClass : ℝ) ∨ 0 < (f.val b₊ : ℝ) ∨ 0 < (f.val b₋ : ℝ) := by
  by_cases hd : 0 < (f.val d.freeClass : ℝ)
  · exact Or.inl hd
  right
  have h := originalThurstonBoundary_le_add_max_dehn_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore f hf
  apply lt_max_iff.mp
  linarith

end LowDimensionalTopology.Geometry.Teichmuller
