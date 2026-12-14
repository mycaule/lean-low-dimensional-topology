module

public import LowDimensionalTopology.Geometry.Surfaces.MarkedGeneralDehnLength
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumLinearInequality
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistIntersectionLimit

/-! Uniform one-sided Dehn growth passes to the complete original marked
length closure and to the independent original intersection boundary. -/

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
    (hi : 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass d.freeClass)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    {k : ℕ} (hk : 0 < k)

local notation "Tₖ" => (dehnAmbientHomeomorph A hA hAo) ^ k
local notation "b₊" => essentialSimpleFreeClassEquiv Tₖ d.freeClass
local notation "b₋" => essentialSimpleFreeClassEquiv (Homeomorph.symm Tₖ) d.freeClass
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
include hi ha hcore hk

/-- The same original annulus gives both separate inequalities on the
entire marked-length projective closure. -/
theorem markedLengthClosure_weakened_mul_le_each_dehn_pow_of_intersection_pos
    (a₀ : EssentialSimpleFreeClass X) (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ markedLengthSpectrumProjectiveClosure R hg hR a₀) :
    (((k : ℝ) / 2 - 1) * (f.val c.freeClass : ℝ) ≤ (f.val d.freeClass : ℝ) + (f.val b₊ : ℝ)) ∧
    (((k : ℝ) / 2 - 1) * (f.val c.freeClass : ℝ) ≤ (f.val d.freeClass : ℝ) + (f.val b₋ : ℝ)) := by
  constructor
  · apply spectrum_mul_le_add_of_mem_projective_closure
      (nonzeroMarkedLengthSpectrum R hg hR a₀) ((k : ℝ) / 2 - 1) c.freeClass d.freeClass b₊ _ f hf
    intro t
    exact (markedLengthSpectrum_weakened_mul_le_each_dehn_pow_of_intersection_pos
      R hg hR hGeom c d hi A hA hAo a ha hcore hk t).1
  · apply spectrum_mul_le_add_of_mem_projective_closure
      (nonzeroMarkedLengthSpectrum R hg hR a₀) ((k : ℝ) / 2 - 1) c.freeClass d.freeClass b₋ _ f hf
    intro t
    exact (markedLengthSpectrum_weakened_mul_le_each_dehn_pow_of_intersection_pos
      R hg hR hGeom c d hi A hA hAo a ha hcore hk t).2

/-- Both fixed twist directions give actual intersection lower bounds,
by the simultaneous marked twist limit. -/
theorem geometricIntersectionNumber_weakened_mul_le_each_dehn_pow_of_intersection_pos
    (x : EssentialSimpleFreeClass X) :
    (((k : ℝ) / 2 - 1) * (ι x c.freeClass : ℝ) ≤ (ι x d.freeClass : ℝ) + (ι x b₊ : ℝ)) ∧
    (((k : ℝ) / 2 - 1) * (ι x c.freeClass : ℝ) ≤ (ι x d.freeClass : ℝ) + (ι x b₋ : ℝ)) := by
  obtain ⟨S, hS⟩ := exists_marked_twist_intersection_limit R hg hR hGeom x
  have hbound : ∀ᶠ t : ℝ in atTop,
      (((k : ℝ) / 2 - 1) * ((markedLengthSpectrum R hg hR (S t) c.freeClass : ℝ) / t) ≤
        (markedLengthSpectrum R hg hR (S t) d.freeClass : ℝ) / t +
          ((markedLengthSpectrum R hg hR (S t) b₊ : ℝ) / t)) ∧
      (((k : ℝ) / 2 - 1) * ((markedLengthSpectrum R hg hR (S t) c.freeClass : ℝ) / t) ≤
        (markedLengthSpectrum R hg hR (S t) d.freeClass : ℝ) / t +
          ((markedLengthSpectrum R hg hR (S t) b₋ : ℝ) / t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := markedLengthSpectrum_weakened_mul_le_each_dehn_pow_of_intersection_pos
      R hg hR hGeom c d hi A hA hAo a ha hcore hk (S t)
    constructor
    · simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h.1 ht.le
    · simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h.2 ht.le
  exact ⟨le_of_tendsto_of_tendsto ((hS c.freeClass).const_mul ((k : ℝ) / 2 - 1))
      ((hS d.freeClass).add (hS b₊)) (hbound.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto ((hS c.freeClass).const_mul ((k : ℝ) / 2 - 1))
      ((hS d.freeClass).add (hS b₋)) (hbound.mono fun _ h => h.2)⟩

/-- A representative of an original boundary ray obeys the true linear
lower bound for each signed integer power separately. -/
theorem originalThurstonBoundary_weakened_mul_le_each_dehn_pow_of_intersection_pos
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom) :
    (((k : ℝ) / 2 - 1) * (f.val c.freeClass : ℝ) ≤ (f.val d.freeClass : ℝ) + (f.val b₊ : ℝ)) ∧
    (((k : ℝ) / 2 - 1) * (f.val c.freeClass : ℝ) ≤ (f.val d.freeClass : ℝ) + (f.val b₋ : ℝ)) := by
  constructor
  · apply spectrum_mul_le_add_of_mem_projective_closure
      (intersectionSpectrum R hg hR hGeom) ((k : ℝ) / 2 - 1) c.freeClass d.freeClass b₊ _ f hf
    intro x
    exact (geometricIntersectionNumber_weakened_mul_le_each_dehn_pow_of_intersection_pos
      R hg hR hGeom c d hi A hA hAo a ha hcore hk x).1
  · apply spectrum_mul_le_add_of_mem_projective_closure
      (intersectionSpectrum R hg hR hGeom) ((k : ℝ) / 2 - 1) c.freeClass d.freeClass b₋ _ f hf
    intro x
    exact (geometricIntersectionNumber_weakened_mul_le_each_dehn_pow_of_intersection_pos
      R hg hR hGeom c d hi A hA hAo a ha hcore hk x).2

end LowDimensionalTopology.Geometry.Teichmuller
