module

public import LowDimensionalTopology.Geometry.Surfaces.SmallIntersectionDehnBoundary
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumScaledMaxInequality

/-! The actual integer full-turn length growth transfers to all original
intersection spectra and to the whole original projective boundary. -/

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
    {k : ℕ} (hk : 0 < k)

local notation "Tₖ" => (dehnAmbientHomeomorph A hA hAo) ^ k
local notation "b₊" => essentialSimpleFreeClassEquiv Tₖ d.freeClass
local notation "b₋" => essentialSimpleFreeClassEquiv (Homeomorph.symm Tₖ) d.freeClass
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
include hi ha hcore hk

/-- The original marked-length closure retains the full integer growth. -/
theorem markedLengthClosure_mul_le_add_max_dehn_pow_of_small_intersection
    (a₀ : EssentialSimpleFreeClass X) (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ markedLengthSpectrumProjectiveClosure R hg hR a₀) :
    (k : ℝ) * (f.val c.freeClass : ℝ) ≤
      (f.val d.freeClass : ℝ) + max (f.val b₊ : ℝ) (f.val b₋ : ℝ) := by
  apply spectrum_mul_le_add_max_of_mem_projective_closure
    (nonzeroMarkedLengthSpectrum R hg hR a₀) (k : ℝ) c.freeClass d.freeClass b₊ b₋ _ f hf
  intro t
  exact markedLengthSpectrum_mul_le_add_max_dehn_pow_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore hk t

/-- The same two fixed original twist directions give a genuine linear
geometric intersection lower bound for every testing class. -/
theorem geometricIntersectionNumber_mul_le_add_max_dehn_pow_of_small_intersection
    (x : EssentialSimpleFreeClass X) :
    (k : ℝ) * (ι x c.freeClass : ℝ) ≤
      (ι x d.freeClass : ℝ) + max (ι x b₊ : ℝ) (ι x b₋ : ℝ) := by
  obtain ⟨S, hS⟩ := exists_marked_twist_intersection_limit R hg hR hGeom x
  have hbound : ∀ᶠ t : ℝ in atTop,
      (k : ℝ) * ((markedLengthSpectrum R hg hR (S t) c.freeClass : ℝ) / t) ≤
        (markedLengthSpectrum R hg hR (S t) d.freeClass : ℝ) / t + max
          ((markedLengthSpectrum R hg hR (S t) b₊ : ℝ) / t)
          ((markedLengthSpectrum R hg hR (S t) b₋ : ℝ) / t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := div_le_div_of_nonneg_right
      (markedLengthSpectrum_mul_le_add_max_dehn_pow_of_small_intersection
        R hg hR hGeom c d hi A hA hAo a ha hcore hk (S t)) ht.le
    simpa only [add_div, max_div_div_right ht.le, mul_div_assoc] using h
  exact le_of_tendsto_of_tendsto ((hS c.freeClass).const_mul (k : ℝ))
    ((hS d.freeClass).add ((hS b₊).max (hS b₋))) hbound

/-- Every representative of an original boundary ray satisfies the actual
linear lower bound, with the original annulus and integer twist classes. -/
theorem originalThurstonBoundary_mul_le_add_max_dehn_pow_of_small_intersection
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom) :
    (k : ℝ) * (f.val c.freeClass : ℝ) ≤
      (f.val d.freeClass : ℝ) + max (f.val b₊ : ℝ) (f.val b₋ : ℝ) := by
  apply spectrum_mul_le_add_max_of_mem_projective_closure
    (intersectionSpectrum R hg hR hGeom) (k : ℝ) c.freeClass d.freeClass b₊ b₋ _ f hf
  intro x
  exact geometricIntersectionNumber_mul_le_add_max_dehn_pow_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore hk x

omit hk in
/-- A positive original boundary coordinate makes one of the two actual
integer twist directions arbitrarily large. No new simple-class or marking
witness is chosen after fixing the original annulus and crossing curve. -/
theorem originalThurstonBoundary_twist_powers_unbounded_of_small_intersection
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom)
    (hc : 0 < (f.val c.freeClass : ℝ)) (M : ℝ) :
    ∃ n : ℕ, 0 < n ∧
      (M < (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n)
        d.freeClass) : ℝ) ∨
      M < (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n).symm
        d.freeClass) : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((M + (f.val d.freeClass : ℝ)) / (f.val c.freeClass : ℝ)) 0)
  have hnR : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hnN : 0 < n := Nat.cast_pos.mp hnR
  have hprod : M + (f.val d.freeClass : ℝ) < (n : ℝ) * (f.val c.freeClass : ℝ) :=
    (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have hbound := originalThurstonBoundary_mul_le_add_max_dehn_pow_of_small_intersection
    R hg hR hGeom c d hi A hA hAo a ha hcore hnN f hf
  refine ⟨n, hnN, lt_max_iff.mp ?_⟩
  linarith

end LowDimensionalTopology.Geometry.Teichmuller
