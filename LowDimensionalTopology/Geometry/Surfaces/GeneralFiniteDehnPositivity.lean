module

public import LowDimensionalTopology.Geometry.Surfaces.GeneralDehnPowerBoundary
public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsTwistData
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumClosure
public import LowDimensionalTopology.Statements.Surfaces.WeightedIntersectionClosureSmallValues

/-! On the original boundary, a positive core coordinate forces eventual
positivity of every crossing class, uniformly for any finite family and
separately in both fixed original twist directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)

theorem originalThurstonBoundary_finite_crossing_twist_powers_eventually_large
    (c : EssentialSimpleCircle X)
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => A (z, a)) = range c.val)
    (F : Finset (EssentialSimpleFreeClass X))
    (hF : ∀ b ∈ F, 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass b)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom)
    (hc : 0 < (f.val c.freeClass : ℝ)) (M : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ b ∈ F,
      (M < (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n) b) : ℝ)) ∧
      (M < (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n).symm b) : ℝ)) := by
  apply exists_uniform_nat_threshold_of_linear_growth F ((f.val c.freeClass : ℝ) / 2)
    (by positivity) (fun b => (f.val b : ℝ) + (f.val c.freeClass : ℝ))
    (fun n b => (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n) b) : ℝ))
    (fun n b => (f.val (essentialSimpleFreeClassEquiv ((dehnAmbientHomeomorph A hA hAo) ^ n).symm b) : ℝ)) _ M
  intro n hn b hb
  obtain ⟨d, rfl⟩ := Quotient.exists_rep b
  have h := originalThurstonBoundary_weakened_mul_le_each_dehn_pow_of_intersection_pos
    R hg hR hGeom c d (hF d.freeClass hb) A hA hAo a ha hcore hn f hf
  dsimp only [EssentialSimpleCircle.freeClass] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Surfaces

theorem positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR hGeom) :
    PositiveBoundaryDehnGrowth R hg hR hGeom f := by
  classical
  intro c A hA hAo a ha hcore b hi hc
  obtain ⟨N, hN, h⟩ := Teichmuller.originalThurstonBoundary_finite_crossing_twist_powers_eventually_large
    R hg hR hGeom c A hA hAo a ha hcore {b} (by simpa only [Finset.mem_singleton] using
      (show ∀ d, d = b → 0 < geometricIntersectionNumber R hg hR hGeom c.freeClass d from
        fun d hd => hd.symm ▸ hi)) f hf hc 0
  exact ⟨N, hN, fun n hn => (h n hn b (Finset.mem_singleton_self b)).1⟩

theorem positiveBoundaryDehnGrowth_of_mem_weightedIntersectionClosure
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    (f : NonzeroNonnegativeSpectrum X)
    (hf : f.val ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hR hGeom) :
    PositiveBoundaryDehnGrowth R hg hR hGeom f := by
  apply positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR hGeom f
  exact (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff R hg hR hGeom f).mpr hf.1

end LowDimensionalTopology.Geometry.Surfaces
