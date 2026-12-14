module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteIntersectionFillingSystem
public import LowDimensionalTopology.Geometry.Surfaces.IntersectionSpectra

/-! A continuous finite coordinate sum uniformly bounds the original curve weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The finite coordinate mass in the full original nonnegative spectrum. -/
def finiteIntersectionMass {X : Type} [TopologicalSpace X]
    (S : Finset (EssentialSimpleFreeClass X)) (f : NonnegativeSpectrum X) : ℝ :=
  ∑ b ∈ S, (f b : ℝ)

theorem continuous_finiteIntersectionMass {X : Type} [TopologicalSpace X]
    (S : Finset (EssentialSimpleFreeClass X)) : Continuous (finiteIntersectionMass S) := by
  exact continuous_finsetSum S (fun b _ => continuous_subtype_val.comp (continuous_apply b))

/-- The finite filling coordinates bound the weight itself, uniformly over
every original simple class. This concerns actual weighted spectra and does
not assert a positive mass for an arbitrary nonzero closure point. -/
theorem exists_finite_intersection_mass_controls_weights
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR) :
    ∃ S : Finset (EssentialSimpleFreeClass X),
      (∀ a : EssentialSimpleFreeClass X, ∃ b ∈ S,
        0 < geometricIntersectionNumber R hg hR hGeom a b) ∧
      ∀ p : Ioi (0 : ℝ) × EssentialSimpleFreeClass X,
        p.1.val ≤ finiteIntersectionMass S
          (weightedIntersectionSpectrum R hg hR hGeom p).val := by
  classical
  obtain ⟨S, hS⟩ := exists_finite_intersection_filling_system R hg hR hGeom
  refine ⟨S, hS, ?_⟩
  intro p
  obtain ⟨b, hb, hpos⟩ := hS p.2
  have hcount : (1 : ℝ) ≤ geometricIntersectionNumber R hg hR hGeom p.2 b := by
    exact_mod_cast (Nat.succ_le_of_lt hpos)
  have hterm : p.1.val ≤
      p.1.val * (geometricIntersectionNumber R hg hR hGeom p.2 b : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcount p.1.property.le
  apply hterm.trans
  change p.1.val * (geometricIntersectionNumber R hg hR hGeom p.2 b : ℝ) ≤
    ∑ c ∈ S, p.1.val * (geometricIntersectionNumber R hg hR hGeom p.2 c : ℝ)
  exact Finset.single_le_sum (fun c _ => mul_nonneg p.1.property.le (Nat.cast_nonneg _)) hb

end LowDimensionalTopology.Geometry.Surfaces
