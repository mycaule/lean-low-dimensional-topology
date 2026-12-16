module

public import LowDimensionalTopology.Geometry.Surfaces.FinitePositiveTwistSelection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PositiveCrossingPartners
public import LowDimensionalTopology.Geometry.Surfaces.GeneralFiniteDehnPositivity

/-! One actual simple class intersects every member of any prescribed
finite family, by the already established genuine Dehn-growth theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

theorem exists_common_crossing_curve_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (a₀ : EssentialSimpleFreeClass X) (F : Finset (EssentialSimpleFreeClass X)) :
    ∃ b : EssentialSimpleFreeClass X, ∀ a ∈ F, 0 < geometricIntersectionNumber R hg hR b a := by
  let f := intersectionSpectrum R hg hR a₀
  have hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hR :=
    subset_closure (mem_range_self a₀)
  have hgrowth := positiveBoundaryDehnGrowth_of_mem_originalThurstonBoundary R hg hR f hf
  obtain ⟨φ, hφ⟩ := exists_oriented_smooth_making_finite_positive R hg hR f
    (hasPositiveCrossingPartners_of_dehnGrowth R hg hR f hgrowth)
    (zeroIntersectionDehnClassesFixed R hg hR) hgrowth F
  let E := essentialSimpleFreeClassEquiv φ.toHomeomorph
  refine ⟨E.symm a₀, fun a ha => ?_⟩
  have hp : 0 < geometricIntersectionNumber R hg hR a₀ (E a) := by
    have h := hφ a ha
    change (0 : ℝ) < geometricIntersectionNumber R hg hR a₀ (E a) at h
    exact_mod_cast h
  have he := geometricIntersectionNumber_homeomorph R R hg hR hR
    φ.toHomeomorph (E.symm a₀) a
  change geometricIntersectionNumber R hg hR (E (E.symm a₀)) (E a) = _ at he
  rw [E.apply_symm_apply] at he
  exact he ▸ hp

theorem exists_common_crossing_curve_indexed
    {J : Type*} [Fintype J] [Nonempty J] {X : Type} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (a : J → EssentialSimpleFreeClass X) :
    ∃ b : EssentialSimpleFreeClass X, ∀ j, 0 < geometricIntersectionNumber R hg hR b (a j) := by
  classical
  obtain ⟨b, hb⟩ := exists_common_crossing_curve_finite R hg hR (a (Classical.arbitrary J))
    (Finset.univ.image a)
  exact ⟨b, fun j => hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

end LowDimensionalTopology.Geometry.Surfaces
