/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPositiveSmoothMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGenusOnePositiveMarking
public import LowDimensionalTopology.Geometry.Teichmuller.GenusZeroSmoothMarking
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTargetUniverse

/-! Full original positive smooth markability. The small-carrier results
are transferred through actual analytic homeomorphisms and their pulled-back
original atlases. Both original carriers, their independent universes, and
all genera are retained. No prescribed-map smoothing statement is asserted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
universe u v

/-- Every two original closed Riemann surfaces of the same native handle
genus have a positive real smooth equivalence. Both carriers and their
original complex atlases are unchanged, in arbitrary independent universes. -/
theorem exists_positive_smooth_equiv_of_same_genus
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hR : R.HasGenus g) (hS : S.HasGenus g) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph := by
  let : Small.{0} X := R.carrier_small
  let : Small.{0} Y := S.carrier_small
  let e : Shrink.{0} X ≃ₜ X := (Shrink.homeomorph X).symm
  let f : Shrink.{0} Y ≃ₜ Y := (Shrink.homeomorph Y).symm
  let R₀ := R.pullbackHomeomorph e
  let S₀ := S.pullbackHomeomorph f
  have hR₀ : R₀.HasGenus g := ⟨e.trans (Classical.choice hR)⟩
  have hS₀ : S₀.HasGenus g := ⟨f.trans (Classical.choice hS)⟩
  have hex : ∃ F₀ : SmoothSurfaceEquiv R₀.toRiemannSurface S₀.toRiemannSurface,
      PreservesComplexOrientation R₀.toRiemannAtlas S₀.toRiemannAtlas F₀.toHomeomorph := by
    by_cases hg₀ : g = 0
    · subst g
      obtain ⟨F₀, hF₀, _ha, _hai⟩ := genus_zero_exists_positive_smooth_equiv R₀ S₀ hR₀ hS₀
      exact ⟨F₀, hF₀⟩
    by_cases hg₁ : g = 1
    · subst g
      exact genus_one_exists_positive_smooth_equiv R₀ S₀ hR₀ hS₀
    exact higher_genus_exists_positive_smooth_equiv R₀ S₀ (by omega : 1 < g) hR₀ hS₀
  obtain ⟨F₀, hF₀⟩ := hex
  have he : RiemannAnalyticMap R₀.toRiemannAtlas R.toRiemannAtlas e := R.pullbackHomeomorph_analytic e
  have hf : RiemannAnalyticMap S₀.toRiemannAtlas S.toRiemannAtlas f := S.pullbackHomeomorph_analytic f
  let E : SmoothSurfaceEquiv R₀.toRiemannSurface R.toRiemannSurface :=
    .ofConformalHomeomorph R₀.toRiemannSurface R.toRiemannSurface e he
  let G : SmoothSurfaceEquiv S₀.toRiemannSurface S.toRiemannSurface :=
    .ofConformalHomeomorph S₀.toRiemannSurface S.toRiemannSurface f hf
  have hE : PreservesComplexOrientation R₀.toRiemannAtlas R.toRiemannAtlas E.toHomeomorph :=
    SmoothSurfaceEquiv.ofConformalHomeomorph_preservesComplexOrientation
      R₀.toRiemannSurface R.toRiemannSurface e he
  have hG : PreservesComplexOrientation S₀.toRiemannAtlas S.toRiemannAtlas G.toHomeomorph :=
    SmoothSurfaceEquiv.ofConformalHomeomorph_preservesComplexOrientation
      S₀.toRiemannSurface S.toRiemannSurface f hf
  refine ⟨E.symm.trans (F₀.trans G), ?_⟩
  exact (hG.comp hF₀ F₀.toHomeomorph.continuous).comp
    (PreservesComplexOrientation.homeomorph_symm E.toHomeomorph hE) E.toHomeomorph.symm.continuous

/-- The unchanged original same-universe positive smooth markability
proposition holds for every fixed original closed reference surface. -/
theorem positiveSmoothMarkability_proved
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    ∀ {Y : Type u} [TopologicalSpace Y] (S : ClosedRiemannSurface Y) (g : ℕ),
      R.HasGenus g → S.HasGenus g →
        ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
          PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph := by
  intro Y _ S g hR hS
  exact exists_positive_smooth_equiv_of_same_genus R S hR hS

end LowDimensionalTopology.Geometry.Teichmuller
