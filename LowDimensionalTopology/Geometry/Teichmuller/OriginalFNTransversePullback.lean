/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseSupport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTransverseMarkedIntersection
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup

/-! A simple transverse geodesic on any actual marked realization returns
to a simple transverse geodesic on the original surface. Actual avoidance
of the other cuffs is retained by straightening, and it supplies precisely
the adjacent-pants support required in the original three-block data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

set_option backward.isDefEq.respectTransparency false in
/-- A genuine simple transverse geodesic on a convenient marked target
supplies the original simple transverse geodesic, its full free class,
the exact adjacent-pants support and its actual intersection. -/
theorem OriginalFNMarkedTransport.exists_original_transverse_of_target
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc)
    (m : MarkedRiemannSurface.{0,0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (D₁ : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D₁)
    (j : Fin (3 * g - 3)) (r : OriginalClosedGeodesic N)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → m.carrier))
    (hother : ∀ k : Fin (3 * g - 3), k ≠ j →
      Disjoint (range r.curve) (range (D₁.cuff k).curve))
    (hne : range r.curve ≠ range (D₁.cuff j).curve)
    (hmeet : (range r.curve ∩ range (D₁.cuff j).curve).Nonempty) :
    ∃ τ : OriginalClosedGeodesic M,
      Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      FreelyHomotopic ⟨m.marking.toHomeomorph.symm r.toLoop.1,
        r.toLoop.2.map m.marking.toHomeomorph.symm.continuous⟩ τ.toLoop ∧
      range τ.curve ⊆ (D₀.component (inc.copy (j, 0)).1).val ∪
        range (D₀.cuff j).curve ∪ (D₀.component (inc.copy (j, 1)).1).val ∧
      range τ.curve ≠ range (D₀.cuff j).curve ∧
      (range τ.curve ∩ range (D₀.cuff j).curve).Nonempty := by
  let e := m.marking.toHomeomorph
  let n : MarkedRiemannSurface.{0,0} m.surface := {
    carrier := X
    topology := inferInstance
    surface := R
    marking := m.marking.symm
    orientation_preserving := PreservesComplexOrientation.homeomorph_symm e m.orientation_preserving }
  have hmgenus : m.surface.HasGenus g := by
    obtain ⟨u⟩ := hgenus
    exact ⟨e.symm.trans u⟩
  have hcuff (k : Fin (3 * g - 3)) : FreelyHomotopic
      ⟨e.symm (D₁.cuff k).toLoop.1, (D₁.cuff k).toLoop.2.map e.symm.continuous⟩
      (D₀.cuff k).toLoop :=
    s30b_fh_trans (s30b_fh_symm (s30b_fh_map e.symm.continuous (t.cuff_orientation k)))
      (s30b_fh_of_eq fun u => e.symm_apply_apply ((D₀.cuff k).toLoop.2 u))
  obtain ⟨τ, hτ, hτfree, hτne, hτmeet⟩ :=
    exists_marked_simple_geodesic_intersecting_of_original_intersecting m.surface hg hmgenus N
      (D₁.cuff j) r (D₁.simple j) hr hne hmeet n M (D₀.cuff j) (D₀.simple j) (hcuff j)
  have hτother (k : Fin (3 * g - 3)) (hk : k ≠ j) :
      Disjoint (range τ.curve) (range (D₀.cuff k).curve) := by
    obtain ⟨s, _hs, hsfree, hsdis⟩ :=
      exists_marked_simple_geodesic_disjoint_of_original_disjoint m.surface R (by omega) hgenus
        N M (D₁.cuff k) r (D₁.simple k) hr (hother k hk).symm e.symm (D₀.cuff k)
          (D₀.simple k) (hcuff k)
    have htrace : range τ.curve = range s.curve := τ.trace_eq_of_freelyHomotopic_general s
      (s30b_fh_trans (s30b_fh_symm hτfree) hsfree)
    rw [htrace]
    exact hsdis.symm
  exact ⟨τ, hτ, hτfree, D₀.transverse_trace_subset_adjacent j τ hτother hτmeet, hτne, hτmeet⟩

end LowDimensionalTopology.Geometry.Teichmuller
