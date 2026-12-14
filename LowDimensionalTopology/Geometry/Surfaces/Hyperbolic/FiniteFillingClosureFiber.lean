module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.InjectiveChamberClosureFiber
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeRegularCutAdjacentBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingLiftInjective

/-! At most two boundary copies over an ordinary point of an actual finite filling graph. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A point belonging to exactly one member of a finite actual geodesic
family has a genuine isolated line germ in the covering plane. Other
members may intersect that line away from this point. -/
theorem HyperbolicSurfaceModel.halfPlane_cut_line_germ_of_unique_trace
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (u : ℍ) (hu : ∃! C : Set X, C ∈ L ∧ M.halfPlaneCover u ∈ C) :
    ∃ l : HalfPlaneLine, l.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) ∧
      ∃ O : Set ℍ, IsOpen O ∧ u ∈ O ∧
        O ∩ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) = O ∩ l.carrier := by
  classical
  let := R.t2Space
  obtain ⟨C, ⟨hCL, huC⟩, hunique⟩ := hu
  obtain ⟨q, hq, htrace⟩ := hgeo C hCL
  obtain ⟨l, O₀, hO₀, huO₀, _hlO₀, hO₀l⟩ :=
    q.trace_preimage_isolated_line hq u (htrace.symm ▸ huC)
  have hother : IsCompact (⋃₀ ((L : Set (Set X)) \ {C})) :=
    L.finite_toSet.sdiff.isCompact_sUnion (fun D hD => by
      obtain ⟨r, _hr, rfl⟩ := hgeo D hD.1
      exact r.isCompact_trace)
  let V := M.halfPlaneCover ⁻¹' (⋃₀ ((L : Set (Set X)) \ {C}))ᶜ
  have hV : IsOpen V := hother.isClosed.isOpen_compl.preimage
    M.halfPlaneCover_covering.continuous
  have huV : u ∈ V := by
    rintro ⟨D, hD, huD⟩
    exact hD.2 (mem_singleton_iff.mpr (hunique D ⟨hD.1, huD⟩))
  have hlC (w : ℍ) (hw : w ∈ l.carrier) : M.halfPlaneCover w ∈ C := by
    have hh : w ∈ O₀ ∩ M.halfPlaneCover ⁻¹' range q.curve := hO₀l.symm ▸ hw
    exact htrace ▸ hh.2
  have hlK : l.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) :=
    fun w hw => mem_sUnion.mpr ⟨C, hCL, hlC w hw⟩
  refine ⟨l, hlK, O₀ ∩ V, hO₀.inter hV, ⟨huO₀, huV⟩, ?_⟩
  apply subset_antisymm
  · rintro w ⟨hwO, D, hDL, hwD⟩
    have hwC : M.halfPlaneCover w ∈ C := by
      by_cases he : D = C
      · exact he ▸ hwD
      · exact (hwO.2 (mem_sUnion.mpr
          ⟨D, ⟨hDL, by simpa only [mem_singleton_iff] using he⟩, hwD⟩)).elim
    exact ⟨hwO, hO₀l ▸ ⟨hwO.1, htrace.symm ▸ hwC⟩⟩
  · rintro w ⟨hwO, hwl⟩
    exact ⟨hwO, hlK hwl⟩

/-- Injectivity on the actual lifted chamber bounds its closure fibre by
two over each original point lying on exactly one cutting geodesic. -/
theorem HyperbolicSurfaceModel.encard_lift_closure_fiber_le_two_of_injOn
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (z : M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ)
    (hinj : InjOn M.halfPlaneCover (connectedComponentIn
      (M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) z.val))
    (x : X) (hx : ∃! C : Set X, C ∈ L ∧ x ∈ C) :
    (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) z.val) ∩
      M.halfPlaneCover ⁻¹' {x}).encard ≤ 2 := by
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  obtain ⟨l, hlK, O, hO, huO, hOK⟩ := M.halfPlane_cut_line_germ_of_unique_trace L hgeo u
    (by simpa only [hu] using hx)
  have hbound := M.encard_closure_fiber_le_adjacent (⋃₀ (L : Set (Set X))) z hinj u
  rw [hu] at hbound
  exact hbound.trans (encard_nativeCutAdjacentComponents_le_two_of_line_germ
    _ l hlK u O hO huO hOK)

/-- For an actual finite filling geodesic graph the two-copy bound has no
extra injectivity premise: convexity and absence of essential circles supply it. -/
theorem HyperbolicSurfaceModel.encard_filling_lift_closure_fiber_le_two
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ)
    (z : M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ)
    (x : X) (hx : ∃! C : Set X, C ∈ L ∧ x ∈ C) :
    (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) z.val) ∩
      M.halfPlaneCover ⁻¹' {x}).encard ≤ 2 := by
  apply M.encard_lift_closure_fiber_le_two_of_injOn L hgeo z _ x hx
  exact M.injOn_filling_lift_component (L : Set (Set X))
    (fun C hC => by obtain ⟨q, _hq, ht⟩ := hgeo C hC; exact ⟨q, ht⟩) hno z

end LowDimensionalTopology.Geometry.Surfaces
