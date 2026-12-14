/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ConnectedFillingGraph
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection

/-! Propagating a property of simple free classes across positive intersections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR hGeom

/-- Any property preserved by crossing propagates to every simple free class.
The induction uses a finite connected graph of actual geodesic traces. -/
theorem simple_class_crossing_induction (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (P : A₀ → Prop) (hex : ∃ a, P a)
    (step : ∀ a b, P a → 0 < ι a b → P b) : ∀ a, P a := by
  classical
  let := R.t2Space
  let := R.compactSpace
  obtain ⟨L, hgeo, _, _, _, hfill⟩ := exists_finite_geodesic_filling_graph R hg hR hGeom M
  have hno := not_essential_circle_subset_filling_complement R hg hR M L hgeo hfill
  rw [← Set.sUnion_eq_biUnion] at hno
  have hpre := M.preconnected_filling_graph R L hgeo hno
  choose q hq hqC using fun C : L => hgeo C.val C.property
  choose c hc _ using fun C : L => (q C).exists_essentialSimpleCircle (hq C)
  let a (C : L) := (c C).freeClass
  have hcross (C D : L) (hne : C ≠ D) (hint : (C.val ∩ D.val).Nonempty) :
      0 < ι (a C) (a D) := by
    have hn : range (q C).curve ≠ range (q D).curve := by
      rw [hqC, hqC]
      exact fun h => hne (Subtype.ext h)
    rw [show ι (a C) (a D) = _ from
      ((q C).intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom (q D)
        (hq C) (hq D) hn (c C) (c D) (hc C) (hc D)).symm]
    exact (Set.ncard_pos ((q C).finite_inter_of_trace_ne _ hn)).mpr (by rwa [hqC, hqC])
  have hpart (b : A₀) : ∃ C : L, 0 < ι b (a C) := by
    obtain ⟨r, d, hr, hd, rfl⟩ := choose_simple_representative R hg hR M b
    obtain ⟨B, hB, hn, hi⟩ := hfill r hr
    let C : L := ⟨B, hB⟩
    have he : range (q C).curve = B := hqC C
    have hne : range r.curve ≠ range (q C).curve := by rwa [he]
    refine ⟨C, ?_⟩
    unfold a
    rw [← r.intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom (q C)
      hr (hq C) hne d (c C) hd (hc C)]
    exact (Set.ncard_pos (r.finite_inter_of_trace_ne _ hne)).mpr (by rwa [he])
  let K (p : L → Prop) := ⋃ C : L, ⋃ _ : p C, C.val
  let T (C : L) := P (a C)
  let V (C : L) := ¬ T C
  have hcl (p : L → Prop) : IsClosed (K p) := isClosed_iUnion_of_finite fun C =>
    isClosed_iUnion_of_finite fun _ => (hqC C) ▸ (q C).isCompact_trace.isClosed
  have hsub : ⋃₀ (L : Set (Set X)) ⊆ K T ∪ K V := by
    rintro x ⟨B, hB, hx⟩
    let C : L := ⟨B, hB⟩
    exact (Classical.em (T C)).imp
      (fun h => mem_iUnion₂.mpr ⟨C, h, hx⟩) (fun h => mem_iUnion₂.mpr ⟨C, h, hx⟩)
  have hd : Disjoint (K T) (K V) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hy
    exact hD (step _ _ hC (hcross C D (fun h => hD (h ▸ hC)) ⟨x, hxC, hxD⟩))
  have h₀ (C : L) : (q C).curve 0 ∈ C.val := (hqC C) ▸ mem_range_self _
  have hall : ⋃₀ (L : Set (Set X)) ⊆ K T := by
    have hC : IsClosed (⋃₀ (L : Set (Set X))) := (L.finite_toSet.isCompact_sUnion (by
      intro B hB
      obtain ⟨r, _, rfl⟩ := hgeo B hB
      exact r.isCompact_trace)).isClosed
    apply ((isPreconnected_iff_subset_of_fully_disjoint_closed hC).mp hpre
      _ _ (hcl T) (hcl V) hsub hd).resolve_right
    intro h
    obtain ⟨b, hb⟩ := hex
    obtain ⟨C, hC⟩ := hpart b
    exact disjoint_left.mp hd (mem_iUnion₂.mpr ⟨C, step _ _ hb hC, h₀ C⟩)
      (h ⟨C.val, C.property, h₀ C⟩)
  intro b
  obtain ⟨C, hC⟩ := hpart b
  apply step (a C) b _ (by rwa [geometricIntersectionNumber_symm])
  by_contra h
  exact disjoint_left.mp hd (hall ⟨C.val, C.property, h₀ C⟩)
    (mem_iUnion₂.mpr ⟨C, h, h₀ C⟩)

end LowDimensionalTopology.Geometry.Surfaces
