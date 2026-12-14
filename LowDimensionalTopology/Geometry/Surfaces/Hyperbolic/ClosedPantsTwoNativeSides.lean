/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCompletedCuffs
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NativeHalfPlaneComponents

/-!
# Exactly two genuine native cut chambers at an actual cuff point

At a point of an isolated complete cut line the universal half-plane has
exactly two actual complement components whose closures contain the point.
Both are produced from the two strict sides in a small ball. The whole line
separates them globally. This statement counts native chambers before taking
the exact stabilizer quotient, so the two sides stay distinct in a self-gluing.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- All actual complementary native chambers incident to one point. -/
def nativeCutAdjacentComponents (K : Set ℍ) (u : ℍ) : Set (Set ℍ) :=
  {C | ∃ v ∈ Kᶜ, connectedComponentIn Kᶜ v = C ∧ u ∈ closure C}

/-- An isolated whole native geodesic line has exactly two adjacent actual
cut chambers. The cut away from its isolating neighborhood is unrestricted. -/
theorem nativeCutAdjacentComponents_eq_pair
    (K : Set ℍ) (l : HalfPlaneLine) (hlK : l.carrier ⊆ K)
    (u : ℍ) (hul : u ∈ l.carrier) (O : Set ℍ) (hO : IsOpen O) (huO : u ∈ O)
    (hOK : O ∩ K = l.carrier) :
    ∃ C₀ C₁ : Set ℍ, C₀ ≠ C₁ ∧ nativeCutAdjacentComponents K u = {C₀, C₁} := by
  classical
  obtain ⟨m, t, hm, hline⟩ := l.klein_affine_equation
  let f : ℍ → ℝ := fun w => inner ℝ m (halfPlaneKleinCoordinate w)
  have hf : Continuous f := continuous_const.inner isOpenEmbedding_halfPlaneKleinCoordinate.continuous
  have hfu : f u = t := (hline u).mp hul
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds huO)
  let B := Metric.ball u r
  let S₀ : Set ℍ := {w | f w < t}
  let S₁ : Set ℍ := {w | t < f w}
  let A₀ := B ∩ S₀
  let A₁ := B ∩ S₁
  have hS₀ : IsOpen S₀ := isOpen_lt hf continuous_const
  have hS₁ : IsOpen S₁ := isOpen_lt continuous_const hf
  have hucl₀ : u ∈ closure S₀ := by
    rw [show S₀ = {w : ℍ | inner ℝ m (halfPlaneKleinCoordinate w) < t} from rfl,
      native_support_cut_closure hm]
    exact hfu.le
  have hucl₁ : u ∈ closure S₁ := by
    have he : S₁ = {w : ℍ | inner ℝ (-m) (halfPlaneKleinCoordinate w) < -t} := by
      ext w
      simp only [S₁, f, mem_ofPred_eq, inner_neg_left, neg_lt_neg_iff]
    rw [he, native_support_cut_closure (neg_ne_zero.mpr hm)]
    change inner ℝ (-m) (halfPlaneKleinCoordinate u) ≤ -t
    rw [inner_neg_left]
    exact neg_le_neg hfu.ge
  have huA₀ : u ∈ closure A₀ := Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hr, hucl₀⟩
  have huA₁ : u ∈ closure A₁ := Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hr, hucl₁⟩
  obtain ⟨v₀, hv₀⟩ := Set.Nonempty.of_closure ⟨u, huA₀⟩
  obtain ⟨v₁, hv₁⟩ := Set.Nonempty.of_closure ⟨u, huA₁⟩
  have hc₀ : HConvex S₀ := by
    rw [show S₀ = openHHalfPlane l v₀ from
      (native_open_halfPlane_eq_lt l m t hline v₀ hv₀.2).symm]
    exact openHHalfPlane_hConvex l v₀ (fun h => hv₀.2.ne ((hline v₀).mp h))
  have hc₁ : HConvex S₁ := by
    rw [show S₁ = openHHalfPlane l v₁ from
      (native_open_halfPlane_eq_gt l m t hline v₁ hv₁.2).symm]
    exact openHHalfPlane_hConvex l v₁ (fun h => hv₁.2.ne' ((hline v₁).mp h))
  have hA₀c : IsPreconnected A₀ := HConvex.isPreconnected (by
    intro a ha b hb w hw
    exact ⟨hConvex_metric_ball u r a ha.1 b hb.1 hw, hc₀ a ha.2 b hb.2 hw⟩)
  have hA₁c : IsPreconnected A₁ := HConvex.isPreconnected (by
    intro a ha b hb w hw
    exact ⟨hConvex_metric_ball u r a ha.1 b hb.1 hw, hc₁ a ha.2 b hb.2 hw⟩)
  have hA₀K : A₀ ⊆ Kᶜ := by
    intro w hw hwK
    exact hw.2.ne ((hline w).mp (hOK ▸ (show w ∈ O ∩ K from ⟨hrO hw.1, hwK⟩)))
  have hA₁K : A₁ ⊆ Kᶜ := by
    intro w hw hwK
    exact hw.2.ne' ((hline w).mp (hOK ▸ (show w ∈ O ∩ K from ⟨hrO hw.1, hwK⟩)))
  let C₀ := connectedComponentIn Kᶜ v₀
  let C₁ := connectedComponentIn Kᶜ v₁
  have hA₀C : A₀ ⊆ C₀ := hA₀c.subset_connectedComponentIn hv₀ hA₀K
  have hA₁C : A₁ ⊆ C₁ := hA₁c.subset_connectedComponentIn hv₁ hA₁K
  have hcover : Kᶜ ⊆ S₀ ∪ S₁ := by
    intro w hw
    have hne : f w ≠ t := fun h => hw (hlK ((hline w).mpr h))
    exact (lt_or_gt_of_ne hne).imp id id
  have hSdis : Disjoint S₀ S₁ := disjoint_left.mpr fun w h₀ h₁ =>
    lt_asymm (show f w < t from h₀) (show t < f w from h₁)
  have hC₀side : C₀ ⊆ S₀ := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset hS₀ hS₁ hSdis
      ((connectedComponentIn_subset Kᶜ v₀).trans hcover) with h | h
    · exact h
    · exact False.elim (lt_asymm (show f v₀ < t from hv₀.2)
        (show t < f v₀ from h (mem_connectedComponentIn (hA₀K hv₀))))
  have hC₁side : C₁ ⊆ S₁ := by
    rcases isPreconnected_connectedComponentIn.subset_or_subset hS₀ hS₁ hSdis
      ((connectedComponentIn_subset Kᶜ v₁).trans hcover) with h | h
    · exact False.elim (lt_asymm (show f v₁ < t from h (mem_connectedComponentIn (hA₁K hv₁)))
        (show t < f v₁ from hv₁.2))
    · exact h
  have hne : C₀ ≠ C₁ := by
    intro he
    have h₀ : v₁ ∈ S₀ := hC₀side (he.symm ▸ mem_connectedComponentIn (hA₁K hv₁))
    exact lt_asymm (show f v₁ < t from h₀) (show t < f v₁ from hv₁.2)
  refine ⟨C₀, C₁, hne, ?_⟩
  ext C
  constructor
  · rintro ⟨v, hvK, hvC, huC⟩
    obtain ⟨w, hwB, hwC⟩ := mem_closure_iff.mp huC B Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hwK : w ∈ Kᶜ := connectedComponentIn_subset Kᶜ v (hvC.symm ▸ hwC)
    rcases hcover hwK with hw₀ | hw₁
    · have hwC₀ := hA₀C ⟨hwB, hw₀⟩
      exact Or.inl ((hvC.symm.trans (connectedComponentIn_eq (hvC.symm ▸ hwC))).trans
        (connectedComponentIn_eq hwC₀).symm)
    · have hwC₁ := hA₁C ⟨hwB, hw₁⟩
      exact Or.inr ((hvC.symm.trans (connectedComponentIn_eq (hvC.symm ▸ hwC))).trans
        (connectedComponentIn_eq hwC₁).symm)
  · rintro (rfl | rfl)
    · exact ⟨v₀, hA₀K hv₀, rfl, closure_mono hA₀C huA₀⟩
    · exact ⟨v₁, hA₁K hv₁, rfl, closure_mono hA₁C huA₁⟩

/-- The entire actual native adjacent-chamber family has cardinality two. -/
theorem nativeCutAdjacentComponents_ncard
    (K : Set ℍ) (l : HalfPlaneLine) (hlK : l.carrier ⊆ K)
    (u : ℍ) (hul : u ∈ l.carrier) (O : Set ℍ) (hO : IsOpen O) (huO : u ∈ O)
    (hOK : O ∩ K = l.carrier) : (nativeCutAdjacentComponents K u).ncard = 2 := by
  obtain ⟨C₀, C₁, hne, heq⟩ := nativeCutAdjacentComponents_eq_pair K l hlK u hul O hO huO hOK
  rw [heq, Set.ncard_pair hne]

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

/-- At any actual lifted cuff point of the original finite geodesic cut
there are exactly two genuine adjacent complementary native chambers. -/
theorem HyperbolicSurfaceModel.geodesicCut_native_adjacent_components_ncard
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ ⋃₀ L) :
    (nativeCutAdjacentComponents (M.halfPlaneCover ⁻¹' ⋃₀ L) u).ncard = 2 := by
  obtain ⟨l, O, hO, huO, _hlO, hOK⟩ := M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u hu
  have hlK : l.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ L := fun _ hw =>
    ((hOK.symm ▸ hw) : _ ∈ O ∩ M.halfPlaneCover ⁻¹' ⋃₀ L).2
  have hul : u ∈ l.carrier := hOK ▸ ⟨huO, hu⟩
  exact nativeCutAdjacentComponents_ncard _ l hlK u hul O hO huO hOK

end LowDimensionalTopology.Geometry.Surfaces
