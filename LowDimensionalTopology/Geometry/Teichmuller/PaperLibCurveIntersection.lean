/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the filling-network theorem of The PaperLib contributors,
PaperLib/LowDimTopology/MappingClassGroup/SimpleCurveIntersection.lean,
https://github.com/google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
The original references to Buser and Farb--Margalit remain in the copied
source and its bibliographic annotations.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibCircleLifts

/-! # Unavoidable intersections for the original unoriented circle classes

The filling-network theorem supplies a simple crossing axis. Its actual
primitive circle is constructed separately. Full homotopy lifts then prove
intersection for every pair of representatives in the original free classes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
open Surfaces

/-- Transversely crossing axes force every pair of continuous equivariant
curves with these same actual deck elements to intersect. -/
theorem equivariant_curves_intersect {g : ℕ} (hg : 2 ≤ g)
    {a b : hyperbolicSurfaceGroup hg} (ha : a ≠ 1) (hb : b ≠ 1)
    (hx : _root_.Fuchsian.AxesIntersect a b)
    (c d : C(ℝ, ℍ))
    (hc : ∀ t : ℝ, c (t + 1) = a • c t)
    (hd : ∀ t : ℝ, d (t + 1) = b • d t) :
    (range c ∩ range d).Nonempty := by
  let hha := isHyperbolic_hyperbolicSurfaceGroup hg ha
  let hhb := isHyperbolic_hyperbolicSurfaceGroup hg hb
  obtain ⟨hne, hmeet⟩ := (_root_.Fuchsian.axesIntersect_iff hha hhb).mp hx
  have hfp : Disjoint ({repellingFixedPoint hha, attractingFixedPoint hha} : Set (OnePoint ℝ))
      {repellingFixedPoint hhb, attractingFixedPoint hhb} := by
    rw [Set.disjoint_left]
    intro ξ hξa hξb
    have hcomm := (commute_and_eq_fixedPoints_of_shared_fixedPoint (hyperbolicSurfaceGroup hg)
      ha hb ((smul_eq_self_iff_of_isHyperbolic hha ξ).mpr hξa)
        ((smul_eq_self_iff_of_isHyperbolic hhb ξ).mpr hξb)).1
    exact not_commute_of_axes_inter hha hhb hne (congrArg Subtype.val hcomm)
  by_contra hnone
  have hdis : Disjoint (range c) (range d) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnone)
  have hsep := ((areUltraparallel_iff_disjoint _ _).mp
    (areUltraparallel_of_disjoint_equivariant_curves hha hhb hfp
      c.continuous hc d.continuous hd hdis)).1
  exact hmeet.ne_empty (Set.disjoint_iff_inter_eq_empty.mp hsep)

/-- Every original essential simple free class on the actual standard closed
surface has a second original class that intersects it for ALL representatives. -/
theorem unavoidable_duals {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialSimpleFreeClass (HyperbolicSurface hg)) :
    ∃ β : EssentialSimpleFreeClass (HyperbolicSurface hg),
      ∀ c d : EssentialSimpleCircle (HyperbolicSurface hg),
        c.freeClass = α → d.freeClass = β → (range c.val ∩ range d.val).Nonempty := by
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep α
  obtain ⟨F, a, ha, hF, hFper⟩ := exists_nontrivial_equivariant_circle_lift hg c₀
  let word := hyperbolicSurfaceGroupMulEquiv hg a
  have hw : word ≠ 1 := fun h => ha
    ((hyperbolicSurfaceGroupMulEquiv hg).injective (h.trans (map_one _).symm))
  obtain ⟨v, hv, hx⟩ :=
    PaperLib.Fuchsian.TeichmullerSpace.exists_simpleElt_axesIntersect_of_ne_one
      (_root_.Fuchsian.TeichmullerSpace.basepoint hg) hw
  let b := (hyperbolicSurfaceGroupMulEquiv hg).symm v
  rw [_root_.Fuchsian.TeichmullerSpace.isSimpleElt_def] at hv
  obtain ⟨hvne, hsimple⟩ := hv
  have hb : b ≠ 1 := fun h => hvne
    (by simpa [b] using congrArg (hyperbolicSurfaceGroupMulEquiv hg) h)
  have hs : IsSimpleAxis (hyperbolicSurfaceGroup hg)
      (isHyperbolic_hyperbolicSurfaceGroup hg hb) := hsimple
  have hx' : _root_.Fuchsian.AxesIntersect b a := by
    simpa only [_root_.Fuchsian.TeichmullerSpace.axesIntersect_iff_basepoint,
      _root_.Fuchsian.basepointRep_apply, word, b, MulEquiv.symm_apply_apply] using hx
  obtain ⟨d₀, δ, G, hδ, hG, hGper, haxis⟩ := exists_essential_circle_of_simple_axis hg hb hs
  have hδa : _root_.Fuchsian.AxesIntersect δ a := by
    rw [_root_.Fuchsian.axesIntersect_iff (isHyperbolic_hyperbolicSurfaceGroup hg hδ)
      (isHyperbolic_hyperbolicSurfaceGroup hg ha), haxis]
    exact (_root_.Fuchsian.axesIntersect_iff (isHyperbolic_hyperbolicSurfaceGroup hg hb)
      (isHyperbolic_hyperbolicSurfaceGroup hg ha)).mp hx'
  refine ⟨d₀.freeClass, ?_⟩
  intro c d hc hd
  obtain ⟨c', hcrange, hchom⟩ := exists_oriented_representative c c₀ (hc.trans hc₀.symm)
  obtain ⟨d', hdrange, hdhom⟩ := exists_oriented_representative d d₀ hd
  obtain ⟨F', hF', hF'per⟩ := lift_homotopy_same_deck hg hF hFper hchom.symm
  obtain ⟨G', hG', hG'per⟩ := lift_homotopy_same_deck hg hG hGper hdhom.symm
  obtain ⟨z, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
    equivariant_curves_intersect hg ha hδ hδa.symm F' G' hF'per hG'per
  rw [← hcrange, ← hdrange]
  refine ⟨hyperbolicSurfaceProj hg z, ⟨Circle.exp (2 * Real.pi * s), ?_⟩,
    ⟨Circle.exp (2 * Real.pi * t), ?_⟩⟩
  · rw [← hF', hs]
  · rw [← hG', ht]

end LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
