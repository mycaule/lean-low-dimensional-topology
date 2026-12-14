/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedSurfaceFiniteDiscAvoidance
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsCurves
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic

/-! Positive topological genus supplies an actual essential embedded circle
with nonempty complement. Finite actual closed caps can be avoided by an
ambient homeomorphism while retaining essentiality in the same capped surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- The original parametrized essential-circle predicate follows from
the actual essential embedded-circle image, retaining precisely that image. -/
theorem exists_essentialSimpleCircle_of_essential_curve_set
    {X : Type} [TopologicalSpace X] (T : Set X)
    (hT : TopologicalSpace.IsEssentialSimpleClosedCurve T) :
    ∃ c : EssentialSimpleCircle X, range c.val = T := by
  obtain ⟨φ⟩ := hT.1
  let f : C(Circle, X) := ⟨fun z => (φ z).val, continuous_subtype_val.comp φ.continuous⟩
  have hnon : ¬ f.Nullhomotopic := by
    rintro ⟨x, hx⟩
    apply hT.2
    refine ⟨x, ?_⟩
    have hh := hx.comp (ContinuousMap.Homotopic.refl (⟨φ.symm, φ.symm.continuous⟩ : C(T, Circle)))
    have he : f.comp ⟨φ.symm, φ.symm.continuous⟩ = ContinuousMap.subtypeVal T := by
      ext y
      exact congrArg Subtype.val (φ.apply_symm_apply y)
    rw [he] at hh
    exact hh
  refine ⟨⟨f, fun x y h => φ.injective (Subtype.ext h), hnon⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (φ z).property
  · intro hx
    exact ⟨φ.symm ⟨x, hx⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)⟩

/-- Every surface with positive genuine handle genus has an actual
essential embedded circle whose image is not the whole surface. -/
theorem HasTopologicalGenus.exists_essential_circle_with_nonempty_complement
    {X : Type} [TopologicalSpace X] {g : ℕ}
    (hgenus : HasTopologicalGenus X g) (hg : 0 < g) :
    ∃ c : EssentialSimpleCircle X, (range c.val)ᶜ.Nonempty := by
  classical
  by_cases hgone : g = 1
  · subst g
    obtain ⟨F₀⟩ := hasTopologicalGenus_one_iff.mp hgenus
    let E : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
    let F := F₀.trans (Homeomorph.prodCongr E E)
    obtain ⟨c, hc⟩ := exists_essentialSimpleCircle_of_essential_curve_set _
      TopologicalSpace.isEssentialSimpleClosedCurve_torusMeridianCurve
    refine ⟨c.mapHomeomorph F.symm, F.symm (1, -1), ?_⟩
    rintro ⟨z, hz⟩
    have hx : ((1 : Circle), (-1 : Circle)) ∈ range c.val := by
      exact ⟨z, F.symm.injective hz⟩
    rw [hc, TopologicalSpace.mem_torusMeridianCurve_iff] at hx
    exact Circle.neg_ne_self 1 hx
  · have hg₂ : 2 ≤ g := by omega
    obtain ⟨F₀⟩ := hgenus
    let F : X ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg₂ := by
      cases g with
      | zero => omega
      | succ g => exact F₀.trans (PaperLibBaer.originalPolygonHomeomorphHyperbolicSurface hg₂)
    let i : Fin (3 * g - 3) := ⟨0, by omega⟩
    let j : Fin (3 * g - 3) := ⟨1, by omega⟩
    let c := paperLibStandardPantsCircle hg₂ i
    let d := paperLibStandardPantsCircle hg₂ j
    have hij : i ≠ j := by intro h; have hh := congrArg Fin.val h; dsimp only [i, j] at hh; omega
    have hdis := paperLibStandardPantsCircle_disjoint hg₂ i j hij
    refine ⟨c.mapHomeomorph F.symm, F.symm (d.val 1), ?_⟩
    rintro ⟨z, hz⟩
    exact disjoint_left.mp hdis ⟨z, F.symm.injective hz⟩ (mem_range_self 1)

/-- Positive genus gives an embedded circle in the complement of all
specified genuine caps which remains essential after every cap is filled. -/
theorem HasTopologicalGenus.exists_essential_circle_avoiding_caps
    {X : Type} [TopologicalSpace X] [ConnectedSpace X] {g : ℕ}
    (hgenus : HasTopologicalGenus X g) (hg : 0 < g)
    (hX : GraphMinor.Surface.IsClosedSurface X) (n : ℕ) (A : Fin n → Set X)
    (hA : ∀ i, GraphMinor.Surface.IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ c : EssentialSimpleCircle X, range c.val ⊆ (⋃ i, A i)ᶜ := by
  obtain ⟨c, hc⟩ := hgenus.exists_essential_circle_with_nonempty_complement hg
  exact exists_essential_circle_avoiding_finite_closed_discs hX n A hA hdis c hc

end LowDimensionalTopology.Geometry.Surfaces
