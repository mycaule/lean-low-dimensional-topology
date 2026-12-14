/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the proved hyperbolic Kneser bound of Google DeepMind's formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94, through the project-local
PantsGeodesic.lean adaptation. The finiteness conclusions concern the
project's original carriers, curve maps and geodesic families.
See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerCurveRange
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsGeodesics
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
public import Mathlib.Data.Set.Card

/-!
# Finiteness of actual original closed-surface curve families

PaperLib's Kneser bound applies to finite disjoint ambient curve classes
on its standard closed hyperbolic surface. Actual original nonparallel
circle maps give distinct such classes after a genuine homeomorphism.
Applying the same numerical bound to every finite subfamily excludes an
infinite original family. In particular every original maximal disjoint
simple-geodesic system is finite. The exact `3g - 3` count and the type or
number of its complement components are not conclusions here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic

/-- The finite Kneser bound holds for arbitrary actual original circle
families with disjoint images and distinct unoriented free classes. -/
theorem original_indexed_multicurve_card_le_kneser
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {ι : Type} [Fintype ι] (c : ι → EssentialSimpleCircle X)
    (hclass : Function.Injective (fun i => (c i).freeClass))
    (hdis : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val))) :
    Fintype.card ι ≤ 1 + 2 * (4 * g) ^ 2 := by
  classical
  let e := originalHomeomorphPaperLibGeodesicSurface R hg hgenus
  let d (i : ι) := (c i).mapHomeomorph e
  let α (i : ι) : TopologicalSpace.EssentialCurveClass (TopologicalSpace.HyperbolicSurface g hg) :=
    TopologicalSpace.EssentialCurveClass.mk (range (d i).val)
      (PaperLibBaer.isEssentialSimpleClosedCurve_range (d i))
  have hα : Function.Injective α := by
    intro i j hij
    have hfree : (d i).freeClass = (d j).freeClass :=
      PaperLibBaer.freeClass_eq_of_ambientlyIsotopic_range (d i) (d j)
        (TopologicalSpace.EssentialCurveClass.mk_eq_mk_iff.mp hij)
    exact hclass ((essentialSimpleFreeClassEquiv e).injective hfree)
  have hd : Pairwise (fun i j => Disjoint (range (d i).val) (range (d j).val)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨s, hs⟩ ⟨t, ht⟩
    have hst : (c i).val s = (c j).val t := e.injective (hs.trans ht.symm)
    exact Set.disjoint_left.mp (hdis hij) (mem_range_self s) ⟨t, hst.symm⟩
  let P : Finset (TopologicalSpace.EssentialCurveClass (TopologicalSpace.HyperbolicSurface g hg)) :=
    Finset.univ.image α
  let f : ι → P := fun i => ⟨α i, by simp [P]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact hα (congrArg Subtype.val hij)
    · intro a
      obtain ⟨i, _hi, hia⟩ := Finset.mem_image.mp a.property
      exact ⟨i, Subtype.ext hia⟩
  let E : ι ≃ P := Equiv.ofBijective f hf
  have hP : TopologicalSpace.IsDisjointCurveSystem P := by
    refine ⟨fun a => range (d (E.symm a)).val, ?_, ?_⟩
    · intro a
      refine ⟨PaperLibBaer.isEssentialSimpleClosedCurve_range (d (E.symm a)), ?_⟩
      exact congrArg Subtype.val (E.apply_symm_apply a)
    · intro a b hab
      exact hd (fun h => hab (E.symm.injective h))
  have hbound := TopologicalSpace.card_le_of_isDisjointCurveSystem_hyperbolic hg hP
  have hcard : P.card = Fintype.card ι := by
    dsimp only [P]
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ]
  rwa [hcard] at hbound

/-- Every arbitrary actual nonparallel multicurve on the original closed
genus-at-least-two surface is finite. Its definition permits infinite
families; finiteness is proved from the uniform bound on finite subsets. -/
theorem original_isMulticurve_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {C : Set (EssentialSimpleCircle X)} (hC : IsMulticurve C) : C.Finite := by
  classical
  by_contra hnot
  let N := 1 + 2 * (4 * g) ^ 2
  obtain ⟨D, hDC, hDfin, hDcard⟩ := (show C.Infinite from hnot).exists_subset_ncard_eq (N + 1)
  let : Fintype D := hDfin.fintype
  have hclass : Function.Injective (fun c : D => c.val.freeClass) := by
    intro c d hcd
    exact Subtype.ext (hC.2 (hDC c.property) (hDC d.property) hcd)
  have hdis : Pairwise (fun c d : D => Disjoint (range c.val.val) (range d.val.val)) := by
    intro c d hcd
    exact hC.1 (hDC c.property) (hDC d.property) (fun h => hcd (Subtype.ext h))
  have hbound := original_indexed_multicurve_card_le_kneser R hg hgenus
    (fun c : D => c.val) hclass hdis
  have hcard : Fintype.card D = N + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hDcard]
  change Fintype.card D ≤ N at hbound
  omega

/-- Every original family of disjoint single-traversal geodesic images is
finite. Actual geodesic uniqueness excludes parallel duplicates before
the topological Kneser bound is applied. -/
theorem original_simpleGeodesicFamily_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsSimpleGeodesicFamily M L) : L.Finite := by
  classical
  let := R.compactSpace
  have hq (C : L) := hL.1 C.val C.property
  choose q hqsimple hqtrace using hq
  have hc (C : L) := (q C).exists_essentialSimpleCircle (hqsimple C)
  choose c hctrace hcfree using hc
  have htrace (C : L) : range (c C).val = C.val := (hctrace C).trans (hqtrace C)
  have hclass : Function.Injective (fun C : L => (c C).freeClass) := by
    intro C D hCD
    apply Subtype.ext
    have hqCD := trace_eq_of_circle_class_eq (q C) (q D) (hqsimple D)
      (c C) (c D) (hcfree C) (hcfree D) hCD
    exact (hqtrace C).symm.trans (hqCD.trans (hqtrace D))
  have hdis : Pairwise (fun C D : L => Disjoint (range (c C).val) (range (c D).val)) := by
    intro C D hCD
    rw [htrace, htrace]
    exact hL.2 C.property D.property (fun h => hCD (Subtype.ext h))
  have hmc : IsMulticurve (range c) := by
    constructor
    · rintro C ⟨i, rfl⟩ D ⟨j, rfl⟩ hCD
      exact hdis (fun h => hCD (congrArg c h))
    · rintro C ⟨i, rfl⟩ D ⟨j, rfl⟩ hCD
      exact congrArg c (hclass hCD)
  have hfinite := original_isMulticurve_finite R hg hgenus hmc
  let := hfinite.fintype
  let f : L → range c := fun C => ⟨c C, mem_range_self C⟩
  have hf : Function.Injective f := by
    intro C D hCD
    exact hclass (congrArg (fun a : range c => a.val.freeClass) hCD)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- In particular every actual original maximal decomposing curve system
is finite. Its complement components and exact census remain separate. -/
theorem original_geodesicDecomposingSystem_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L) : L.Finite :=
  original_simpleGeodesicFamily_finite R hg hgenus hL.1

/-- The original closed surface admits a genuinely finite maximal
disjoint geodesic system in its specified metric. Finiteness comes from
the Kneser bound, beyond the earlier unrestricted Zorn construction. -/
theorem exists_original_finite_geodesicDecomposingSystem
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ L : Set (Set X), L.Finite ∧ IsGeodesicDecomposingSystem M L := by
  obtain ⟨L, hL⟩ := M.exists_geodesicDecomposingSystem
  exact ⟨L, original_geodesicDecomposingSystem_finite R hg hgenus hL, hL⟩

end LowDimensionalTopology.Geometry.Teichmuller
