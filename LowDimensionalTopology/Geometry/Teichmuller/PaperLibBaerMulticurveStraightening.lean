/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses simultaneous geodesic straightening by The PaperLib contributors,
https://github.com/google-deepmind/formal-papers, commit
e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerCurveClasses
public import
  LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.MultiCurveStraightening
public import LowDimensionalTopology.Statements.Surfaces.SimultaneousAdmissibleCurveStraightening
public import LowDimensionalTopology.Geometry.Surfaces.AdmissibleCurveClassCriterion

/-!
# Simultaneous straightening of the actual original multicurves

Both original families are moved onto the same canonical geodesics in
PaperLib's actual standard closed surface. Their original free classes
are compared using the proved covering-space bridge, rather than being
identified with ambient-isotopy classes by definition. Composing one
straightening with the inverse of the other retains the supplied member
matching and gives an ambient isotopy on the original surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

namespace PaperLibBaer

private theorem range_mapHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (c : EssentialSimpleCircle X) :
    range (c.mapHomeomorph e).val = e '' range c.val :=
  range_comp e c.val

/-- Two finite disjoint systems of actual embedded essential circles
with the same corresponding original free classes can be aligned by one
ambient isotopy, in any original space with an actual standard-surface
homeomorphism. -/
theorem exists_ambientIsotopy_matching_finite_family
    {X : Type} [TopologicalSpace X] [T2Space X]
    {g : ℕ} (hg : 2 ≤ g) (e : X ≃ₜ TopologicalSpace.HyperbolicSurface g hg)
    (n : ℕ) (c d : Fin n → EssentialSimpleCircle X)
    (hcdis : Pairwise fun i j => Disjoint (range (c i).val) (range (c j).val))
    (hddis : Pairwise fun i j => Disjoint (range (d i).val) (range (d j).val))
    (hcinj : Function.Injective (fun i => (c i).freeClass))
    (hclass : ∀ i, (c i).freeClass = (d i).freeClass) :
    ∃ Φ : TauCeti.AmbientIsotopy X,
      ∀ i, Φ.finalHomeomorph '' range (c i).val = range (d i).val := by
  let c' := fun i => (c i).mapHomeomorph e
  let d' := fun i => (d i).mapHomeomorph e
  have hcess i := isEssentialSimpleClosedCurve_range (c' i)
  have hdess i := isEssentialSimpleClosedCurve_range (d' i)
  have hcdis' : Pairwise fun i j => Disjoint (range (c' i).val) (range (c' j).val) := by
    intro i j hij
    rw [range_mapHomeomorph, range_mapHomeomorph]
    exact Set.disjoint_image_of_injective e.injective (hcdis hij)
  have hddis' : Pairwise fun i j => Disjoint (range (d' i).val) (range (d' j).val) := by
    intro i j hij
    rw [range_mapHomeomorph, range_mapHomeomorph]
    exact Set.disjoint_image_of_injective e.injective (hddis hij)
  have hclass' i : (c' i).freeClass = (d' i).freeClass :=
    congrArg (essentialSimpleFreeClassEquiv e) (hclass i)
  let α := fun i => TopologicalSpace.EssentialCurveClass.mk (range (c' i).val) (hcess i)
  let β := fun i => TopologicalSpace.EssentialCurveClass.mk (range (d' i).val) (hdess i)
  have hαβ i : α i = β i :=
    (essentialCurveClass_eq_iff_freeClass_eq hg (c' i) (d' i)).mpr (hclass' i)
  have hαinj : Function.Injective α := by
    intro i j hij
    apply hcinj
    apply (essentialSimpleFreeClassEquiv e).injective
    exact (essentialCurveClass_eq_iff_freeClass_eq hg (c' i) (c' j)).mp hij
  have hβinj : Function.Injective β := by
    intro i j hij
    apply hαinj
    exact (hαβ i).trans (hij.trans (hαβ j).symm)
  obtain ⟨Φc, hΦc⟩ := TopologicalSpace.exists_ambientIsotopy_straighten_disjoint_curves
    hg n (fun i => range (c' i).val) hcess hcdis' hαinj
  obtain ⟨Φd, hΦd⟩ := TopologicalSpace.exists_ambientIsotopy_straighten_disjoint_curves
    hg n (fun i => range (d' i).val) hdess hddis' hβinj
  let Ψ := Φc.trans Φd.symm
  have hΨ i : Ψ.finalHomeomorph '' range (c' i).val = range (d' i).val := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
    change (Φd.symm.finalHomeomorph ∘ Φc.finalHomeomorph) '' range (c' i).val = _
    rw [Set.image_comp, hΦc]
    change Φd.symm.finalHomeomorph '' TopologicalSpace.geodesicSet hg (α i) = _
    rw [hαβ, ← hΦd, TauCeti.AmbientIsotopy.finalHomeomorph_symm]
    exact Φd.finalHomeomorph.toEquiv.symm_image_image _
  refine ⟨Ψ.transport e.symm, ?_⟩
  intro i
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport]
  change (e.symm ∘ Ψ.finalHomeomorph ∘ e) '' range (c i).val = range (d i).val
  rw [Set.image_comp, Set.image_comp, ← range_mapHomeomorph, hΨ, range_mapHomeomorph]
  exact e.toEquiv.symm_image_image _

end PaperLibBaer

/-- The concrete original simultaneous-straightening proposition is
proved for the existing genuine closed genus model. The conclusion keeps
the exact supplied correspondence of all original circle images. -/
theorem original_simultaneousAdmissibleCurveStraightening
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (g : ℕ) :
    Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening R g := by
  intro hg hgenus C D matchCurves hclasses
  let : T2Space X := R.t2Space
  let e := originalHomeomorphPaperLibGeodesicSurface R (by omega : 2 ≤ g) hgenus
  let n := Fintype.card C.curves
  let index : Fin n ≃ C.curves := (Fintype.equivFin C.curves).symm
  let c := fun i : Fin n => (index i).val
  let d := fun i : Fin n => (matchCurves (index i)).val
  have hcdis : Pairwise fun i j => Disjoint (range (c i).val) (range (c j).val) := by
    intro i j hij
    apply C.disjoint (index i).property (index j).property
    intro h
    exact hij (index.injective (Subtype.ext h))
  have hddis : Pairwise fun i j => Disjoint (range (d i).val) (range (d j).val) := by
    intro i j hij
    apply D.disjoint (matchCurves (index i)).property (matchCurves (index j)).property
    intro h
    exact hij (index.injective (matchCurves.injective (Subtype.ext h)))
  have hcinj : Function.Injective (fun i => (c i).freeClass) := by
    intro i j hij
    apply index.injective
    exact Subtype.ext (C.classes_injective (index i).property (index j).property hij)
  obtain ⟨Φ, hΦ⟩ := PaperLibBaer.exists_ambientIsotopy_matching_finite_family
    (by omega : 2 ≤ g) e n c d hcdis hddis hcinj (fun i => hclasses (index i))
  refine ⟨Φ.finalHomeomorph, ?_, ?_⟩
  · exact (Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup
      (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, rfl⟩)).symm
  · intro c₀
    simpa only [c, d, index.apply_symm_apply] using hΦ (index.symm c₀)

/-- The original closed-surface reducibility criterion now uses the
proved simultaneous straightening and the proved circle-parameter
homotopy dichotomy, with neither classical prerequisite left as input. -/
theorem original_isReducible_iff_preserves_admissibleFreeClasses
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (f : X ≃ₜ X) :
    IsReducible f ↔ ∃ C : AdmissibleMulticurve X,
      essentialSimpleFreeClassEquiv f '' C.freeClasses = C.freeClasses :=
  isReducible_iff_preserves_admissibleFreeClasses_of_straightening R hg hgenus
    Auxiliary.Topology.circleHomeomorphHomotopyDichotomy
    (original_simultaneousAdmissibleCurveStraightening R g) f

end LowDimensionalTopology.Geometry.Teichmuller
