/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the project-local adaptation of The PaperLib contributors' simultaneous
straightening theorem from https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0).
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerMulticurveStraightening
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedDecompositionExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDecompositionTransport
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffExistence

/-!
# An actual marking-compatible map to the produced target cuffs

The existing original-surface theorem produces a complete target geodesic
decomposing system in the marked full free classes. Simultaneous ambient
straightening now produces a homeomorphism homotopic to the original
marking that sends every original reference cuff onto its specified target
cuff. No full target pants realization or intrinsic boundary-copy transport
is supplied as input or asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic LiZhongQC

/-- Every given original FN realization and actual marked target have a
produced complete geodesic cuff system and a produced homeomorphism in the
original marking homotopy class matching each cuff as an actual point set.
The same target geodesics retain their oriented full free classes. -/
theorem OriginalFNRealization.exists_marked_cuff_straightening
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) :
    ∃ (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier),
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsGeodesicDecomposingSystem N (range (fun j => range (q j).curve)) ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) m.markingMap ∧
      (∀ j, f '' range (D₀.cuff j).curve = range (q j).curve) ∧
      ∀ j, FreelyHomotopic
        ⟨m.markingMap (D₀.cuff j).toLoop.1,
          (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩ (q j).toLoop := by
  classical
  let := R.compactSpace
  let := m.surface.compactSpace
  let := m.surface.t2Space
  obtain ⟨q, hqsimple, hqdistinct, hqdecomposing, hqfree⟩ :=
    D₀.exists_marked_decomposing_cuffs hg hgenus m N
  have hc (j : Fin (3 * g - 3)) :=
    (D₀.cuff j).exists_essentialSimpleCircle (D₀.simple j)
  choose c hctrace hcfree using hc
  have hd (j : Fin (3 * g - 3)) := (q j).exists_essentialSimpleCircle (hqsimple j)
  choose d hdtrace hdfree using hd
  let s := fun j => (c j).mapHomeomorph m.marking.toHomeomorph
  have hsrange j : range (s j).val = m.marking.toHomeomorph '' range (D₀.cuff j).curve := by
    change range (m.marking.toHomeomorph ∘ (c j).val) = _
    rw [range_comp, hctrace]
  have hsdis : Pairwise fun i j => Disjoint (range (s i).val) (range (s j).val) := by
    intro i j hij
    rw [hsrange, hsrange]
    apply Set.disjoint_image_of_injective m.marking.toHomeomorph.injective
    exact D₀.decomposing.pairwise_disjoint (mem_range_self i) (mem_range_self j)
      (fun h => hij (D₀.distinct h))
  have hddis : Pairwise fun i j => Disjoint (range (d i).val) (range (d j).val) := by
    intro i j hij
    rw [hdtrace, hdtrace]
    exact hqdecomposing.pairwise_disjoint (mem_range_self i) (mem_range_self j)
      (fun h => hij (hqdistinct h))
  have hsinj : Function.Injective (fun j => (s j).freeClass) := by
    intro i j hij
    have hcclass : (c i).freeClass = (c j).freeClass :=
      (essentialSimpleFreeClassEquiv m.marking.toHomeomorph).injective hij
    apply D₀.distinct
    exact trace_eq_of_circle_class_eq (D₀.cuff i) (D₀.cuff j) (D₀.simple j)
      (c i) (c j) (hcfree i) (hcfree j) hcclass
  have hclasses j : (s j).freeClass = (d j).freeClass := by
    apply (EssentialSimpleCircle.freeClass_eq_iff _ _).mpr
    left
    apply (circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
    exact s30b_fh_trans (s30b_fh_map m.markingMap.continuous (hcfree j))
      (s30b_fh_trans (hqfree j) (s30b_fh_symm (hdfree j)))
  have hmgenus : m.surface.HasGenus g := by
    obtain ⟨e⟩ := hgenus
    exact ⟨m.marking.toHomeomorph.symm.trans e⟩
  let e := originalHomeomorphPaperLibGeodesicSurface m.surface
    (by omega : 2 ≤ g) hmgenus
  obtain ⟨Φ, hΦ⟩ := PaperLibBaer.exists_ambientIsotopy_matching_finite_family
    (by omega : 2 ≤ g) e (3 * g - 3) s d hsdis hddis hsinj hclasses
  let f := m.marking.toHomeomorph.trans Φ.finalHomeomorph
  refine ⟨q, f, hqsimple, hqdistinct, hqdecomposing, ?_, ?_, hqfree⟩
  · have H := (Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup
      (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, rfl⟩)).symm.comp
        (ContinuousMap.Homotopic.refl m.markingMap)
    convert H using 1 <;> ext x <;> simp [f, MarkedRiemannSurface.markingMap]
  · intro j
    change (Φ.finalHomeomorph ∘ m.marking.toHomeomorph) '' range (D₀.cuff j).curve = _
    rw [image_comp, ← hsrange, hΦ, hdtrace]

/-- Matching every indexed cuff identifies the two entire actual cuff
families as a genuine homeomorphic image family. -/
theorem OriginalFNRealization.cuffFamily_image_eq
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier)
    (himage : ∀ j, f '' range (D₀.cuff j).curve = range (q j).curve) :
    (fun V : Set X => f '' V) '' range (fun j => range (D₀.cuff j).curve) =
      range (fun j => range (q j).curve) := by
  ext V
  constructor
  · rintro ⟨A, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (himage j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨range (D₀.cuff j).curve, mem_range_self j, himage j⟩

/-- Transport the complete existing component enumeration by the actual
cuff-matching homeomorphism. This records all target components and uses
no pants-type or intrinsic-boundary-copy premise. -/
def OriginalFNRealization.componentEquivOfCuffImages
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier)
    (himage : ∀ j, f '' range (D₀.cuff j).curve = range (q j).curve) :
    Fin (2 * g - 2) ≃
      {C : Set m.carrier // C ∈ geodesicComplementComponents (range (fun j => range (q j).curve))} :=
  (D₀.component.trans (geodesicComplementComponents.imageEquiv f _)).trans
    (Set.equivOfEq (congrArg geodesicComplementComponents
      (D₀.cuffFamily_image_eq m q f himage)))

/-- Each new component is literally the image of the original same-label
component under the same cuff-matching homeomorphism. -/
theorem OriginalFNRealization.componentEquivOfCuffImages_val
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier)
    (himage : ∀ j, f '' range (D₀.cuff j).curve = range (q j).curve)
    (a : Fin (2 * g - 2)) :
    (D₀.componentEquivOfCuffImages m q f himage a).val = f '' (D₀.component a).val := rfl

/-- The same produced marked cuff system and correcting homeomorphism
also produce all ordered target complement components. Intrinsic pants,
their boundary copies and shortest seams remain separate obligations. -/
theorem OriginalFNRealization.exists_marked_cuff_component_straightening
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) :
    ∃ (q : Fin (3 * g - 3) → OriginalClosedGeodesic N) (f : X ≃ₜ m.carrier)
      (component : Fin (2 * g - 2) ≃
        {C : Set m.carrier // C ∈ geodesicComplementComponents (range (fun j => range (q j).curve))}),
      (∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → m.carrier)) ∧
      Function.Injective (fun j => range (q j).curve) ∧
      IsGeodesicDecomposingSystem N (range (fun j => range (q j).curve)) ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) m.markingMap ∧
      (∀ j, f '' range (D₀.cuff j).curve = range (q j).curve) ∧
      (∀ a, f '' (D₀.component a).val = (component a).val) ∧
      ∀ j, FreelyHomotopic
        ⟨m.markingMap (D₀.cuff j).toLoop.1,
          (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩ (q j).toLoop := by
  obtain ⟨q, f, hsimple, hdistinct, hdecomposing, hmark, himage, hfree⟩ :=
    D₀.exists_marked_cuff_straightening hg hgenus m N
  refine ⟨q, f, D₀.componentEquivOfCuffImages m q f himage,
    hsimple, hdistinct, hdecomposing, hmark, himage, ?_, hfree⟩
  intro a
  exact (D₀.componentEquivOfCuffImages_val m q f himage a).symm

end LowDimensionalTopology.Geometry.Teichmuller
