/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsTwoNativeSides
public import Mathlib.Topology.LocallyFinite

/-! All chambers of the original whole half-plane geodesic cut have a
locally finite family of closures covering the same half-plane. The local
finite side covers and the actual adjacent chambers are derived from the
original finite simple geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Every actual complementary chamber, before taking any deck quotient. -/
def NativeCutChamber (K : Set ℍ) : Type :=
  {C : Set ℍ // ∃ u ∈ Kᶜ, connectedComponentIn Kᶜ u = C}

private def chosenNativeComponent (K A : Set ℍ) : Set ℍ := by
  classical
  exact if h : A.Nonempty then connectedComponentIn Kᶜ h.choose else ∅

private theorem nativeCutChambers_locallyFinite_of_local_sides
    (K : Set ℍ)
    (hlocal : ∀ u : ℍ, ∃ W : Set ℍ, IsOpen W ∧ u ∈ W ∧
      ∃ F : Finset (Set ℍ), (∀ A ∈ F, IsPreconnected A) ∧ (⋃ A ∈ F, A) = W \ K) :
    LocallyFinite (fun C : NativeCutChamber K => C.val) := by
  classical
  intro u
  obtain ⟨W, hW, huW, F, hconn, hcover⟩ := hlocal u
  refine ⟨W, hW.mem_nhds huW, ?_⟩
  apply Set.Finite.of_finite_image (f := fun C : NativeCutChamber K => C.val)
  · apply (F.image (chosenNativeComponent K)).finite_toSet.subset
    rintro C ⟨D, ⟨y, hyD, hyW⟩, rfl⟩
    obtain ⟨v, _hv, hvD⟩ := D.property
    have hyD' : y ∈ D.val := hyD
    have hyK : y ∈ Kᶜ := connectedComponentIn_subset _ _ (hvD.symm ▸ hyD')
    have hyF : y ∈ ⋃ A ∈ F, A := hcover.symm ▸ ⟨hyW, hyK⟩
    obtain ⟨A, hAF, hyA⟩ := mem_iUnion₂.mp hyF
    have hAne : A.Nonempty := ⟨y, hyA⟩
    have hAK : A ⊆ Kᶜ := by
      intro w hw
      have h : w ∈ ⋃ B ∈ F, B := mem_iUnion₂.mpr ⟨A, hAF, hw⟩
      exact (hcover ▸ h).2
    have hAc : A ⊆ connectedComponentIn Kᶜ y :=
      (hconn A hAF).subset_connectedComponentIn hyA hAK
    have he : chosenNativeComponent K A = D.val := by
      rw [chosenNativeComponent, dite_eq_left hAne]
      exact (connectedComponentIn_eq (hAc hAne.choose_spec)).symm.trans
        ((connectedComponentIn_eq (hvD.symm ▸ hyD')).symm.trans hvD)
    exact Finset.mem_image.mpr ⟨A, hAF, he⟩
  · exact Subtype.val_injective.injOn

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X))
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)

/-- The entire original lifted chamber family, with no selected orbit or
chosen component removed. -/
abbrev nativeGeodesicCutChamber : Type := NativeCutChamber (M.halfPlaneCover ⁻¹' ⋃₀ L)

include hL hdis hgeo in
private theorem native_geodesicCut_finite_local_sides (u : ℍ) :
    ∃ W : Set ℍ, IsOpen W ∧ u ∈ W ∧
      ∃ F : Finset (Set ℍ), (∀ A ∈ F, IsPreconnected A) ∧
        (⋃ A ∈ F, A) = W \ (M.halfPlaneCover ⁻¹' ⋃₀ L) := by
  classical
  let := R.t2Space
  let K := M.halfPlaneCover ⁻¹' ⋃₀ L
  have hK : IsClosed K :=
    (hL.isCompact_sUnion (fun C hC => by
      obtain ⟨q, _hq, rfl⟩ := hgeo C hC
      exact q.isCompact_trace)).isClosed.preimage M.halfPlaneCover_covering.continuous
  by_cases hu : u ∈ K
  · obtain ⟨l, O, hO, huO, _hlO, hOK⟩ := M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u hu
    obtain ⟨g, _hg, hline⟩ := l.exists_normalizer
    let e0 := (realGLActionHomeomorph g).toOpenPartialHomeomorph.trans UpperHalfPlane.ofComplex.symm
    let e := e0.restrOpen O hO
    have hsource (v : ℍ) : v ∈ e.source ↔ v ∈ O := by
      change (v ∈ univ ∧ True) ∧ v ∈ O ↔ v ∈ O
      simp only [mem_univ, true_and]
    have haxis (v : ℍ) (hv : v ∈ e.source) : v ∈ K ↔ (e v).re = 0 := by
      change v ∈ K ↔ (g • v).re = 0
      have hvline : v ∈ K ↔ v ∈ l.carrier := by
        constructor
        · intro h
          exact hOK ▸ And.intro ((hsource v).mp hv) h
        · intro h
          exact (show v ∈ O ∩ K from hOK.symm ▸ h).2
      exact hvline.trans (Set.ext_iff.mp hline v)
    exact axis_chart_local_complement e u ((hsource u).mpr huO) haxis
  · let C := connectedComponentIn Kᶜ u
    refine ⟨C, hK.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hu, {C}, ?_, ?_⟩
    · intro A hA
      have he : A = C := Finset.mem_singleton.mp hA
      rw [he]
      exact isPreconnected_connectedComponentIn
    · have he : (⋃ A ∈ ({C} : Finset (Set ℍ)), A) = C := by ext v; simp
      rw [he]
      apply subset_antisymm
      · intro v hv
        exact ⟨hv, connectedComponentIn_subset _ _ hv⟩
      · exact sdiff_subset

include hL hdis hgeo in
/-- Actual native whole chambers form a locally finite family; the proof
uses the genuine finite local side covers at every original lift point. -/
theorem HyperbolicSurfaceModel.nativeGeodesicCutChambers_locallyFinite :
    LocallyFinite (fun C : nativeGeodesicCutChamber M L => C.val) :=
  nativeCutChambers_locallyFinite_of_local_sides _
    (native_geodesicCut_finite_local_sides M L hL hdis hgeo)

include hL hdis hgeo in
/-- Their actual whole closures remain locally finite. -/
theorem HyperbolicSurfaceModel.nativeGeodesicCutChamberClosures_locallyFinite :
    LocallyFinite (fun C : nativeGeodesicCutChamber M L => closure C.val) :=
  (M.nativeGeodesicCutChambers_locallyFinite L hL hdis hgeo).closure

include hL hdis hgeo in
/-- Every unchanged original half-plane point belongs to a closed actual
chamber. On the cut the genuine two-side theorem supplies a representative. -/
theorem HyperbolicSurfaceModel.nativeGeodesicCutChamberClosures_cover :
    (⋃ C : nativeGeodesicCutChamber M L, closure C.val) = univ := by
  apply eq_univ_of_forall
  intro u
  let K := M.halfPlaneCover ⁻¹' ⋃₀ L
  by_cases hu : u ∈ K
  · obtain ⟨l, O, hO, huO, _hlO, hOK⟩ := M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u hu
    have hlK : l.carrier ⊆ K := fun v hv => (show v ∈ O ∩ K from hOK.symm ▸ hv).2
    have hul : u ∈ l.carrier := hOK ▸ And.intro huO hu
    obtain ⟨C₀, C₁, _hne, he⟩ := nativeCutAdjacentComponents_eq_pair K l hlK u hul O hO huO hOK
    have hm : C₀ ∈ nativeCutAdjacentComponents K u := he.symm ▸ (by simp)
    obtain ⟨v, hv, hvC, huC⟩ := hm
    exact mem_iUnion.mpr ⟨⟨C₀, v, hv, hvC⟩, huC⟩
  · exact mem_iUnion.mpr ⟨⟨connectedComponentIn Kᶜ u, u, hu, rfl⟩,
      subset_closure (mem_connectedComponentIn hu)⟩

end LowDimensionalTopology.Geometry.Surfaces
