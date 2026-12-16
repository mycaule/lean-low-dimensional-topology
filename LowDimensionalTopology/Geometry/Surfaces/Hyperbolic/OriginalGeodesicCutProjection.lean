/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutLocalSides
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHubbardIntrinsicCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-! Every point of the closure of an actual finite geodesic-cut component
has a representative in the closure of its same chosen lift. The literal
Hubbard completion therefore projects onto the entire original closure.
Local sides are lifted inside true covering charts and moved by actual
deck elements; no closed-projection or compactness certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
local notation "D" => unitDiscMobiusInvariantDomain M.group M.invariant

/-- The local sides of a finite actual simple geodesic cut can be chosen
inside any prescribed original open neighborhood. -/
theorem HyperbolicSurfaceModel.geodesicCut_local_sides_subset
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (x : X) (hx : x ∈ ⋃₀ L) (O : Set X) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧
      ∃ F : Finset (Set X), (∀ A ∈ F, IsPreconnected A) ∧ (⋃ A ∈ F, A) = W \ ⋃₀ L := by
  classical
  let := R.t2Space
  obtain ⟨C, hCL, hxC⟩ := mem_sUnion.mp hx
  obtain ⟨q, hq, htrace⟩ := hgeo C hCL
  obtain ⟨e, hxe, _hxAxis, heAxis⟩ := q.exists_axis_chart hq x (htrace.symm ▸ hxC)
  have hOtherCompact : IsCompact (⋃₀ (L \ {C})) :=
    hL.sdiff.isCompact_sUnion fun Q hQ => by
      obtain ⟨r, _hr, rfl⟩ := hgeo Q hQ.1
      exact r.isCompact_trace
  let V := (⋃₀ (L \ {C}))ᶜ
  have hV : IsOpen V := hOtherCompact.isClosed.isOpen_compl
  have hxV : x ∈ V := by
    rintro ⟨Q, hQL, hxQ⟩
    exact (disjoint_left.mp (hdis hCL hQL.1
      (by simpa only [mem_singleton_iff] using Ne.symm hQL.2))) hxC hxQ
  let e' := e.restrOpen V hV
  have hxe' : x ∈ e'.source := ⟨hxe, hxV⟩
  have hAxis' (y : X) (hy : y ∈ e'.source) : y ∈ ⋃₀ L ↔ (e' y).re = 0 := by
    change y ∈ ⋃₀ L ↔ (e y).re = 0
    have hcut : y ∈ ⋃₀ L ↔ y ∈ C := by
      constructor
      · rintro ⟨Q, hQL, hyQ⟩
        by_cases hQC : Q = C
        · simpa only [hQC] using hyQ
        · exact False.elim (hy.2 (mem_sUnion.mpr ⟨Q, ⟨hQL, hQC⟩, hyQ⟩))
      · intro hyC
        exact mem_sUnion.mpr ⟨C, hCL, hyC⟩
    exact hcut.trans (by simpa only [htrace] using heAxis y hy.1)
  exact axis_chart_local_complement_subset e' x hxe' hAxis' O hO hxO

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the actual original component closure has a representative
in the closure of the same chosen lift. No closed-projection certificate is
assumed, and two local sides may belong to the same original component. -/
theorem HyperbolicSurfaceModel.geodesicComplement_closedLift_image
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    M.discCover '' hubbardClosedLift M P s = closure P := by
  classical
  let := R.t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hgeo C hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  have himage := discCover_component_image M P hconn s
  have hK : IsClosed (⋃₀ L) := (hL.isCompact_sUnion (by
    intro C hC
    obtain ⟨q, _hq, rfl⟩ := hgeo C hC
    exact q.isCompact_trace)).isClosed
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  have hproj (g : M.group) (v : (D).carrier) : M.discCover (g • v) = M.discCover v := by
    change M.homeomorph.symm (mobiusDomainProjection D (g • v)) = _
    rw [mobiusDomainProjection_smul]
    rfl
  apply subset_antisymm
  · change M.discCover '' closure C ⊆ closure P
    exact (image_closure_subset_closure_image M.discCover_covering.continuous).trans
      (by rw [himage])
  · intro x hx
    by_cases hxP : x ∈ P
    · obtain ⟨v, hv, hpx⟩ := himage.symm ▸ hxP
      exact ⟨v, subset_closure hv, hpx⟩
    have hxK : x ∈ ⋃₀ L := by
      by_contra hn
      obtain ⟨y, _hy, hPy⟩ := hP
      have hxc : x ∈ closure (connectedComponentIn (⋃₀ L)ᶜ y) := by
        rwa [hPy]
      obtain ⟨w, hwx, hwy⟩ := mem_closure_iff.mp hxc (connectedComponentIn (⋃₀ L)ᶜ x)
        hK.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hn)
      have hcomp : connectedComponentIn (⋃₀ L)ᶜ y = connectedComponentIn (⋃₀ L)ᶜ x :=
        (connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwx).symm
      exact hxP (hPy ▸ (hcomp.symm ▸ mem_connectedComponentIn hn))
    obtain ⟨u, hu⟩ := M.discCover_surjective x
    obtain ⟨E, huE, hpE⟩ := M.discCover_covering.isLocalHomeomorph u
    have hxE : x ∈ E.target := by
      rw [← hu, hpE]
      exact E.map_source huE
    obtain ⟨W, hW, hxW, hWE, F, hF, hcover⟩ :=
      M.geodesicCut_local_sides_subset L hL hdis hgeo x hxK E.target E.open_target hxE
    obtain ⟨y, _hy, hPy⟩ := hP
    have hx' : x ∈ closure (connectedComponentIn (⋃₀ L)ᶜ y) := by rwa [hPy]
    obtain ⟨A, hAconn, hAP', hAW, hxA⟩ :=
      exists_preconnected_local_side_of_component_closure (⋃₀ L) y x hx' W hW hxW F hF hcover
    have hAP : A ⊆ P := by simpa only [hPy] using hAP'
    have hAE : A ⊆ E.target := hAW.trans hWE
    obtain ⟨a, haA⟩ := Set.Nonempty.of_closure ⟨x, hxA⟩
    obtain ⟨v, hvC, hpv⟩ := himage.symm ▸ hAP haA
    have hpa : M.discCover (E.symm a) = a := by
      rw [hpE]
      exact E.right_inv (hAE haA)
    have hq : mobiusDomainProjection D (E.symm a) = mobiusDomainProjection D v :=
      M.homeomorph.symm.injective (hpa.trans hpv.symm)
    obtain ⟨g, hgv⟩ := Quotient.exact hq.symm
    let e : (D).carrier ≃ₜ (D).carrier := Homeomorph.smul g
    let f : X → extendedUnitDisc := fun z => e (E.symm z)
    have hpre (z : X) (hz : z ∈ A) : M.discCover (f z) = z := by
      calc
        M.discCover (f z) = M.discCover (E.symm z) := hproj g (E.symm z)
        _ = z := by rw [hpE]; exact E.right_inv (hAE hz)
    have hBconn : IsPreconnected (f '' A) :=
      hAconn.image f (e.continuous.comp_continuousOn (E.symm.continuousOn.mono hAE))
    have hBsub : f '' A ⊆ M.discCover ⁻¹' P := by
      rintro _ ⟨z, hz, rfl⟩
      change M.discCover (f z) ∈ P
      rw [hpre z hz]
      exact hAP hz
    have hvB : v ∈ f '' A := ⟨a, haA, hgv⟩
    have hBC : f '' A ⊆ C := by
      change f '' A ⊆ connectedComponentIn (M.discCover ⁻¹' P) s.val
      rw [connectedComponentIn_eq hvC]
      exact hBconn.subset_connectedComponentIn hvB hBsub
    have hfc : ContinuousAt f x :=
      e.continuous.continuousAt.comp (E.symm.continuousOn.continuousAt
        (E.open_target.mem_nhds hxE))
    have hfx : f x ∈ closure C :=
      hfc.continuousWithinAt.mem_closure hxA (fun z hz => hBC ⟨z, hz, rfl⟩)
    refine ⟨f x, hfx, ?_⟩
    calc
      M.discCover (f x) = M.discCover (E.symm x) := hproj g (E.symm x)
      _ = x := by rw [hpE]; exact E.right_inv hxE

/-- The literal Hubbard completion projects onto the entire closure of the
same finite-cut component, with no extra closedness or range assumption. -/
theorem HyperbolicSurfaceModel.geodesicComplementCut_projection_range
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (W : HubbardCutCompletion M P s) : range W.projection = closure P := by
  rw [hubbardCut_projection_range_closedLift M P s W]
  exact M.geodesicComplement_closedLift_image L hL hdis hgeo P hP s

end LowDimensionalTopology.Geometry.Surfaces
