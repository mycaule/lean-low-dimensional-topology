module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutChamberIntersection
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.BoundarySideComponents

/-! An actual complementary native chamber is determined by two of its
disjoint complete frontier lines. This retains both sides of self-gluings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem preconnected_subset_halfPlane_of_closure_point
    (L : HalfPlaneLine) (C : Set ℍ) (hC : IsPreconnected C)
    (u : ℍ) (hu : u ∈ C) (hCL : C ⊆ L.carrierᶜ)
    (w : ℍ) (hw : w ∈ closure C) (hwL : w ∉ L.carrier) :
    C ⊆ openHHalfPlane L w := by
  have hside : C ⊆ openHHalfPlane L u := hC.subset_connectedComponentIn hu hCL
  have hwclosed : w ∈ closedHHalfPlane L u := closure_mono hside hw
  obtain ⟨m, t, hm, hline⟩ := L.klein_affine_equation
  have huoff : inner ℝ m (halfPlaneKleinCoordinate u) ≠ t := fun he => hCL hu ((hline u).mpr he)
  have hwoff : inner ℝ m (halfPlaneKleinCoordinate w) ≠ t := fun he => hwL ((hline w).mpr he)
  rcases huoff.lt_or_gt with hneg | hpos
  · rw [native_closed_halfPlane_eq_le L m t hm hline u hneg] at hwclosed
    have hwneg : inner ℝ m (halfPlaneKleinCoordinate w) < t := lt_of_le_of_ne hwclosed hwoff
    rw [native_open_halfPlane_eq_lt L m t hline w hwneg]
    rwa [native_open_halfPlane_eq_lt L m t hline u hneg] at hside
  · rw [native_closed_halfPlane_eq_ge L m t hm hline u hpos] at hwclosed
    have hwpos : t < inner ℝ m (halfPlaneKleinCoordinate w) := lt_of_le_of_ne hwclosed hwoff.symm
    rw [native_open_halfPlane_eq_gt L m t hline w hwpos]
    rwa [native_open_halfPlane_eq_gt L m t hline u hpos] at hside

theorem components_eq_of_common_boundary_axis_closure_point
    (V : Set ℍ) (hVo : IsOpen V) (L : HalfPlaneLine) (O : Set ℍ) (hOo : IsOpen O)
    (hfront : O ∩ frontier V = O ∩ L.carrier) (a : ℍ) (haO : a ∈ O)
    (z₁ z₂ : V)
    (ha₁ : a ∈ closure (connectedComponentIn V z₁.val))
    (ha₂ : a ∈ closure (connectedComponentIn V z₂.val))
    (hL : Disjoint V L.carrier)
    (w : ℍ) (hw : w ∉ L.carrier)
    (hw₁ : w ∈ closure (connectedComponentIn V z₁.val))
    (hw₂ : w ∈ closure (connectedComponentIn V z₂.val)) :
    connectedComponentIn V z₁.val = connectedComponentIn V z₂.val := by
  have hside (z : V) (hwz : w ∈ closure (connectedComponentIn V z.val)) :
      connectedComponentIn V z.val ⊆ openHHalfPlane L w :=
    preconnected_subset_halfPlane_of_closure_point L _ isPreconnected_connectedComponentIn
      z.val (mem_connectedComponentIn z.property)
      (fun u hu => disjoint_left.mp hL (connectedComponentIn_subset V z.val hu)) w hwz hw
  exact components_eq_of_common_boundary_axis_side V hVo L O hOo hfront a haO z₁ z₂
    ha₁ ha₂ w hw (hside z₁ hw₁) (hside z₂ hw₂)

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem HyperbolicSurfaceModel.nativeGeodesicCutChambers_eq_of_two_common_frontier_lines
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (C D : nativeGeodesicCutChamber M L) (A B : HalfPlaneLine)
    (hAB : Disjoint A.carrier B.carrier)
    (hAC : A.carrier ⊆ frontier C.val) (hAD : A.carrier ⊆ frontier D.val)
    (hBC : B.carrier ⊆ frontier C.val) (hBD : B.carrier ⊆ frontier D.val) : C = D := by
  let := R.t2Space
  let K := M.halfPlaneCover ⁻¹' ⋃₀ L
  have hK : IsClosed K :=
    (hL.isCompact_sUnion (fun Q hQ => by
      obtain ⟨q, _hq, rfl⟩ := hgeo Q hQ
      exact q.isCompact_trace)).isClosed.preimage M.halfPlaneCover_covering.continuous
  obtain ⟨u, _u', hu, _hu', _hune⟩ := A.exists_two_points
  obtain ⟨w, _w', hw, _hw', _hwne⟩ := B.exists_two_points
  have hAK : A.carrier ⊆ K := hAC.trans (C.frontier_subset hK)
  obtain ⟨N, O, hO, huO, _hNO, hOK⟩ :=
    M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u (hAK hu)
  have hAN : A = N := halfPlaneLine_eq_of_open_segment N A O hO ⟨u, hu, huO⟩ (by
    intro v hv
    exact hOK ▸ And.intro hv.2 (hAK hv.1))
  have hOKA : O ∩ K = A.carrier := hOK.trans (congrArg HalfPlaneLine.carrier hAN).symm
  obtain ⟨c, hc, hcC⟩ := C.property
  obtain ⟨d, hd, hdD⟩ := D.property
  have hAfront : A.carrier ⊆ frontier Kᶜ := by
    apply hAC.trans
    rw [← hcC]
    exact frontier_connectedComponentIn_open_subset hK.isOpen_compl c
  have hfront : O ∩ frontier Kᶜ = O ∩ A.carrier := by
    apply subset_antisymm
    · rintro v ⟨hvO, hvF⟩
      have hvK : v ∈ K := hK.frontier_subset (by simpa only [frontier_compl] using hvF)
      exact ⟨hvO, hOKA ▸ And.intro hvO hvK⟩
    · rintro v ⟨hvO, hvA⟩
      exact ⟨hvO, hAfront hvA⟩
  have hKA : Disjoint Kᶜ A.carrier := disjoint_left.mpr fun v hv hvA => hv (hAK hvA)
  apply Subtype.ext
  rw [← hcC, ← hdD]
  apply components_eq_of_common_boundary_axis_closure_point Kᶜ hK.isOpen_compl A O hO hfront
    u huO ⟨c, hc⟩ ⟨d, hd⟩
  · exact hcC.symm ▸ frontier_subset_closure (hAC hu)
  · exact hdD.symm ▸ frontier_subset_closure (hAD hu)
  · exact hKA
  · exact fun hwA => disjoint_left.mp hAB hwA hw
  · exact hcC.symm ▸ frontier_subset_closure (hBC hw)
  · exact hdD.symm ▸ frontier_subset_closure (hBD hw)

end LowDimensionalTopology.Geometry.Surfaces
