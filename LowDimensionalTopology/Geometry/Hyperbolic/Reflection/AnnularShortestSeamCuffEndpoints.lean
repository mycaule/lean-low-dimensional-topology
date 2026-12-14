/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestSeamChamberEndpoints
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.ProjectedPerpendicularHalfSegment
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamLiftEndpoints

/-! Actual mirror periods and true covering-fiber SL isometries normalize
an arbitrary shortest endpoint pair into the original chamber. The given
original ALL-rectifiable seam minimum then supplies the entire native pair
minimum and both of its original endpoints are fixed by the same original J.
No preferred lift, chamber or orthogonality certificate is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces LowDimensionalTopology.Geometry.Polygon
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "C" => threeBoundaryOpenCore D hNE
local notation "K" => HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout

variable (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
local notation "L" => (![K12, K31, K23] : Fin 3 → HalfPlaneLine)
local notation "B" => (fun i : Fin 3 => HyperbolicSurfaceModel.halfPlaneCover M '' HalfPlaneLine.carrier (L i))

/-- The actual complete lifted cuffs project into the actual original
frontier, and its full preimage is the same native Nielsen frontier. -/
theorem annularSixFeet_original_cuff_images_subset_frontier
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    (M).halfPlaneCover ⁻¹' frontier C = frontier K ∧ ∀ i : Fin 3, B i ⊆ frontier C := by
  have hpre : (M).halfPlaneCover ⁻¹' C = K := by
    change (P).cayleyCoordinate ⁻¹' (mobiusDomainProjection (D).domain ⁻¹' C) = K
    rw [preimage_threeBoundaryOpenCore D hNE]
  have hfront : (M).halfPlaneCover ⁻¹' frontier C = frontier K := by
    rw [(M).halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      (M).halfPlaneCover_covering.continuous, hpre]
  obtain ⟨hf0, hf2, hf1⟩ := annularSixFeet_axes_originalNielsen_frontier E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have haxes (i : Fin 3) : (L i).carrier ⊆ frontier K := by
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  refine ⟨hfront, ?_⟩
  intro i y hy
  obtain ⟨u, hu, rfl⟩ := hy
  change u ∈ (M).halfPlaneCover ⁻¹' frontier C
  rw [hfront]
  exact haxes i hu

/-- Every genuinely shortest pair in the two complete actual cuff
preimages starts at an original reflection-fixed point. The native chamber
representative is produced from the actual mirror period and covering
fibers; it is not an input certificate. -/
theorem annularSixFeet_native_shortest_pair_start_fixed
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (i j : Fin 3) (hij : i ≠ j) (u v : ℍ)
    (hu : (M).halfPlaneCover u ∈ B i) (hv : (M).halfPlaneCover v ∈ B j)
    (hmin : ∀ a ∈ (M).halfPlaneCover ⁻¹' B i,
      ∀ b ∈ (M).halfPlaneCover ⁻¹' B j, dist u v ≤ dist a b) :
    J ((M).halfPlaneCover u) = (M).halfPlaneCover u := by
  classical
  let := (threeBoundaryQuotientRiemannSurface D).toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := (M).exists_halfPlaneCover_uniformization
  have hdeck (a b : ℍ) (hab : (M).halfPlaneCover a = (M).halfPlaneCover b) :
      ∃ ι : ℍ ≃ᵢ ℍ, ι a = b ∧ ∀ w : ℍ, (M).halfPlaneCover (ι w) = (M).halfPlaneCover w := by
    obtain ⟨A, hA, hAb⟩ := (hp.2.2.2 a b).mp hab
    exact ⟨hSLIsometry A, hAb, fun w => LiZhongQC.s30a_p_smul hp hA w⟩
  obtain ⟨u₀, hu₀, hu₀proj⟩ := hu
  let a : ℍ := ![p12, p13, p23] i
  let b : ℍ := ![p21, p31, p32] i
  let l : Fin 3 := ![0, 0, 1] i
  let r' : Fin 3 := ![1, 2, 2] i
  have ha : (S l).OrthogonalAt (L i) a := by fin_cases i <;> assumption
  have hb : (S r').OrthogonalAt (L i) b := by fin_cases i <;> assumption
  have hinj : Function.Injective (![p12, p21, p23, p32, p31, p13] : Fin 6 → ℍ) :=
    hvertex ▸ Q.vertex_injective
  have hab : a ≠ b := by
    fin_cases i
    · exact hinj.ne (by decide : (0 : Fin 6) ≠ 1)
    · exact hinj.ne (by decide : (5 : Fin 6) ≠ 4)
    · exact hinj.ne (by decide : (2 : Fin 6) ≠ 3)
  have hcover (k : Fin 3) (w : ℍ) : (M).halfPlaneCover ((S k).reflection w) = J ((M).halfPlaneCover w) :=
    (annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout k w).symm
  have hJ : Function.Involutive J := annularPairDiscQuotientReflection_involutive E r x hE hr hin hout
  obtain ⟨w, hw, hwproj⟩ := HalfPlaneLine.projected_mem_half_segment_or_reflection
    (M).halfPlaneCover J hJ (L i) (S l) (S r') a b hab ha hb (hcover l) (hcover r') u₀ hu₀
  have hwL : w ∈ (L i).carrier := (L i).hConvex a ha.2.1 b hb.2.1 hw
  have hwC : w ∈ annularClosedMirrorChamber E r x :=
    annularClosedMirrorChamber_hConvex E r x hE hr a
      (annularMirrors_carrier_subset_closedChamber E r x hE hr hin hout l ha.1) b
      (annularMirrors_carrier_subset_closedChamber E r x hE hr hin hout r' hb.1) hw
  let ρ := halfPlaneLineReflectionIsometry (S 0)
  have hρ (z : ℍ) : (M).halfPlaneCover (ρ z) = J ((M).halfPlaneCover z) := hcover 0 z
  obtain ⟨ι, hiu, he⟩ : ∃ ι : ℍ ≃ᵢ ℍ, ι u = w ∧
      ((∀ z : ℍ, (M).halfPlaneCover (ι z) = (M).halfPlaneCover z) ∨
        ∀ z : ℍ, (M).halfPlaneCover (ι z) = J ((M).halfPlaneCover z)) := by
    rcases hwproj with he | he
    · obtain ⟨ι, hi, hc⟩ := hdeck u w (he.trans hu₀proj).symm
      exact ⟨ι, hi, Or.inl hc⟩
    · have he' : (M).halfPlaneCover (ρ u) = (M).halfPlaneCover w := by
        rw [hρ, he, hu₀proj]
      obtain ⟨κ, hk, hc⟩ := hdeck (ρ u) w he'
      refine ⟨ρ.trans κ, hk, Or.inr ?_⟩
      intro z
      exact (hc (ρ z)).trans (hρ z)
  have hJB (k : Fin 3) : J '' B k = B k :=
    annularSixFeet_reflection_preserves_cuff_axis_image E r x hE hr hin hout
      K12 K23 K31 p12 p23 p13 h12 h23 h13 k
  have hJmem (k : Fin 3) (y : MobiusDomainQuotient (D).domain) : J y ∈ B k ↔ y ∈ B k := by
    constructor
    · intro hy
      have hy' : J (J y) ∈ B k := hJB k ▸ mem_image_of_mem J hy
      simpa only [hJ y] using hy'
    · intro hy
      exact hJB k ▸ mem_image_of_mem J hy
  have hι (k : Fin 3) : ι '' ((M).halfPlaneCover ⁻¹' B k) = (M).halfPlaneCover ⁻¹' B k := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      change (M).halfPlaneCover z ∈ B k at hz
      change (M).halfPlaneCover (ι z) ∈ B k
      rcases he with he | he
      · simpa only [he z] using hz
      · rw [he]
        exact (hJmem k _).mpr hz
    · intro z hz
      refine ⟨ι.symm z, ?_, ι.apply_symm_apply z⟩
      change (M).halfPlaneCover (ι.symm z) ∈ B k
      rcases he with he | he
      · have hh := he (ι.symm z)
        rw [ι.apply_symm_apply] at hh
        rwa [← hh]
      · have hh := he (ι.symm z)
        rw [ι.apply_symm_apply] at hh
        apply (hJmem k _).mp
        rwa [← hh]
  have hnew := native_shortest_pair_isometry
    ((M).halfPlaneCover ⁻¹' B i) ((M).halfPlaneCover ⁻¹' B j) u v ι (hι i) (hι j) hmin
  have hv' : (M).halfPlaneCover (ι v) ∈ B j := by
    change ι v ∈ (M).halfPlaneCover ⁻¹' B j
    rw [← hι j]
    exact mem_image_of_mem ι hv
  obtain ⟨hfront, hBfront⟩ := annularSixFeet_original_cuff_images_subset_frontier
    E r x hE hr hin hout K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hvF : ι v ∈ frontier K := by
    rw [← hfront]
    exact hBfront j hv'
  have hfixed := annularSixFeet_shortest_pair_fixed_of_source_mem_chamber
    E r x hE hr hin hout K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    Q hvertex hside i j hij w (ι v) hwL hv' hvF hwC (by simpa only [hiu] using hnew)
  rcases he with he | he
  · have hwproj : (M).halfPlaneCover w = (M).halfPlaneCover u := by rw [← hiu, he]
    rwa [hwproj] at hfixed
  · have hwproj : (M).halfPlaneCover w = J ((M).halfPlaneCover u) := by rw [← hiu, he]
    rw [hwproj, hJ] at hfixed
    exact hfixed.symm


/-- The given globally shortest original rectifiable seam has both actual
endpoints fixed by the original annular reflection. The entire native pair
minimum is derived here from ALL original rectifiable competitors. No C1,
preferred lift, chamber, or regular-germ hypothesis is added. -/
theorem annularSixFeet_original_shortest_seam_endpoints_fixed
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (i j : Fin 3) (hij : i ≠ j)
    (p : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D))
    (hpi : p.curve 0 ∈ B i) (hpj : p.curve 1 ∈ B j)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ B i → q.curve 1 ∈ B j →
        (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength q) :
    J (p.curve 0) = p.curve 0 ∧ J (p.curve 1) = p.curve 1 := by
  obtain ⟨hpre, hconvex⟩ := annularOriginal_closedCore_preimage_convex E r x hE hr hin hout
  obtain ⟨_hfront, hBfront⟩ := annularSixFeet_original_cuff_images_subset_frontier
    E r x hE hr hin hout K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hlegal (k : Fin 3) (a : ℍ) (ha : (M).halfPlaneCover a ∈ B k) : a ∈ closure K := by
    rw [← hpre]
    exact frontier_subset_closure (hBfront k ha)
  obtain ⟨u, hu⟩ := (M).halfPlaneCover_surjective (p.curve 0)
  let f := (M).halfPlaneCover_covering.liftPath p.curve u hu.symm
  have hf (t : I) : (M).halfPlaneCover (f t) = p.curve t :=
    congrFun ((M).halfPlaneCover_covering.liftPath_lifts p.curve u hu.symm) t
  have hi : (M).halfPlaneCover (f 0) ∈ B i := by rw [hf]; exact hpi
  have hj : (M).halfPlaneCover (f 1) ∈ B j := by rw [hf]; exact hpj
  have hnative : ∀ a ∈ (M).halfPlaneCover ⁻¹' B i,
      ∀ b ∈ (M).halfPlaneCover ⁻¹' B j, dist (f 0) (f 1) ≤ dist a b := by
    intro a ha b hb
    exact shortest_original_seam_native_dist_le M C (B i) (B j) (closure K) hpre hconvex p hmin f hf
      a b (hlegal i a ha) (hlegal j b hb) ha hb
  have hstart := annularSixFeet_native_shortest_pair_start_fixed E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    Q hvertex hside i j hij (f 0) (f 1) hi hj hnative
  have hend := annularSixFeet_native_shortest_pair_start_fixed E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    Q hvertex hside j i hij.symm (f 1) (f 0) hj hi (by
      intro a ha b hb
      calc
        dist (f 1) (f 0) = dist (f 0) (f 1) := dist_comm _ _
        _ ≤ dist b a := hnative b hb a ha
        _ = dist a b := dist_comm _ _)
  exact ⟨by simpa only [hf] using hstart, by simpa only [hf] using hend⟩

end LowDimensionalTopology.Geometry.Hyperbolic
