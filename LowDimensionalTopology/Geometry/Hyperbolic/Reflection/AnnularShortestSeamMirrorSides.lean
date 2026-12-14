/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamMirrorSides
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairAllMirrorNielsenInvariance

/-! Every actual globally shortest original annular seam has both lift
endpoints on the same closed side of all three original mirrors. The closed
convex Nielsen lift, every reflection square, and preservation of the target
cuff are proved for the unchanged quotient; no such geometry is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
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

/-- The entire preimage of the actual original closed core is the closure
of its genuine native Nielsen lift, which is truly hyperbolically convex. -/
theorem annularOriginal_closedCore_preimage_convex :
    (M).halfPlaneCover ⁻¹' closure C = closure K ∧ HConvex (closure K) := by
  have hpre : (M).halfPlaneCover ⁻¹' C = K := by
    change (P).cayleyCoordinate ⁻¹' (mobiusDomainProjection (D).domain ⁻¹' C) = K
    rw [preimage_threeBoundaryOpenCore D hNE]
  refine ⟨?_, (annularPairOriginalNielsenLift_properties E r x hE hr hin hout).2.2.closure⟩
  rw [(M).halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
    (M).halfPlaneCover_covering.continuous, hpre]

/-- On the unchanged original annular quotient, the endpoints of every
actual lift of a globally shortest original rectifiable seam lie on the
same closed side of each of its three original mirrors. -/
theorem annularOriginal_shortest_seam_mirror_sides_of_lift
    (A B : Set (MobiusDomainQuotient (D).domain))
    (hB : ∃ y ∈ frontier C, connectedComponentIn (frontier C) y = B)
    (p : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D))
    (hpC : range p.curve ⊆ closure C) (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength q)
    (f : C(I, ℍ)) (hf : ∀ t : I, (M).halfPlaneCover (f t) = p.curve t) :
    ∀ i : Fin 3, 0 ≤ (S i).normalTimeAt (f 0) * (S i).normalTimeAt (f 1) := by
  obtain ⟨hpre, hconvex⟩ := annularOriginal_closedCore_preimage_convex E r x hE hr hin hout
  intro i
  apply shortest_original_seam_normal_mul_nonneg M C A B (closure K) hpre hconvex (S i) J
    (fun w => (annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout i w).symm)
    ?_ ?_ p hpC hpA hpB hmin f hf
  · intro y hy
    rw [← annularPairDiscQuotientReflection_preserves_closedCore E r x hE hr hin hout]
    exact mem_image_of_mem J hy
  · intro y hy
    rw [← annularPairDiscQuotientReflection_preserves_each_boundary_component E r x hE hr hin hout B hB]
    exact mem_image_of_mem J hy

/-- The actual all-rectifiable C1 minimality field supplies these three
mirror inequalities from every prescribed genuine starting lift. No chosen
or preferred lift is required as a certificate. -/
theorem annularOriginal_shortest_c1_seam_exists_lift_mirror_sides
    (A B : Set (MobiusDomainQuotient (D).domain))
    (hB : ∃ y ∈ frontier C, connectedComponentIn (frontier C) y = B)
    (p : HyperbolicSurfaceC1CurvePiece M)
    (hpC : range p.curve ⊆ closure C) (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        ENNReal.ofReal p.length ≤ (M).rectifiableCurveLength q)
    (u : ℍ) (hu : (M).halfPlaneCover u = p.curve 0) :
    ∃ f : C(I, ℍ), f 0 = u ∧ (∀ t : I, (M).halfPlaneCover (f t) = p.curve t) ∧
      ∀ i : Fin 3, 0 ≤ (S i).normalTimeAt (f 0) * (S i).normalTimeAt (f 1) := by
  let f := (M).halfPlaneCover_covering.liftPath p.curve u hu.symm
  have hf (t : I) : (M).halfPlaneCover (f t) = p.curve t :=
    congrFun ((M).halfPlaneCover_covering.liftPath_lifts p.curve u hu.symm) t
  refine ⟨f, (M).halfPlaneCover_covering.liftPath_zero p.curve u hu.symm, hf, ?_⟩
  apply annularOriginal_shortest_seam_mirror_sides_of_lift E r x hE hr hin hout A B hB
    p.toRectifiable hpC hpA hpB ?_ f hf
  intro q hqC hqA hqB
  rw [p.toRectifiable_length]
  exact hmin q hqC hqA hqB

end LowDimensionalTopology.Geometry.Hyperbolic
