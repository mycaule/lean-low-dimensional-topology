/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBookHalfStrip
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCompactExteriorAnalytic

/-! Every actual point of the global canonical collar lying in a source
pants component belongs to one of its two literal incidence copies, with
the SAME normalized lift point. Nonadjacent pieces avoid the entire collar.
This supplies the whole source coverage needed by the corrected atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The actual complementary-component index is determined by any one
common original point. -/
theorem originalFN_component_index_eq_of_common_point
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (a b : Fin (2 * g - 2)) (x : X)
    (ha : x ∈ (D.component a).val) (hb : x ∈ (D.component b).val) : a = b := by
  apply D.component.injective
  apply Subtype.ext
  obtain ⟨u, _hu, he⟩ := (D.component a).property
  obtain ⟨v, _hv, hf⟩ := (D.component b).property
  have hux : x ∈ connectedComponentIn (⋃₀ range (fun j => range (D.cuff j).curve))ᶜ u := he.symm ▸ ha
  have hvx : x ∈ connectedComponentIn (⋃₀ range (fun j => range (D.cuff j).curve))ᶜ v := hf.symm ▸ hb
  exact he.symm.trans ((connectedComponentIn_eq hux).trans ((connectedComponentIn_eq hvx).symm.trans hf))

set_option backward.isDefEq.respectTransparency false in
/-- A point of an actual source component avoids every prescribed full cuff. -/
theorem originalFN_component_not_cuff
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (a : Fin (2 * g - 2)) (x : X) (hx : x ∈ (D.component a).val)
    (j : Fin (3 * g - 3)) : x ∉ range (D.cuff j).curve := by
  obtain ⟨u, _hu, he⟩ := (D.component a).property
  have hcut := connectedComponentIn_subset
    (⋃₀ range (fun j => range (D.cuff j).curve))ᶜ u (he.symm ▸ hx)
  exact fun h => hcut ⟨range (D.cuff j).curve, mem_range_self j, h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two actual copy frames cover ALL canonical-collar points of ALL
source components, preserving the exact native point and copy label. -/
theorem OriginalFNRealization.exists_angular_copy_component_coverage
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ (left : Fin 2) (S : Fin 2 → Deck), OriginalFNCopyLeftGerm D j left ∧
      (∀ c z, (D.pants (inc.copy (j, c)).1).projection
        (LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z) =
          LiZhongQC.adjustProjection M.halfPlaneCover Q z) ∧
      (∀ c, ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
        LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z ∈
          (D.pants (inc.copy (j, c)).1).kernel ↔ if c = left then z.re < 0 else 0 < z.re) ∧
      ∀ a, ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
        LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈ (D.component a).val →
          ∃ c : Fin 2, a = (inc.copy (j, c)).1 ∧
            LiZhongQC.adjustProjection (D.pants (inc.copy (j, c)).1).model.halfPlaneCover (Q * S c) z ∈
              (D.pants (inc.copy (j, c)).1).kernel := by
  obtain ⟨left, hleft, hgeom⟩ :=
    OriginalFNRealization.exists_book_copy_angular_collar_geometry D j hp A Q s hs hAΓ hcov hQA
  choose S hproject _haxis _hU _hfront hfill _hfamily using hgeom
  refine ⟨left, S, hleft, hproject, hfill, ?_⟩
  intro a z hz hza
  have hnonzero : z.re ≠ 0 := by
    intro he
    have hx : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈ range (D.cuff j).curve := by
      rw [originalCuff_normalized_axis_image (D.cuff j) hp A Q s hs hAΓ hcov hQA]
      exact ⟨z, he, rfl⟩
    exact originalFN_component_not_cuff D a _ hza j hx
  have hex : ∃ c : Fin 2, if c = left then z.re < 0 else 0 < z.re := by
    rcases lt_or_gt_of_ne hnonzero with hn | hp'
    · exact ⟨left, by simpa only [ite_true] using hn⟩
    · fin_cases left
      · exact ⟨1, by simpa using hp'⟩
      · exact ⟨0, by simpa using hp'⟩
  obtain ⟨c, hc⟩ := hex
  have hin := (hfill c z hz).mpr hc
  have hPc : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈
      (D.component (inc.copy (j, c)).1).val := by
    rw [← (D.pants (inc.copy (j, c)).1).projection_kernel_image, ← hproject]
    exact mem_image_of_mem _ hin
  exact ⟨c, originalFN_component_index_eq_of_common_point D a (inc.copy (j, c)).1 _ hza hPc, hin⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
