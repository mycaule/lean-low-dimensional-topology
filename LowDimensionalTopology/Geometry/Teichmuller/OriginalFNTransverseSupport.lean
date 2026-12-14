/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularComponentCoverage
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutFibres
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutCompletion

/-! Avoiding every other original cuff forces a connected transverse
geodesic into the two specified adjacent pants and the selected cuff.
The genuine canonical collar proves the local statement at the cuff;
connectedness then propagates it along the entire original full curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Mobius AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The geometric support used by the original three-block data follows
from actual intersection with one cuff and actual avoidance of all others.
The two labelled sides may belong to the same original pants component. -/
theorem OriginalFNRealization.transverse_trace_subset_adjacent
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (r : OriginalClosedGeodesic M)
    (hother : ∀ k : Fin (3 * g - 3), k ≠ j →
      Disjoint (range r.curve) (range (D.cuff k).curve))
    (hmeet : (range r.curve ∩ range (D.cuff j).curve).Nonempty) :
    range r.curve ⊆ (D.component (inc.copy (j, 0)).1).val ∪
      range (D.cuff j).curve ∪ (D.component (inc.copy (j, 1)).1).val := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let L := range (fun k => range (D.cuff k).curve)
  let a₀ := (inc.copy (j, 0)).1
  let a₁ := (inc.copy (j, 1)).1
  let U := (D.component a₀).val ∪ range (D.cuff j).curve ∪ (D.component a₁).val
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    rintro C ⟨k, rfl⟩
    exact ⟨D.cuff k, rfl⟩
  have hcomponentOpen (a : Fin (2 * g - 2)) : IsOpen (D.component a).val :=
    (M.geodesicComplement_open_pathConnected L (finite_range _) hgeo
      (D.component a).val (D.component a).property).1
  have hexComponent {x : X} (hx : x ∈ (⋃₀ L)ᶜ) :
      ∃ a : Fin (2 * g - 2), x ∈ (D.component a).val := by
    let C := connectedComponentIn (⋃₀ L)ᶜ x
    have hC : C ∈ geodesicComplementComponents L := ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := D.component.surjective ⟨C, hC⟩
    refine ⟨a, ?_⟩
    have he := congrArg Subtype.val ha
    exact he.symm ▸ mem_connectedComponentIn hx
  have hoff {x : X} (hxr : x ∈ range r.curve) (hxj : x ∉ range (D.cuff j).curve) :
      x ∈ (⋃₀ L)ᶜ := by
    rintro ⟨C, ⟨k, rfl⟩, hxk⟩
    by_cases hk : k = j
    · exact hxj (hk ▸ hxk)
    · exact disjoint_left.mp (hother k hk) hxr hxk
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := (D.cuff j).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let W := pQ '' hCanonicalRegion (hLogDilationSL s)
  have hstripOpen : IsOpen (hCanonicalRegion (hLogDilationSL s)) := by
    rw [hCanonicalRegion_logDilation]
    exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs)
      UpperHalfPlane.continuous_im
  have hWopen : IsOpen W :=
    (LiZhongQC.adjustProjection_isUniformization hp Q).1.isLocalHomeomorph.isOpenMap _ hstripOpen
  have haxis : range (D.cuff j).curve = pQ '' (HalfPlaneLine.vertical 0).carrier :=
    originalCuff_normalized_axis_image (D.cuff j) hp A Q s hs hAΓ hcov hQA
  obtain ⟨_left, _S, _hleft, _hproject, _hfill, hcover⟩ :=
    OriginalFNRealization.exists_angular_copy_component_coverage D j hp A Q s hs hAΓ hcov hQA
  have hWr (t : ℝ) (ht : r.curve t ∈ W) : r.curve t ∈ U := by
    by_cases htj : r.curve t ∈ range (D.cuff j).curve
    · exact Or.inl (Or.inr htj)
    · obtain ⟨a, hta⟩ := hexComponent (hoff (mem_range_self t) htj)
      obtain ⟨z, hz, he⟩ := ht
      have hzA : LiZhongQC.adjustProjection M.halfPlaneCover Q z ∈ (D.component a).val := by
        change pQ z ∈ (D.component a).val
        rw [he]
        exact hta
      obtain ⟨c, hac, _hin⟩ := hcover a z hz hzA
      fin_cases c
      · refine Or.inl (Or.inl ?_)
        change r.curve t ∈ (D.component (inc.copy (j, 0)).1).val
        simpa [hac] using hta
      · refine Or.inr ?_
        change r.curve t ∈ (D.component (inc.copy (j, 1)).1).val
        simpa [hac] using hta
  let T := r.curve ⁻¹' U
  have hTopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    rcases ht with (ht₀ | htj) | ht₁
    · apply Filter.mem_of_superset (((hcomponentOpen a₀).preimage r.continuous).mem_nhds ht₀)
      intro v hv
      exact Or.inl (Or.inl hv)
    · have htW : r.curve t ∈ W := by
        obtain ⟨z, hz, he⟩ := haxis ▸ htj
        refine ⟨z, ?_, he⟩
        rw [hCanonicalRegion_logDilation]
        change |Real.sinh s * z.re| < z.im
        change z.re = 0 at hz
        simpa only [hz, mul_zero, abs_zero] using z.im_pos
      apply Filter.mem_of_superset ((hWopen.preimage r.continuous).mem_nhds htW)
      intro v hv
      exact hWr v hv
    · apply Filter.mem_of_superset (((hcomponentOpen a₁).preimage r.continuous).mem_nhds ht₁)
      intro v hv
      exact Or.inr hv
  have hTcomplOpen : IsOpen Tᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have htU : r.curve t ∉ U := ht
    have htj : r.curve t ∉ range (D.cuff j).curve := fun h => htU (Or.inl (Or.inr h))
    obtain ⟨a, hta⟩ := hexComponent (hoff (mem_range_self t) htj)
    have ha₀ : a ≠ a₀ := fun h => htU (Or.inl (Or.inl (h ▸ hta)))
    have ha₁ : a ≠ a₁ := fun h => htU (Or.inr (h ▸ hta))
    have hsub : (D.component a).val ⊆ Uᶜ := by
      intro x hx hxU
      rcases hxU with (hx₀ | hxj) | hx₁
      · exact ha₀ (originalFN_component_index_eq_of_common_point D a a₀ x hx hx₀)
      · exact originalFN_component_not_cuff D a x hx j hxj
      · exact ha₁ (originalFN_component_index_eq_of_common_point D a a₁ x hx hx₁)
    apply Filter.mem_of_superset (((hcomponentOpen a).preimage r.continuous).mem_nhds hta)
    intro v hv
    exact hsub hv
  have hT : IsClopen T := ⟨isOpen_compl_iff.mp hTcomplOpen, hTopen⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, ⟨t, rfl⟩, hx⟩ := hmeet
    exact ⟨t, Or.inl (Or.inr hx)⟩
  have hTall : T = univ := hT.eq_univ hTne
  rintro x ⟨t, rfl⟩
  have ht : t ∈ T := by rw [hTall]; exact mem_univ t
  exact ht

end LowDimensionalTopology.Geometry.Teichmuller
