/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreRetainedDisks

/-! Deleting the new disks and the actual punctures recovers exactly the original carrier and atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}

set_option backward.isDefEq.respectTransparency false in
/-- The original embedding into the compact region, followed by its
closed inclusion after attachment, realizes both required carrier equalities.
The analytic statement uses the original map, point for point. -/
theorem presentation_of_embedding [T2Space X] (R : RiemannSurface X)
    (hK : IsConnected K) (hne : (interior K).Nonempty)
    (ha : ∀ i, ∀ c ∈ R.charts, AnalyticOnNhd ℂ ((D.e i).trans c) ((D.e i).trans c).source)
    (i : S → X) (hi : IsEmbedding i) (hana : RiemannAnalyticMap A R.toRiemannAtlas
      (i ∘ (Subtype.val : U → S))) (hsub : range i ⊆ K) (hf : (K \ range i).Finite)
    (hfront : i '' (U : Set S)ᶜ = frontier K) :
    HasFiniteRetainedConformalPresentation U A := by
  classical
  let f : S → K := fun s => ⟨i s, hsub (mem_range_self s)⟩
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have hfc : (range f)ᶜ.Finite := by
    apply (hf.preimage (Subtype.val_injective (p := fun x => x ∈ K)).injOn).subset
    rintro x hx
    refine ⟨x.property, ?_⟩
    rintro ⟨s, hs⟩
    exact hx ⟨s, Subtype.ext hs⟩
  have hfi (s : S) : (f s).val ∈ interior K ↔ s ∈ U := by
    have he : i s ∈ frontier K ↔ s ∉ U := by
      rw [← hfront, hi.injective.mem_set_image]
      rfl
    have h : (f s).val ∈ frontier K ↔ (f s).val ∉ interior K :=
      and_iff_right (subset_closure (f s).property)
    exact not_iff_not.mp (h.symm.trans he)
  have hfint (x : K) (hx : x ∉ range f) : x.val ∈ interior K := by
    by_contra hn
    have hb : x.val ∈ frontier K := ⟨subset_closure x.property, hn⟩
    obtain ⟨s, _, hs⟩ := hfront.symm.subset hb
    exact hx ⟨s, Subtype.ext hs⟩
  obtain ⟨T, b, hb, he, hm, han⟩ := D.exists_analytic_surface R hK hne ha
  obtain ⟨d, hd⟩ := D.exists_disks T b hb he hm
  have hP := hfc.image D.core
  let B : FiniteRetainedBoundaryData T :=
    { punctures := hP.toFinset
      circleCount := D.count
      disks := d
      disjoint_closures := by
        intro a b hab
        rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk T,
          ← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk T]
        exact D.closedDisks_disjoint d hd hab
      punctures_disjoint_closures := by
        intro a
        rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk T, hP.coe_toFinset]
        apply disjoint_left.mpr
        rintro _ ⟨x, hx, rfl⟩ hc
        exact (D.core_mem_caps_iff_not_interior x).mp
          ((D.mem_closedDisks_iff d hd (D.core x)).mp (mem_iUnion.mpr ⟨a, hc⟩)) (hfint x hx) }
  have hpun : (B.punctures : Set D.Space) = D.core '' (range f)ᶜ := hP.coe_toFinset
  have hcar : range (D.core ∘ f) =
      {y | y ∉ (B.punctures : Set D.Space) ∧ ∀ j, y ∉ (B.disks j).openDisk} := by
    rw [range_comp, hpun]
    ext y
    change y ∈ D.core '' range f ↔ y ∉ D.core '' (range f)ᶜ ∧ ∀ j, y ∉ (d j).openDisk
    rw [← D.mem_core_iff_outside_openDisks d hd]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => (D.core_injective.mem_set_image.mp h) hx, mem_range_self _⟩
    · rintro ⟨h, x, rfl⟩
      exact mem_image_of_mem _ (not_not.mp (fun hx => h (mem_image_of_mem _ hx)))
  refine hasFiniteRetainedConformalPresentation_of_embedding T B (D.core ∘ f)
    (D.isClosedEmbedding_core.isEmbedding.comp hfe) hcar ?_
    (han (f ∘ (Subtype.val : U → S)) (fun x => (hfi _).mpr x.property) hana)
  have hdisks : (⋃ a, closure (B.disks a).openDisk) = range D.caps := by
    simp_rw [← SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk T]
    exact Set.ext (D.mem_closedDisks_iff d hd)
  change range _ = ((B.punctures : Set D.Space) ∪ ⋃ a, closure (B.disks a).openDisk)ᶜ
  rw [hdisks, hpun]
  ext y
  constructor
  · rintro ⟨s, rfl⟩ (hp | hc)
    · exact (D.core_injective.mem_set_image.mp hp) (mem_range_self _)
    · exact (D.core_mem_caps_iff_not_interior (f s.val)).mp hc ((hfi _).mpr s.property)
  · intro hy
    have h : y ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
    obtain ⟨x, rfl⟩ := h.resolve_right (fun hc => hy (Or.inr hc))
    have hxf : x ∈ range f := not_not.mp fun hn => hy (Or.inl (mem_image_of_mem _ hn))
    obtain ⟨s, rfl⟩ := hxf
    have hs : (f s).val ∈ interior K := not_not.mp
      (fun hn => hy (Or.inr ((D.core_mem_caps_iff_not_interior _).mpr hn)))
    exact ⟨⟨s, (hfi s).mp hs⟩, rfl⟩

end RoundCoreCollars


end LowDimensionalTopology.Geometry.Surfaces
