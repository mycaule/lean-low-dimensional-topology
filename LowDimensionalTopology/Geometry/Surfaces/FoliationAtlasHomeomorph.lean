module

public import LowDimensionalTopology.Geometry.Surfaces.SingularMeasuredFoliation
public import Mathlib.Topology.Order.IntermediateValue

/-! Actual homeomorphisms preserving local plaques transport the original transverse arcs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] {R : ClosedRiemannSurface X}

def PreservesSingularFoliationAtlas (A : SingularFoliationAtlas R) (f : X ≃ₜ X) : Prop :=
  f '' A.singular = A.singular ∧
    ∀ p ∉ A.singular, ∃ e ∈ A.charts, ∃ d ∈ A.charts,
      ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ e.source ∩ f ⁻¹' d.source ∧
        ∀ x ∈ W, ∀ y ∈ W,
          (e x).im = (e y).im ↔ (d (f x)).im = (d (f y)).im

theorem PreservesSingularFoliationAtlas.symm {A : SingularFoliationAtlas R} {f : X ≃ₜ X}
    (hf : PreservesSingularFoliationAtlas A f) : PreservesSingularFoliationAtlas A f.symm := by
  have hs : f.symm '' A.singular = A.singular := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      rw [← hf.1] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa only [f.symm_apply_apply] using hz
    · intro x hx
      refine ⟨f x, ?_, f.symm_apply_apply x⟩
      rw [← hf.1]
      exact ⟨x, hx, rfl⟩
  refine ⟨hs, ?_⟩
  intro p hp
  have hx : f.symm p ∉ A.singular := by
    intro h
    apply hp
    rw [← hf.1]
    exact ⟨f.symm p, h, f.apply_symm_apply p⟩
  obtain ⟨e, he, d, hd, W, hWo, hxW, hWsub, hW⟩ := hf.2 (f.symm p) hx
  refine ⟨d, hd, e, he, f '' W, f.isOpenMap W hWo, ⟨f.symm p, hxW, f.apply_symm_apply p⟩, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨(hWsub hy).2, by simpa only [mem_preimage, f.symm_apply_apply] using (hWsub hy).1⟩
  · rintro x ⟨y, hy, rfl⟩ z ⟨w, hw, rfl⟩
    simpa only [f.symm_apply_apply] using (hW y hy w hw).symm

theorem PreservesSingularFoliationAtlas.exists_transverseArc_image
    {A : SingularFoliationAtlas R} {f : X ≃ₜ X}
    (hf : PreservesSingularFoliationAtlas A f) (α : A.TransverseArc) :
    ∃ β : A.TransverseArc, ∀ t, β.curve t = f (α.curve t) := by
  let c : C(unitInterval, X) := (ContinuousMap.ofClass f).comp α.curve
  have hemb : Topology.IsEmbedding c := f.isEmbedding.comp α.isEmbedding
  have hregular : ∀ t, c t ∉ A.singular := by
    intro t ht
    change f (α.curve t) ∈ A.singular at ht
    rw [← hf.1] at ht
    obtain ⟨x, hx, hxeq⟩ := ht
    exact α.regular t (f.injective hxeq ▸ hx)
  have hcross : ∀ t : unitInterval, ∃ d ∈ A.charts, ∃ J : Set unitInterval,
      IsOpen J ∧ t ∈ J ∧ (∀ s ∈ J, c s ∈ d.source) ∧
        (StrictMonoOn (fun s => (d (c s)).im) J ∨ StrictAntiOn (fun s => (d (c s)).im) J) := by
    intro t
    obtain ⟨e, he, d, hd, W, hWo, htW, hWsub, hW⟩ := hf.2 (α.curve t) (α.regular t)
    obtain ⟨e', he', J, hJo, htJ, hJsource, hJmono⟩ := α.crosses t
    obtain ⟨V, hVo, htV, _, hV⟩ := A.compatible e' he' e he (α.curve t)
      ⟨hJsource t htJ, (hWsub htW).1⟩
    have hN : J ∩ α.curve ⁻¹' (W ∩ V) ∈ 𝓝 t := inter_mem (hJo.mem_nhds htJ)
      (α.curve.continuous.continuousAt.preimage_mem_nhds ((hWo.inter hVo).mem_nhds ⟨htW, htV⟩))
    obtain ⟨a, b, htab, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds hN
    have hsource : ∀ u ∈ Icc a b, c u ∈ d.source := fun u hu => (hWsub (habsub hu).2.1).2
    have hcont : ContinuousOn (fun u => (d (c u)).im) (Icc a b) :=
      Complex.continuous_im.comp_continuousOn (d.continuousOn.comp c.continuous.continuousOn hsource)
    have hinj : (Icc a b).InjOn (fun u => (d (c u)).im) := by
      intro u hu v hv huv
      have heq : (e (α.curve u)).im = (e (α.curve v)).im :=
        (hW _ (habsub hu).2.1 _ (habsub hv).2.1).mpr huv
      have heq' := (hV _ (habsub hu).2.2 _ (habsub hv).2.2).mpr heq
      rcases hJmono with hm | hm
      · exact hm.injOn (habsub hu).1 (habsub hv).1 heq'
      · exact hm.injOn (habsub hu).1 (habsub hv).1 heq'
    have hmono := hcont.strictMonoOn_of_injOn_Icc' (htab.1.trans htab.2) hinj
    exact ⟨d, hd, interior (Icc a b), isOpen_interior, mem_interior_iff_mem_nhds.mpr habN,
      fun u hu => hsource u (interior_subset hu),
      hmono.imp (fun h => h.mono interior_subset) (fun h => h.mono interior_subset)⟩
  exact ⟨⟨c, hemb, hregular, hcross⟩, fun _ => rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
