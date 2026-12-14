module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientCoreTraceHomotopy

/-! Naturality of the actual identity-extended annular full turn. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Moving the entire actual annulus by a homeomorphism conjugates its
literal ambient full turn. The same annular circle parameter is retained. -/
theorem dehnAmbientHomeomorph_comp_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (e : X ≃ₜ Y)
    (hB : Topology.IsClosedEmbedding (e ∘ A))
    (hBo : IsOpen ((e ∘ A) '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) :
    ∀ x : X, dehnAmbientHomeomorph (e ∘ A) hB hBo (e x) =
      e (dehnAmbientHomeomorph A hA hAo x) := by
  intro x
  by_cases hx : x ∈ range A
  · obtain ⟨⟨s, t⟩, rfl⟩ := hx
    change dehnAmbientHomeomorph (e ∘ A) hB hBo ((e ∘ A) (s, t)) = _
    rw [dehnAmbientHomeomorph_apply_image, dehnAmbientHomeomorph_apply_image]
    rfl
  · have hxe : e x ∉ range (e ∘ A) := by
      rintro ⟨p, hp⟩
      exact hx ⟨p, e.injective hp⟩
    rw [dehnAmbientHomeomorph_apply_not_mem _ _ _ hxe,
      dehnAmbientHomeomorph_apply_not_mem _ _ _ hx]

/-- The inverse full turn has the same actual naturality square. -/
theorem dehnAmbientHomeomorph_symm_comp_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (e : X ≃ₜ Y)
    (hB : Topology.IsClosedEmbedding (e ∘ A))
    (hBo : IsOpen ((e ∘ A) '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) :
    ∀ x : X, (dehnAmbientHomeomorph (e ∘ A) hB hBo).symm (e x) =
      e ((dehnAmbientHomeomorph A hA hAo).symm x) := by
  intro x
  apply (dehnAmbientHomeomorph (e ∘ A) hB hBo).injective
  rw [Homeomorph.apply_symm_apply]
  have h := dehnAmbientHomeomorph_comp_homeomorph A hA hAo e hB hBo
    ((dehnAmbientHomeomorph A hA hAo).symm x)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- Conjugation by a homeomorphism homotopic to the identity does not
change the homotopy class of any self homeomorphism. -/
theorem homeomorph_conjugate_homotopic_of_homotopic_id
    {X : Type} [TopologicalSpace X] (f e : X ≃ₜ X)
    (he : ContinuousMap.Homotopic (ContinuousMap.ofClass e)
      (ContinuousMap.id X)) :
    ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((e.symm.trans f).trans e)) (ContinuousMap.ofClass f) := by
  have hi : ContinuousMap.Homotopic (ContinuousMap.ofClass e.symm) (ContinuousMap.id X) :=
    homotopic_homeomorph_symm (f := e) (g := Homeomorph.refl X) he
  have h := he.comp ((ContinuousMap.Homotopic.refl (ContinuousMap.ofClass f)).comp hi)
  have hleft : (ContinuousMap.ofClass e).comp
      ((ContinuousMap.ofClass f).comp (ContinuousMap.ofClass e.symm)) =
      ContinuousMap.ofClass ((e.symm.trans f).trans e) := ContinuousMap.ext fun _ => rfl
  rw [hleft] at h
  simpa only [ContinuousMap.comp_id, ContinuousMap.id_comp] using h

end LowDimensionalTopology.Geometry.Surfaces
