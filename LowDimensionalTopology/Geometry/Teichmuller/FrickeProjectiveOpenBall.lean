/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrumCompactification
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeDomain
public import LowDimensionalTopology.Geometry.Teichmuller.NativeProjectiveMarkedLengthEmbeddingProof
public import LowDimensionalTopology.Geometry.Surfaces.PositiveProjectiveSubspace

/-! The actual Fricke length image is an open dense ball in the compact projective closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

private theorem open_range_in_closure {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] [LocallyCompactSpace Y] (f : Y → Z) (hf : IsEmbedding f) :
    IsOpen ((Subtype.val : closure (range f) → Z) ⁻¹' range f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨_, h⟩ ⟨x, rfl⟩
  obtain ⟨K, hk, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨V, hv, he⟩ := hf.isInducing.isOpen_iff.mp (isOpen_interior (s := K))
  have hV : f x ∈ V := show x ∈ f ⁻¹' V by rwa [he, mem_interior_iff_mem_nhds]
  have hsub : V ∩ range f ⊆ f '' K := by
    rintro _ ⟨hy, y, rfl⟩
    exact mem_image_of_mem _ (interior_subset (he ▸ (show y ∈ f ⁻¹' V from hy)))
  filter_upwards [(hv.preimage continuous_subtype_val).mem_nhds (x := ⟨f x,h⟩) hV] with y hy
  have hy' := hv.inter_closure ⟨hy, y.property⟩
  exact image_subset_range _ _ (closure_minimal hsub (hk.image hf.continuous).isClosed hy')

/-- The projectivization into the full cone, with zeros allowed on its boundary,
is an embedding of the actual Fricke space. -/
theorem isEmbedding_frickeProjectiveMarkedLengthSpectrum (a₀ : EssentialSimpleFreeClass X) :
    IsEmbedding (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀) := by
  let := nativeFrickeTopology hA
  exact isEmbedding_on_positive_rays (frickeMarkedLengthSpectrum R hg hgenus hA hAlt)
    (fun t => nonzeroMarkedLengthSpectrum R hg hgenus a₀ ((nativeFrickeHomeomorph hA hAlt).symm t))
    (fun _ => rfl) (frickeMarkedLengthSpectrum_properEmbedding_proved R hg hgenus hA hAlt).1.continuous
    (nativeProjectiveMarkedLengthEmbedding_proved R hg hgenus hA hAlt)

/-- The marked-length part is open in the compactification. -/
theorem isOpen_frickeProjectiveMarkedLengthSpectrum (a₀ : EssentialSimpleFreeClass X) :
    IsOpen ((Subtype.val : frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt a₀ →
      ProjectiveNonnegativeSpectrum X) ⁻¹'
        range (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀)) := by
  have ho := (nativeFrickeImage_domain R (Nat.lt_of_succ_le hg) hgenus hA hAlt).1
  let : LocallyCompactSpace (nativeFrickeImage hA) := ho.locallyCompactSpace
  exact open_range_in_closure _
    (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀)

theorem frickeProjectiveMarkedLengthSpectrum_open_ball (a₀ : EssentialSimpleFreeClass X) :
    Nonempty (range (frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀) ≃ₜ
      ball (0 : EuclideanSpace ℝ (Fin (6 * g - 6))) 1) := by
  obtain ⟨H⟩ := (nativeFrickeImage_domain R (Nat.lt_of_succ_le hg) hgenus hA hAlt).2.2.2
  let e₀ : EuclideanSpace ℝ (Fin (6 * g - 6)) ≃L[ℝ] (Fin (6 * g - 6) → ℝ) :=
    PiLp.continuousLinearEquiv _ _ _
  let e₁ := (isEmbedding_frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt a₀).toHomeomorph
  exact ⟨e₁.symm.trans (H.trans (e₀.symm.toHomeomorph.trans Homeomorph.unitBall))⟩

end LowDimensionalTopology.Geometry.Teichmuller
