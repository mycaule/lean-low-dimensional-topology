/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHandleReflection

/-! A genuine local reflection in one embedded open pants reverses any
global homological orientation. The embedding and local chart need only
be topological; no analytic or smooth comparison is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

/-- A global homeomorphism agreeing with literal pants conjugation near
the actual embedded origin reverses every global homological orientation.
Changes supported in boundary collars can therefore be retained. -/
theorem not_preserves_homologicalOrientation_of_local_pants_reflection
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (o : HomologicalOrientation X ℂ 2) (J : X ≃ₜ X)
    (P : pantsPlanarRegion → X) (hP : IsOpenEmbedding P)
    (hJ : ∀ᶠ z in 𝓝 (⟨0, by norm_num [pantsPlanarRegion]⟩ : pantsPlanarRegion),
      J (P z) = P (pantsPlanarReflection z)) :
    o.comap J.isOpenEmbedding ≠ o := by
  let z₀ : pantsPlanarRegion := ⟨0, by norm_num [pantsPlanarRegion]⟩
  let : Nonempty pantsPlanarRegion := ⟨z₀⟩
  let A := hP.toOpenPartialHomeomorph P
  let B := isOpen_pantsPlanarRegion.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : pantsPlanarRegion → ℂ)
  let φ := A.symm.trans B
  let x := P z₀
  have hA (z : pantsPlanarRegion) : A.symm (P z) = z := hP.toOpenPartialHomeomorph_left_inv
  have hB (w : ℂ) (hw : w ∈ pantsPlanarRegion) : (B.symm w).val = w := by
    exact B.right_inv ⟨⟨w, hw⟩, mem_univ _, rfl⟩
  have hB₀ : B.symm 0 = z₀ := Subtype.ext (hB 0 z₀.property)
  have hxφ : x ∈ φ.source := by
    change x ∈ A.target ∧ A.symm x ∈ B.source
    exact ⟨⟨z₀, mem_univ _, rfl⟩, mem_univ _⟩
  have hφx : φ x = 0 := by
    change (A.symm (P z₀)).val = 0
    rw [hA]
  have hz₀ : pantsPlanarReflection z₀ = z₀ := Subtype.ext (by simp [z₀])
  have hx : J x = x := by
    have h := hJ.self_of_nhds
    change J (P z₀) = P (pantsPlanarReflection z₀) at h
    simpa only [hz₀] using h
  have hBtarget : (0 : ℂ) ∈ B.target := ⟨z₀, mem_univ _, rfl⟩
  have hBt : Tendsto B.symm (𝓝 (0 : ℂ)) (𝓝 z₀) := by
    simpa only [hB₀] using (B.symm.continuousAt hBtarget).tendsto
  have hlocal : (φ ∘ J ∘ φ.symm) =ᶠ[𝓝 (0 : ℂ)] conj := by
    filter_upwards [hBt.eventually hJ,
      isOpen_pantsPlanarRegion.mem_nhds z₀.property] with w hw hwp
    change (A.symm (J (P (B.symm w)))).val = conj w
    rw [hw, hA, pantsPlanarReflection_apply, hB w hwp]
  have hder : HasFDerivAt (φ ∘ J ∘ φ.symm) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ x) := by
    rw [hφx]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq hlocal
  have hdet : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0 := by
    change LinearMap.det Complex.conjAe.toLinearEquiv.toLinearMap < 0
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Complex.toMatrix_conjAe]
    norm_num [Matrix.det_fin_two]
  exact not_preserves_homologicalOrientation_of_fixed_negative_chart o J x hx φ hxφ _ hder hdet

end LowDimensionalTopology.Geometry.Surfaces
