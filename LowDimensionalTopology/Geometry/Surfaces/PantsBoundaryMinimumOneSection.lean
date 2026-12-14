module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinimumOneSection
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsProjectiveInteriorChart

/-! Positive original boundary rays have their unique minimum-one
weighted-intersection representatives, with the inherited original topology. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
    {κ : Type*} [Fintype κ] [Nonempty κ] (L : κ → EssentialSimpleCircle X)

set_option backward.isDefEq.respectTransparency false in
/-- The original positive-pants boundary domain is exactly its minimum-one
section. This normalization changes no original curve coordinate arbitrarily. -/
def pantsBoundaryMinimumOneHomeomorph :
    nativePantsBoundaryDomain R hg hR L hGeom ≃ₜ
      {x : pantsIntersectionSpectrumDomain R hg hR hGeom L //
        testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1} where
  toFun w := by
    let z : finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
      ⟨w.val, w.property.2⟩
    let v := finiteSpectrumMinSection Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) z
    have hB : projectivizeNonnegativeSpectrum v ∈ originalThurstonBoundary R hg hR hGeom := by
      rw [projectivize_finiteSpectrumMinSection]
      exact w.property.1
    have hclosure := (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff
      R hg hR hGeom v).mp hB
    have hpos : ∀ j, 0 < (v.val (L j).freeClass : ℝ) := fun j =>
      finiteSpectrumMinSection_mem Finset.univ Finset.univ_nonempty
        (fun j => (L j).freeClass) z j (Finset.mem_univ j)
    exact ⟨⟨v.val, ⟨⟨hclosure, fun hz => v.property (mem_singleton_iff.mp hz)⟩, hpos⟩⟩,
      testMin_finiteSpectrumMinSection Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) z⟩
  invFun x := by
    let v : NonzeroNonnegativeSpectrum X := ⟨x.val.val,
      fun hz => x.val.property.1.2 (mem_singleton_iff.mpr hz)⟩
    exact ⟨projectivizeNonnegativeSpectrum v,
      (projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff R hg hR hGeom v).mpr
        x.val.property.1.1,
      v, (fun j _ => x.val.property.2 j), rfl⟩
  left_inv w := by
    apply Subtype.ext
    exact projectivize_finiteSpectrumMinSection Finset.univ Finset.univ_nonempty
      (fun j => (L j).freeClass) ⟨w.val, w.property.2⟩
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    let v : NonzeroNonnegativeSpectrum X := ⟨x.val.val,
      fun hz => x.val.property.1.2 (mem_singleton_iff.mpr hz)⟩
    let w : finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
      ⟨projectivizeNonnegativeSpectrum v, v, (fun j _ => x.val.property.2 j), rfl⟩
    change (finiteSpectrumMinSection Finset.univ Finset.univ_nonempty
      (fun j => (L j).freeClass) w).val = v.val
    exact congrArg (fun z : NonzeroNonnegativeSpectrum X => z.val)
      (finiteSpectrumMinSection_eq_of_testMin_one
        Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) w v rfl x.property)
  continuous_toFun := by
    have hc : Continuous (fun w : nativePantsBoundaryDomain R hg hR L hGeom =>
        (⟨w.val, w.property.2⟩ : finiteSpectrumProjectiveDomain Finset.univ
          (fun j => (L j).freeClass))) := continuous_subtype_val.subtype_mk _
    exact ((continuous_subtype_val.comp ((continuous_finiteSpectrumMinSection
      Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass)).comp hc)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply isQuotientMap_projectivizeNonnegativeSpectrum.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

end LowDimensionalTopology.Geometry.Teichmuller
