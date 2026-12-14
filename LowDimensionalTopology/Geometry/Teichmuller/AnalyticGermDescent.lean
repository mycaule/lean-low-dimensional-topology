/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermAction

public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-! Invariant analytic germs and descent through a finite local orbit relation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Group H]


variable (F : H →* Equiv.Perm E) (z : E)
    (hp : ∀ h : H, F h z = z) (ha : ∀ h : H, AnalyticAt ℂ (F h) z)

/-- Germ invariance for the stabilizer is eventual invariance of any representative. -/
theorem mem_fixedGerms_iff (a : analyticGerms z) (f : E → ℂ)
    (he : (Germ.coeRingHom (𝓝 z)) f = a.val) :
    letI := germAction F z hp ha
    a ∈ FixedPoints.subring (analyticGerms z) H ↔
      ∀ h : H, ∀ᶠ w in 𝓝 z, f (F h w) = f w := by
  let := germAction F z hp ha
  have eq (g : H) : g • a = a ↔ ∀ᶠ w in 𝓝 z, f (F g⁻¹ w) = f w := by
    rw [← Subtype.val_inj]
    change a.val.compTendsto (F g⁻¹) (analytic_tendsto F z hp ha g⁻¹) = a.val ↔ _
    rw [← he]
    exact Germ.coe_eq
  constructor
  · intro ha' h
    simpa only [inv_inv] using (eq h⁻¹).mp (ha' h⁻¹)
  · exact fun k g => (eq g).mpr (k g⁻¹)

variable {M : Type*} [TopologicalSpace M] (P : E → M)

omit [NormedSpace ℂ E] [TopologicalSpace M] in
theorem descend_representative [Finite H]
    (hs : ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, P x = P y → ∃ h : H, F h x = y)
    (f : E → ℂ) (hf : ∀ h : H, ∀ᶠ w in 𝓝 z, f (F h w) = f w) :
    ∃ g : M → ℂ, g ∘ P =ᶠ[𝓝 z] f := by
  classical
  obtain ⟨U, hU, h⟩ := hs
  let V := {x ∈ U | ∀ i : H, f (F i x) = f x}
  have hv : V ∈ 𝓝 z := inter_mem hU (eventually_all.mpr hf)
  let g : M → ℂ := fun y =>
    if h : ∃ x ∈ V, P x = y then f h.choose else 0
  refine ⟨g, ?_⟩
  filter_upwards [hv] with x hx
  have hex : ∃ w ∈ V, P w = P x := ⟨x, hx, rfl⟩
  obtain ⟨hh, he⟩ := hex.choose_spec
  obtain ⟨i, hi⟩ := h x hx.1 hex.choose hh.1 he.symm
  simpa only [Function.comp_apply, g, dite_eq_left hex, hi] using hx.2 i

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
