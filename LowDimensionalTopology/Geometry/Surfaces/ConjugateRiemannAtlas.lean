/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! The conjugate complex structure with the original chart domains and conjugated coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces


open scoped ComplexConjugate
namespace RiemannAtlas
variable {X : Type} [TopologicalSpace X]

/-- Realize complex conjugation as an involution on the coordinate plane. -/
def conjugation : ℂ ≃ₜ ℂ where
  toFun := conj
  invFun := conj
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  continuous_toFun := Complex.continuous_conj
  continuous_invFun := Complex.continuous_conj

/-- The conjugated coordinate on the same open set. -/
def conjugateChart (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X ℂ :=
  e.trans conjugation.toOpenPartialHomeomorph

theorem conjugateChart_source (e : OpenPartialHomeomorph X ℂ) :
    (conjugateChart e).source = e.source := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

theorem conjugateChart_apply (e : OpenPartialHomeomorph X ℂ) (x : X) :
    conjugateChart e x = conj (e x) := rfl

theorem conjugateChart_symm_apply (e : OpenPartialHomeomorph X ℂ) (z : ℂ) :
    (conjugateChart e).symm z = e.symm (conj z) := rfl

/-- The complex structure of the opposite sheet. -/
def conjugate (A : RiemannAtlas X) : RiemannAtlas X where
  charts := conjugateChart '' A.charts
  cover := by
    intro x
    obtain ⟨e, he, hx⟩ := A.cover x
    exact ⟨_, mem_image_of_mem _ he, (conjugateChart_source e).symm.subset hx⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    apply DifferentiableOn.analyticOnNhd _ (OpenPartialHomeomorph.open_source _)
    intro z hz
    have h : conj z ∈ (e.symm.trans f).source := ⟨hz.1.2, hz.2.1⟩
    have ha := (A.compatible _ he _ hf _ h).differentiableAt.conj_conj
    rw [Complex.conj_conj] at ha
    exact ha.differentiableWithinAt

theorem conjugateChart_mem (A : RiemannAtlas X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ A.charts) : conjugateChart e ∈ A.conjugate.charts :=
  mem_image_of_mem _ he

end RiemannAtlas


end LowDimensionalTopology.Geometry.Surfaces
