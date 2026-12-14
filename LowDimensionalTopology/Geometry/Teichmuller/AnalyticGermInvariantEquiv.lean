/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermDescent

public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-! Pullback identifies a quotient germ ring with the actual stabilizer-invariant germs. -/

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
    {M : Type*} [TopologicalSpace M] (P : E → M) (m : M)
    (A : Subring (M → ℂ)) (hA : ∀ f, f ∈ A ↔ AnalyticAt ℂ (f ∘ P) z)
    (hP : Filter.map P (𝓝 z) = 𝓝 m) (hfix : ∀ h : H, ∀ᶠ w in 𝓝 z, P (F h w) = P w)

local notation "B" => A.map (Germ.coeRingHom (𝓝 m))

/-- Pullback of actual quotient germs at the chosen center. -/
def analyticPullback : B →+* analyticGerms z :=
  ((pullHom P hP.le).comp (B).subtype).codRestrict (analyticGerms z) (by
    rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
    exact Subring.mem_map.mpr ⟨f ∘ P, (hA f).mp hf, rfl⟩)

theorem analyticPullback_injective :
    Function.Injective (analyticPullback z P m A hA hP) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ he
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
  obtain ⟨g, hg, rfl⟩ := Subring.mem_map.mp hy
  have h : (f ∘ P) =ᶠ[𝓝 z] (g ∘ P) := Germ.coe_eq.mp (congrArg Subtype.val he)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  rw [← hP]
  exact eventually_map.mpr h

include hfix in
theorem analyticPullback_isFixed (a : B) :
    letI := germAction F z hp ha
    analyticPullback z P m A hA hP a ∈ FixedPoints.subring (analyticGerms z) H := by
  rcases a with ⟨x, hx⟩
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
  apply (mem_fixedGerms_iff F z hp ha _ (f ∘ P) rfl).mpr
  intro h
  filter_upwards [hfix h] with w hw using congrArg f hw

/-- Only the orbit relation in a neighborhood of the center is required. -/
def equivFixedGerms [Finite H]
    (hs : ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, P x = P y → ∃ h : H, F h x = y) :
    letI := germAction F z hp ha
    B ≃+* FixedPoints.subring (analyticGerms z) H := by
  letI := germAction F z hp ha
  let L := (analyticPullback z P m A hA hP).codRestrict (FixedPoints.subring (analyticGerms z) H)
    (analyticPullback_isFixed F z hp ha P m A hA hP hfix)
  apply RingEquiv.ofBijective L
  constructor
  · exact fun x y he => analyticPullback_injective z P m A hA hP (congrArg Subtype.val he)
  rintro ⟨⟨x, hx⟩, hi⟩
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp hx
  have he := (mem_fixedGerms_iff F z hp ha _ f rfl).mp hi
  obtain ⟨g, hg⟩ := descend_representative F z P hs f he
  change AnalyticAt ℂ f z at hf
  have hga : g ∈ A := (hA g).mpr (hf.congr hg.symm)
  refine ⟨⟨Germ.coeRingHom (𝓝 m) g, Subring.mem_map.mpr ⟨g, hga, rfl⟩⟩, ?_⟩
  exact Subtype.ext (Subtype.ext (Germ.coe_eq.mpr hg))

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
