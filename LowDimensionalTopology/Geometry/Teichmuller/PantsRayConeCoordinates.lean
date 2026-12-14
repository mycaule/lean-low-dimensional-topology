/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsRemainderChart

/-! Reciprocal-minimum coordinates for an arbitrary collection of positive projective rays. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation


variable {X : Type} [TopologicalSpace X] {κ : Type*} [Fintype κ] [Nonempty κ]
    (L : κ → EssentialSimpleCircle X) (K : Set (ProjectiveNonnegativeSpectrum X))

set_option quotPrecheck false in
local notation "a" => (fun j => (L j).freeClass)
local notation "F" => (Finset.univ : Finset κ)
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "U₁" => positivePantsRayCone L K
set_option quotPrecheck false in
local notation "W₁" => (K ∩ finiteSpectrumProjectiveDomain F a)
set_option quotPrecheck false in
local notation "S₁" => {w : finiteSpectrumProjectiveDomain F a | w.val ∈ K}

omit [Fintype κ] [Nonempty κ] in
theorem positivePantsRayCone_nonzero (x : ↥U₁) : x.val ≠ 0 := by
  obtain ⟨f,hf,_⟩ := x.property.1
  rw [← hf]
  exact f.property

omit [Fintype κ] [Nonempty κ] in
theorem positivePantsRayCone_projectivize (x : ↥U₁) :
    projectivizeNonnegativeSpectrum (⟨_,positivePantsRayCone_nonzero L K x⟩ : V₀) ∈ K := by
  obtain ⟨f,hf,h⟩ := x.property.1
  exact (show (⟨_,positivePantsRayCone_nonzero L K x⟩ : V₀) = f from Subtype.ext hf.symm).symm ▸ h

def positivePantsMinSource : Set (positiveFiniteSpectrumDomain F a) :=
  {f | projectivizeNonnegativeSpectrum f.val ∈ K ∧
    1 < testMin F Finset.univ_nonempty a f.val.val}

def positivePantsThickEquiv :
    pantsSpectrumThickPart U₁ L 1 ≃ₜ positivePantsMinSource L K where
  toFun x :=
    ⟨⟨⟨_,positivePantsRayCone_nonzero L K x.val⟩,fun j _ => x.val.property.2 j⟩,
      positivePantsRayCone_projectivize L K x.val,
      (lt_testMin_iff F Finset.univ_nonempty a _ 1).mpr (fun j _ => x.property j)⟩
  invFun f :=
    ⟨⟨_,⟨f.val.val,rfl,f.property.1⟩,fun j => f.val.property j (Finset.mem_univ _)⟩,
      fun j => (lt_testMin_iff F Finset.univ_nonempty a _ 1).mp f.property.2 j (Finset.mem_univ j)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

omit [Nonempty κ] in
def positivePantsRayFlatten : ↥S₁ ≃ₜ ↥W₁ where
  toFun w := ⟨w.val.val,w.property,w.val.property⟩
  invFun w := ⟨⟨_,w.property.2⟩,w.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def positivePantsMinCoordinates :
    pantsSpectrumThickPart U₁ L 1 ≃ₜ (↥W₁ × Ioo (0 : ℝ) 1) :=
  (positivePantsThickEquiv L K).trans
    ((restrictRadialProductAboveOne (finiteSpectrumMinHomeomorph F Finset.univ_nonempty a)
      S₁).trans (Homeomorph.prodCongr (positivePantsRayFlatten L K) (Homeomorph.refl _)))

end LowDimensionalTopology.Geometry.Teichmuller
