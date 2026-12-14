module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinimumOneSection
public import LowDimensionalTopology.Geometry.Teichmuller.PantsRemainderChart

/-! Minimum-one normalization for the positive pants region of any actual
projective ray set, in particular the entire marked Fricke remainder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X : Type} [TopologicalSpace X] {κ : Type*}
  (L : κ → EssentialSimpleCircle X) (K : Set (ProjectiveNonnegativeSpectrum X))

/-- Keep the actual nonzero spectrum of a point in the positive ray cone. -/
def positivePantsRayConeNonzero (x : positivePantsRayCone L K) : NonzeroNonnegativeSpectrum X :=
  ⟨x.val, by
    obtain ⟨f, hf, _hK⟩ := x.property.1
    exact hf ▸ f.property⟩

theorem projectivize_positivePantsRayConeNonzero_mem (x : positivePantsRayCone L K) :
    projectivizeNonnegativeSpectrum (positivePantsRayConeNonzero L K x) ∈ K := by
  obtain ⟨f, hf, hK⟩ := x.property.1
  have he : f = positivePantsRayConeNonzero L K x := Subtype.ext hf
  rwa [he] at hK

variable [Fintype κ] [Nonempty κ]

set_option backward.isDefEq.respectTransparency false in
/-- The whole positive region of K has its unique minimum-one spectrum,
with exactly the inherited projective and subspace topologies. -/
def pantsRemainderMinimumOneHomeomorph :
    ↥(K ∩ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass)) ≃ₜ
      {x : positivePantsRayCone L K //
        testMin Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) x.val = 1} where
  toFun w := by
    let z : finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
      ⟨w.val, w.property.2⟩
    let v := finiteSpectrumMinSection Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) z
    have hK : projectivizeNonnegativeSpectrum v ∈ K := by
      rw [projectivize_finiteSpectrumMinSection]
      exact w.property.1
    have hpos : ∀ j, 0 < (v.val (L j).freeClass : ℝ) := fun j =>
      finiteSpectrumMinSection_mem Finset.univ Finset.univ_nonempty
        (fun j => (L j).freeClass) z j (Finset.mem_univ j)
    exact ⟨⟨v.val, ⟨⟨v, rfl, hK⟩, hpos⟩⟩,
      testMin_finiteSpectrumMinSection Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) z⟩
  invFun x := by
    let v := positivePantsRayConeNonzero L K x.val
    exact ⟨projectivizeNonnegativeSpectrum v,
      projectivize_positivePantsRayConeNonzero_mem L K x.val,
      v, (fun j _ => x.val.property.2 j), rfl⟩
  left_inv w := by
    apply Subtype.ext
    exact projectivize_finiteSpectrumMinSection Finset.univ Finset.univ_nonempty
      (fun j => (L j).freeClass) ⟨w.val, w.property.2⟩
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    let v := positivePantsRayConeNonzero L K x.val
    let w : finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) :=
      ⟨projectivizeNonnegativeSpectrum v, v, (fun j _ => x.val.property.2 j), rfl⟩
    change (finiteSpectrumMinSection Finset.univ Finset.univ_nonempty
      (fun j => (L j).freeClass) w).val = v.val
    exact congrArg (fun z : NonzeroNonnegativeSpectrum X => z.val)
      (finiteSpectrumMinSection_eq_of_testMin_one
        Finset.univ Finset.univ_nonempty (fun j => (L j).freeClass) w v rfl x.property)
  continuous_toFun := by
    have hc : Continuous (fun w : ↥(K ∩ finiteSpectrumProjectiveDomain Finset.univ
        (fun j => (L j).freeClass)) =>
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
