/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumHausdorff

/-! Compact projective closure from coordinatewise domination by finitely many coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


variable {X : Type} [TopologicalSpace X]
local notation "A₀" => EssentialSimpleFreeClass X
local notation "N₀" => NonnegativeSpectrum X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "π" => projectivizeNonnegativeSpectrum (X := X)

variable {ι : Type*} (F : Finset ι) (a : ι → EssentialSimpleFreeClass X)

def testMass (F : Finset ι) (a : ι → EssentialSimpleFreeClass X) (f : N₀) : ℝ := ∑ i ∈ F, (f (a i) : ℝ)

theorem continuous_testMass : Continuous (testMass F a) :=
  continuous_finsetSum _ fun _ _ => continuous_subtype_val.comp (continuous_apply _)

theorem testMass_scale (w : Ioi (0 : ℝ)) (f : N₀) :
    testMass F a (scaleNonnegativeSpectrumPositive w f) = w.val * testMass F a f := by
  rw [testMass, testMass, Finset.mul_sum]
  rfl

theorem isCompact_testMass_one (D : A₀ → ℝ) :
    IsCompact {f : V₀ | testMass F a f.val = 1 ∧ ∀ b, (f.val b : ℝ) ≤ D b} := by
  let S := {f : N₀ | testMass F a f = 1 ∧ ∀ b, (f b : ℝ) ≤ D b}
  have hc : IsClosed S := by
    have he : S = {f | testMass F a f = 1} ∩ ⋂ b, {f : N₀ | (f b : ℝ) ≤ D b} := by
      ext
      simp [S]
    rw [he]
    refine (isClosed_eq (continuous_testMass F a) continuous_const).inter (isClosed_iInter ?_)
    exact fun b => isClosed_le (continuous_subtype_val.comp (continuous_apply _)) continuous_const
  have hk : IsCompact S := by
    apply (isCompact_univ_pi (fun b => isCompact_Icc (a := (0 : ℝ≥0))
      (b := (D b).toNNReal))).of_isClosed_subset hc
    intro f hf b _
    exact ⟨bot_le, NNReal.coe_le_coe.mp ((hf.2 b).trans (Real.le_coe_toNNReal _))⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  suffices h : Subtype.val '' {f : V₀ | testMass F a f.val = 1 ∧ ∀ b, (f.val b : ℝ) ≤ D b} =
      S by rwa [h]
  apply subset_antisymm
  · exact image_subset_iff.mpr fun _ h => h
  intro f hf
  have hne : f ≠ 0 := by
    intro h
    have he := hf.1
    simp [h, testMass] at he
  exact ⟨⟨f, hne⟩, hf, rfl⟩

theorem compact_projective_closure_of_testMass {Y : Type*} (u : Y → V₀)
    (h : ∀ b, ∃ C : ℝ, ∀ y, ((u y).val b : ℝ) ≤ C * testMass F a (u y).val) :
    IsCompact (closure (range (π ∘ u))) := by
  choose D hd using h
  have hπ := (isQuotientMap_projectivizeNonnegativeSpectrum (X := X)).continuous
  have hk := (isCompact_testMass_one F a D).image hπ
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro _ ⟨y, rfl⟩
  let m := testMass F a (u y).val
  have hm : 0 < m := by
    obtain ⟨b, hb⟩ := positive_coordinate (u y)
    have hn : 0 ≤ m := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
    refine hn.lt_of_ne ?_
    intro he
    have hy : ((u y).val b : ℝ) ≤ D b * m := hd b y
    rw [← he, mul_zero] at hy
    exact hb.not_ge hy
  let w : Ioi (0 : ℝ) := ⟨m⁻¹, inv_pos.mpr hm⟩
  refine ⟨scaleNonzeroNonnegativeSpectrumPositive w (u y), ⟨?_, ?_⟩,
    (projectivizeNonnegativeSpectrum_eq_iff _ _).mpr ⟨w, w.property, fun _ => rfl⟩⟩
  · exact (testMass_scale F a w _).trans (inv_mul_cancel₀ hm.ne')
  intro b
  change m⁻¹ * ((u y).val b : ℝ) ≤ D b
  rw [inv_mul_le_iff₀ hm, mul_comm]
  exact hd b y

end LowDimensionalTopology.Geometry.Surfaces
