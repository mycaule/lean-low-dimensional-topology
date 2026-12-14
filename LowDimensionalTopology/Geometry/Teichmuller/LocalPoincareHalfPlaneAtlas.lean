/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlasTensor
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
public import LowDimensionalTopology.Geometry.Hyperbolic.ModelMaps.HyperbolicExamples

/-! Actual half-plane charts with real SL overlap germs produce the same
local disk atlas used in native target metric identification. Cayley
conjugation and normalized disk coefficients are constructed internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic Mobius Auxiliary.Analysis
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The actual Cayley coordinate as an open partial homeomorphism. -/
def halfPlaneDiscChart : OpenPartialHomeomorph ℍ ℂ :=
  originalSLDiscCoordinate.toOpenPartialHomeomorph.trans discFiniteChart

/-- The Cayley coordinate is defined at every actual half-plane point. -/
theorem halfPlaneDiscChart_source : halfPlaneDiscChart.source = univ := by
  ext z
  change (z ∈ univ ∧ originalSLDiscCoordinate z ∈ discFiniteChart.source) ↔ z ∈ univ
  rw [discFiniteChart_source]
  simp only [mem_univ, and_self]

/-- This partial homeomorphism retains the literal native Cayley formula. -/
theorem halfPlaneDiscChart_apply (z : ℍ) :
    halfPlaneDiscChart z = (cayleyHomeomorph z : ℂ) :=
  congrArg Subtype.val (discFiniteHomeomorph.apply_symm_apply (cayleyHomeomorph z))

/-- Every given real SL action has genuine normalized disk coefficients
in these same actual Cayley coordinates. -/
theorem exists_normalized_disc_action (A : Deck) :
    ∃ a c : ℂ, ∃ _hdet : Complex.normSq a - Complex.normSq c = 1,
      ∀ z : ℍ, (cayleyHomeomorph (A • z) : ℂ) =
        discFractionalMap a c (cayleyHomeomorph z : ℂ) := by
  have hpres : (discCayleyMobius A).val '' extendedUnitDisc = extendedUnitDisc := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hh := (originalSLDiscHomeomorph A ⟨z, hz⟩).property
      rwa [originalSLDiscHomeomorph_coe] at hh
    · intro z hz
      obtain ⟨w, hw⟩ := (originalSLDiscHomeomorph A).surjective ⟨z, hz⟩
      refine ⟨w.val, w.property, ?_⟩
      exact (originalSLDiscHomeomorph_coe A w).symm.trans (congrArg Subtype.val hw)
  obtain ⟨a, c, hdet, hnormal⟩ := complexMobius_disc_normal_form (discCayleyMobius A) hpres
  have hfinite (z : ℍ) :
      (originalSLDiscCoordinate z).val = ((cayleyHomeomorph z : ℂ) : ExtendedComplex) :=
    (discFiniteChart_coe _).symm.trans
      (congrArg (fun w : ℂ => (w : ExtendedComplex)) (halfPlaneDiscChart_apply z))
  refine ⟨a, c, hdet, fun z => ?_⟩
  have hh := congrArg (fun f : Equiv.Perm ExtendedComplex => f (originalSLDiscCoordinate z).val) hnormal
  have hleft : (discCayleyMobius A).val (originalSLDiscCoordinate z).val =
      ((cayleyHomeomorph (A • z) : ℂ) : ExtendedComplex) := by
    rw [← originalSLDiscHomeomorph_coe, originalSLDiscHomeomorph_coordinate, hfinite]
  rw [hleft, hfinite, normalizedDiscTransformation_of_closedDisc a c _ hdet
    (cayleyHomeomorph z).norm_lt_one.le] at hh
  exact OnePoint.coe_injective hh

universe u v
variable {X : Type u} [TopologicalSpace X]

/-- Convert each given actual half-plane chart to its same Cayley disk chart. -/
def discCharts {ι : Type v} (T : ι → OpenPartialHomeomorph X ℍ) (i : ι) :
    OpenPartialHomeomorph X ℂ := (T i).trans halfPlaneDiscChart

/-- The converted chart has exactly the same original source domain. -/
theorem discCharts_source {ι : Type v} (T : ι → OpenPartialHomeomorph X ℍ) (i : ι) :
    (discCharts T i).source = (T i).source := by
  ext x
  change (x ∈ (T i).source ∧ T i x ∈ halfPlaneDiscChart.source) ↔ x ∈ (T i).source
  rw [halfPlaneDiscChart_source]
  simp only [mem_univ, and_true]

/-- The converted chart keeps its literal original half-plane coordinate. -/
theorem discCharts_apply {ι : Type v} (T : ι → OpenPartialHomeomorph X ℍ) (i : ι) (x : X) :
    discCharts T i x = (cayleyHomeomorph (T i x) : ℂ) := halfPlaneDiscChart_apply _

/-- These genuine converted charts have their entire actual target in the disk. -/
theorem discCharts_target_disc {ι : Type v} (T : ι → OpenPartialHomeomorph X ℍ) (i : ι) :
    ∀ z ∈ (discCharts T i).target, ‖z‖ < 1 := by
  intro z hz
  have he := (discCharts T i).right_inv hz
  rw [discCharts_apply] at he
  exact he ▸ (cayleyHomeomorph (T i ((discCharts T i).symm z))).norm_lt_one

/-- Actual real SL overlap germs produce genuine normalized disk Möbius
overlap germs, for exactly the same raw chart family and points. -/
theorem discCharts_normalized_overlap {ι : Type v} (T : ι → OpenPartialHomeomorph X ℍ)
    (hT : ∀ i j x, x ∈ (T i).source → x ∈ (T j).source →
      ∃ A : Deck, (T j : X → ℍ) =ᶠ[𝓝 x] fun y => A • T i y) :
    ∀ i j x, x ∈ (discCharts T i).source → x ∈ (discCharts T j).source →
      ∃ a c : ℂ, ∃ _hdet : Complex.normSq a - Complex.normSq c = 1,
        (discCharts T j : X → ℂ) =ᶠ[𝓝 x]
          discFractionalMap a c ∘ (discCharts T i : X → ℂ) := by
  intro i j x hi hj
  rw [discCharts_source] at hi hj
  obtain ⟨A, hA⟩ := hT i j x hi hj
  obtain ⟨a, c, hdet, hformula⟩ := exists_normalized_disc_action A
  refine ⟨a, c, hdet, ?_⟩
  filter_upwards [hA] with y hy
  simp only [Function.comp_apply, discCharts_apply, hy, hformula]

/-- Local analyticity of the actual half-plane coordinates automatically
gives local analyticity of the derived disk charts. -/
theorem discCharts_analytic {R : RiemannSurface X} {ι : Type v}
    (T : ι → OpenPartialHomeomorph X ℍ)
    (hT : ∀ i (e : OriginalComplexChart R),
      AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source) :
    ∀ i (e : OriginalComplexChart R),
      AnalyticOnNhd ℂ (e.val.symm.trans (discCharts T i))
        (e.val.symm.trans (discCharts T i)).source := by
  intro i e z hz
  have hzT : z ∈ (e.val.symm.trans (T i)).source := by
    refine ⟨hz.1, ?_⟩
    have hh := hz.2
    rw [discCharts_source] at hh
    exact hh
  have hC : AnalyticAt ℂ cayleyFormula (T i (e.val.symm z) : ℂ) :=
    (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
      (cayley_denom_ne_zero _)
  have hh : AnalyticAt ℂ
      (cayleyFormula ∘ (fun w : ℂ => (T i (e.val.symm w) : ℂ))) z :=
    hC.comp (f := fun w : ℂ => (T i (e.val.symm w) : ℂ)) (hT i e z hzT)
  have hformula : (e.val.symm.trans (discCharts T i) : ℂ → ℂ) =
      cayleyFormula ∘ (fun w => (T i (e.val.symm w) : ℂ)) := by
    funext w
    exact discCharts_apply T i (e.val.symm w)
  rw [hformula]
  exact hh

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
