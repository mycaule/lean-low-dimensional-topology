/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumHausdorff

/-! The positive projective spectrum has the subspace topology inside the full projective cone. -/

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

theorem isEmbedding_positiveSpectrumToNonnegative :
    IsEmbedding (positiveSpectrumToNonnegative (X := X)) := by
  let j : Ioi (0 : ℝ) → ℝ≥0 := fun r => ⟨r, r.property.le⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  exact IsEmbedding.piMap (A := fun _ : A₀ => Ioi (0 : ℝ))
    (B := fun _ => ℝ≥0) (f := fun _ => j) (fun _ => hj)

/-- Passage from positive to nonnegative rays retains the topology
detected by the full positive marked spectrum. -/
theorem isEmbedding_on_positive_rays {Y : Type*} [TopologicalSpace Y]
    (f : Y → PositiveSpectrum X) (v : Y → V₀)
    (he : ∀ y, (v y).val = positiveSpectrumToNonnegative (f y))
    (hf : Continuous f) (hp : IsEmbedding (projectivizePositiveSpectrum ∘ f)) :
    IsEmbedding (π ∘ v) := by
  let j := positiveSpectrumToNonnegative (X := X)
  have hj : IsEmbedding j := isEmbedding_positiveSpectrumToNonnegative
  have hi (x y : Y) (h : π (v x) = π (v y)) :
      projectivizePositiveSpectrum (f x) = projectivizePositiveSpectrum (f y) := by
    have e := (projectivizeNonnegativeSpectrum_eq_iff _ _).mp h
    rw [he, he] at e
    exact (projectivizePositiveSpectrum_eq_iff _ _).mpr e
  have hv : Continuous v := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    rw [show Subtype.val ∘ v = j ∘ f from funext he]
    exact hj.continuous.comp hf
  have hcont := (isQuotientMap_projectivizeNonnegativeSpectrum (X := X)).continuous.comp hv
  refine ⟨⟨TopologicalSpace.ext (funext fun U => propext ?_)⟩,
    fun x y h => hp.injective (hi x y h)⟩
  constructor
  · intro hU
    obtain ⟨W, hW, rfl⟩ := hp.isInducing.isOpen_iff.mp hU
    obtain ⟨T, hT, hTW⟩ := hj.isInducing.isOpen_iff.mp
      (hW.preimage isQuotientMap_projectivizePositiveSpectrum.continuous)
    refine ⟨π '' (Subtype.val ⁻¹' T),
      isOpenMap_projectivizeNonnegativeSpectrum _ (hT.preimage continuous_subtype_val), ?_⟩
    ext y
    constructor
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨c, hc, h⟩ := (projectivizeNonnegativeSpectrum_eq_iff w (v y)).mp hw'
      rw [he] at h
      let u : PositiveSpectrum X := fun i =>
        ⟨c * (f y i : ℝ), mul_pos hc (f y i).property⟩
      have hjw : j u = w.val := funext fun i => Subtype.ext (h i).symm
      have hu : u ∈ j ⁻¹' T := by rw [mem_preimage, hjw]; exact hw
      rw [hTW] at hu
      have hfu : projectivizePositiveSpectrum u = projectivizePositiveSpectrum (f y) :=
        (projectivizePositiveSpectrum_eq_iff _ _).mpr ⟨c, hc, fun _ => rfl⟩
      change projectivizePositiveSpectrum (f y) ∈ W
      rw [← hfu]
      exact hu
    · intro hy
      have hfy : f y ∈ j ⁻¹' T := by rw [hTW]; exact hy
      refine ⟨v y, ?_, rfl⟩
      change (v y).val ∈ T
      rw [he]
      exact hfy
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage hcont

end LowDimensionalTopology.Geometry.Surfaces
