/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsClockExtension
public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsReflection

/-! Arbitrary negative changes of the three literal standard pants clocks
extend over the same closed pants. The extension is actual complex
conjugation on a whole neighbourhood of the unchanged origin. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The same actual closed-pants conjugation intertwines all three clocks. -/
theorem pantsClosedPlanarReflection_clock (i : Fin 3) (v : Circle) :
    pantsClosedPlanarReflection (pantsBoundaryClock i v) =
      pantsBoundaryClock i (pantsReflectionCircleMap i v) := by
  apply Subtype.ext
  fin_cases i
  · change conj (pantsBoundaryClock 0 v).val = (pantsBoundaryClock 0 (pantsReflectionCircleMap 0 v)).val
    rw [pantsBoundaryClock_zero, pantsBoundaryClock_zero, Complex.real_smul, Complex.real_smul]
    exact pantsReflectionCircleMap_outer v
  · change conj (pantsBoundaryClock 1 v).val = (pantsBoundaryClock 1 (pantsReflectionCircleMap 1 v)).val
    rw [pantsBoundaryClock_one, pantsBoundaryClock_one, Complex.real_smul, Complex.real_smul]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      pantsReflectionCircleMap_left v
  · change conj (pantsBoundaryClock 2 v).val = (pantsBoundaryClock 2 (pantsReflectionCircleMap 2 v)).val
    rw [pantsBoundaryClock_two, pantsBoundaryClock_two, Complex.real_smul, Complex.real_smul]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      pantsReflectionCircleMap_right v

/-- Three prescribed negative circle clocks extend to the actual closed
pants while remaining literal reflection near the origin. The half-space
comparison supplies the genuine disjoint collars internally. -/
theorem exists_standard_pants_negative_clock_extension
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (E : Y ≃ₜ pantsClosedPlanarRegion) (h : Fin 3 → Circle ≃ₜ Circle)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom (h i) = -1) :
    ∃ J : pantsClosedPlanarRegion ≃ₜ pantsClosedPlanarRegion,
      (∀ i v, J (pantsBoundaryClock i v) = pantsBoundaryClock i (h i v)) ∧
      ∃ V : Set pantsClosedPlanarRegion, IsOpen V ∧ pantsClosedOrigin ∈ V ∧
        ∀ z ∈ V, J z = pantsClosedPlanarReflection z := by
  let k (i : Fin 3) := (pantsReflectionCircleMap i).symm.trans (h i)
  have hk (i : Fin 3) : Homeomorph.circleOrientationHom (k i) = 1 := by
    simp [k, Homeomorph.circleOrientationHom_trans, Homeomorph.circleOrientationHom_symm,
      pantsReflectionCircleMap_orientation, hdeg]
  obtain ⟨Ψ, hΨ, V, hV, h0V, hfix⟩ :=
    exists_standard_pants_clock_isotopy_of_closed_comparison E k hk
  refine ⟨pantsClosedPlanarReflection.trans Ψ.finalHomeomorph, ?_,
    pantsClosedPlanarReflection ⁻¹' V, hV.preimage pantsClosedPlanarReflection.continuous, ?_, ?_⟩
  · intro i v
    rw [Homeomorph.trans_apply, pantsClosedPlanarReflection_clock, hΨ]
    simp only [k, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  · have he : pantsClosedPlanarReflection pantsClosedOrigin = pantsClosedOrigin := by
      apply Subtype.ext
      simp [pantsClosedOrigin]
    change pantsClosedPlanarReflection pantsClosedOrigin ∈ V
    rwa [he]
  · intro z hz
    simpa only [Homeomorph.trans_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply] using hfix 1 (pantsClosedPlanarReflection z) hz

end LowDimensionalTopology.Geometry.Surfaces
