/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAmbientBoundaryClocks
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OpenPartialLocalOrientation

/-! Compare two seam maps in the same standard pants coordinates.
Only one germ for each map, at the common parameter selected by the
reference inverse, is used to compare the degrees. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Near each source parameter a positive local map realizes the circle
identification, interchanging the exterior and interior sides. -/
def HasPositiveStandardSeamGerms (i k : Fin 3) (h : Circle ≃ₜ Circle) : Prop :=
  ∀ u : Circle, ∃ F : OpenPartialHomeomorph ℂ ℂ,
    (∀ᶠ v in 𝓝 u, (pantsBoundaryClock i v).val ∈ F.source ∧
      F (pantsBoundaryClock i v).val = (pantsBoundaryClock k (h v)).val) ∧
    (∀ᶠ z in 𝓝 (pantsBoundaryClock i u).val,
      z ∉ pantsClosedPlanarRegion ↔ F z ∈ pantsPlanarRegion) ∧
    ∀ hx : (pantsBoundaryClock i u).val ∈ F.source,
      partialHomeomorphLocalOrientationEquiv F _ hx
        (complexStandardLocalOrientation (pantsBoundaryClock i u).val) =
          complexStandardLocalOrientation (F (pantsBoundaryClock i u).val)

/-- Positivity at the one common source point suffices. The reference
inverse transports that point to the domain of the target germ. -/
theorem relativeStandardSeamChange_localOrientation
    (R T : OpenPartialHomeomorph ℂ ℂ) (x : ℂ)
    (hx : x ∈ (relativeStandardSeamChange R T).source)
    (hR : ∀ h : R.symm x ∈ R.source, partialHomeomorphLocalOrientationEquiv R _ h
      (complexStandardLocalOrientation (R.symm x)) = complexStandardLocalOrientation (R (R.symm x)))
    (hT : ∀ h : R.symm x ∈ T.source, partialHomeomorphLocalOrientationEquiv T _ h
      (complexStandardLocalOrientation (R.symm x)) = complexStandardLocalOrientation (T (R.symm x))) :
    partialHomeomorphLocalOrientationEquiv (relativeStandardSeamChange R T) x hx
      (complexStandardLocalOrientation x) =
      complexStandardLocalOrientation (relativeStandardSeamChange R T x) := by
  unfold relativeStandardSeamChange at hx ⊢
  rw [partialHomeomorphLocalOrientationEquiv_trans,
    partialHomeomorphLocalOrientationEquiv_symm_positive R x hx.1 (hR _)]
  exact hT _

/-- Compare the actual two circle clocks at the right-hand anchor.
The local sheets need not extend along the whole cuff. -/
theorem HasPositiveStandardSeamGerms.relative
    {i k : Fin 3} {hR hT : Circle ≃ₜ Circle}
    (hr : HasPositiveStandardSeamGerms i k hR) (ht : HasPositiveStandardSeamGerms i k hT) :
    ∃ (F : OpenPartialHomeomorph ℂ ℂ) (hx : (pantsBoundaryClock k 1).val ∈ F.source),
      (∀ᶠ v in 𝓝 (1 : Circle), F (pantsBoundaryClock k v).val =
        (pantsBoundaryClock k ((hR.symm.trans hT) v)).val) ∧
      (∀ᶠ z in 𝓝 (pantsBoundaryClock k 1).val, F z ∈ pantsPlanarRegion ↔ z ∈ pantsPlanarRegion) ∧
      partialHomeomorphLocalOrientationEquiv F _ hx
        (complexStandardLocalOrientation (pantsBoundaryClock k 1).val) =
        complexStandardLocalOrientation (F (pantsBoundaryClock k 1).val) := by
  let u := hR.symm 1
  obtain ⟨R, hrb, hrs, hrp⟩ := hr u
  obtain ⟨T, htb, hts, htp⟩ := ht u
  let c := fun v => (pantsBoundaryClock i v).val
  let d := fun v => (pantsBoundaryClock k v).val
  have hb := relativeStandardSeamChange_circle_germ R T c d hR hT 1 hrb htb
  have hx := hb.self_of_nhds.1
  have hback : R.symm (d 1) = c u := by
    obtain ⟨hs, he⟩ := hrb.self_of_nhds
    change R (c u) = d (hR (hR.symm 1)) at he
    rw [hR.apply_symm_apply] at he
    rw [← he, R.left_inv hs]
  refine ⟨relativeStandardSeamChange R T, hx, hb.mono (fun _ hv => hv.2), ?_, ?_⟩
  · have hh := relativeStandardSeamChange_preserves_side R T pantsPlanarRegion
      pantsClosedPlanarRegion (d 1) hx (by rw [hback]; exact hrs) (by rw [hback]; exact hts)
    exact hh.mono fun _ hz => hz.symm
  · exact relativeStandardSeamChange_localOrientation R T (d 1) hx
      (by rw [hback]; exact hrp) (by rw [hback]; exact htp)

end LowDimensionalTopology.Geometry.Teichmuller
