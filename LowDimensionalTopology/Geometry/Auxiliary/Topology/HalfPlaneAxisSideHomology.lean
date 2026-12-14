/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.ComplexAxisSideHomology
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
import all LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation

/-! A genuine topological half-plane homeomorphism preserving a
homological orientation and an anchored oriented vertical axis preserves
both entire strict sides. The coordinate x + i log y retains the real
sides; its transported orientation suffices, with no smoothness assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology
open TauCeti

/-- An actual positive topological half-plane map preserves both sides
of its anchored oriented imaginary axis. Only the actual local homological
orientation and the actual axis clock are used. -/
theorem halfPlane_axis_sides_preserved_of_homologicalOrientation
    (o : HomologicalOrientation ℍ ℂ 2)
    (F : ℍ ≃ₜ ℍ) (hF0 : F UpperHalfPlane.I = UpperHalfPlane.I)
    (hF : o.comap F.isOpenEmbedding = o)
    (haxis : ∀ z : ℍ, (F z).re = 0 ↔ z.re = 0)
    (hclock : ∀ z : ℍ, z.re = 0 → z ≠ UpperHalfPlane.I →
      0 < Real.log (F z).im * Real.log z.im) (z : ℍ) :
    ((F z).re < 0 ↔ z.re < 0) ∧ (0 < (F z).re ↔ 0 < z.re) := by
  let E := TauCeti.UpperHalfPlane.upperHalfPlaneHomeomorphComplex
  let G : ℂ ≃ₜ ℂ := E.symm.trans (F.trans E)
  let oc : HomologicalOrientation ℂ ℂ 2 := o.comap E.symm.isOpenEmbedding
  have hE0 : E UpperHalfPlane.I = 0 := by
    apply Complex.ext
    · rfl
    · exact Real.log_one
  have hE0' : E.symm 0 = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply, hE0]
  have hG0 : G 0 = 0 := by
    change E (F (E.symm 0)) = 0
    rw [hE0', hF0, hE0]
  have hG : oc.comap G.isOpenEmbedding = oc := by
    change (o.comap E.symm.isOpenEmbedding).comap G.isOpenEmbedding = _
    calc
      _ = (o.comap F.isOpenEmbedding).comap E.symm.isOpenEmbedding := by
        rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
        apply HomologicalOrientation.comap_congr
        funext w
        change E.symm (E (F (E.symm w))) = F (E.symm w)
        exact E.symm_apply_apply _
      _ = oc := by rw [hF]
  have hGaxis (w : ℂ) : (G w).re = 0 ↔ w.re = 0 := by
    change (F (E.symm w)).re = 0 ↔ w.re = 0
    exact haxis (E.symm w)
  have hGclock (w : ℂ) (hw : w.re = 0) (hw0 : w ≠ 0) : 0 < (G w).im * w.im := by
    have hwi : E.symm w ≠ UpperHalfPlane.I := by
      intro h
      apply hw0
      calc
        w = E (E.symm w) := (E.apply_symm_apply w).symm
        _ = E UpperHalfPlane.I := congrArg E h
        _ = 0 := hE0
    have hh := hclock (E.symm w) hw hwi
    change 0 < Real.log (F (E.symm w)).im * w.im
    have hlog : Real.log (E.symm w).im = w.im := congrArg Complex.im (E.apply_symm_apply w)
    rw [← hlog]
    exact hh
  have hh := complex_axis_sides_preserved_of_homologicalOrientation oc G hG0 hG hGaxis hGclock (E z)
  change ((E (F (E.symm (E z)))).re < 0 ↔ (E z).re < 0) ∧
    (0 < (E (F (E.symm (E z)))).re ↔ 0 < (E z).re) at hh
  rw [E.symm_apply_apply] at hh
  exact hh

end LowDimensionalTopology.Geometry.Auxiliary.Topology
