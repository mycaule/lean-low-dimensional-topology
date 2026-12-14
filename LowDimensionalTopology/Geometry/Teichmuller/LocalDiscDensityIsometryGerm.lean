/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ComplexCayleyLocalDensity
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AnalyticDensityIsometryGerm

/-! An actual analytic local disk chart preserving its Poincare density
has a positive native hyperbolic isometry germ, in the same literal Cayley
coordinates. No distance or inverse metric certificate is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic

/-- The same actual local disk map, expressed by literal inverse Cayley,
is locally an actual positive determinant-one real Mobius isometry. -/
theorem exists_realSL_germ_of_analytic_disc_density
    (F : OpenPartialHomeomorph ℂ ℂ)
    (hT : ∀ w ∈ F.target, ‖w‖ < 1)
    (hF : AnalyticOnNhd ℂ F F.source)
    (hρ : ∀ z ∈ F.source,
      localPoincarePullbackDensity F z = poincareLengthDensity z ^ 2)
    {x : ℍ} (hx : cayleyFormula x ∈ F.source) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (fun z : ℍ => ((A • z : ℍ) : ℂ)) =ᶠ[𝓝 x]
        (fun z : ℍ => inverseCayleyFormula (F (cayleyFormula z))) := by
  let E := halfPlaneConjugate F
  have hxC : complexCayleyChart (x : ℂ) ∈ F.source := by
    rwa [complexCayleyChart_apply _ x.im_pos]
  have hxE : (x : ℂ) ∈ E.source := halfPlaneConjugate_mem_source F hT x hxC
  obtain ⟨A, hA⟩ := exists_realSL_germ_of_analytic_halfPlane_density E
    (halfPlaneConjugate_source_pos F) (halfPlaneConjugate_target_pos F)
    (halfPlaneConjugate_analytic F hF) (halfPlaneConjugate_density F hF hρ) hxE
  refine ⟨A, ?_⟩
  filter_upwards [hA, (E.open_source.preimage UpperHalfPlane.continuous_coe).mem_nhds hxE] with z hz hzE
  exact hz.trans (halfPlaneConjugate_apply F (z : ℂ) hzE)

/-- Equivalently, the original local disk chart is the literal Cayley
conjugate of one actual positive real SL2 action near the same original point. -/
theorem exists_realSL_cayley_germ_of_analytic_disc_density
    (F : OpenPartialHomeomorph ℂ ℂ)
    (hT : ∀ w ∈ F.target, ‖w‖ < 1)
    (hF : AnalyticOnNhd ℂ F F.source)
    (hρ : ∀ z ∈ F.source,
      localPoincarePullbackDensity F z = poincareLengthDensity z ^ 2)
    {x : ℍ} (hx : cayleyFormula x ∈ F.source) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (fun z : ℍ => cayleyFormula (A • z : ℍ)) =ᶠ[𝓝 x]
        (fun z : ℍ => F (cayleyFormula z)) := by
  obtain ⟨A, hA⟩ := exists_realSL_germ_of_analytic_disc_density F hT hF hρ hx
  have hopen : IsOpen {z : ℍ | cayleyFormula z ∈ F.source} :=
    F.open_source.preimage (Complex.UnitDisc.continuous_coe.comp continuous_halfPlaneToDisc)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hopen.mem_nhds hx] with z hz hzF
  have hdisc : ‖F (cayleyFormula z)‖ < 1 := hT _ (F.map_source hzF)
  let w := Complex.UnitDisc.mk (F (cayleyFormula z)) hdisc
  have hh := congrArg cayleyFormula hz
  have hc : cayleyFormula (inverseCayleyFormula (F (cayleyFormula z))) = F (cayleyFormula z) :=
    congrArg (fun u : Complex.UnitDisc => (u : ℂ)) (halfPlaneToDisc_discToHalfPlane w)
  exact hh.trans hc

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
