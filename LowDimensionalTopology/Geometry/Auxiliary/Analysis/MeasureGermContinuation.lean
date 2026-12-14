module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CompatibleLocalMeasures
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UnitInterval

/-! A family of measures whose germs are locally constant is constant on an interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory

namespace LowDimensionalTopology.Geometry.Auxiliary

/-- Equality of actual measure restrictions on some neighborhood of one parameter. -/
def intervalMeasureGermSetoid (t : unitInterval) : Setoid (Measure unitInterval) where
  r μ ν := ∃ U ∈ 𝓝 t, μ.restrict U = ν.restrict U
  iseqv := by
    refine ⟨fun μ => ⟨univ, univ_mem, rfl⟩, ?_, ?_⟩
    · rintro μ ν ⟨U, hU, heq⟩
      exact ⟨U, hU, heq.symm⟩
    · rintro μ ν ρ ⟨U, hU, hμν⟩ ⟨V, hV, hνρ⟩
      exact ⟨U ∩ V, inter_mem hU hV,
        (Measure.restrict_congr_mono inter_subset_left hμν).trans
          (Measure.restrict_congr_mono inter_subset_right hνρ)⟩

/-- Local preservation of all measure germs along a continuous parameter interval
preserves the complete measures at its endpoints. -/
theorem measures_eq_of_locally_constant_germs (μ : unitInterval → Measure unitInterval)
    (hloc : ∀ s t : unitInterval, ∃ S ∈ 𝓝 s, ∃ U ∈ 𝓝 t,
      ∀ r ∈ S, (μ r).restrict U = (μ s).restrict U) : μ 0 = μ 1 := by
  apply measure_eq_of_local
  intro t
  have hconstant : IsLocallyConstant
      (fun s : unitInterval => Quotient.mk (intervalMeasureGermSetoid t) (μ s)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨S, hS, U, hU, hEq⟩ := hloc s t
    filter_upwards [hS] with r hr
    exact Quotient.sound ⟨U, hU, hEq r hr⟩
  have heq := hconstant.apply_eq_of_preconnectedSpace (0 : unitInterval) 1
  obtain ⟨U, hU, hrestrict⟩ := Quotient.exact heq
  obtain ⟨V, hVU, hVo, htV⟩ := mem_nhds_iff.mp hU
  exact ⟨V, hVo, htV, Measure.restrict_congr_mono hVU hrestrict⟩

end LowDimensionalTopology.Geometry.Auxiliary
