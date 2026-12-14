module

public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuasiconformalSmoothing
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQuasiconformalKnownGenus

/-!
# Close smooth coefficients from the actual reference genus

The original marking transports its reference genus to the source of the
given quasiconformal map. Quantitative smoothing on those same surfaces and
the intrinsic composition estimate give a close realized coefficient in
the prescribed marked-surface class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

namespace MarkedRiemannSurface

universe u
variable {X : Type u} [TopologicalSpace X] {R : ClosedRiemannSurface X}

/-- A reference genus witness supplies a close smooth marking in the actual
class of a given quasiconformal comparison map. -/
theorem exists_close_marking_of_hasGenus
    {g : ℕ} (hgenus : R.HasGenus g)
    (M N : MarkedRiemannSurface.{u, u} R) (f : M.carrier ≃ₜ N.carrier)
    {K ε : ℝ} (hK : 1 ≤ K)
    (hf : let := M.surface.toRiemannAtlas.toChartedSpace
      let := N.surface.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsKQCRS f K)
    (hhom : ContinuousMap.Homotopic
      ((ContinuousMap.ofClass f).comp M.markingMap) N.markingMap)
    (hε : 0 < ε) (hsmall : (K - 1) / (K + 1) + ε < 1) :
    ∃ P : MarkedRiemannSurface.{u, u} R,
      TeichmullerSpace.mk P = TeichmullerSpace.mk N ∧
      ‖P.beltramiCoefficient - M.beltramiCoefficient‖ ≤
        2 * ((K - 1) / (K + 1) + ε) / (1 - ((K - 1) / (K + 1) + ε)) := by
  let := R.compactSpace
  let := M.surface.compactSpace
  have hM : M.surface.HasGenus g := by
    obtain ⟨e⟩ := hgenus
    exact ⟨M.marking.toHomeomorph.symm.trans e⟩
  obtain ⟨F, hF, hFhom, hFnorm⟩ :=
    quasiconformalSmoothing_of_hasGenus M.surface N.surface hM f hK hf hε
  let P : MarkedRiemannSurface.{u, u} R :=
    { carrier := N.carrier
      topology := N.topology
      surface := N.surface
      marking := M.marking.trans F
      orientation_preserving := hF.comp M.orientation_preserving
        M.marking.toHomeomorph.continuous }
  have hPN : Equivalent P N := by
    refine ⟨Homeomorph.refl _, RiemannAnalyticMap.id _, ?_⟩
    change ContinuousMap.Homotopic P.markingMap N.markingMap
    exact ((hFhom.comp (ContinuousMap.Homotopic.refl M.markingMap)).trans hhom)
  refine ⟨P, (TeichmullerSpace.mk_eq_mk_iff P N).2 hPN, ?_⟩
  have hk0 : 0 ≤ (K - 1) / (K + 1) + ε :=
    add_nonneg (div_nonneg (sub_nonneg.mpr hK) (by linarith)) hε.le
  exact M.marking.beltrami_trans_difference_bound F M.orientation_preserving hF hk0 hsmall
    (fun b z => ((F.beltrami hF).coeff_norm_le_supNorm b z).trans hFnorm)

end MarkedRiemannSurface
end LowDimensionalTopology.Geometry.Teichmuller
