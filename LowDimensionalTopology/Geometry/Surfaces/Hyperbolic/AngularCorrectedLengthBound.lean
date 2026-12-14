module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectedPeriodLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeCrossingPeriodLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ActualSignedTwoCrossingTwistLength

/-! The actual angular estimate read in either corrected original free class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The actual full free-class length after the specified original homeomorphism. -/
def mappedLoopFreeLength
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (b : LiZhongQC.Loop X) (C : X ≃ₜ X) : ℝ :=
  (LiZhongQC.freeHomotopyLength M.halfPlaneCover ⟨C b.1, b.2.map C.continuous⟩).toReal

theorem mappedLoopFreeLength_eq_of_homotopic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (b : LiZhongQC.Loop X) {C D : X ≃ₜ X}
    (h : ContinuousMap.Homotopic (ContinuousMap.ofClass C) (ContinuousMap.ofClass D)) :
    mappedLoopFreeLength M b C = mappedLoopFreeLength M b D :=
  congrArg ENNReal.toReal (LiZhongQC.s30b_fhl_congr M.halfPlaneCover
    (LiZhongQC.s30b_fh_of_homotopic h b))

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- One or two true crossings give the same original inverse-corrected
length lower bound at either nonzero signed angular time. -/
theorem originalCuff_abs_time_le_period_add_corrected_length
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (D : NativeOnCutCrossingPeriodData (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      (LiZhongQC.conjGroup Γ Q) (range q.curve) b T n) (hn : n = 1 ∨ n = 2)
    (t : ℝ) (ht : t ≠ 0) (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q (elementaryMap (canonicalBandWidth s hs) (-t) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s → C x = x) :
    |t| ≤ T + mappedLoopFreeLength M b C.symm := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨hD, htD, hDlen⟩ := D.source_hyperbolic_and_length R hpQ
  obtain ⟨F, E, hF, hE, htE, hlen⟩ := exists_actual_angular_corrected_period R q hq hp
    A Q s hs hAΓ hcov hQA D t C hcollar hoff
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have ho := hK.isClosed.isOpen_compl.preimage hpQ.1.continuous
  have hbound : |t| ≤ LiZhongQC.translationLength D.deck + LiZhongQC.translationLength E := by
    rcases hn with rfl | rfl
    · exact D.actual_single_crossing_length_lower hpQ s hs hfib ho htrace t F hF E hE hD htD htE
    · have h := D.actual_two_crossing_abs_length_lower hpQ s hs hfib ho htrace t ht F hF E hE hD htD htE
      linarith [abs_nonneg t]
  rw [hDlen, hlen] at hbound
  exact hbound

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
