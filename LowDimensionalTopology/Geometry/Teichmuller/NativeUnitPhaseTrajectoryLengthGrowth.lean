module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeUnitHorizontalArcLengthGrowth
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticUnitRotationLength

/-!
# One original shortening constant for every unit phase

The constant is chosen from the original differential's homotopy-track
bound, before the unit scalar and all uniformization data. The existing
unit trajectories of `u • q` have their actual finite length and lifted
minimum supplied by the horizontal-trajectory theorems. Equality of the
actual lifted densities transfers that minimum to the original `q`.

The exact original invariant source length is `2T`. This proves the image
length bound for these given trajectories in every unit phase, without
normalizing an arbitrary continuous quadratic segment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- One constant for the original `q` controls the actual image lengths of
all given unit-horizontal trajectories of all unit rotations of `q`.
The scalar, covering, trajectory and radius are chosen after this constant. -/
theorem native_unitPhaseTrajectory_imageLength_lowerBound
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X),
      ContinuousMap.Homotopic (f : C(X, X)) (ContinuousMap.id X) →
      ∃ M : ℝ, 0 < M ∧
        ∀ (u : ℂ), ‖u‖ = 1 →
          ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
            (p : UpperHalfPlane → X) (_hp : IsUniformization Γ p)
            (c : C(ℝ, X)),
            s26v_IsTraj
              ((u • q : HolomorphicQuadraticDifferential R.toRiemannAtlas) : X → ℂ → ℂ) c →
            ∀ T : ℝ, 0 < T →
              ENNReal.ofReal (2 * T) ≤
                phiLengthPathInv (q : X → ℂ → ℂ) ((s26v_arc c T).map f.continuous) +
                  ENNReal.ofReal M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro f hhom
  obtain ⟨M, hM, hshort⟩ :=
    native_quadratic_boundedShortening_of_fixedLiftMinimum R q hq f hhom
  refine ⟨M, hM, ?_⟩
  intro u hu Γ p hp c hc T hT
  let qu : HolomorphicQuadraticDifferential R.toRiemannAtlas := u • q
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  have hqu : qu ≠ 0 := smul_ne_zero hu0 hq
  let α := s26v_arc c T
  obtain ⟨hhorizontal, hlengthu⟩ := LiZhongQC.s26v_arc_props qu.property hc hT
  have hlength : phiLengthPath (q : X → ℂ → ℂ) α = ENNReal.ofReal (2 * T) :=
    (native_quadratic_phiLengthPath_unitRotation R.toRiemannSurface q u hu α).symm.trans
      hlengthu
  have hfinite : phiLengthPath (q : X → ℂ → ℂ) α < ⊤ :=
    hlength.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨z, hz⟩ := hp.2.2.1 (c (-T))
  have hα0 : α.toContinuousMap 0 = p z := α.source.trans hz.symm
  let A : C(unitInterval, UpperHalfPlane) := hp.1.liftPath α.toContinuousMap z hα0
  let L : Path z (A 1) := ⟨A, hp.1.liftPath_zero α.toContinuousMap z hα0, rfl⟩
  have hL (t : unitInterval) : p (L t) = α t :=
    congrFun (hp.1.liftPath_lifts α.toContinuousMap z hα0) t
  have hρ : phiDensity (utm_liftQD (qu : X → ℂ → ℂ) p) =
      phiDensity (utm_liftQD (q : X → ℂ → ℂ) p) := by
    funext w
    exact native_quadratic_liftDensity_unitRotation R.toRiemannSurface q u hu p w
  have hminimum : ∀ β : LRCurve, β.trace ⊆ upperHalf →
      Tendsto β.toFun (𝓝[>] 0) (𝓝 (z : ℂ)) →
      Tendsto β.toFun (𝓝[<] 1) (𝓝 (A 1 : ℂ)) →
      (∫⁻ t in Ioo (0 : ℝ) 1,
        phiDensity (utm_liftQD (q : X → ℂ → ℂ) p) (L.extend t : ℂ) *
          ‖deriv (fun s : ℝ => (L.extend s : ℂ)) t‖ₑ) ≤
            phiLength (utm_liftQD (q : X → ℂ → ℂ) p) β := by
    intro β hβH hβ0 hβ1
    let d : ℝ → ℂ := fun t => (L.extend t : ℂ)
    have hhorizontalLift : IsHorizontalArc (utm_liftQD (qu : X → ℂ → ℂ) p) d 0 1 :=
      utm_horizontal_lift qu.property hp α hhorizontal L.toContinuousMap hL
    have hcontinuous : ContinuousOn d (Icc 0 1) :=
      (utm_a_lift_continuous L.toContinuousMap).continuousOn
    have htrace : d '' Icc 0 1 ⊆ upperHalf := by
      rintro _ ⟨t, _ht, rfl⟩
      exact (L.extend t).im_pos
    have hβ0' : Tendsto β.toFun (𝓝[>] 0) (𝓝 (d 0)) := by
      simpa only [d, Path.extend_zero] using hβ0
    have hβ1' : Tendsto β.toFun (𝓝[<] 1) (𝓝 (d 1)) := by
      simpa only [d, Path.extend_one] using hβ1
    have hminu := nativeLiftedHorizontalArc_shortest R qu hqu Γ p hp d 0 1 zero_lt_one
      hhorizontalLift hcontinuous htrace β hβH hβ0' hβ1'
    simpa only [phiLength, hρ, d] using hminu
  have hbound := hshort Γ p hp (c (-T)) (c T) z (A 1) α L hL hfinite hminimum
  have hsource : phiLengthPathInv (q : X → ℂ → ℂ) α = ENNReal.ofReal (2 * T) :=
    (native_quadratic_phiLengthPathInv_unitRotation R.toRiemannSurface q u hu α).symm.trans
      (native_unitHorizontalArc_invariantLength R qu hqu Γ p hp c hc T hT)
  calc
    ENNReal.ofReal (2 * T) = phiLengthPathInv (q : X → ℂ → ℂ) α := hsource.symm
    _ ≤ _ := hbound

end LowDimensionalTopology.Geometry.Teichmuller
