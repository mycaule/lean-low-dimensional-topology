module

public import LowDimensionalTopology.Geometry.Surfaces.HalfPeriodClockRigidity
public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSelectedWordFootData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamFootComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeams

/-! Lift the genuine shortest-seam half-phase law to the full real clock
on the actual covering axis. Both the original seam label and the complete
covering period are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- A genuine order-two cuff phase gives an exact integral half-length
in every positive full real frame of its specified covering matrix. -/
theorem OriginalClosedGeodesic.log_separation_half_period_of_phase_sq
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ M.halfPlaneCover)
    (A : Deck) (hAΓ : A ∈ Γ) (hA : realSLMobius A ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (hcov : Covers M.halfPlaneCover A q.toLoop)
    (E : OriginalFNPositiveWordFrame A) (c : Fin 2 → range q.curve) (u : Fin 2 → ℍ)
    (hu : ∀ s, u s ∈ (hHyperbolicAxis A hA htA).carrier)
    (hproj : ∀ s, M.halfPlaneCover (u s) = (c s).val)
    (hphase : originalCuffTwistPhase q hq (c 0) (c 1) ^ 2 = 1) :
    ∃ m : ℤ, originalFNFootLogSeparation E.frame u = (m : ℝ) / 2 * q.length.toReal := by
  let n := Matrix.SpecialLinearGroup.mapGL ℝ E.frame⁻¹
  have hn : 0 < n.val.det := by
    simpa only [n, ← Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.SpecialLinearGroup.det_mapGL, Units.val_one] using (zero_lt_one : (0 : ℝ) < 1)
  have himage := raw_parameter_frame_main_axis_image (E.scalar • A.val) A E.frame
    hA htA E.scalar E.plus E.minus E.scalar_ne_zero rfl (E.minus_pos.trans E.gap)
    E.minus_pos E.diagonal
  have hre (s : Fin 2) : (n • u s).re = 0 := by
    change E.frame⁻¹ • u s ∈ (HalfPlaneLine.vertical 0).carrier
    rw [← himage]
    exact mem_image_of_mem _ (hu s)
  have hperiod := (q.full_period_of_raw_parameter_frame hp A E.frame hAΓ hA htA hcov
    (E.scalar • A.val) E.scalar E.plus E.minus E.scalar_ne_zero rfl E.minus_pos E.gap E.diagonal).2
  have hclock := q.twistPhase_eq_log_height_of_covers hq hp A hAΓ hA htA hcov n hn
    q.length.toReal q.length_toReal_pos hperiod (c 0) (c 1) (u 0) (u 1)
    (hre 0) (hre 1) (hproj 0) (hproj 1)
  change originalCuffTwistPhase q hq (c 0) (c 1) =
    Circle.exp (2 * Real.pi / q.length.toReal * originalFNFootLogSeparation E.frame u) at hclock
  rw [hclock] at hphase
  exact exists_int_half_period_of_exp_sq_eq_one _ _ q.length_toReal_pos hphase

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Given any other shortest seam in the specified original pants copy,
its global foot lifts to the SAME actual main axis an integral half-period
from the selected old foot. The original full period is not reduced modulo
one, and the lift may wind any number of times. -/
theorem OriginalFNRealization.shortest_seam_foot_half_period_clock
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (k : Fin 3) (hk : (inc.copy s).2 ≠ k)
    (p : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy s).1).model)
    (hp₀ : p.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve)
    (hp₁ : p.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve)
    (hmin : ∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy s).1).riemannSurface,
      range r.curve ⊆ closure (D.pants (inc.copy s).1).kernel →
      r.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve →
      r.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve →
        ENNReal.ofReal p.length ≤ (D.pants (inc.copy s).1).model.rectifiableCurveLength r)
    (c : range (D.cuff s.1).curve)
    (hc : c.val = (D.pants (inc.copy s).1).projection (p.curve 0))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ M.halfPlaneCover)
    (A : Deck) (hAΓ : A ∈ Γ) (hA : realSLMobius A ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (hcov : Covers M.halfPlaneCover A (D.cuff s.1).toLoop)
    (E : OriginalFNPositiveWordFrame A) (u : ℍ)
    (hu : u ∈ (hHyperbolicAxis A hA htA).carrier)
    (hproj : M.halfPlaneCover u = (D.foot s).val) :
    ∃ (v : ℍ) (m : ℤ), v ∈ (hHyperbolicAxis A hA htA).carrier ∧
      M.halfPlaneCover v = c.val ∧
      Real.log (E.frame⁻¹ • v).im - Real.log (E.frame⁻¹ • u).im =
        (m : ℝ) / 2 * (D.cuff s.1).length.toReal := by
  have htrace := (D.cuff s.1).trace_eq_axis_image_of_covers hp A hAΓ hA htA hcov
  have hcaxis : c.val ∈ M.halfPlaneCover '' (hHyperbolicAxis A hA htA).carrier := by
    rw [← htrace]
    exact c.property
  obtain ⟨v, hv, hpv⟩ := hcaxis
  have hphase := D.foot_phase_sq_eq_one_of_shortest_seam s k hk p hp₀ hp₁ hmin c hc
  obtain ⟨m, hm⟩ := (D.cuff s.1).log_separation_half_period_of_phase_sq
    (D.simple s.1) hp A hAΓ hA htA hcov E ![D.foot s, c] ![u, v]
    (by intro a; fin_cases a <;> assumption) (by intro a; fin_cases a <;> assumption) hphase
  exact ⟨v, m, hv, hpv, hm⟩

/-- Construct the other labelled actual shortest seam, with all regular
inward endpoint conditions, and its lifted foot on the already fixed axis.
Only the given actual pants and full covering data enter the construction. -/
theorem OriginalFNRealization.exists_labelled_seam_half_period_clock
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (k : Fin 3) (hk : (inc.copy s).2 ≠ k)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ M.halfPlaneCover)
    (A : Deck) (hAΓ : A ∈ Γ) (hA : realSLMobius A ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (hcov : Covers M.halfPlaneCover A (D.cuff s.1).toLoop)
    (E : OriginalFNPositiveWordFrame A) (u : ℍ)
    (hu : u ∈ (hHyperbolicAxis A hA htA).carrier)
    (hproj : M.halfPlaneCover u = (D.foot s).val) :
    ∃ p : HyperbolicSurfaceC1CurvePiece (D.pants (inc.copy s).1).model,
      IsOriginalGeodesicArc (D.pants (inc.copy s).1).model p.curve ∧
      range p.curve ⊆ closure (D.pants (inc.copy s).1).kernel ∧
      (∀ a ∈ Ioo (0 : I) 1, p.curve a ∈ (D.pants (inc.copy s).1).kernel) ∧
      p.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve ∧
      p.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve ∧
      HasRegularOrthogonalInwardGerms (D.pants (inc.copy s).1).riemannSurface
        (range p.curve ∩ (D.pants (inc.copy s).1).kernel)
        (range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve) (p.curve 0) ∧
      HasRegularOrthogonalInwardGerms (D.pants (inc.copy s).1).riemannSurface
        (range p.curve ∩ (D.pants (inc.copy s).1).kernel)
        (range ((D.pants (inc.copy s).1).cuff k).curve) (p.curve 1) ∧
      (∀ r : RiemannSurfaceRectifiableCurvePiece (D.pants (inc.copy s).1).riemannSurface,
        range r.curve ⊆ closure (D.pants (inc.copy s).1).kernel →
        r.curve 0 ∈ range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve →
        r.curve 1 ∈ range ((D.pants (inc.copy s).1).cuff k).curve →
          ENNReal.ofReal p.length ≤ (D.pants (inc.copy s).1).model.rectifiableCurveLength r) ∧
      ∃ (v : ℍ) (m : ℤ), v ∈ (hHyperbolicAxis A hA htA).carrier ∧
        M.halfPlaneCover v = (D.pants (inc.copy s).1).projection (p.curve 0) ∧
        Real.log (E.frame⁻¹ • v).im - Real.log (E.frame⁻¹ • u).im =
          (m : ℝ) / 2 * (D.cuff s.1).length.toReal := by
  obtain ⟨p, hgeo, hclosed, hinterior, hp₀, hp₁, ho₀, ho₁, hmin⟩ :=
    (D.pants (inc.copy s).1).exists_shortest_orthogonal_c1_seam (inc.copy s).2 k hk
  let c : range (D.cuff s.1).curve := by
    refine ⟨(D.pants (inc.copy s).1).projection (p.curve 0), ?_⟩
    let z : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve := ⟨p.curve 0, hp₀⟩
    have hz := ((D.pants (inc.copy s).1).cuffMap (inc.copy s).2 z).property
    rw [(D.pants (inc.copy s).1).cuffMap_val (inc.copy s).2 z] at hz
    simpa only [z, Prod.eta, Equiv.symm_apply_apply] using hz
  exact ⟨p, hgeo, hclosed, hinterior, hp₀, hp₁, ho₀, ho₁, hmin,
    D.shortest_seam_foot_half_period_clock s k hk p hp₀ hp₁ hmin c rfl hp A hAΓ hA htA hcov
      E u hu hproj⟩

end LowDimensionalTopology.Geometry.Teichmuller
