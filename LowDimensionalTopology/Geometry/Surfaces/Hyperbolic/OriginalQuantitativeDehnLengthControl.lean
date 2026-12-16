module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnnularDehnPeriodTransport

/-! Quantitative angular errors transfer to each actual original annular
power without choosing the annulus orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LowDimensionalTopology.Geometry.Fuchsian Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A quantitative signed angular error bound transfers to both fixed
annular twist classes, with their original full lengths. -/
theorem OriginalClosedGeodesic.dehn_pow_length_error_of_crossing_control
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    {N : ℕ} (D : NativeOnCutCrossingPeriodData (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      (LiZhongQC.conjGroup Γ Q) (range q.curve) r.toLoop r.length.toReal N)
    (hcontrol : ∀ (t : ℝ), t ≠ 0 → ∀ (F : ℍ ≃ₜ ℍ),
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs t F →
      ∀ (E : Deck), (∀ z : ℍ, F (D.deck • z) = E • F z) →
      4 < (Matrix.trace E.val) ^ 2 →
      |LiZhongQC.translationLength E - (N : ℝ) * (|t|)| ≤
        r.length.toReal + (N : ℝ) * (4 * s + 4))
    (B₀ : Circle × I → X) (he₀ : Topology.IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) {k : ℕ} (hk : 0 < k) :
    let T := (dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k
    |mappedLoopFreeLength M r.toLoop T - (k : ℝ) * (N : ℝ) * q.length.toReal| ≤
        r.length.toReal + (N : ℝ) * (2 * q.length.toReal + 4) ∧
      |mappedLoopFreeLength M r.toLoop T.symm - (k : ℝ) * (N : ℝ) * q.length.toReal| ≤
        r.length.toReal + (N : ℝ) * (2 * q.length.toReal + 4) := by
  obtain ⟨FPos, FNeg, EPos, ENeg, hFPos, hEPos, htEPos, hFNeg, hENeg, htENeg, hlength⟩ :=
    q.exists_signed_angular_periods_of_dehn_pow R r hq hp A Q s hs hAΓ hcov hQA D
      B₀ he₀ ho₀ a ha hcore hk
  let u := (k : ℝ) * (2 * s)
  have hu : 0 < u := mul_pos (Nat.cast_pos.mpr hk) (by positivity)
  have hpos := hcontrol u hu.ne' FPos hFPos EPos hEPos htEPos
  have hneg := hcontrol (-u) (neg_ne_zero.mpr hu.ne') FNeg hFNeg ENeg hENeg htENeg
  rw [abs_of_pos hu] at hpos
  rw [abs_neg, abs_of_pos hu] at hneg
  have hqLen := originalCuff_full_length_eq_twice_log_parameter q hp A Q s hs hAΓ hcov hQA
  have hprod : (N : ℝ) * u = (k : ℝ) * (N : ℝ) * q.length.toReal := by
    rw [hqLen]
    dsimp only [u]
    ring
  have herror : r.length.toReal + (N : ℝ) * (4 * s + 4) =
      r.length.toReal + (N : ℝ) * (2 * q.length.toReal + 4) := by rw [hqLen]; ring
  rw [hprod, herror] at hpos hneg
  rcases hlength with ⟨hplus, hminus⟩ | ⟨hplus, hminus⟩
  · exact ⟨by rw [hplus]; exact hpos, by rw [hminus]; exact hneg⟩
  · exact ⟨by rw [hplus]; exact hneg, by rw [hminus]; exact hpos⟩

end LowDimensionalTopology.Geometry.Surfaces
