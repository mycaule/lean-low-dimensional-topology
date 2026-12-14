/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPeriodicStripClocks
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.DisjointHyperbolicDirections

/-! Actual full-period data for a transverse original closed geodesic in
the prescribed normalized covering. A genuine intersection with the cuff
chooses a translated cut line and the origin of its unit-speed axis clock.
No primitive deck transformation or replacement loop is selected. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Every actual deck translate of the normalized cuff clock has exactly
the same projected full geometric image. -/
theorem stripClock_projection_image
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (B : Deck) (hB : B ∈ Γ) :
    p '' range (stripClock B) = p '' (HalfPlaneLine.vertical 0).carrier := by
  exact stripClock_projected_trace B (LiZhongQC.s30a_p_smul hp hB)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed normalized uniformization retains the transverse
curve's actual covering matrix, full positive period and unit-speed axis.
Its zero parameter meets one actual deck translate of the cuff clock,
and the two complete lifted geodesics are distinct. -/
theorem exists_original_transverse_axis_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q τ : OriginalClosedGeodesic M)
    (hτneq : range τ.curve ≠ range q.curve)
    (hinter : (range τ.curve ∩ range q.curve).Nonempty)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (Q : Deck)
    (hq : range q.curve = LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      (HalfPlaneLine.vertical 0).carrier) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    ∃ (D : Deck) (_hDΓ : D ∈ ΓQ) (hD : realSLMobius D ≠ 1)
      (htD : 4 < (Matrix.trace D.val) ^ 2) (γ : ℝ → ℍ) (d : ℝ) (_hd : 0 < d)
      (B : Deck) (_hBΓ : B ∈ ΓQ),
      LiZhongQC.Covers pQ D τ.toLoop ∧ IsHGeodesicParam γ ∧
      range γ = (hHyperbolicAxis D hD htD).carrier ∧
      (∀ r : ℝ, γ (r + d) = D • γ r) ∧ pQ '' range γ = range τ.curve ∧
      γ 0 ∈ range (stripClock B) ∧ range γ ≠ range (stripClock B) := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨A, hAΓ, hcovA, hA, htA⟩ := τ.exists_actual_hyperbolic_cover hp
  let D := Q * A * Q⁻¹
  have hDΓ : D ∈ ΓQ := Subgroup.mem_map.mpr ⟨A, hAΓ, rfl⟩
  have hD : realSLMobius D ≠ 1 := hSL_nontrivial_conjugation A Q hA
  have htD : 4 < (Matrix.trace D.val) ^ 2 := by
    dsimp only [D]
    rwa [hSL_trace_conjugation]
  have hcovD : LiZhongQC.Covers pQ D τ.toLoop := by
    obtain ⟨c, hc, hpc, hend⟩ := hcovA
    refine ⟨fun r => Q • c r, (Homeomorph.smul Q).continuous.comp_continuousOn hc, ?_, ?_⟩
    · intro r hr
      change M.halfPlaneCover (Q⁻¹ • (Q • c r)) = _
      rw [inv_smul_smul]
      exact hpc r hr
    · change Q • c 1 = (Q * A * Q⁻¹) • (Q • c 0)
      rw [hend]
      simp only [mul_smul, inv_smul_smul]
  obtain ⟨β, hβ, hβrange, hd, hβperiod⟩ := exists_unitSpeed_axis_with_actual_period D hD htD
  have haxis : (hHyperbolicAxis D hD htD).carrier =
      (Q • · : ℍ → ℍ) '' (hHyperbolicAxis A hA htA).carrier := by
    dsimp only [D]
    rw [hHyperbolicAxis_conjugation, HalfPlaneLine.realGLMap_carrier]
    rfl
  have hprojection : pQ '' range β = range τ.curve := by
    rw [hβrange, haxis, image_image]
    have he : (fun z : ℍ => pQ (Q • z)) = M.halfPlaneCover := by
      funext z
      change M.halfPlaneCover (Q⁻¹ • (Q • z)) = M.halfPlaneCover z
      rw [inv_smul_smul]
    rw [he]
    exact (τ.trace_eq_axis_image_of_covers hp A hAΓ hA htA hcovA).symm
  obtain ⟨x, hxτ, hxq⟩ := hinter
  obtain ⟨z, hzβ, hpz⟩ := hprojection.symm ▸ hxτ
  obtain ⟨w, hw, hpw⟩ := hq ▸ hxq
  obtain ⟨B, hBΓ, hBw⟩ := (hpQ.2.2.2 w z).mp (hpw.trans hpz.symm)
  have hzclock : z ∈ range (stripClock B) := by
    apply (stripClock_iff B z).mpr
    rw [← hBw, inv_smul_smul]
    exact hw
  obtain ⟨r₀, hr₀⟩ := hzβ
  let γ : ℝ → ℍ := fun r => β (r + r₀)
  have hrange : range γ = range β := by
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r + r₀, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r - r₀, by change β (r - r₀ + r₀) = β r; rw [sub_add_cancel]⟩
  have hγ : IsHGeodesicParam γ :=
    ⟨hβ.1.comp (isometry_add_right r₀), hrange.symm ▸ hβ.2⟩
  have hγprojection : pQ '' range γ = range τ.curve := by rw [hrange, hprojection]
  refine ⟨D, hDΓ, hD, htD, γ, hTranslationLength (hSLIsometry D), hd, B, hBΓ,
    hcovD, hγ, hrange.trans hβrange, ?_, hγprojection, ?_, ?_⟩
  · intro r
    change β (r + hTranslationLength (hSLIsometry D) + r₀) = D • β (r + r₀)
    rw [add_right_comm r _ r₀, hβperiod]
  · change β (0 + r₀) ∈ range (stripClock B)
    simpa only [zero_add, hr₀] using hzclock
  · intro he
    apply hτneq
    exact hγprojection.symm.trans ((congrArg (fun T : Set ℍ => pQ '' T) he).trans
      ((stripClock_projection_image hpQ B hBΓ).trans hq.symm))

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
