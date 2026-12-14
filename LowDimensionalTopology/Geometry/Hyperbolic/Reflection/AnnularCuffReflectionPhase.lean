/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalBoundaryGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPerpendicularReflection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffNormalizerClock

/-!
# Original annular cuff reflection and its actual BV half-period

The specified original full-period matrix aligns the given cuff clock to its
actual axis. The original adjacent mirrors therefore reverse that same clock,
including singular increasing parametrizations. The original six feet give
two actual fixed seam endpoints whose signed BV displacement is half of the
full original length. The literal three words, labels, quotient, atlas and
whole frontier census remain unchanged.

The actual original-clock producer is reused from its generic low-level
module; no new regularity or geometric certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval MatrixGroups ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Align the actual original clock to the axis of its specified full-period matrix. -/
theorem OriginalClosedGeodesic.exists_arclength_coordinate_of_covers
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ),
      IsHGeodesicParam γ ∧ range γ = (hHyperbolicAxis A hA ht).carrier ∧
      Continuous κ ∧ StrictMono κ ∧
      (∀ t : ℝ, M.halfPlaneCover (γ (κ t)) = q.curve t) ∧
      ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal := by
  obtain ⟨γ, κ, hγ, hrange, hκc, hκm, hproj, hperiod, _hact⟩ :=
    q.exists_equivariant_arclength_coordinate_of_covers hp A hAΓ hA ht hcov
  exact ⟨γ, κ, hγ, hrange, hκc, hκm, hproj, hperiod⟩

/-- Physical feet separated by half of the original full BV length have
exactly the half-period signed displacement, for either orientation. -/
theorem originalCuffSignedDisplacement_of_half_period_lift_distance
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, M.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (p₀ p₁ : ℍ) (hp₀ : p₀ ∈ range γ) (hp₁ : p₁ ∈ range γ)
    (hdist : dist p₀ p₁ = q.length.toReal / 2)
    (c₀ c₁ : range q.curve)
    (hc₀ : c₀.val = M.halfPlaneCover p₀) (hc₁ : c₁.val = M.halfPlaneCover p₁) :
    originalCuffSignedDisplacement q hq c₀ c₁ =
      ((q.length.toReal / 2 : ℝ) : AddCircle q.length.toReal) := by
  obtain ⟨a₀, ha₀⟩ := hp₀
  obtain ⟨a₁, ha₁⟩ := hp₁
  obtain ⟨t₀, ht₀⟩ := arclength_clock_surjective q.length_toReal_pos hκcont hκmono hperiod a₀
  obtain ⟨t₁, ht₁⟩ := arclength_clock_surjective q.length_toReal_pos hκcont hκmono hperiod a₁
  have hpoint₀ : q.curve t₀ = c₀.val := by rw [← hproj, ht₀, ha₀, hc₀]
  have hpoint₁ : q.curve t₁ = c₁.val := by rw [← hproj, ht₁, ha₁, hc₁]
  have hcoord₀ := originalCuffLengthCoordinate_coe_of_arclength_parameter
    q hq hγ hκcont hκmono hproj hperiod c₀ t₀ hpoint₀
  have hcoord₁ := originalCuffLengthCoordinate_coe_of_arclength_parameter
    q hq hγ hκcont hκmono hproj hperiod c₁ t₁ hpoint₁
  have hd : |κ t₁ - κ t₀| = q.length.toReal / 2 := by
    rw [ht₀, ht₁, ← Real.dist_eq, ← hγ.1.dist_eq, ha₀, ha₁, dist_comm]
    exact hdist
  have hhalf : 0 ≤ q.length.toReal / 2 := (half_pos q.length_toReal_pos).le
  have hvalue : κ t₁ - κ t₀ = q.length.toReal / 2 ∨
      κ t₁ - κ t₀ = -(q.length.toReal / 2) :=
    (abs_eq hhalf).mp hd
  unfold originalCuffSignedDisplacement
  rw [AddCircle.coe_sub, hcoord₁, hcoord₀, ← AddCircle.coe_sub]
  have hs : (κ t₁ - κ 0) - (κ t₀ - κ 0) = κ t₁ - κ t₀ := by ring
  rw [hs]
  rcases hvalue with hv | hv
  · rw [hv]
  · rw [hv]
    have he := AddCircle.coe_add_period q.length.toReal (-(q.length.toReal / 2))
    have ha : -(q.length.toReal / 2) + q.length.toReal = q.length.toReal / 2 := by ring
    rw [ha] at he
    exact he.symm

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces Mobius
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
local notation "g" => annularDiscPeripheralWord E r x hE hr hin hout

/-- The original parameter is lifted along the given invariant perpendicular,
with the same literal peripheral matrix rather than a conjugate axis. -/
theorem annularOriginalCuff_arclength_coordinate
    (i : Fin 3) (q : OriginalClosedGeodesic M)
    (hcov : LiZhongQC.Covers (M).halfPlaneCover (A i) q.toLoop)
    (N : HalfPlaneLine) (hN : (A i • · : ℍ → ℍ) '' N.carrier = N.carrier) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ), IsHGeodesicParam γ ∧ range γ = N.carrier ∧
      Continuous κ ∧ StrictMono κ ∧
      (∀ t : ℝ, (M).halfPlaneCover (γ (κ t)) = q.curve t) ∧
      ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal := by
  obtain ⟨hA, ht, _M, _q, _hp, _hc, _hi, _hl, _hr⟩ :=
    annularDiscPeripheralWord_original_simple_closed_geodesic E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      i (A i) (annularPeripheralMatrix_disc E r x hE hr hin hout i)
  have haxis := hHyperbolicAxis_unique_invariant (A i) hA ht N hN
  have hcoord (z : ℍ) : ((D).finiteCoordinate.symm (halfPlaneToDisc z)).val =
      cayleyMobius.val (halfPlaneBoundaryPoint z) := by
    have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc z)
    change _ = cayleyMobius.val (((z : ℂ) : ExtendedComplex))
    rw [cayleyMobius_apply, extendedCayley_halfPlane]
    exact he
  have hdeck (z : ℍ) : (M).halfPlaneCover (A i • z) = (M).halfPlaneCover z := by
    change mobiusDomainProjection (D).domain ((D).finiteCoordinate.symm
      (halfPlaneToDisc (A i • z))) =
        mobiusDomainProjection (D).domain ((D).finiteCoordinate.symm (halfPlaneToDisc z))
    apply Quotient.sound
    refine ⟨g i, Subtype.ext ?_⟩
    change (g i).val.val ((D).finiteCoordinate.symm (halfPlaneToDisc z)).val = _
    rw [hcoord, hcoord, ← annularPeripheralMatrix_disc E r x hE hr hin hout i]
    change (cayleyMobius * realSLMobius (A i) * cayleyMobius⁻¹) •
      (cayleyMobius • halfPlaneBoundaryPoint z) = cayleyMobius • halfPlaneBoundaryPoint (A i • z)
    have hz : halfPlaneBoundaryPoint (A i • z) =
        (realSLMobius (A i)) • halfPlaneBoundaryPoint z :=
      (realSLMobius_action (A i) z).symm
    rw [hz]
    simp only [mul_smul, inv_smul_smul]
  let := (threeBoundaryQuotientRiemannSurface D).toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := (M).exists_halfPlaneCover_uniformization
  obtain ⟨γ, κ, hγ, hrange, hκcont, hκmono, hproj, hperiod⟩ :=
    q.exists_arclength_coordinate_of_covers hp (A i) ((hΓ (A i)).2 hdeck) hA ht hcov
  exact ⟨γ, κ, hγ, hrange.trans (congrArg HalfPlaneLine.carrier haxis.symm),
    hκcont, hκmono, hproj, hperiod⟩

/-- The same original reflection reverses the genuine original clock and
inverts all BV foot phases on this actual invariant cuff. -/
theorem annularOriginalCuff_reflection_clock_and_phase
    (i : Fin 3) (q : OriginalClosedGeodesic M)
    (hcov : LiZhongQC.Covers (M).halfPlaneCover (A i) q.toLoop)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain))
    (N : HalfPlaneLine) (hN : (A i • · : ℍ → ℍ) '' N.carrier = N.carrier)
    (j : Fin 3) (p : ℍ) (hp : (S j).OrthogonalAt N p) :
    (∃ θ : ℝ → ℝ, Continuous θ ∧ StrictAnti θ ∧
      (∀ t : ℝ, θ (t + 1) = θ t - 1) ∧
      ∀ t : ℝ, q.curve (θ t) = J (q.curve t)) ∧
    ∃ hJcuff : J '' range q.curve = range q.curve,
      ∀ c₀ c₁ : range q.curve,
        originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
          (originalCuffReflectionFoot q J hJcuff c₁) =
            (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  obtain ⟨γ, κ, hγ, hrange, hκcont, hκmono, hproj, hperiod⟩ :=
    annularOriginalCuff_arclength_coordinate E r x hE hr hin hout i q hcov N hN
  obtain ⟨t₀, ht₀⟩ : p ∈ range γ := hrange.symm ▸ hp.2.1
  have horth : (S j).OrthogonalAt N (γ t₀) := ht₀.symm ▸ hp
  have hcover (z : ℍ) : (M).halfPlaneCover ((S j).reflection z) = J ((M).halfPlaneCover z) :=
    (annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout j z).symm
  have hline := (S j).reflection_geodesic_parameter_of_orthogonalAt N hγ hrange t₀ horth
  obtain ⟨θ, hθcont, hθanti, hθperiod, hlift⟩ :=
    q.exists_reflection_clock hκcont hκmono hperiod (halfPlaneLineReflectionIsometry (S j))
      (2 * t₀) hline
  have htrace := annularPeripheralInvariantLine_original_trace E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout) i q hcov N hN
  have hJcuff : J '' range q.curve = range q.curve := by
    rw [htrace]
    exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout j N p hp
  refine ⟨⟨θ, hθcont, hθanti, hθperiod, ?_⟩, hJcuff, ?_⟩
  · intro t
    rw [← hproj, ← hlift]
    change (M).halfPlaneCover ((S j).reflection (γ (κ t))) = J (q.curve t)
    rw [hcover, hproj]
  · exact originalCuffTwistPhase_of_perpendicular_reflection q hq J hJcuff
      (S j) N hcover hγ hκcont hκmono hproj hperiod hrange t₀ horth

/-- The two actual adjacent-mirror feet are distinct fixed points of the same
original quotient reflection and are separated by half of the full BV period. -/
theorem annularOriginalCuff_feet_half_phase
    (i : Fin 3) (q : OriginalClosedGeodesic M)
    (hcov : LiZhongQC.Covers (M).halfPlaneCover (A i) q.toLoop)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain))
    (N : HalfPlaneLine) (hN : (A i • · : ℍ → ℍ) '' N.carrier = N.carrier)
    (p₀ p₁ : ℍ)
    (hp₀ : (S (annularBoundaryGapLeftMirror i)).OrthogonalAt N p₀)
    (hp₁ : (S (annularBoundaryGapRightMirror i)).OrthogonalAt N p₁)
    (hfull : q.length = ENNReal.ofReal
      (2 * (S (annularBoundaryGapLeftMirror i)).lineDist
        (S (annularBoundaryGapRightMirror i)))) :
    ∃ c₀ c₁ : range q.curve,
      c₀.val = (M).halfPlaneCover p₀ ∧ c₁.val = (M).halfPlaneCover p₁ ∧
      J c₀.val = c₀.val ∧ J c₁.val = c₁.val ∧ c₀ ≠ c₁ ∧
      originalCuffSignedDisplacement q hq c₀ c₁ =
        ((q.length.toReal / 2 : ℝ) : AddCircle q.length.toReal) ∧
      originalCuffTwistPhase q hq c₀ c₁ = -1 := by
  obtain ⟨γ, κ, hγ, hrange, hκcont, hκmono, hproj, hperiod⟩ :=
    annularOriginalCuff_arclength_coordinate E r x hE hr hin hout i q hcov N hN
  have htrace := annularPeripheralInvariantLine_original_trace E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout) i q hcov N hN
  let c₀ : range q.curve := ⟨(M).halfPlaneCover p₀, htrace.symm ▸ ⟨p₀, hp₀.2.1, rfl⟩⟩
  let c₁ : range q.curve := ⟨(M).halfPlaneCover p₁, htrace.symm ▸ ⟨p₁, hp₁.2.1, rfl⟩⟩
  have hlength : q.length.toReal =
      2 * (S (annularBoundaryGapLeftMirror i)).lineDist
        (S (annularBoundaryGapRightMirror i)) := by
    rw [hfull, ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      ((S (annularBoundaryGapLeftMirror i)).lineDist_nonneg _))]
  have hdist : dist p₀ p₁ = q.length.toReal / 2 := by
    rw [hlength, ← (S (annularBoundaryGapLeftMirror i)).lineDist_eq_commonOrthogonal
      (S (annularBoundaryGapRightMirror i)) N p₀ p₁ hp₀ hp₁]
    ring
  have hd := originalCuffSignedDisplacement_of_half_period_lift_distance q hq
    hγ hκcont hκmono hproj hperiod p₀ p₁ (hrange.symm ▸ hp₀.2.1)
    (hrange.symm ▸ hp₁.2.1) hdist c₀ c₁ rfl rfl
  have hphase : originalCuffTwistPhase q hq c₀ c₁ = -1 := by
    rw [originalCuffTwistPhase, hd, AddCircle.toCircle_apply_mk]
    have ha : 2 * Real.pi / q.length.toReal * (q.length.toReal / 2) = Real.pi := by
      field_simp [q.length_toReal_pos.ne']
    rw [ha]
    apply Subtype.ext
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
  refine ⟨c₀, c₁, rfl, rfl, ?_, ?_, ?_, hd, hphase⟩
  · change J ((M).halfPlaneCover p₀) = (M).halfPlaneCover p₀
    rw [annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout
      (annularBoundaryGapLeftMirror i), ((S _).reflection_fixed_iff _).mpr hp₀.1]
  · change J ((M).halfPlaneCover p₁) = (M).halfPlaneCover p₁
    rw [annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout
      (annularBoundaryGapRightMirror i), ((S _).reflection_fixed_iff _).mpr hp₁.1]
  · intro he
    rw [he, originalCuffTwistPhase_self] at hphase
    have hh : (1 : ℂ) = -1 := congrArg (fun c : Circle => (c : ℂ)) hphase
    norm_num at hh

/-- All three original labelled cuffs simultaneously carry their genuine
orientation-reversing reflection clocks and their two actual seam endpoints
at half of the original BV period. No phase or reversal certificate is given. -/
theorem annularSixFeet_original_reflection_phases
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    ∃ q : Fin 3 → OriginalClosedGeodesic M,
      ∃ hq : ∀ i, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain),
      (∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop) ∧
      (∀ i, (q i).length = ENNReal.ofReal
        (2 * (S (annularBoundaryGapLeftMirror i)).lineDist
          (S (annularBoundaryGapRightMirror i)))) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier (threeBoundaryOpenCore D
          (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)),
          connectedComponentIn (frontier (threeBoundaryOpenCore D
            (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin))) z = T} ∧
      ∃ c₀ c₁ : (i : Fin 3) → range (q i).curve,
        (∀ i, (c₀ i).val = (M).halfPlaneCover (![p21, p13, p32] i) ∧
          (c₁ i).val = (M).halfPlaneCover (![p12, p31, p23] i) ∧
          J (c₀ i).val = (c₀ i).val ∧ J (c₁ i).val = (c₁ i).val ∧ c₀ i ≠ c₁ i ∧
          originalCuffSignedDisplacement (q i) (hq i) (c₀ i) (c₁ i) =
            (((q i).length.toReal / 2 : ℝ) : AddCircle (q i).length.toReal) ∧
          originalCuffTwistPhase (q i) (hq i) (c₀ i) (c₁ i) = -1) ∧
        (∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictAnti θ ∧
          (∀ t : ℝ, θ (t + 1) = θ t - 1) ∧
          ∀ t : ℝ, (q i).curve (θ t) = J ((q i).curve t)) ∧
        ∀ i, ∃ hJcuff : J '' range (q i).curve = range (q i).curve,
          ∀ d₀ d₁ : range (q i).curve,
            originalCuffTwistPhase (q i) (hq i)
              (originalCuffReflectionFoot (q i) J hJcuff d₀)
              (originalCuffReflectionFoot (q i) J hJcuff d₁) =
                (originalCuffTwistPhase (q i) (hq i) d₀ d₁)⁻¹ := by
  classical
  obtain ⟨q, hq, hinj, hall, _ht12, _ht31, _ht23, _hfeet⟩ :=
    annularSixFeet_original_cuff_endpoints E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      (annularPair_originalNielsenSignature E r x hE hr hin hout)
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  let N : Fin 3 → HalfPlaneLine := ![K12, K31, K23]
  let u : Fin 3 → ℍ := ![p21, p13, p32]
  let v : Fin 3 → ℍ := ![p12, p31, p23]
  have hN (i : Fin 3) : (A i • · : ℍ → ℍ) '' (N i).carrier = (N i).carrier := by
    fin_cases i
    · change (reflectionProductSL (S 0) (S 1) • · : ℍ → ℍ) '' K12.carrier = K12.carrier
      exact reflectionProductSL_preserves_perpendicular (S 0) (S 1) K12 p12 p21 h12 h21
    · change (reflectionProductSL (S 2) (S 0) • · : ℍ → ℍ) '' K31.carrier = K31.carrier
      exact reflectionProductSL_preserves_perpendicular (S 2) (S 0) K31 p31 p13 h31 h13
    · change (reflectionProductSL (S 1) (S 2) • · : ℍ → ℍ) '' K23.carrier = K23.carrier
      exact reflectionProductSL_preserves_perpendicular (S 1) (S 2) K23 p23 p32 h23 h32
  have hu (i : Fin 3) : (S (annularBoundaryGapLeftMirror i)).OrthogonalAt (N i) (u i) := by
    fin_cases i
    · exact h21
    · exact h13
    · exact h32
  have hv (i : Fin 3) : (S (annularBoundaryGapRightMirror i)).OrthogonalAt (N i) (v i) := by
    fin_cases i
    · exact h12
    · exact h31
    · exact h23
  have hfull (i : Fin 3) : (q i).length = ENNReal.ofReal
      (2 * (S (annularBoundaryGapLeftMirror i)).lineDist
        (S (annularBoundaryGapRightMirror i))) :=
    (hq i).2.2.trans (congrArg ENNReal.ofReal
      (annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout i))
  choose c₀ c₁ hc₀ hc₁ hfix₀ hfix₁ hne hd hphase using fun i =>
    annularOriginalCuff_feet_half_phase E r x hE hr hin hout i (q i) (hq i).1 (hq i).2.1
      (N i) (hN i) (u i) (v i) (hu i) (hv i) (hfull i)
  have hreflect (i : Fin 3) :=
    annularOriginalCuff_reflection_clock_and_phase E r x hE hr hin hout i (q i) (hq i).1
      (hq i).2.1 (N i) (hN i) (annularBoundaryGapLeftMirror i) (u i) (hu i)
  refine ⟨q, fun i => (hq i).2.1, fun i => (hq i).1, hfull, hinj, hall,
    c₀, c₁, ?_, fun i => (hreflect i).1, fun i => (hreflect i).2⟩
  intro i
  exact ⟨hc₀ i, hc₁ i, hfix₀ i, hfix₁ i, hne i, hd i, hphase i⟩

/-- On the unchanged original annular quotient, all boundary cuffs have
orientation-reversing period-circle lifts. Their two genuine seam feet are
fixed and have normalized phase `-1`; every pair of actual feet has its BV
phase inverted. All geometric input is supplied by the original parameters. -/
theorem annularPair_original_cuff_reflection_phases :
    ∃ q : Fin 3 → OriginalClosedGeodesic M,
      ∃ hq : ∀ i, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain),
      (∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier (threeBoundaryOpenCore D
          (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)),
          connectedComponentIn (frontier (threeBoundaryOpenCore D
            (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin))) z = T} ∧
      ∃ c₀ c₁ : (i : Fin 3) → range (q i).curve,
        (∀ i, J (c₀ i).val = (c₀ i).val ∧ J (c₁ i).val = (c₁ i).val ∧ c₀ i ≠ c₁ i ∧
          originalCuffSignedDisplacement (q i) (hq i) (c₀ i) (c₁ i) =
            (((q i).length.toReal / 2 : ℝ) : AddCircle (q i).length.toReal) ∧
          originalCuffTwistPhase (q i) (hq i) (c₀ i) (c₁ i) = -1) ∧
        (∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictAnti θ ∧
          (∀ t : ℝ, θ (t + 1) = θ t - 1) ∧
          ∀ t : ℝ, (q i).curve (θ t) = J ((q i).curve t)) ∧
        ∀ i, ∃ hJcuff : J '' range (q i).curve = range (q i).curve,
          ∀ d₀ d₁ : range (q i).curve,
            originalCuffTwistPhase (q i) (hq i)
              (originalCuffReflectionFoot (q i) J hJcuff d₀)
              (originalCuffReflectionFoot (q i) J hJcuff d₁) =
                (originalCuffTwistPhase (q i) (hq i) d₀ d₁)⁻¹ := by
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  obtain ⟨q, hq, hcov, _hfull, hinj, hall, c₀, c₁, hfeet, hclock, hphase⟩ :=
    annularSixFeet_original_reflection_phases E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  exact ⟨q, hq, hcov, hinj, hall, c₀, c₁, fun i => (hfeet i).2.2, hclock, hphase⟩

end LowDimensionalTopology.Geometry.Hyperbolic
