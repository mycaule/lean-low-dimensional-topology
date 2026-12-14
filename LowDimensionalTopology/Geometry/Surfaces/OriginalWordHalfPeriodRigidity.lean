module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSeamHalfPeriodClock
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenWordRealBranch
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordRealBranch
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordRealBranch

/-! Full real half-period rigidity for two specified neighboring words.
The hypotheses retain actual perpendicular feet on the same original cuff.
Continuity and the constant integer are proved from the native raw word
parameters, rather than assumed as extra target regularity certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Actual two-word feet whose original cuff phase has order at most two.
The words determine the complete covering matrix and both perpendiculars. -/
structure OriginalWordHalfPeriodLift
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m : MarkedRiemannSurface.{0, 0} R} (P : NormalizedCanonicalFuchsianModel hg e m)
    (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)) where
  cuff : OriginalClosedGeodesic P.model
  simple : Function.Injective (cuff.periodic.lift : AddCircle (1 : ℝ) → m.carrier)
  main_nontrivial : realSLMobius (originalFNWordValue P w) ≠ 1
  main_trace : 4 < (Matrix.trace (originalFNWordValue P w).val) ^ 2
  main_covers : Covers P.model.halfPlaneCover (originalFNWordValue P w) cuff.toLoop
  foot : Fin 2 → range cuff.curve
  lift : Fin 2 → ℍ
  projection : ∀ s, P.model.halfPlaneCover (lift s) = (foot s).val
  neighbor_nontrivial : ∀ s, realSLMobius (originalFNWordValue P (v s)) ≠ 1
  neighbor_trace : ∀ s, 4 < (Matrix.trace (originalFNWordValue P (v s)).val) ^ 2
  perpendicular : Fin 2 → HalfPlaneLine
  main_orthogonal : ∀ s,
    (hHyperbolicAxis (originalFNWordValue P w) main_nontrivial main_trace).OrthogonalAt
      (perpendicular s) (lift s)
  neighbor_orthogonal : ∀ s,
    (hHyperbolicAxis (originalFNWordValue P (v s)) (neighbor_nontrivial s) (neighbor_trace s)).Orthogonal
      (perpendicular s)
  axes_ne : ∀ s, hHyperbolicAxis (originalFNWordValue P w) main_nontrivial main_trace ≠
    hHyperbolicAxis (originalFNWordValue P (v s)) (neighbor_nontrivial s) (neighbor_trace s)
  phase_sq : originalCuffTwistPhase cuff simple (foot 0) (foot 1) ^ 2 = 1

/-- All actual targets carry the same specified original words. -/
def OriginalWordHalfPeriodGeometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)) : Prop :=
  ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
    Nonempty (OriginalWordHalfPeriodLift P w v)

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
  {w : FreeGroup (StandardLabels g)} {v : Fin 2 → FreeGroup (StandardLabels g)}

private theorem halfPeriodFrame_angle_eq
    {x : Fin (6 * g - 6) → ℝ} (F G : FixedWordFrame R hg e w v x)
    {m : MarkedRiemannSurface.{0, 0} R} (P : NormalizedCanonicalFuchsianModel hg e m)
    (hx : flattenFirstBookData P.firstBookCoordinates = x) (T : OriginalWordHalfPeriodLift P w v) :
    F.angle = G.angle := by
  have hP := P.canonicalLastPairAxisAlternation
  let S := originalFNWordValue P w
  let B := fun s => originalFNWordValue P (v s)
  obtain ⟨qF, hqF, hWF, hF⟩ := F.angle_eq_height P hP hx S B rfl (fun _ => rfl)
    T.main_nontrivial T.main_trace T.neighbor_nontrivial T.neighbor_trace T.lift T.perpendicular
    T.main_orthogonal T.neighbor_orthogonal T.axes_ne
  obtain ⟨qG, hqG, hWG, hG⟩ := G.angle_eq_height P hP hx S B rfl (fun _ => rfl)
    T.main_nontrivial T.main_trace T.neighbor_nontrivial T.neighbor_trace T.lift T.perpendicular
    T.main_orthogonal T.neighbor_orthogonal T.axes_ne
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hSΓ : S ∈ Γ := (hΓ S).mpr (canonicalWord_preserves_halfPlaneCover P w)
  have hLF := (T.cuff.full_period_of_raw_parameter_frame hp S F.E hSΓ
    T.main_nontrivial T.main_trace T.main_covers F.W qF F.p F.m hqF hWF F.hm F.hgap F.diag).1
  have hLG := (T.cuff.full_period_of_raw_parameter_frame hp S G.E hSΓ
    T.main_nontrivial T.main_trace T.main_covers G.W qG G.p G.m hqG hWG G.hm G.hgap G.diag).1
  have hh := raw_positive_frames_log_height_difference S F.E G.E F.W G.W
    qF qG F.p F.m G.p G.m hqF hqG hWF hWG F.hm F.hgap G.hm G.hgap F.diag G.diag
    (T.lift 0) (T.lift 1)
  rw [hF, hG, hLF, hLG, hh]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The actual fixed-word signed foot separation has a real analytic
normalized angle on the whole original Fricke image. -/
theorem exists_analytic_half_period_word_angle
    (hR : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hgeometry : OriginalWordHalfPeriodGeometry R hg e w v) :
    ∃ ψ : (Fin (6 * g - 6) → ℝ) → ℝ,
      AnalyticOnNhd ℝ ψ (nativeFrickeImage hA) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (T : OriginalWordHalfPeriodLift P w v) (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)),
        ψ (flattenFirstBookData P.firstBookCoordinates) =
          2 * Real.pi / T.cuff.length.toReal * originalFNFootLogSeparation E.frame T.lift := by
  classical
  have hopen := (nativeFrickeImage_domain R hg hR hA hAlt).1
  have hframe (x : Fin (6 * g - 6) → ℝ) (hx : x ∈ nativeFrickeImage hA) :
      Nonempty (FixedWordFrame R hg e w v x) := by
    obtain ⟨t, ht⟩ := hx
    obtain ⟨m, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA m
    have hc : flattenFirstBookData P.firstBookCoordinates = x :=
      (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨T⟩ := hgeometry m P
    obtain ⟨ε, W, E, hε, _hW, _hE, _hC, _hL, hnear⟩ :=
      exists_canonicalLocal_analytic_all_word_parameters P (hAlt m) w T.main_trace
    have hn := hnear.self_of_nhds
    refine ⟨⟨ε • W x w, fun s => W x (v s), E x,
      rawHyperbolicEigenPlus (ε • W x w), rawHyperbolicEigenMinus (ε • W x w),
      ?_, ?_, ?_, ?_⟩⟩
    · simpa only [hc] using hn.1
    · simpa only [hc] using hn.2.1
    · simpa only [hc] using hn.2.2.1
    · intro k Q hQ hQc
      have hraw := hn.2.2.2 k Q hQ (hQc.trans hc.symm)
      obtain ⟨q, hq, hW⟩ := hraw w
      choose r hr hV using fun s => hraw (v s)
      refine ⟨ε * q, r, mul_ne_zero ?_ hq, hr, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> norm_num
      · simpa only [hc, smul_smul] using congrArg (fun V => ε • V) hW
      · intro s; simpa only [hc] using hV s
  let frame := fun x hx => Classical.choice (hframe x hx)
  let ψ := fun x => if hx : x ∈ nativeFrickeImage hA then (frame x hx).angle else 0
  have hψ (x : Fin (6 * g - 6) → ℝ) (hx : x ∈ nativeFrickeImage hA)
      (F : FixedWordFrame R hg e w v x) : ψ x = F.angle := by
    have hxkeep := hx
    obtain ⟨t, ht⟩ := hxkeep
    obtain ⟨m, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA m
    have hc : flattenFirstBookData P.firstBookCoordinates = x :=
      (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨T⟩ := hgeometry m P
    exact (dite_eq_left hx).trans (halfPeriodFrame_angle_eq (frame x hx) F P hc T)
  refine ⟨ψ, ?_, ?_⟩
  · intro x hx
    have hxkeep := hx
    obtain ⟨t, ht⟩ := hxkeep
    obtain ⟨m, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA m
    let a := flattenFirstBookData P.firstBookCoordinates
    have ha : a = x := (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨T⟩ := hgeometry m P
    obtain ⟨ε, W, E, hε, _hW, _hE, hC, hL, hnear⟩ :=
      exists_canonicalLocal_analytic_all_word_parameters P (hAlt m) w T.main_trace
    let L := fun y => rawHyperbolicLogPeriod (ε • W y w)
    let C := fun s y => (E y)⁻¹.val * W y (v s) * (E y).val
    let y := fun s x => Real.sqrt (-C s x 0 1 / C s x 1 0)
    let f := fun x => 2 * Real.pi / L x * (Real.log (y 1 x) - Real.log (y 0 x))
    have hdata (z : Fin (6 * g - 6) → ℝ) (hz : z ∈ nativeFrickeImage hA)
        (hn : 0 < rawHyperbolicEigenMinus (ε • W z w) ∧
          rawHyperbolicEigenMinus (ε • W z w) < rawHyperbolicEigenPlus (ε • W z w) ∧
          (E z)⁻¹.val * (ε • W z w) * (E z).val =
            !![rawHyperbolicEigenPlus (ε • W z w), 0; 0, rawHyperbolicEigenMinus (ε • W z w)] ∧
          ∀ (k : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e k),
            Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
            flattenFirstBookData Q.firstBookCoordinates = z →
            ∀ u : FreeGroup (StandardLabels g), ∃ r : ℝ, r ≠ 0 ∧ W z u = r •
              (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) u).val) :
        ψ z = f z ∧ 0 < L z ∧
          ∀ s, C s z 1 0 ≠ 0 ∧ 0 < -C s z 0 1 / C s z 1 0 := by
      let F : FixedWordFrame R hg e w v z :=
        ⟨ε • W z w, fun s => W z (v s), E z,
          rawHyperbolicEigenPlus (ε • W z w), rawHyperbolicEigenMinus (ε • W z w),
          hn.1, hn.2.1, hn.2.2.1, by
            intro k Q hQ hc
            obtain ⟨q, hq, hraw⟩ := hn.2.2.2 k Q hQ hc w
            choose r hr hv using fun s => hn.2.2.2 k Q hQ hc (v s)
            refine ⟨ε * q, r, mul_ne_zero ?_ hq, hr, ?_, hv⟩
            · rcases hε with rfl | rfl <;> norm_num
            · rw [hraw, smul_smul]⟩
      have hval : ψ z = f z := hψ z hz F
      obtain ⟨t, ht⟩ := hz
      obtain ⟨k, rfl⟩ := Quotient.exists_rep t
      let Q := chosenCanonicalModel hA k
      have hc : flattenFirstBookData Q.firstBookCoordinates = z :=
        (finiteFrickeCoordinates_eq_model hA Q).symm.trans ht
      obtain ⟨U⟩ := hgeometry k Q
      obtain ⟨q, r, hq, hr, hW, hV⟩ := F.word_eq k Q (hAlt k) hc
      have hh (s : Fin 2) := raw_parameter_commonFoot_height (originalFNWordValue Q w)
        (originalFNWordValue Q (v s)) (E z) U.main_nontrivial U.main_trace
        (U.neighbor_nontrivial s) (U.neighbor_trace s) (U.lift s) (U.perpendicular s)
        (U.main_orthogonal s) (U.neighbor_orthogonal s) (U.axes_ne s)
        F.W (F.V s) q (r s) F.p F.m hq hW (hr s) (hV s) F.hm F.hgap F.diag
      exact ⟨hval, Real.log_pos ((one_lt_div hn.1).mpr hn.2.1),
        fun s => ⟨(hh s).1, (hh s).2.1⟩⟩
    have haI : a ∈ nativeFrickeImage hA := ha.symm ▸ hx
    have hbase := hdata a haI hnear.self_of_nhds
    have hy (s : Fin 2) : AnalyticAt ℝ (y s) a := by
      have hr : AnalyticAt ℝ (fun x => -C s x 0 1 / C s x 1 0) a :=
        (hC (v s) 0 1).neg.div (hC (v s) 1 0) (hbase.2.2 s).1
      exact (hr.contDiffAt.sqrt (hbase.2.2 s).2.ne').analyticAt
    have hylog (s : Fin 2) : AnalyticAt ℝ (fun x => Real.log (y s x)) a := by
      exact (analyticAt_log (Real.sqrt_pos.mpr (hbase.2.2 s).2)).comp (f := y s) (hy s)
    have hf : AnalyticAt ℝ f a := by
      simpa only [Pi.sub_def, Pi.mul_def, Pi.div_def] using
        (analyticAt_const.div hL hbase.2.1.ne').mul ((hylog 1).sub (hylog 0))
    rw [← ha]
    apply hf.congr
    filter_upwards [hnear, hopen.mem_nhds haI] with z hn hz
    exact (hdata z hz hn).1.symm
  · intro m P T E
    let x := flattenFirstBookData P.firstBookCoordinates
    have hx : x ∈ nativeFrickeImage hA :=
      ⟨TeichmullerSpace.mk m, finiteFrickeCoordinates_eq_model hA P⟩
    let F := frame x hx
    obtain ⟨q, hq, hW, hF⟩ := F.angle_eq_height P P.canonicalLastPairAxisAlternation rfl
      (originalFNWordValue P w) (fun s => originalFNWordValue P (v s)) rfl (fun _ => rfl)
      T.main_nontrivial T.main_trace T.neighbor_nontrivial T.neighbor_trace T.lift T.perpendicular
      T.main_orthogonal T.neighbor_orthogonal T.axes_ne
    let := m.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
    have hSΓ : originalFNWordValue P w ∈ Γ :=
      (hΓ _).mpr (canonicalWord_preserves_halfPlaneCover P w)
    have hLF := (T.cuff.full_period_of_raw_parameter_frame hp (originalFNWordValue P w) F.E hSΓ
      T.main_nontrivial T.main_trace T.main_covers F.W q F.p F.m hq hW F.hm F.hgap F.diag).1
    have hh := raw_positive_frames_log_height_difference (originalFNWordValue P w) F.E E.frame
      F.W (E.scalar • (originalFNWordValue P w).val) q E.scalar F.p F.m E.plus E.minus
      hq E.scalar_ne_zero hW rfl F.hm F.hgap E.minus_pos E.gap F.diag E.diagonal
      (T.lift 0) (T.lift 1)
    rw [hψ x hx F, hF, hLF, ← hh]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- With the same main and neighboring words, the integral half-period
coefficient is constant on the whole original Fricke domain. In particular
it is independent of target, representative, positive frame and raw scale.
The only geometric input consists of the actual word lifts themselves. -/
theorem exists_fixed_word_half_period_index
    (hR : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hgeometry : OriginalWordHalfPeriodGeometry R hg e w v) :
    ∃ k : ℤ, ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
      (T : OriginalWordHalfPeriodLift P w v) (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)),
      originalFNFootLogSeparation E.frame T.lift = (k : ℝ) / 2 * T.cuff.length.toReal := by
  obtain ⟨ψ, hψa, hformula⟩ := exists_analytic_half_period_word_angle hR hA hAlt hgeometry
  have hdomain := nativeFrickeImage_domain R hg hR hA hAlt
  let : ConnectedSpace (nativeFrickeImage hA) := isConnected_iff_connectedSpace.mp hdomain.2.1
  have hψc : Continuous (fun x : nativeFrickeImage hA => ψ x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hψa.continuousOn
  have hhalf (x : nativeFrickeImage hA) : ∃ k : ℤ, ψ x = (k : ℝ) / 2 * (2 * Real.pi) := by
    obtain ⟨t, ht⟩ := x.property
    obtain ⟨m, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA m
    have hc : flattenFirstBookData P.firstBookCoordinates = x.val :=
      (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨T⟩ := hgeometry m P
    obtain ⟨E⟩ := exists_originalFNPositiveWordFrame (originalFNWordValue P w) T.main_trace
    let := m.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
    have hSΓ : originalFNWordValue P w ∈ Γ :=
      (hΓ _).mpr (canonicalWord_preserves_halfPlaneCover P w)
    obtain ⟨k, hk⟩ := T.cuff.log_separation_half_period_of_phase_sq T.simple hp
      (originalFNWordValue P w) hSΓ T.main_nontrivial T.main_trace T.main_covers E T.foot T.lift
      (fun s => (T.main_orthogonal s).1) T.projection T.phase_sq
    refine ⟨k, ?_⟩
    have hval := hformula m P T E
    rw [hc] at hval
    rw [hval, hk]
    field_simp [T.cuff.length_toReal_pos.ne']
  let x₀ : nativeFrickeImage hA :=
    ⟨finiteFrickeCoordinates hA (TeichmullerSpace.basePoint R), ⟨TeichmullerSpace.basePoint R, rfl⟩⟩
  obtain ⟨k, hk⟩ := exists_const_int_half_period_of_continuous
    (fun _ : nativeFrickeImage hA => 2 * Real.pi) (fun x => ψ x.val)
    continuous_const hψc (fun _ => by positivity) hhalf x₀
  refine ⟨k, ?_⟩
  intro m P T E
  let x : nativeFrickeImage hA :=
    ⟨flattenFirstBookData P.firstBookCoordinates,
      ⟨TeichmullerSpace.mk m, finiteFrickeCoordinates_eq_model hA P⟩⟩
  have hindex := hk x
  change ψ (flattenFirstBookData P.firstBookCoordinates) = (k : ℝ) / 2 * (2 * Real.pi) at hindex
  rw [hformula m P T E] at hindex
  apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  calc
    2 * Real.pi * originalFNFootLogSeparation E.frame T.lift =
        (2 * Real.pi / T.cuff.length.toReal * originalFNFootLogSeparation E.frame T.lift) *
          T.cuff.length.toReal := by field_simp [T.cuff.length_toReal_pos.ne']
    _ = ((k : ℝ) / 2 * (2 * Real.pi)) * T.cuff.length.toReal := by rw [hindex]
    _ = 2 * Real.pi * ((k : ℝ) / 2 * T.cuff.length.toReal) := by ring

end LowDimensionalTopology.Geometry.Teichmuller
