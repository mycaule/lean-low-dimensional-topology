module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SingleCrossingTwistLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionPowers
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionSmoothMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullPeriodParameter
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBandFullTurn
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.Topology.DehnAmbientCoreTraceHomotopy

/-! A genuine one-crossing full angular turn returns to the original surface
and gives a metric-independent lower bound in either annular twist class. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LowDimensionalTopology.Geometry.Fuchsian Teichmuller Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Any number of actual crossings transfers a genuine full-turn length
control to the two fixed original annular twist classes.
The comparison annulus is arbitrary: only its actual core trace is fixed.
Its parameter orientation is absorbed by the maximum of the two twist signs. -/
theorem OriginalClosedGeodesic.length_le_add_max_dehn_pow_of_full_turn_control
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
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
    (k : ℕ) (hLower : ∀ (F : ℍ ≃ₜ ℍ),
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs ((k : ℝ) * (2 * s)) F →
      ∀ (E : Deck), (∀ z : ℍ, F (D.deck • z) = E • F z) →
        realSLMobius D.deck ≠ 1 → 4 < (Matrix.trace D.deck.val) ^ 2 →
        4 < (Matrix.trace E.val) ^ 2 →
        (k : ℝ) * (2 * s) ≤ LiZhongQC.translationLength D.deck + LiZhongQC.translationLength E)
    (B₀ : Circle × I → X) (he₀ : IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) :
    let C₀ := (dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k
    (k : ℝ) * q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C₀ r.toLoop.1, r.toLoop.2.map C₀.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C₀.symm r.toLoop.1, r.toLoop.2.map C₀.symm.continuous⟩).toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.compactSpace
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let G := LiZhongQC.conjGroup Γ Q
  have hpQ : LiZhongQC.IsUniformization G p := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable G := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hfib := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
  have htrace := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  obtain ⟨B, he, ho, hB⟩ := exists_full_period_annulus p s hs hpQ.1.continuous
    hpQ.1.isLocalHomeomorph.isOpenMap hfib
  let C := dehnAmbientHomeomorph B he ho
  have hCcollar := full_period_annulus_collar p s hs B he ho hB hfib
  have hCoff := full_period_annulus_off p s hs B he ho hB
  have hBcore : range (fun z => B (z, angularCoreHeight)) = range q.curve :=
    (full_period_annulus_core p s hs B hB).trans htrace.symm
  have hcompare0 := dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq
    B₀ B he₀ he ho₀ ho a angularCoreHeight ha (by constructor <;> norm_num [angularCoreHeight])
    (hcore.trans hBcore.symm)
  have hCkcollar := angular_correction_pow_collar p (canonicalBandWidth s hs) s (2 * s) C hCcollar k
  have hCkoff (x : X) (hx : x ∉ p '' closedCanonicalSlopeBand s) : (C ^ k) x = x :=
    homeomorph_pow_apply_of_fixed C (hCoff x hx) k
  have hcompare : ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
      (ContinuousMap.ofClass (C ^ k)) ∨ ContinuousMap.Homotopic
        (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
        (ContinuousMap.ofClass (C ^ k).symm) := by
    rcases hcompare0 with h | h
    · exact Or.inl (homotopic_homeomorph_pow h k)
    · right
      have hh := homotopic_homeomorph_pow h k
      change ContinuousMap.Homotopic
        (ContinuousMap.ofClass ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k))
        (ContinuousMap.ofClass ((C⁻¹) ^ k)) at hh
      rw [inv_pow] at hh
      exact hh
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨m, F, hm⟩ := exists_actual_angular_marked_family R hpQ (canonicalBandWidth s hs) s hsep
  obtain ⟨n, hclass, hlen⟩ := exists_native_marking_deck_lengths R hg hR hpQ
    (m ((k : ℝ) * (2 * s))) (F ((k : ℝ) * (2 * s))) (hm ((k : ℝ) * (2 * s))).2.1
  obtain ⟨E, hE, hElen⟩ := hlen r.toLoop r.not_nullHomotopic_of_actual_cover
    D.deck D.deck_mem D.covers
  obtain ⟨f, hf, hhom, hmark⟩ := originalCuff_angular_correction_smooth_marking R hg hR q hq hp
    A Q s hs hAΓ hcov hQA ((k : ℝ) * (2 * s)) (C ^ k) hCkcollar hCkoff (TeichmullerSpace.mk n)
    (m ((k : ℝ) * (2 * s))) hclass (hm ((k : ℝ) * (2 * s))).2.2.2
  have hDnoncentral : D.deck ≠ 1 ∧ D.deck ≠ -1 := by
    constructor <;> intro h
    all_goals
      have heq := D.equivariance 0
      rw [zero_add, h] at heq
      simp only [one_smul, LiZhongQC.s27g_neg_one_smul] at heq
      have ht := D.geodesic.1.injective heq
      exact (ne_of_gt D.period_pos) ht
  have hDhyp : LiZhongQC.IsHyperbolic D.deck :=
    LiZhongQC.s27f_hyp hpQ D.deck_mem hDnoncentral.1 hDnoncentral.2
  have htD : 4 < (Matrix.trace D.deck.val) ^ 2 := by
    have h : 2 < |Matrix.trace D.deck.val| := by
      simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hDhyp
    nlinarith [sq_abs (Matrix.trace D.deck.val)]
  have hD := realSLMobius_ne_one_of_trace_sq_gt_four D.deck htD
  have hEnoncentral : E ≠ 1 ∧ E ≠ -1 := by
    constructor <;> intro h
    all_goals
      have heq := hE (D.clock 0)
      rw [h] at heq
      simp only [one_smul, LiZhongQC.s27g_neg_one_smul] at heq
      have hclock := D.equivariance 0
      rw [zero_add] at hclock
      have ht := D.geodesic.1.injective
        ((hclock.trans ((F ((k : ℝ) * (2 * s))).injective heq)))
      exact (ne_of_gt D.period_pos) ht
  have hEhyp : LiZhongQC.IsHyperbolic E :=
    LiZhongQC.s27f_hyp (hm ((k : ℝ) * (2 * s))).2.1 ⟨D.deck, D.deck_mem, hE⟩
      hEnoncentral.1 hEnoncentral.2
  have htE : 4 < (Matrix.trace E.val) ^ 2 := by
    have h : 2 < |Matrix.trace E.val| := by
      simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hEhyp
    nlinarith [sq_abs (Matrix.trace E.val)]
  have hF := originalCuff_isAngularPlaneLift q hq hp A Q s hs hAΓ hcov hQA
    (m ((k : ℝ) * (2 * s))).X (m ((k : ℝ) * (2 * s))).marking (F ((k : ℝ) * (2 * s))) ((k : ℝ) * (2 * s))
    (hm ((k : ℝ) * (2 * s))).1 (hm ((k : ℝ) * (2 * s))).2.1
  have hbound := hLower (F ((k : ℝ) * (2 * s))) hF E hE hD htD htE
  have hDlen : LiZhongQC.translationLength D.deck = r.length.toReal := by
    rw [liZhong_translationLength_eq_native D.deck hDhyp]
    have hperiod := (equivariant_hGeodesic_axis_and_period D.deck hD htD
      D.geodesic r.length.toReal D.equivariance).2
    simpa only [abs_of_pos r.length_toReal_pos] using hperiod.symm
  rw [hDlen, ← hElen, ← hmark] at hbound
  rw [← originalCuff_full_length_eq_twice_log_parameter q hp A Q s hs hAΓ hcov hQA] at hbound
  dsimp only
  rcases hcompare with h | h
  · have hh := hhom.trans (homotopic_homeomorph_symm h).symm
    have hv := markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R hg hR r.toLoop
      (originalFNSelfMarkedSurface R f hf) M
      ⟨((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k).symm r.toLoop.1,
        r.toLoop.2.map ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k).symm.continuous⟩
      (LiZhongQC.s30b_fh_of_homotopic hh r.toLoop)
    rw [hv] at hbound
    exact hbound.trans (add_le_add le_rfl (le_max_right _ _))
  · have hh := hhom.trans h.symm
    have hv := markedGeodesicLength_mk_eq_freeLength_of_freelyHomotopic R hg hR r.toLoop
      (originalFNSelfMarkedSurface R f hf) M
      ⟨((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k) r.toLoop.1,
        r.toLoop.2.map ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ k).continuous⟩
      (LiZhongQC.s30b_fh_of_homotopic hh r.toLoop)
    rw [hv] at hbound
    exact hbound.trans (add_le_add le_rfl (le_max_left _ _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Any number of actual crossings transfers a genuine full-turn length
control to the two fixed original annular twist classes.
The comparison annulus is arbitrary: only its actual core trace is fixed.
Its parameter orientation is absorbed by the maximum of the two twist signs. -/
theorem OriginalClosedGeodesic.length_le_add_max_dehn_of_full_turn_control
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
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
    (hLower : ∀ (F : ℍ ≃ₜ ℍ),
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs (2 * s) F →
      ∀ (E : Deck), (∀ z : ℍ, F (D.deck • z) = E • F z) →
        realSLMobius D.deck ≠ 1 → 4 < (Matrix.trace D.deck.val) ^ 2 →
        4 < (Matrix.trace E.val) ^ 2 →
        2 * s ≤ LiZhongQC.translationLength D.deck + LiZhongQC.translationLength E)
    (B₀ : Circle × I → X) (he₀ : IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) :
    let C₀ := dehnAmbientHomeomorph B₀ he₀ ho₀
    q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C₀ r.toLoop.1, r.toLoop.2.map C₀.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C₀.symm r.toLoop.1, r.toLoop.2.map C₀.symm.continuous⟩).toReal := by
  have h := q.length_le_add_max_dehn_pow_of_full_turn_control R hg hR r hq hp A Q s hs hAΓ hcov hQA
    D 1 (by simpa only [Nat.cast_one, one_mul] using hLower) B₀ he₀ ho₀ a ha hcore
  let L : (X ≃ₜ X) → ℝ := fun C₀ => r.length.toReal + max
    (LiZhongQC.freeHomotopyLength M.halfPlaneCover
      ⟨C₀ r.toLoop.1, r.toLoop.2.map C₀.continuous⟩).toReal
    (LiZhongQC.freeHomotopyLength M.halfPlaneCover
      ⟨C₀.symm r.toLoop.1, r.toLoop.2.map C₀.symm.continuous⟩).toReal
  change ((1 : ℕ) : ℝ) * q.length.toReal ≤ L ((dehnAmbientHomeomorph B₀ he₀ ho₀) ^ 1) at h
  change q.length.toReal ≤ L (dehnAmbientHomeomorph B₀ he₀ ho₀)
  rwa [pow_one, Nat.cast_one, one_mul] at h

set_option backward.isDefEq.respectTransparency false in
/-- The original one-crossing API is the full-turn transfer applied to the
proved actual one-crossing angular length lower bound. -/
theorem OriginalClosedGeodesic.length_le_add_max_dehn_of_single_crossing_period
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (D : NativeOnCutCrossingPeriodData (LiZhongQC.adjustProjection M.halfPlaneCover Q)
      (LiZhongQC.conjGroup Γ Q) (range q.curve) r.toLoop r.length.toReal 1)
    (B₀ : Circle × I → X) (he₀ : IsClosedEmbedding B₀)
    (ho₀ : IsOpen (B₀ '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hcore : range (fun z => B₀ (z, a)) = range q.curve) :
    let C₀ := dehnAmbientHomeomorph B₀ he₀ ho₀
    q.length.toReal ≤ r.length.toReal + max
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C₀ r.toLoop.1, r.toLoop.2.map C₀.continuous⟩).toReal
      (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C₀.symm r.toLoop.1, r.toLoop.2.map C₀.symm.continuous⟩).toReal := by
  apply q.length_le_add_max_dehn_of_full_turn_control R hg hR r hq hp A Q s hs hAΓ hcov hQA
    D _ B₀ he₀ ho₀ a ha hcore
  intro F hF E hequiv hD htD htE
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  have hK := originalCuff_projected_slopeBand_isCompact q hq hp A Q s hs hAΓ hcov hQA
  have h := D.actual_single_crossing_length_lower hpQ s hs
    (originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA)
    (hK.isClosed.isOpen_compl.preimage hpQ.1.continuous)
    (originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA)
    (2 * s) F hF E hequiv hD htD htE
  simpa only [abs_of_pos (by positivity : 0 < 2 * s)] using h

end LowDimensionalTopology.Geometry.Surfaces
