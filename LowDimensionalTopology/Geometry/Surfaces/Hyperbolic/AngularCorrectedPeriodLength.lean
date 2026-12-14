module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistDeckLength
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPlaneLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeOnCutCrossingPeriodData

/-! A genuine global elementary correction identifies the actual deformed
period length with the inverse-corrected class on the unchanged source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- This is the length of the same full actual covering word, read through
the genuinely analytic corrected marking at an arbitrary angular time. -/
theorem originalCuff_corrected_period_length
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (S : LiZhongQC.ClosedRS.{0}) (m : X ≃ₜ S.carrier) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z : ℍ, (F z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum
      (canonicalBandWidth s hs) (Γ.map (MulAut.conj Q).toMonoidHom) s t) z)
    (hU : LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup
      (Γ.map (MulAut.conj Q).toMonoidHom) F)
      (LiZhongQC.s27u_proj (LiZhongQC.adjustProjection M.halfPlaneCover Q) m F))
    (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q (elementaryMap (canonicalBandWidth s hs) (-t) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s → C x = x)
    (b : LiZhongQC.Loop X) (D E : Deck) (hDΓ : D ∈ LiZhongQC.conjGroup Γ Q)
    (hDb : LiZhongQC.Covers (LiZhongQC.adjustProjection M.halfPlaneCover Q) D b)
    (hequiv : ∀ z : ℍ, F (D • z) = E • F z) (htE : 4 < (Matrix.trace E.val) ^ 2) :
    LiZhongQC.translationLength E = (LiZhongQC.freeHomotopyLength M.halfPlaneCover
      ⟨C.symm b.1, b.2.map C.symm.continuous⟩).toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let p' := LiZhongQC.s27u_proj p m F
  let β : LiZhongQC.Loop S.carrier := ⟨m b.1, b.2.map m.continuous⟩
  have hlift (z : ℍ) : p' (F z) = m (p z) := by simp [p', LiZhongQC.s27u_proj]
  have hcovE : LiZhongQC.Covers p' E β := by
    obtain ⟨u, hu, hproj, hend⟩ := hDb
    refine ⟨F ∘ u, F.continuous.comp_continuousOn hu, ?_, ?_⟩
    · intro v hv
      change p' (F (u v)) = _
      rw [hlift]
      change m (LiZhongQC.adjustProjection M.halfPlaneCover Q (u v)) = _
      rw [hproj v hv]
      rfl
    · simp only [Function.comp_apply, hend, hequiv]
  have hEΓ : E ∈ LiZhongQC.s27u_conjGroup (LiZhongQC.conjGroup Γ Q) F := ⟨D, hDΓ, hequiv⟩
  have hEhyp : LiZhongQC.IsHyperbolic E := by
    change 2 < |LiZhongQC.slTrace E|
    rw [LiZhongQC.slTrace, ← Matrix.trace_fin_two]
    nlinarith [sq_abs (Matrix.trace E.val), abs_nonneg (Matrix.trace E.val)]
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization S.toNative.toRiemannSurface
    (NormalizedCoefficientTransport.source_uniformization_toNative S hU)
  have hlen : LiZhongQC.freeHomotopyLength N.halfPlaneCover β =
      ENNReal.ofReal (LiZhongQC.translationLength E) := by
    rw [hN]
    exact LiZhongQC.s30a_len_hyp hU hEΓ hEhyp hcovE
  let e := C.trans m
  have ha := originalCuff_angular_correction_analytic q hq hp A Q s hs hAΓ hcov hQA
    t S m F hF hU C hcollar hoff
  let b₀ : LiZhongQC.Loop X := ⟨C.symm b.1, b.2.map C.symm.continuous⟩
  have hβ : LiZhongQC.FreelyHomotopic
      ⟨e b₀.1, b₀.2.map e.continuous⟩ β := by
    apply LiZhongQC.s30b_fh_of_eq
    intro u
    exact congrArg m (C.apply_symm_apply (b.2 u))
  have h := Teichmuller.freeLength_eq_of_analyticHomeomorph
    R.toRiemannSurface S.toNative.toRiemannSurface M N e ha b₀
  have hvalue : LiZhongQC.freeHomotopyLength M.halfPlaneCover b₀ =
      ENNReal.ofReal (LiZhongQC.translationLength E) :=
    h.symm.trans ((LiZhongQC.s30b_fhl_congr N.halfPlaneCover hβ).trans hlen)
  rw [hvalue, ENNReal.toReal_ofReal (LiZhongQC.s30a_tl_pos hEhyp).le]

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed actual correction produces an actual angular lift and
deformed deck, together with its original inverse-corrected length. -/
theorem exists_actual_angular_corrected_period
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
      (LiZhongQC.conjGroup Γ Q) (range q.curve) b T n)
    (t : ℝ) (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q (elementaryMap (canonicalBandWidth s hs) (-t) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s → C x = x) :
    ∃ (F : ℍ ≃ₜ ℍ) (E : Deck),
      IsAngularPlaneLift (LiZhongQC.adjustProjection M.halfPlaneCover Q) s hs t F ∧
      (∀ z : ℍ, F (D.deck • z) = E • F z) ∧ 4 < (Matrix.trace E.val) ^ 2 ∧
      LiZhongQC.translationLength E = (LiZhongQC.freeHomotopyLength M.halfPlaneCover
        ⟨C.symm b.1, b.2.map C.symm.continuous⟩).toReal := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let G := LiZhongQC.conjGroup Γ Q
  have hpQ : LiZhongQC.IsUniformization G p := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable G := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨m, F, hm⟩ := exists_actual_angular_marked_family R hpQ (canonicalBandWidth s hs) s hsep
  have hlift : LiZhongQC.IsLift p (LiZhongQC.s27u_proj p (m t).marking (F t)) (m t).marking (F t) := by
    intro z
    simp [LiZhongQC.s27u_proj]
  obtain ⟨E, hEΓ, hE⟩ := LiZhongQC.h23l_deck hpQ (hm t).2.1 hlift D.deck_mem
  have hEnoncentral : E ≠ 1 ∧ E ≠ -1 := by
    constructor <;> intro h
    all_goals
      have heq := hE (D.clock 0)
      rw [h] at heq
      simp only [one_smul, LiZhongQC.s27g_neg_one_smul] at heq
      have hclock := D.equivariance 0
      rw [zero_add] at hclock
      have ht := D.geodesic.1.injective (hclock.trans ((F t).injective heq))
      exact (ne_of_gt D.period_pos) ht
  have hEhyp := LiZhongQC.s27f_hyp (hm t).2.1 hEΓ hEnoncentral.1 hEnoncentral.2
  have htE : 4 < (Matrix.trace E.val) ^ 2 := by
    rw [Matrix.trace_fin_two]
    nlinarith [sq_abs (E 0 0 + E 1 1)]
  refine ⟨F t, E, originalCuff_isAngularPlaneLift q hq hp A Q s hs hAΓ hcov hQA
    (m t).X (m t).marking (F t) t (hm t).1 (hm t).2.1, hE, htE, ?_⟩
  exact originalCuff_corrected_period_length R q hq hp A Q s hs hAΓ hcov hQA t
    (m t).X (m t).marking (F t) (hm t).1 (hm t).2.1 C hcollar hoff
    b D.deck E D.deck_mem D.covers hE htE

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
