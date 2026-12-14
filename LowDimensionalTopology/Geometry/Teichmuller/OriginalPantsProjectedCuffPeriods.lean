module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsFixedCopyPhase
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDiscPeriodPrimitivity
/-! The same intrinsic cuff traverses its projected original cuff once.
The record's actual cuffMap proves injectivity of the entire projected period
circle. A genuine same-atlas SL comparison identifies the actual projection
covering square. The same full period then covers that embedded global circle,
so the existing simple/primitive axis theorems apply in the ORIGINAL entire
disc group, not merely in the intrinsic subgroup. A single actual SL matrix
works for all three cuffs. No global primitivity or multiplicity certificate
is supplied; these are needed for the later intrinsic-copy interpretation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- Retain the same-atlas comparison to the literal exact-stabilizer model,
as well as its true projection square. Both use the same actual SL matrix. -/
theorem OriginalFNIntrinsicPants.exists_canonical_projection_realSL
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (A • u) =
        D.model.halfPlaneCover u) ∧
      (∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (A • u)) := by
  let B : HyperbolicSurfaceModel D.riemannSurface := pantsNielsenExtensionModel M C D.seed
  obtain ⟨ΓN, _hΓN, hpN⟩ := D.model.exists_halfPlaneCover_uniformization
  obtain ⟨ΓB, _hΓB, hpB⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA⟩ := D.riemannSurface.exists_covering_realSL hpN hpB
  refine ⟨A, hA, ?_⟩
  intro u
  rw [← hA u]
  exact D.projection_eq (discFiniteHomeomorph.symm (halfPlaneToDisc (A • u)))

theorem OriginalFNIntrinsicPants.exists_projection_realSL
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ u : ℍ,
      D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (A • u) := by
  obtain ⟨A, _hcanonical, hA⟩ := D.exists_canonical_projection_realSL
  exact ⟨A, hA⟩

theorem OriginalFNIntrinsicPants.projection_periodic_cuff_injective
    (D : OriginalFNIntrinsicPants M C globalCuff) (i : Fin 3) :
    Function.Injective (fun t : AddCircle (1 : ℝ) => D.projection ((D.cuff i).periodic.lift t)) := by
  have hrange (t : AddCircle (1 : ℝ)) : (D.cuff i).periodic.lift t ∈ range (D.cuff i).curve := by
    induction t using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, rfl⟩
  intro s t hst
  have hMap : D.cuffMap i ⟨(D.cuff i).periodic.lift s, hrange s⟩ =
      D.cuffMap i ⟨(D.cuff i).periodic.lift t, hrange t⟩ := by
    apply Subtype.ext
    rw [D.cuffMap_val, D.cuffMap_val]
    exact hst
  exact D.simple i (congrArg Subtype.val ((D.cuffMap i).injective hMap))


theorem OriginalFNIntrinsicPants.projected_cuff_period_simple_primitive
    (D : OriginalFNIntrinsicPants M C globalCuff) (i : Fin 3)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u))
    (H : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hH : realSLMobius H ≠ 1) (ht : 4 < (Matrix.trace H.val) ^ 2)
    (hdeck : ∀ u, D.model.halfPlaneCover (H • u) = D.model.halfPlaneCover u)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover H (D.cuff i).toLoop) :
    Fuchsian.IsSimple M.group
        (cayleyMobius * realSLMobius (S * H * S⁻¹) * cayleyMobius⁻¹) ∧
      Fuchsian.IsPrimitive M.group
        (cayleyMobius * realSLMobius (S * H * S⁻¹) * cayleyMobius⁻¹) := by
  let q := D.cuff i
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → D.Extension) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun w => D.projection (q.periodic.lift (e.symm w)),
      D.projection.continuous.comp (hcont.comp e.symm.continuous)⟩
  have hcinj : Function.Injective c := (D.projection_periodic_cuff_injective i).comp e.symm.injective
  have hexp (t : I) : e ((t : ℝ) : AddCircle (1 : ℝ)) = Circle.expLoop t := by
    dsimp only [e]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.expLoop_apply]
    simp only [div_one]
  have hpoint (t : I) : (circleRepresentativeLoop c).2 t = D.projection (q.curve (t : ℝ)) := by
    change D.projection (q.periodic.lift (e.symm (Circle.expLoop t))) = D.projection (q.curve (t : ℝ))
    rw [← hexp t, e.symm_apply_apply]
    exact congrArg D.projection (q.periodic.lift_coe (t : ℝ))
  let B := S * H * S⁻¹
  have hBtr : Matrix.trace B.val = Matrix.trace H.val := by
    change Matrix.trace (S.val * H.val * S⁻¹.val) = _
    rw [Matrix.trace_mul_cycle]
    change Matrix.trace (S⁻¹ * S * H).val = _
    rw [inv_mul_cancel, one_mul]
  have hB : realSLMobius B ≠ 1 := by
    intro hzero
    apply hH
    have h := congrArg (fun f => (realSLMobius S)⁻¹ * f * realSLMobius S) hzero
    simpa [B, map_mul, map_inv, mul_assoc] using h
  have hBt : 4 < (Matrix.trace B.val)^2 := by rw [hBtr]; exact ht
  have hBdeck (u : ℍ) : M.halfPlaneCover (B • u) = M.halfPlaneCover u := by
    change M.halfPlaneCover ((S * H * S⁻¹) • u) = _
    rw [mul_smul, mul_smul, ← hS, hdeck, hS, smul_inv_smul]
  have hBcov : LiZhongQC.Covers M.halfPlaneCover B (circleRepresentativeLoop c) := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcov
    refine ⟨fun t => S • γ t, (hSLIsometry S).continuous.comp_continuousOn hγ, ?_, ?_⟩
    · intro t htI
      rw [← hS, hproj t htI, Path.extend_apply _ htI, Path.extend_apply _ htI]
      exact (hpoint ⟨t, htI⟩).symm
    · change S • γ 1 = (S * H * S⁻¹) • (S • γ 0)
      rw [hend]
      simp only [mul_smul, inv_smul_smul]
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannSurface.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hprim := Fuchsian.isPrimitive_of_covers_embeddedCircle hp c hcinj B
    ((hΓ B).mpr hBdeck) hB hBt hBcov
  have hconj := (Fuchsian.isPrimitive_conjugation_iff (Γ.map realSLMobius)
    (realSLMobius B) cayleyMobius).mpr hprim
  have hsimp := Fuchsian.isSimple_of_covers_embeddedCircle hp c hcinj B
    ((hΓ B).mpr hBdeck) hB hBt hBcov
  have hsimpConj := (Hyperbolic.isSimple_conjugation (Γ.map realSLMobius)
    (realSLMobius B) cayleyMobius).mpr hsimp
  rw [M.cayley_conjugate_uniformization_group Γ hΓ] at hconj hsimpConj
  exact ⟨hsimpConj, hconj⟩


theorem OriginalFNIntrinsicPants.exists_projected_primitive_cuff_periods
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u)) ∧
      ∀ i : Fin 3, ∃ (H : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (hH : realSLMobius H ≠ 1) (ht : 4 < (Matrix.trace H.val)^2),
        (∀ u, D.model.halfPlaneCover (H • u) = D.model.halfPlaneCover u) ∧
        LiZhongQC.Covers D.model.halfPlaneCover H (D.cuff i).toLoop ∧
        range (D.cuff i).curve = D.model.halfPlaneCover '' (hHyperbolicAxis H hH ht).carrier ∧
        Fuchsian.IsSimple M.group
            (cayleyMobius * realSLMobius (S * H * S⁻¹) * cayleyMobius⁻¹) ∧
          Fuchsian.IsPrimitive M.group
            (cayleyMobius * realSLMobius (S * H * S⁻¹) * cayleyMobius⁻¹) := by
  obtain ⟨S, hS⟩ := D.exists_projection_realSL
  refine ⟨S, hS, ?_⟩
  intro i
  obtain ⟨Γ, hΓ, hp⟩ := D.model.exists_halfPlaneCover_uniformization
  obtain ⟨H, hH, ht, hHΓ, hcov, _f, _hf, _hperiod, _hfull⟩ :=
    (D.cuff i).exists_actual_hyperbolic_axis_lift hp
  have hdeck := (hΓ H).mp hHΓ
  exact ⟨H, hH, ht, hdeck, hcov,
    (D.cuff i).trace_eq_axis_image_of_covers hp H hHΓ hH ht hcov,
    D.projected_cuff_period_simple_primitive i S hS H hH ht hdeck hcov⟩

end LowDimensionalTopology.Geometry.Teichmuller
