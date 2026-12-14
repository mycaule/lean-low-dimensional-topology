module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCirclePeriodicConnector
public import LowDimensionalTopology.Geometry.Fuchsian.Action.SourceHalfPlaneGroup
public import LowDimensionalTopology.Geometry.Fuchsian.Axis.SimpleHyperbolicAxisSeparation
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-!
# Simplicity of the hyperbolic axis of an embedded circle

The original covering supplies the full lifted traversal and its free deck
action. A proved positive dilation normalization transports those data to
the periodic-connector theorem, and the whole-group conjugation returns its
axis-simplicity conclusion to the original covering matrix. No primitive
root or simple geodesic representative is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane Pointwise

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Surfaces
  LowDimensionalTopology.Geometry.Teichmuller
  LowDimensionalTopology.Geometry.DiscreteGroups.Action

private theorem circleCover_projective_conjugate_group
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (LiZhongQC.conjGroup Γ Q).map realSLMobius =
      Actions.subgroupConjugate (realSLMobius Q) (Γ.map realSLMobius) := by
  ext g
  constructor
  · intro hg
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨B, hB, rfl⟩ := LiZhongQC.s30l_mem_conjGroup.mp hA
    apply (Actions.mem_subgroupConjugate_iff _ _ _).mpr
    refine ⟨realSLMobius B, Subgroup.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
    simp only [map_mul, map_inv]
  · intro hg
    obtain ⟨f, hf, rfl⟩ := (Actions.mem_subgroupConjugate_iff _ _ _).mp hg
    obtain ⟨B, hB, rfl⟩ := Subgroup.mem_map.mp hf
    exact Subgroup.mem_map.mpr
      ⟨Q * B * Q⁻¹, LiZhongQC.s30l_mem_conjGroup.mpr ⟨B, hB, rfl⟩,
        by simp only [map_mul, map_inv]⟩

/-- A hyperbolic element covering the original full traversal of an actual
embedded circle has a simple axis in the original entire projective group. -/
theorem isSimple_of_covers_embeddedCircle
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers p A (circleRepresentativeLoop c)) :
    IsSimple (Γ.map realSLMobius) (realSLMobius A) := by
  have hAH : MobiusHyperbolic (realSLMobius A) :=
    (realSLMobius_hyperbolic_iff A hA).mpr ht
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A hAH
  let ΓQ := LiZhongQC.conjGroup Γ Q
  let pQ := LiZhongQC.adjustProjection p Q
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ :=
    LiZhongQC.adjustProjection_isUniformization hp Q
  let H := ΓQ.map realSLMobius
  let P : HalfPlaneFuchsianGroup H := sourceHalfPlaneFuchsianGroup
    (LiZhongQC.utm_x2_isFuchsian hpQ)
  let : MulAction H ℍ := P.nativeAction
  let B := Q * A * Q⁻¹
  have hBΓ : B ∈ ΓQ := LiZhongQC.s30l_mem_conjGroup.mpr ⟨A, hAΓ, rfl⟩
  have hBdil : realSLMobius B = stableAxisDilation (2 * s) :=
    hQA.trans ((realSLMobius_logDilation s).trans
      (realSLMobius_verticalDilation (Real.exp (2 * s)) (Real.exp_pos _)))
  have hfH : stableAxisDilation (2 * s) ∈ H :=
    hBdil ▸ Subgroup.mem_map.mpr ⟨B, hBΓ, rfl⟩
  let f : H := ⟨stableAxisDilation (2 * s), hfH⟩
  have hdeck (g : H) (z : ℍ) : pQ (g • z) = pQ z := by
    obtain ⟨D, hD, hDg⟩ := Subgroup.mem_map.mp g.property
    rw [P.nativeAction_realSL g D hDg]
    exact LiZhongQC.s30a_p_smul hpQ hD z
  have hfree (g : H) (z : ℍ) (hfix : g • z = z) : g = 1 := by
    obtain ⟨D, hD, hDg⟩ := Subgroup.mem_map.mp g.property
    have hfixD : D • z = z := (P.nativeAction_realSL g D hDg z).symm.trans hfix
    have hDid : realSLMobius D = 1 := by
      rcases LiZhongQC.s27g_actsFreely hpQ D hD z hfixD with he | he
      · rw [he, map_one]
      · rw [he, realSLMobius_neg, map_one]
    apply Subtype.ext
    exact hDg.symm.trans hDid
  obtain ⟨γ, hγ, hproj, hend⟩ := hcov
  let δ : ℝ → ℍ := fun t => Q • γ t
  have hδ : ContinuousOn δ (Icc 0 1) :=
    (continuous_const_smul Q).comp_continuousOn hγ
  have hδproj (t : ℝ) (htI : t ∈ Icc (0 : ℝ) 1) :
      pQ (δ t) = c (Circle.exp (2 * Real.pi * t)) := by
    change p (Q⁻¹ • (Q • γ t)) = c (Circle.exp (2 * Real.pi * t))
    rw [inv_smul_smul, hproj t htI, Path.extend_apply _ htI]
    exact (congrFun (Path.map_coe Circle.expLoop c.continuous) ⟨t, htI⟩).trans
      (congrArg c (Circle.expLoop_apply ⟨t, htI⟩))
  have hδend : δ 1 = f • δ 0 := by
    rw [P.nativeAction_realSL f B hBdil]
    change Q • γ 1 = (Q * A * Q⁻¹) • (Q • γ 0)
    rw [hend, mul_smul, mul_smul, inv_smul_smul]
  have hsimple := P.dilation_isSimple_of_circleLift (2 * s) (by positivity) hfH
    pQ hdeck hfree c hc δ hδ hδproj hδend
  have hsimpleB : IsSimple ((LiZhongQC.conjGroup Γ Q).map realSLMobius)
      (realSLMobius (Q * A * Q⁻¹)) := by
    change IsSimple H (realSLMobius B)
    rw [hBdil]
    exact hsimple
  rw [circleCover_projective_conjugate_group, map_mul, map_mul, map_inv] at hsimpleB
  exact (isSimple_conjugation (Γ.map realSLMobius) (realSLMobius A) (realSLMobius Q)).mp
    hsimpleB

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Teichmuller

/-- The original essential embedded circle supplies a hyperbolic covering
element with a simple entire axis. Its complete original traversal is kept;
generation of the full axis stabilizer remains a separate assertion. -/
theorem exists_hyperbolic_simple_cover_of_essentialCircle
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p) (c : EssentialSimpleCircle X) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      A ∈ Γ ∧ LiZhongQC.Covers p A (circleRepresentativeLoop c.val) ∧
      LiZhongQC.IsHyperbolic A ∧ realSLMobius A ≠ 1 ∧
      4 < (Matrix.trace A.val) ^ 2 ∧ Fuchsian.IsSimple (Γ.map realSLMobius) (realSLMobius A) := by
  obtain ⟨A, hAΓ, hcov, hAH, hA, ht⟩ := exists_hyperbolic_cover_of_not_null hp
    (circleRepresentativeLoop c.val) (essentialSimpleCircle_loop_not_null c)
  exact ⟨A, hAΓ, hcov, hAH, hA, ht,
    Fuchsian.isSimple_of_covers_embeddedCircle hp c.val c.property.1 A hAΓ hA ht hcov⟩

end LowDimensionalTopology.Geometry.Surfaces
