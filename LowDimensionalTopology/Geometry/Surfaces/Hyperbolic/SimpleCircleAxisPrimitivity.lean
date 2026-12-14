module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAnnulusPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisSimplicity
public import LowDimensionalTopology.Geometry.Fuchsian.CanonicalRegion.PrimitiveCanonicalTransport

/-!
# The original covering element of an embedded circle is primitive

The given full traversal and its covering matrix are conjugated together to
the explicit annulus coordinate. The resulting primitivity assertion is
transported back to the same matrix in the same original whole group.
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

private theorem primitiveCircle_projective_conjugate_group
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (LiZhongQC.conjGroup Γ Q).map realSLMobius =
      Actions.subgroupConjugate (realSLMobius Q) (Γ.map realSLMobius) := by
  change (Γ.map (MulAut.conj Q).toMonoidHom).map realSLMobius =
    (Γ.map realSLMobius).map (MulAut.conj (realSLMobius Q)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro A
  change realSLMobius (Q * A * Q⁻¹) = realSLMobius Q * realSLMobius A * (realSLMobius Q)⁻¹
  simp only [map_mul, map_inv]

/-- The matrix covering an embedded circle's original full traversal is
primitive in its original projective deck group. Its free class and period
are preserved throughout the annulus calculation. -/
theorem isPrimitive_of_covers_embeddedCircle
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers p A (circleRepresentativeLoop c)) :
    IsPrimitive (Γ.map realSLMobius) (realSLMobius A) := by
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
  have hprimitive := P.dilation_isPrimitive_of_circleLift (2 * s) (by positivity) hfH
    pQ hdeck c hc δ hδ hδproj hδend
  have hprimitiveB : IsPrimitive ((LiZhongQC.conjGroup Γ Q).map realSLMobius)
      (realSLMobius (Q * A * Q⁻¹)) := by
    change IsPrimitive H (realSLMobius B)
    rw [hBdil]
    exact hprimitive
  rw [primitiveCircle_projective_conjugate_group, map_mul, map_mul, map_inv] at hprimitiveB
  exact (isPrimitive_conjugation_iff (Γ.map realSLMobius) (realSLMobius A) (realSLMobius Q)).mp
    hprimitiveB

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Teichmuller

/-- The original essential embedded circle supplies a primitive hyperbolic
covering element with a simple entire axis. The same element still covers
the entire original oriented traversal. -/
theorem exists_hyperbolic_simple_primitive_cover_of_essentialCircle
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p) (c : EssentialSimpleCircle X) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      A ∈ Γ ∧ LiZhongQC.Covers p A (circleRepresentativeLoop c.val) ∧
      LiZhongQC.IsHyperbolic A ∧ realSLMobius A ≠ 1 ∧
      4 < (Matrix.trace A.val) ^ 2 ∧
      Fuchsian.IsSimple (Γ.map realSLMobius) (realSLMobius A) ∧
      Fuchsian.IsPrimitive (Γ.map realSLMobius) (realSLMobius A) := by
  obtain ⟨A, hAΓ, hcov, hAH, hA, ht, hs⟩ :=
    exists_hyperbolic_simple_cover_of_essentialCircle hp c
  exact ⟨A, hAΓ, hcov, hAH, hA, ht, hs,
    Fuchsian.isPrimitive_of_covers_embeddedCircle hp c.val c.property.1 A hAΓ hA ht hcov⟩

end LowDimensionalTopology.Geometry.Surfaces
