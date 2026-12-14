module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFuchsian
public import LowDimensionalTopology.Geometry.Teichmuller.DiskPoincareSeries
public import LowDimensionalTopology.Geometry.Teichmuller.SourceFuchsianRegions
public import LowDimensionalTopology.Geometry.DiscreteGroups.Matrix

/-! # The exact special-linear lift of the original projective Cayley group -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Metric
open scoped ComplexConjugate UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare

open Hyperbolic Mobius

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))

/-- The actual disc group lifted through the existing determinant-one covering.
Both ineffective signs are retained, without choosing a matrix section. -/
def liftedDiscGroup : Subgroup TakhtajanTeo.SL2C :=
  (discGroup Γ).comap mobiusSpecialLinearProjection

/-- The lifted group projects to exactly the already constructed disc group. -/
def liftedDiscProjection : liftedDiscGroup Γ →* discGroup Γ where
  toFun A := ⟨mobiusSpecialLinearProjection A.val, A.property⟩
  map_one' := Subtype.ext (map_one mobiusSpecialLinearProjection)
  map_mul' A B := Subtype.ext (map_mul mobiusSpecialLinearProjection A.val B.val)

theorem liftedDiscProjection_surjective : Function.Surjective (liftedDiscProjection Γ) := by
  intro g
  obtain ⟨A, hA⟩ := mobiusSpecialLinearProjection_surjective g.val
  refine ⟨⟨A, ?_⟩, Subtype.ext hA⟩
  change mobiusSpecialLinearProjection A ∈ discGroup Γ
  rw [hA]
  exact g.property

/-- The source matrix fibre has precisely the two ineffective scalar signs. -/
theorem liftedDiscProjection_eq_one_iff (A : liftedDiscGroup Γ) :
    liftedDiscProjection Γ A = 1 ↔
      (A.val : Auxiliary.Algebra.ComplexMatrix2) = 1 ∨
        (A.val : Auxiliary.Algebra.ComplexMatrix2) = -1 := by
  rw [Subtype.ext_iff]
  exact mobiusSpecialLinearProjection_eq_one_iff A.val

/-- The source's finite matrix action is the original projective action, even
at the shared zero convention for a pole. -/
theorem liftedDiscGroup_mob_eq_action (A : liftedDiscGroup Γ) (z : ℂ) :
    TakhtajanTeo.mob A.val z = action Γ (liftedDiscProjection Γ A) z := by
  have haction : (mobiusSpecialLinearProjection A.val : Equiv.Perm ExtendedComplex) =
      fractionalLinear (Matrix.SpecialLinearGroup.toGL A.val) := mobiusMatrixProjection_coe _
  change TakhtajanTeo.mob A.val z =
    ((mobiusSpecialLinearProjection A.val).val (z : ExtendedComplex)).elim 0 id
  rw [haction]
  by_cases hd : A.val 1 0 * z + A.val 1 1 = 0
  · simp [TakhtajanTeo.mob, fractionalLinear_coe, hd]
  · simp [TakhtajanTeo.mob, fractionalLinear_coe, hd]

private theorem extended_action_coordinate (g : discGroup Γ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    g.val.val (z : ExtendedComplex) = (action Γ g z : ExtendedComplex) := by
  obtain ⟨h, rfl⟩ := (cayleyGroupEquiv Γ).surjective g
  rw [extended_action_equiv Γ h hz, action_equiv Γ h hz]

/-- The entire actual projective group preserves the entire disc, in both directions. -/
theorem discGroup_preserves_extendedDisc (g : discGroup Γ) :
    g.val.val '' extendedUnitDisc = extendedUnitDisc := by
  have hmaps (h : discGroup Γ) : MapsTo h.val.val extendedUnitDisc extendedUnitDisc := by
    rintro _ ⟨z, hz, rfl⟩
    have hzD : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
    rw [extended_action_coordinate Γ h hzD]
    exact (coe_mem_extendedUnitDisc _).mpr (mem_ball_zero_iff.mp (action_mem Γ h hzD))
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hmaps g hz
  · intro z hz
    refine ⟨(g⁻¹).val.val z, hmaps g⁻¹ hz, ?_⟩
    change g.val.val (g.val.val.symm z) = z
    exact g.val.val.apply_symm_apply z

/-- Every actual lifted matrix has exactly the source SU(1,1) entry equations. -/
theorem liftedDiscGroup_isSU11 (A : TakhtajanTeo.SL2C) (hA : A ∈ liftedDiscGroup Γ) :
    TakhtajanTeo.IsSU11 A := by
  have hpres := discGroup_preserves_extendedDisc Γ
    (⟨mobiusSpecialLinearProjection A, hA⟩ : discGroup Γ)
  have haction : (mobiusSpecialLinearProjection A : Equiv.Perm ExtendedComplex) =
      fractionalLinear (Matrix.SpecialLinearGroup.toGL A) := mobiusMatrixProjection_coe _
  rw [haction] at hpres
  obtain ⟨hb, hd, _⟩ := specialLinear_disc_coefficients A hpres
  exact ⟨by simpa only [Complex.conj_conj] using (congrArg conj hb).symm, hd⟩

/-- Discreteness is transported by actual Cayley conjugation and lifted through
the proved two-sheeted covering, giving the unchanged source Fuchsian predicate. -/
theorem liftedDiscGroup_sourceFuchsian (hΓ : LiZhongQC.IsFuchsian Γ) :
    TakhtajanTeo.IsFuchsian (liftedDiscGroup Γ) := by
  let : DiscreteTopology (Γ.map realSLMobius) := (sourceHalfPlaneFuchsianGroup hΓ).discrete
  have hD : IsDiscreteMobiusSubgroup (discGroup Γ) :=
    DiscreteGroups.MatrixGroups.conjugateSubgroup_discrete cayleyMobius (Γ.map realSLMobius)
  exact ⟨liftedDiscGroup_isSU11 Γ, discreteMobius_preimage (discGroup Γ) hD⟩

end LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare
