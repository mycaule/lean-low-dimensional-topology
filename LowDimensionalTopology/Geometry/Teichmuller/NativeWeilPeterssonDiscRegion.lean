module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFundamentalDomain
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscGroup
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyPairing
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.HalfPlaneMeasure
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S23_QCOnSurfaces

/-! # The same genuine fundamental region in the source disc model -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare

open Hyperbolic Mobius WeilPetersson GammaMeasurableBeltrami WeightedQuadraticBergman

variable {Γ : Subgroup Deck}
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius))

private theorem native_action_coordinate (g : Γ.map realSLMobius) (z : ℍ) :
    letI := P.nativeAction
    ProjectivePoincare.action Γ g z = ((g • z : ℍ) : ℂ) := by
  let := P.nativeAction
  obtain ⟨A, hA, hAg⟩ := Subgroup.mem_map.mp g.property
  let a : Γ := ⟨A, hA⟩
  have ha : ProjectivePoincare.imageHom Γ a = g := Subtype.ext hAg
  rw [← ha, ProjectivePoincare.action_image Γ a z.im_pos,
    P.nativeAction_realSL (ProjectivePoincare.imageHom Γ a) A rfl z]
  exact LiZhongQC.h36p_m_coe A z

private theorem action_mem_cayleyRegion (F : Set ℍ) (g : Γ.map realSLMobius)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    letI := P.nativeAction
    action Γ (cayleyGroupEquiv Γ g) w ∈ cayleyRegion F ↔
      g • (⟨inverseCayleyFormula w, inverseCayley_mapsTo hw⟩ : ℍ) ∈ F := by
  let := P.nativeAction
  let x : ℍ := ⟨inverseCayleyFormula w, inverseCayley_mapsTo hw⟩
  have hx : ProjectivePoincare.action Γ g (inverseCayleyFormula w) = ((g • x : ℍ) : ℂ) :=
    native_action_coordinate P g x
  rw [action_equiv Γ g hw, hx]
  have hi : Function.Injective (fun z : ℍ => cayleyFormula z) :=
    (disc_isOpenEmbedding_coe.comp cayleyHomeomorph.isOpenEmbedding).injective
  constructor
  · rintro ⟨y, hy, he⟩
    exact (hi he) ▸ hy
  · intro hy
    exact ⟨g • x, hy, rfl⟩

/-- The exact Cayley image of the original genuine region satisfies all fields
of the unchanged source predicate for the full lifted matrix group. -/
theorem cayleyRegion_sourceFundDomain (F : Set ℍ)
    (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    TakhtajanTeo.IsFundDomainOn (liftedDiscGroup Γ) LiZhongQC.unitDisc (cayleyRegion F) := by
  let := P.nativeAction
  refine ⟨cayleyRegion_measurable F hF.1.measurableSet, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact mem_ball_zero_iff.mpr (cayley_mem_disc z)
  · have hFD := Fuchsian.IsHalfPlaneFundamentalRegion.measureFundamentalDomain P hF
    have hcover : ∀ᵐ z ∂(volume.restrict LiZhongQC.upperHalf),
        ∀ hz : 0 < z.im, ∃ g : Γ.map realSLMobius, g • (⟨z, hz⟩ : ℍ) ∈ F := by
      apply ae_plane_iff.mpr
      filter_upwards [hFD.ae_covers] with z hz
      intro hz'
      obtain ⟨g, hg⟩ := hz
      refine ⟨g, ?_⟩
      have he : (⟨(z : ℂ), hz'⟩ : ℍ) = z := UpperHalfPlane.coe_injective rfl
      simpa only [he] using hg
    have hI : LiZhongQC.IsKQC LiZhongQC.cayleyInv LiZhongQC.unitDisc 1 :=
      LiZhongQC.isKQC_one_of_conformal isOpen_ball
        LiZhongQC.s35a_x_isConformalOnto_cayleyInv
    filter_upwards [LiZhongQC.s23_c2_ae_pullback hI
      LiZhongQC.s35a_x_isConformalOnto_cayleyInv.2.2.subset hcover,
      ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
    have hInv : LiZhongQC.cayleyInv w = inverseCayleyFormula w := by
      simp only [LiZhongQC.cayleyInv, inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
    rw [hInv] at hw
    obtain ⟨g, hg⟩ := hw (inverseCayley_mapsTo hwD)
    obtain ⟨A, hA⟩ := liftedDiscProjection_surjective Γ (cayleyGroupEquiv Γ g)
    refine ⟨A.val, A.property, ?_⟩
    rw [liftedDiscGroup_mob_eq_action Γ A w, hA]
    exact (action_mem_cayleyRegion P F g hwD).mpr hg
  · intro A hA B hB hAB
    let a : liftedDiscGroup Γ := ⟨A, hA⟩
    let b : liftedDiscGroup Γ := ⟨B, hB⟩
    let ga := (cayleyGroupEquiv Γ).symm (liftedDiscProjection Γ a)
    let gb := (cayleyGroupEquiv Γ).symm (liftedDiscProjection Γ b)
    have hne : ga ≠ gb := by
      intro he
      apply hAB
      funext z
      change TakhtajanTeo.mob a.val z = TakhtajanTeo.mob b.val z
      rw [liftedDiscGroup_mob_eq_action Γ a z, liftedDiscGroup_mob_eq_action Γ b z,
        (cayleyGroupEquiv Γ).symm.injective he]
    have hempty : TakhtajanTeo.mob A ⁻¹' cayleyRegion F ∩
        TakhtajanTeo.mob B ⁻¹' cayleyRegion F ∩ LiZhongQC.unitDisc = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨⟨hAw, hBw⟩, hwD⟩ := hw
      change TakhtajanTeo.mob a.val w ∈ cayleyRegion F at hAw
      change TakhtajanTeo.mob b.val w ∈ cayleyRegion F at hBw
      rw [liftedDiscGroup_mob_eq_action Γ a w] at hAw
      rw [liftedDiscGroup_mob_eq_action Γ b w] at hBw
      let x : ℍ := ⟨inverseCayleyFormula w, inverseCayley_mapsTo hwD⟩
      have hga : ga • x ∈ F := (action_mem_cayleyRegion P F ga hwD).mp (by
        simpa only [ga, MulEquiv.apply_symm_apply] using hAw)
      have hgb : gb • x ∈ F := (action_mem_cayleyRegion P F gb hwD).mp (by
        simpa only [gb, MulEquiv.apply_symm_apply] using hBw)
      have hne1 : ga * gb⁻¹ ≠ 1 := by
        intro he
        exact hne (mul_inv_eq_one.mp he)
      have hd := hF.2.1 (ga * gb⁻¹) hne1
      exact Set.disjoint_left.mp hd
        ⟨gb • x, hgb, by simp only [mul_smul, inv_smul_smul]⟩ hga
    rw [hempty, measure_empty]

end LowDimensionalTopology.Geometry.Teichmuller.DiskPoincare
