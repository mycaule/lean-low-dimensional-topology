module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyDiscNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedProjectiveFuchsianChange
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscRegion
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscPeterssonPairing

/-! # The actual image of the source chosen disc fundamental domain

The original normalized coefficient map transports the same source domain to
the exact deformed group. The existing projective conjugacy compares all
actions; both signs remain in each full special-linear lift. The actual
homeomorphism gives measurability and quasiconformal null-set preservation
gives coverage and the source predicate's overlap condition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Metric
open scoped UpperHalfPlane Complex.UnitDisc OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami LiZhongQC Hyperbolic Mobius DiskPoincare

variable {Γ : Subgroup Deck}

private theorem nativeCayleyMap_formula (ν : Ball Γ) :
    nativeCayleyMap ν = cayleyFormula ∘ (normalizedMap ν ∘ inverseCayleyFormula) := by
  funext z
  simp only [nativeCayleyMap, Function.comp_def, cayley, cayleyFormula, cayleyInv,
    inverseCayleyFormula, div_eq_mul_inv, mul_assoc]

private def nativeCayleyDiscHomeomorph (ν : Ball Γ) : 𝔻 ≃ₜ 𝔻 :=
  (cayleyHomeomorph.symm.trans (normalizedUpperHomeomorph ν)).trans cayleyHomeomorph

private theorem nativeCayleyDiscHomeomorph_coe (ν : Ball Γ) (z : 𝔻) :
    (nativeCayleyDiscHomeomorph ν z : ℂ) = nativeCayleyMap ν z := by
  change cayleyFormula (normalizedMap ν (inverseCayleyFormula z)) = _
  rw [nativeCayleyMap_formula]
  rfl

private theorem nativeCayleyMap_mapsTo (ν : Ball Γ) :
    MapsTo (nativeCayleyMap ν) unitDisc unitDisc := by
  intro z hz
  rw [← nativeCayleyMap_image ν]
  exact mem_image_of_mem _ hz

/-- The image of the same measurable disc set is measurable under the
actual native map; the packaged homeomorphism has exactly its point values. -/
theorem nativeCayleyMap_measurableSet_image (ν : Ball Γ)
    {S : Set ℂ} (hS : MeasurableSet S) (hSD : S ⊆ unitDisc) :
    MeasurableSet (nativeCayleyMap ν '' S) := by
  have he : nativeCayleyMap ν '' S =
      ((↑) : 𝔻 → ℂ) '' (nativeCayleyDiscHomeomorph ν '' (((↑) : 𝔻 → ℂ) ⁻¹' S)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      let zD := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp (hSD hz))
      exact ⟨nativeCayleyDiscHomeomorph ν zD, ⟨zD, hz, rfl⟩,
        nativeCayleyDiscHomeomorph_coe ν zD⟩
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z : ℂ), hz, (nativeCayleyDiscHomeomorph_coe ν z).symm⟩
  rw [he]
  exact disc_measurableEmbedding_coe.measurableSet_image.mpr
    ((nativeCayleyDiscHomeomorph ν).measurableEmbedding.measurableSet_image.mpr
      (hS.preimage Complex.UnitDisc.continuous_coe.measurable))

private def nativeCayleyGroupEquiv (hΓ : IsFuchsian Γ) (ν : Ball Γ) :
    discGroup Γ ≃* discGroup (deformedGroup hΓ ν) :=
  ((cayleyGroupEquiv Γ).symm.trans (normalizedProjectiveFuchsianEquiv hΓ ν)).trans
    (cayleyGroupEquiv (deformedGroup hΓ ν))

private theorem normalized_projective_action (hΓ : IsFuchsian Γ) (ν : Ball Γ)
    (g : Γ.map realSLMobius) (z : ℍ) :
    ProjectivePoincare.action (deformedGroup hΓ ν) (normalizedProjectiveFuchsianEquiv hΓ ν g)
        (normalizedMap ν z) =
      normalizedMap ν (ProjectivePoincare.action Γ g z) := by
  have hs : ProjectivePoincare.action Γ g z =
      (projectiveConjugatedCoverAction Γ (Homeomorph.refl ℍ) g z : ℂ) := by
    unfold ProjectivePoincare.action
    rw [projectiveConjugatedCoverAction_id_sphere]
    rfl
  have ht := congrArg (fun w : ExtendedComplex => w.elim 0 id)
    (normalizedProjectiveFuchsianEquiv_conjugacy hΓ ν g z)
  change ProjectivePoincare.action (deformedGroup hΓ ν)
      (normalizedProjectiveFuchsianEquiv hΓ ν g) (normalizedMap ν z) =
    normalizedMap ν (projectiveConjugatedCoverAction Γ (Homeomorph.refl ℍ) g z : ℂ) at ht
  rwa [← hs] at ht

private theorem nativeCayleyMap_action (hΓ : IsFuchsian Γ) (ν : Ball Γ)
    (g : discGroup Γ) {z : ℂ} (hz : z ∈ unitDisc) :
    nativeCayleyMap ν (action Γ g z) =
      action (deformedGroup hΓ ν) (nativeCayleyGroupEquiv hΓ ν g) (nativeCayleyMap ν z) := by
  obtain ⟨g, rfl⟩ := (cayleyGroupEquiv Γ).surjective g
  have he : nativeCayleyGroupEquiv hΓ ν (cayleyGroupEquiv Γ g) =
      cayleyGroupEquiv (deformedGroup hΓ ν) (normalizedProjectiveFuchsianEquiv hΓ ν g) := by
    simp only [nativeCayleyGroupEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  have hzU : inverseCayleyFormula z ∈ upperHalf := WeightedQuadraticBergman.inverseCayley_mapsTo hz
  have hactU : 0 < (ProjectivePoincare.action Γ g (inverseCayleyFormula z)).im :=
    ProjectivePoincare.action_mem Γ g hzU
  have hNU : 0 < (normalizedMap ν (inverseCayleyFormula z)).im :=
    normalizedMap_mapsTo_upper ν hzU
  rw [he, action_equiv Γ g hz,
    action_equiv (deformedGroup hΓ ν) (normalizedProjectiveFuchsianEquiv hΓ ν g)
      (nativeCayleyMap_mapsTo ν hz)]
  simp only [nativeCayleyMap_formula, Function.comp_def]
  rw [WeightedQuadraticBergman.inverseCayley_cayley hactU,
    WeightedQuadraticBergman.inverseCayley_cayley hNU]
  exact congrArg cayleyFormula
    (normalized_projective_action hΓ ν g (UpperHalfPlane.mk _ hzU)).symm

private theorem liftedDiscProjection_eq_of_mob_eq {Δ : Subgroup Deck}
    (a b : liftedDiscGroup Δ) (h : TakhtajanTeo.mob a.val = TakhtajanTeo.mob b.val) :
    liftedDiscProjection Δ a = liftedDiscProjection Δ b := by
  apply Subtype.ext
  apply complexMobiusEquivFractionalLinear.injective
  change complexMobiusEquivFractionalLinear (mobiusSpecialLinearProjection a.val) =
    complexMobiusEquivFractionalLinear (mobiusSpecialLinearProjection b.val)
  rw [mobiusSpecialLinearProjection_equiv, mobiusSpecialLinearProjection_equiv]
  apply (specialLinear_same_projection_iff a.val b.val).mpr
  rcases TakhtajanTeo.fd_mob_eq h with he | he
  · exact Or.inl (congrArg Subtype.val he)
  · exact Or.inr (congrArg Subtype.val he)

/-- The exact source measurable-domain predicate is preserved under the
actual coefficient map, for the full original and deformed matrix lifts. -/
theorem nativeCayleyMap_sourceFundDomain_image (hΓ : IsFuchsian Γ) (ν : Ball Γ)
    {S : Set ℂ} (hS : TakhtajanTeo.IsFundDomainOn (liftedDiscGroup Γ) unitDisc S) :
    TakhtajanTeo.IsFundDomainOn (liftedDiscGroup (deformedGroup hΓ ν)) unitDisc
      (nativeCayleyMap ν '' S) := by
  classical
  let Δ := deformedGroup hΓ ν
  let e := nativeCayleyGroupEquiv hΓ ν
  obtain ⟨K, hK⟩ := nativeCayleyMap_quasiconformal ν
  have hinj : InjOn (nativeCayleyMap ν) unitDisc := hK.2.2.1.2.1
  have hforward (a : liftedDiscGroup Γ) : ∃ b : liftedDiscGroup Δ,
      liftedDiscProjection Δ b = e (liftedDiscProjection Γ a) ∧
      ∀ z ∈ unitDisc, nativeCayleyMap ν (TakhtajanTeo.mob a.val z) =
        TakhtajanTeo.mob b.val (nativeCayleyMap ν z) := by
    obtain ⟨b, hb⟩ := liftedDiscProjection_surjective Δ (e (liftedDiscProjection Γ a))
    refine ⟨b, hb, ?_⟩
    intro z hz
    rw [liftedDiscGroup_mob_eq_action Γ a, liftedDiscGroup_mob_eq_action Δ b, hb]
    exact nativeCayleyMap_action hΓ ν (liftedDiscProjection Γ a) hz
  have hback (b : liftedDiscGroup Δ) : ∃ a : liftedDiscGroup Γ,
      e (liftedDiscProjection Γ a) = liftedDiscProjection Δ b ∧
      ∀ z ∈ unitDisc, nativeCayleyMap ν (TakhtajanTeo.mob a.val z) =
        TakhtajanTeo.mob b.val (nativeCayleyMap ν z) := by
    obtain ⟨a, ha⟩ := liftedDiscProjection_surjective Γ (e.symm (liftedDiscProjection Δ b))
    have he : e (liftedDiscProjection Γ a) = liftedDiscProjection Δ b := by
      rw [ha, e.apply_symm_apply]
    refine ⟨a, he, ?_⟩
    intro z hz
    rw [liftedDiscGroup_mob_eq_action Γ a, liftedDiscGroup_mob_eq_action Δ b, ← he]
    exact nativeCayleyMap_action hΓ ν (liftedDiscProjection Γ a) hz
  refine ⟨nativeCayleyMap_measurableSet_image ν hS.1 hS.2.1, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact nativeCayleyMap_mapsTo ν (hS.2.1 hz)
  · have hcover : ∀ᵐ z ∂(volume.restrict unitDisc),
        ∃ b ∈ liftedDiscGroup Δ, TakhtajanTeo.mob b (nativeCayleyMap ν z) ∈
          nativeCayleyMap ν '' S := by
      filter_upwards [hS.2.2.1, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzD
      obtain ⟨a, ha, haz⟩ := hz
      obtain ⟨b, _, he⟩ := hforward ⟨a, ha⟩
      exact ⟨b.val, b.property, TakhtajanTeo.mob a z, haz, he z hzD⟩
    have hpush := abT_ae_image hK
      (p := fun z => ∃ b ∈ liftedDiscGroup Δ, TakhtajanTeo.mob b z ∈ nativeCayleyMap ν '' S)
      hcover
    rwa [nativeCayleyMap_image ν] at hpush
  · intro a ha b hb hab
    let a' : liftedDiscGroup Δ := ⟨a, ha⟩
    let b' : liftedDiscGroup Δ := ⟨b, hb⟩
    obtain ⟨c, hce, hc⟩ := hback a'
    obtain ⟨d, hde, hd⟩ := hback b'
    have hcd : TakhtajanTeo.mob c.val ≠ TakhtajanTeo.mob d.val := by
      intro he
      have hp := liftedDiscProjection_eq_of_mob_eq c d he
      have habp : liftedDiscProjection Δ a' = liftedDiscProjection Δ b' :=
        hce.symm.trans ((congrArg e hp).trans hde)
      apply hab
      funext z
      change TakhtajanTeo.mob a'.val z = TakhtajanTeo.mob b'.val z
      rw [liftedDiscGroup_mob_eq_action Δ a', liftedDiscGroup_mob_eq_action Δ b', habp]
    have hold := hS.2.2.2 c.val c.property d.val d.property hcd
    have hnull := thm9_6_cor1_null hK
      (show TakhtajanTeo.mob c.val ⁻¹' S ∩ TakhtajanTeo.mob d.val ⁻¹' S ∩ unitDisc ⊆
        unitDisc from inter_subset_right) hold
    apply measure_mono_null ?_ hnull
    intro y hy
    have hyD : y ∈ nativeCayleyMap ν '' unitDisc := by
      rw [nativeCayleyMap_image ν]
      exact hy.2
    obtain ⟨z, hzD, rfl⟩ := hyD
    have hcz : TakhtajanTeo.mob c.val z ∈ unitDisc := by
      rw [liftedDiscGroup_mob_eq_action Γ c]
      exact action_mem Γ (liftedDiscProjection Γ c) hzD
    have hdz : TakhtajanTeo.mob d.val z ∈ unitDisc := by
      rw [liftedDiscGroup_mob_eq_action Γ d]
      exact action_mem Γ (liftedDiscProjection Γ d) hzD
    have hcS : TakhtajanTeo.mob c.val z ∈ S := by
      obtain ⟨x, hx, he⟩ := hy.1.1
      have hcx : TakhtajanTeo.mob c.val z = x :=
        hinj hcz (hS.2.1 hx) ((hc z hzD).trans he.symm)
      rwa [hcx]
    have hdS : TakhtajanTeo.mob d.val z ∈ S := by
      obtain ⟨x, hx, he⟩ := hy.1.2
      have hdx : TakhtajanTeo.mob d.val z = x :=
        hinj hdz (hS.2.1 hx) ((hd z hzD).trans he.symm)
      rwa [hdx]
    exact ⟨z, ⟨⟨hcS, hdS⟩, hzD⟩, rfl⟩

/-- The image is taken of the actual source-selected domain of the original
full lift, and is a domain for the actual full deformed lift. -/
theorem nativeCayleyMap_chosenFundDomain_image
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ) (ν : Ball Γ) :
    TakhtajanTeo.IsFundDomainOn (liftedDiscGroup (deformedGroup hΓ ν)) unitDisc
      (nativeCayleyMap ν '' TakhtajanTeo.fundDomainOn (liftedDiscGroup Γ) unitDisc) := by
  obtain ⟨F, hF⟩ := exists_sourceHalfPlaneFundamentalRegion hΓ hfree
  apply nativeCayleyMap_sourceFundDomain_image hΓ ν
  apply TakhtajanTeo.isFundDomainOn_fundDomainOn_of_exists
  exact ⟨WeilPetersson.cayleyRegion F,
    cayleyRegion_sourceFundDomain (sourceHalfPlaneFuchsianGroup hΓ) F hF⟩

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
