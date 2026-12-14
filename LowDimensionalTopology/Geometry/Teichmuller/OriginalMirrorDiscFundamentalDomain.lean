module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNativeDirections
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscRegion
public import LowDimensionalTopology.Geometry.Teichmuller.FixedBersReflectionQuadraticDifferential
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.EllipticRotationAngles

/-!
# The reflected actual source disc fundamental domain

The selected upper-half-plane reflection gives both actual deck-action
relations. Cayley coordinates turn these into conjugation of the existing
full lifted disc groups. Thus conjugating any genuine source domain gives
a genuine domain for the other actual group, without identifying choices
of domains or discarding the ineffective matrix signs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open LiZhongQC GammaMeasurableBeltrami BersWeighted Hyperbolic Mobius
  DiskPoincare WeightedQuadraticBergman

private theorem liftedDisc_action_cayley {Γ : Subgroup Deck}
    (a : liftedDiscGroup Γ) (γ : Γ)
    (ha : liftedDiscProjection Γ a = cayleyGroupEquiv Γ (ProjectivePoincare.imageHom Γ γ))
    (τ : ℍ) :
    TakhtajanTeo.mob a.val (cayleyFormula τ) = cayleyFormula (γ.val • τ : ℍ) := by
  rw [liftedDiscGroup_mob_eq_action Γ a, ha,
    action_equiv Γ (ProjectivePoincare.imageHom Γ γ) (cayley_mapsTo τ.im_pos),
    inverseCayley_cayley τ.im_pos, ProjectivePoincare.action_image Γ γ τ.im_pos,
    h36p_m_coe]

private theorem liftedDisc_exists_deck {Γ : Subgroup Deck} (a : liftedDiscGroup Γ) :
    ∃ γ : Γ,
      liftedDiscProjection Γ a = cayleyGroupEquiv Γ (ProjectivePoincare.imageHom Γ γ) := by
  obtain ⟨γ, hγ⟩ := ProjectivePoincare.imageHom_surjective Γ
    ((cayleyGroupEquiv Γ).symm (liftedDiscProjection Γ a))
  exact ⟨γ, ((congrArg (cayleyGroupEquiv Γ) hγ).trans
    ((cayleyGroupEquiv Γ).apply_symm_apply _)).symm⟩

private theorem liftedDisc_mob_eq_of_eqOn_disc {Γ : Subgroup Deck}
    (a b : liftedDiscGroup Γ)
    (h : ∀ z ∈ unitDisc, TakhtajanTeo.mob a.val z = TakhtajanTeo.mob b.val z) :
    TakhtajanTeo.mob a.val = TakhtajanTeo.mob b.val := by
  obtain ⟨γ, hγ⟩ := liftedDisc_exists_deck a
  obtain ⟨δ, hδ⟩ := liftedDisc_exists_deck b
  have hc : Function.Injective (fun τ : ℍ => cayleyFormula τ) :=
    (disc_isOpenEmbedding_coe.comp cayleyHomeomorph.isOpenEmbedding).injective
  have hact (τ : ℍ) : γ.val • τ = δ.val • τ := by
    apply hc
    exact (liftedDisc_action_cayley a γ hγ τ).symm.trans
      ((h (cayleyFormula τ) (cayley_mapsTo τ.im_pos)).trans
        (liftedDisc_action_cayley b δ hδ τ))
  have hp : ProjectivePoincare.imageHom Γ γ = ProjectivePoincare.imageHom Γ δ :=
    Subtype.ext (realSLMobius_eq_of_native_action γ.val δ.val hact)
  have he : liftedDiscProjection Γ a = liftedDiscProjection Γ b := by
    rw [hγ, hδ, hp]
  funext z
  rw [liftedDiscGroup_mob_eq_action Γ a, liftedDiscGroup_mob_eq_action Γ b, he]

private theorem cayley_selectedMirror (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ)) (τ : ℍ) :
    cayleyFormula (σ τ) = conj (cayleyFormula τ) := by
  simp only [cayleyFormula, hσ, map_div₀, map_sub, map_add, Complex.conj_I,
    sub_neg_eq_add]
  rw [show -conj (τ : ℂ) - I = -(conj (τ : ℂ) + I) by ring,
    show -conj (τ : ℂ) + I = -(conj (τ : ℂ) - I) by ring,
    neg_div_neg_eq, sub_eq_add_neg]

/-- The actual deck relation gives reflected actions for every element of the full disc lift. -/
theorem liftedDisc_nativeMirror_action {Γ Γσ : Subgroup Deck}
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (a : liftedDiscGroup Γσ) :
    ∃ b : liftedDiscGroup Γ, ∀ z ∈ unitDisc,
      conj (TakhtajanTeo.mob a.val z) = TakhtajanTeo.mob b.val (conj z) := by
  obtain ⟨γ, hγ⟩ := liftedDisc_exists_deck a
  obtain ⟨δ, hδ, hrel⟩ := hs γ.val γ.property
  let d : Γ := ⟨δ, hδ⟩
  obtain ⟨b, hb⟩ := liftedDiscProjection_surjective Γ
    (cayleyGroupEquiv Γ (ProjectivePoincare.imageHom Γ d))
  refine ⟨b, ?_⟩
  intro z hz
  let τ : ℍ := ⟨inverseCayleyFormula z, inverseCayley_mapsTo hz⟩
  have hτ : cayleyFormula τ = z := cayley_inverseCayley hz
  rw [← hτ, liftedDisc_action_cayley a γ hγ,
    ← cayley_selectedMirror σ hσ τ, liftedDisc_action_cayley b d hb]
  exact (cayley_selectedMirror σ hσ (γ.val • τ)).symm.trans
    (congrArg (fun q : ℍ => cayleyFormula q) (hrel τ))

/-- Conjugating the literal source domain preserves its exact fundamental-domain predicate. -/
theorem nativeMirror_sourceFundDomain {Γ Γσ : Subgroup Deck}
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ht : ∀ γ₀ ∈ Γ, ∃ γ ∈ Γσ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    {S : Set ℂ} (hS : TakhtajanTeo.IsFundDomainOn (liftedDiscGroup Γσ) unitDisc S) :
    TakhtajanTeo.IsFundDomainOn (liftedDiscGroup Γ) unitDisc (conj '' S) := by
  have hback := fixedBersReflection_reverse_action σ hσ ht
  have himage : conj '' S = (fun z : ℂ => conj z) ⁻¹' S :=
    congrFun (Set.image_eq_preimage_of_inverse (f := fun z : ℂ => conj z)
      Complex.conj_conj Complex.conj_conj) S
  have hconj {z : ℂ} (hz : z ∈ unitDisc) : conj z ∈ unitDisc := by
    simpa only [unitDisc, mem_ball_zero_iff, Complex.norm_conj] using hz
  refine ⟨Complex.conjLIE.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS.1,
    ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hconj (hS.2.1 hz)
  · filter_upwards [conj_measurePreserving_unitDisc.quasiMeasurePreserving.ae hS.2.2.1,
      ae_restrict_mem isOpen_ball.measurableSet] with z hz hzD
    obtain ⟨a, ha, haz⟩ := hz
    obtain ⟨b, hb⟩ := liftedDisc_nativeMirror_action σ hσ hs ⟨a, ha⟩
    refine ⟨b.val, b.property, TakhtajanTeo.mob a (conj z), haz, ?_⟩
    simpa only [Complex.conj_conj] using hb (conj z) (hconj hzD)
  · intro a ha b hb hab
    obtain ⟨c, hc⟩ := liftedDisc_nativeMirror_action σ hσ hback
      (⟨a, ha⟩ : liftedDiscGroup Γ)
    obtain ⟨d, hd⟩ := liftedDisc_nativeMirror_action σ hσ hback
      (⟨b, hb⟩ : liftedDiscGroup Γ)
    have hcd : TakhtajanTeo.mob c.val ≠ TakhtajanTeo.mob d.val := by
      intro he
      apply hab
      apply liftedDisc_mob_eq_of_eqOn_disc (⟨a, ha⟩ : liftedDiscGroup Γ) ⟨b, hb⟩
      intro z hz
      have heq := (hc z hz).trans ((congrFun he (conj z)).trans (hd z hz).symm)
      simpa only [Complex.conj_conj] using congrArg conj heq
    have hnull := hS.2.2.2 c.val c.property d.val d.property hcd
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [gzE_conj_measurePreserving.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp hnull)] with z hz hzS
    obtain ⟨⟨haz, hbz⟩, hzD⟩ := hzS
    rw [himage, mem_preimage] at haz hbz
    apply hz
    refine ⟨⟨?_, ?_⟩, hconj hzD⟩
    · change TakhtajanTeo.mob c.val (conj z) ∈ S
      rw [← hc z hzD]
      exact haz
    · change TakhtajanTeo.mob d.val (conj z) ∈ S
      rw [← hd z hzD]
      exact hbz

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
