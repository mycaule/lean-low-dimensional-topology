module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferencePostnormalizer
public import LowDimensionalTopology.Geometry.Teichmuller.MarkingMobiusRecentring
public import LowDimensionalTopology.Geometry.Teichmuller.PeterssonIntegralNaturality

/-!
# Actual deformed deck actions under the given reference lift

The actual given lift and its point-dependent postnormalizer identify the
deformed projective actions. The existing weighted Möbius isometry then
acts between these actual spaces, retaining the possible central signs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami BersWeighted

private theorem reference_upper_conjugacy {Γ : Subgroup Deck} (ν : Ball Γ) (γ δ : Deck)
    (h : ∀ z ∈ LiZhongQC.upperHalf,
      normalizedMap ν (LiZhongQC.mobiusFn (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) z) =
        LiZhongQC.mobiusFn (δ 0 0) (δ 0 1) (δ 1 0) (δ 1 1) (normalizedMap ν z))
    (z : ℍ) : normalizedUpperEquiv ν (γ • z) = δ • normalizedUpperEquiv ν z := by
  apply UpperHalfPlane.ext
  simpa only [normalizedUpperEquiv_coe, LiZhongQC.h23l_b_coe_smul,
    LiZhongQC.mobiusFn] using h z z.im_pos

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {Γ Γ1 : Subgroup Deck} {p : ℍ → X} {p1 : ℍ → Y}
    (hp : LiZhongQC.IsUniformization Γ p) (hp1 : LiZhongQC.IsUniformization Γ1 p1)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hΓ1 : LiZhongQC.IsFuchsian Γ1)
    (e : X ≃ₜ Y) (w : ℍ ≃ₜ ℍ) (hw : LiZhongQC.IsLift p p1 e w)
    (ν : Ball Γ) (ν1 : Ball Γ1) (α : Deck)
    (hα : ∀ z : ℍ, normalizedUpperEquiv ν1 z =
      α • normalizedUpperEquiv ν (w.symm z))

include hp hp1 hw hα

/-- The same actual postnormalizer conjugates both deformed deck actions,
without requiring equality of their determinant-one matrix lifts. -/
theorem referenceRecentring_deck_actions :
    (∀ A ∈ deformedGroup hΓ ν,
      ∃ B ∈ LiZhongQC.conjGroup (deformedGroup hΓ1 ν1) α⁻¹,
        ∀ z : ℍ, A • z = B • z) ∧
    (∀ B ∈ LiZhongQC.conjGroup (deformedGroup hΓ1 ν1) α⁻¹,
      ∃ A ∈ deformedGroup hΓ ν, ∀ z : ℍ, B • z = A • z) := by
  have compare (γ δ A B : Deck)
      (hwγ : ∀ z : ℍ, w (γ • z) = δ • w z)
      (hA : ∀ z : ℍ, normalizedUpperEquiv ν (γ • z) = A • normalizedUpperEquiv ν z)
      (hB : ∀ z : ℍ, normalizedUpperEquiv ν1 (δ • z) = B • normalizedUpperEquiv ν1 z)
      (z : ℍ) : A • z = (α⁻¹ * B * α) • z := by
    obtain ⟨t, rfl⟩ := (normalizedUpperEquiv ν).surjective z
    have he : α • (A • normalizedUpperEquiv ν t) =
        B • (α • normalizedUpperEquiv ν t) := by
      calc
        _ = α • normalizedUpperEquiv ν (γ • t) := congrArg (fun q : ℍ => α • q) (hA t).symm
        _ = normalizedUpperEquiv ν1 (w (γ • t)) := by rw [hα, w.symm_apply_apply]
        _ = normalizedUpperEquiv ν1 (δ • w t) := congrArg (normalizedUpperEquiv ν1) (hwγ t)
        _ = B • normalizedUpperEquiv ν1 (w t) := hB _
        _ = B • (α • normalizedUpperEquiv ν t) := by rw [hα, w.symm_apply_apply]
    have hi := congrArg (fun q : ℍ => α⁻¹ • q) he
    simpa only [mul_smul, inv_smul_smul] using hi
  constructor
  · intro A hA
    obtain ⟨γ, hγ, hν⟩ := (deformedGroup_spec hΓ ν).2.2 A hA
    obtain ⟨δ, hδ, hwγ⟩ := LiZhongQC.h23l_deck hp hp1 hw hγ
    obtain ⟨B, hB, hν1⟩ := (deformedGroup_spec hΓ1 ν1).2.1 δ hδ
    refine ⟨α⁻¹ * B * α, ?_, compare γ δ A B hwγ
      (reference_upper_conjugacy ν γ A hν) (reference_upper_conjugacy ν1 δ B hν1)⟩
    change α⁻¹ * B * α ∈ (deformedGroup hΓ1 ν1).map (MulAut.conj α⁻¹).toMonoidHom
    exact Subgroup.mem_map.mpr ⟨B, hB, by simp⟩
  · intro C hC
    obtain ⟨B, hB, hBC⟩ := Subgroup.mem_map.mp hC
    obtain ⟨δ, hδ, hν1⟩ := (deformedGroup_spec hΓ1 ν1).2.2 B hB
    obtain ⟨γ, hγ, hwi⟩ := LiZhongQC.h23l_deck hp1 hp (LiZhongQC.s27g_isLift_symm hw) hδ
    obtain ⟨A, hA, hν⟩ := (deformedGroup_spec hΓ ν).2.1 γ hγ
    have hwγ (z : ℍ) : w (γ • z) = δ • w z := by
      have he := congrArg w (hwi (w z))
      simpa only [w.apply_symm_apply, w.symm_apply_apply] using he.symm
    refine ⟨A, hA, fun z => ?_⟩
    have hCeq : C = α⁻¹ * B * α := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using hBC.symm
    rw [hCeq]
    exact (compare γ δ A B hwγ
      (reference_upper_conjugacy ν γ A hν) (reference_upper_conjugacy ν1 δ B hν1) z).symm

/-- The actual projective groups agree after the same postnormalization. -/
theorem referenceRecentring_projectiveImage :
    (LiZhongQC.conjGroup (deformedGroup hΓ1 ν1) α⁻¹).map Hyperbolic.realSLMobius =
      (deformedGroup hΓ ν).map Hyperbolic.realSLMobius := by
  have h := referenceRecentring_deck_actions hp hp1 hΓ hΓ1 e w hw ν ν1 α hα
  exact realSL_image_eq_of_actions h.2 h.1

/-- The weighted spaces identify through their original literal actions. -/
theorem referenceRecentring_submodule_eq :
    automorphicSubmodule (deformedGroup hΓ ν) =
      automorphicSubmodule (LiZhongQC.conjGroup (deformedGroup hΓ1 ν1) α⁻¹) := by
  have h := referenceRecentring_deck_actions hp hp1 hΓ hΓ1 e w hw ν ν1 α hα
  exact automorphicSubmodule_eq_of_sameActions _ _ h.1 h.2

/-- The existing equality and Möbius isometries give the actual recentering map. -/
def referenceRecentringIsometry :
    Automorphic (deformedGroup hΓ ν) ≃ₗᵢ[ℂ] Automorphic (deformedGroup hΓ1 ν1) :=
  (LinearIsometryEquiv.ofEq _ _
    (referenceRecentring_submodule_eq hp hp1 hΓ hΓ1 e w hw ν ν1 α hα)).trans
      (automorphicRealMobiusIsometry (deformedGroup hΓ1 ν1) α⁻¹)

/-- Its values have the literal quadratic pullback by that same inverse postnormalizer. -/
theorem referenceRecentringIsometry_toSource (φ : Automorphic (deformedGroup hΓ ν)) :
    ((referenceRecentringIsometry hp hp1 hΓ hΓ1 e w hw ν ν1 α hα φ).toSource : ℂ → ℂ) =
      realMobiusPullback α⁻¹ (φ.toSource : ℂ → ℂ) := by
  change ((automorphicRealMobiusIsometry (deformedGroup hΓ1 ν1) α⁻¹
    (LinearIsometryEquiv.ofEq _ _
      (referenceRecentring_submodule_eq hp hp1 hΓ hΓ1 e w hw ν ν1 α hα) φ)).toSource :
      ℂ → ℂ) = _
  rw [automorphicRealMobiusIsometry_toSource]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
