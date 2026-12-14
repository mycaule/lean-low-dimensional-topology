module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalFrickeBoundaryNormalization
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.ParabolicEllipticNormalForms

/-!
# Dynamic labels under an actual compact-cover intertwiner

The target's attracting and repelling pair comes from compact-cover
hyperbolicity. Boundary orbit limits identify its labels with the actual
boundary extension of the intertwining homeomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller

open Hyperbolic Mobius

private theorem attractingPair_ne_one {f : complexMobiusGroup}
    {a b : ExtendedComplex} (h : IsMobiusAttractingRepellingPair f a b) : f ≠ 1 := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({a, b} : Finset ExtendedComplex)
  have hz' : z ≠ a ∧ z ≠ b := by simpa using hz
  intro hf
  have hlim := h.2.2.2.1 z hz'.2
  rw [hf] at hlim
  have hconst : Tendsto (fun _ : ℕ => z) atTop (𝓝 a) := by simpa using hlim
  exact hz'.1 (tendsto_nhds_unique tendsto_const_nhds hconst)

private theorem compact_deck_intertwiner_loxodromic
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [CompactSpace Y]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → Y}
    (hp : LiZhongQC.IsUniformization Γ p)
    (A D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hD : D ∈ Γ)
    (F : ℍ ≃ₜ ℍ) (hAD : ∀ z : ℍ, F (A • z) = D • F z)
    {a : ExtendedComplex} (hA : MobiusAttractiveFixedPoint (realSLMobius A) a) :
    MobiusLoxodromic (realSLMobius D) := by
  obtain ⟨b, hA⟩ := hA
  have hnA := attractingPair_ne_one hA
  have hnD : realSLMobius D ≠ 1 := by
    intro he
    have hDfix (z : ℍ) : D • z = z := by
      apply UpperHalfPlane.ext
      apply OnePoint.coe_injective
      rw [← realSLMobius_action, he]
      rfl
    apply hnA
    calc
      realSLMobius A = realSLMobius (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
        apply realSLMobius_eq_of_native_action
        intro z
        rw [one_smul]
        apply F.injective
        rw [hAD, hDfix]
      _ = 1 := map_one realSLMobius
  have hD1 : D ≠ 1 := by
    intro he
    exact hnD (by rw [he, map_one])
  have hDm1 : D ≠ -1 := by
    intro he
    exact hnD (by rw [he, realSLMobius_neg, map_one])
  have ht := LiZhongQC.s27f_hyp hp hD hD1 hDm1
  have ht' : 4 < (Matrix.trace D.val) ^ 2 := by
    rw [Matrix.trace_fin_two]
    nlinarith [sq_abs (D 0 0 + D 1 1)]
  exact ((realSLMobius_hyperbolic_iff D hnD).mpr ht').1

/-- An actual boundary intertwiner carries the source attracting label to
the attracting label of its compact-cover target deck transformation. -/
theorem compact_deck_intertwiner_attracting
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [CompactSpace Y]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → Y}
    (hp : LiZhongQC.IsUniformization Γ p)
    (A D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hD : D ∈ Γ)
    (F : ℍ ≃ₜ ℍ) (G : LiZhongQC.ExtPlane → LiZhongQC.ExtPlane)
    (hG : LiZhongQC.IsHomeoExtension (LiZhongQC.liftToC F)
      LiZhongQC.upperHalf LiZhongQC.upperHalf G)
    (hAD : ∀ z : ℍ, F (A • z) = D • F z)
    {a : ExtendedComplex}
    (ha : a ∈ closure (LiZhongQC.toExt LiZhongQC.upperHalf))
    (hA : MobiusAttractiveFixedPoint (realSLMobius A) a) :
    MobiusAttractiveFixedPoint (realSLMobius D) (G a) := by
  obtain ⟨c, d, hpair⟩ := mobius_loxodromic_attracting_repelling _
    (compact_deck_intertwiner_loxodromic hp A D hD F hAD hA)
  obtain ⟨b, hA⟩ := hA
  have he := boundary_forward_limit A D F G hG hAD ha hA.2.2.2.1 hpair.2.2.2.1
  rw [he]
  exact ⟨d, hpair⟩

/-- Both dynamic labels are transported by the actual boundary extension,
with no axis-position premise. -/
theorem compact_deck_intertwiner_attracting_repelling
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [CompactSpace Y]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → Y}
    (hp : LiZhongQC.IsUniformization Γ p)
    (A D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hD : D ∈ Γ)
    (F : ℍ ≃ₜ ℍ) (G : LiZhongQC.ExtPlane → LiZhongQC.ExtPlane)
    (hG : LiZhongQC.IsHomeoExtension (LiZhongQC.liftToC F)
      LiZhongQC.upperHalf LiZhongQC.upperHalf G)
    (hAD : ∀ z : ℍ, F (A • z) = D • F z)
    {a b : ExtendedComplex}
    (ha : a ∈ closure (LiZhongQC.toExt LiZhongQC.upperHalf))
    (hb : b ∈ closure (LiZhongQC.toExt LiZhongQC.upperHalf))
    (hA : IsMobiusAttractingRepellingPair (realSLMobius A) a b) :
    IsMobiusAttractingRepellingPair (realSLMobius D) (G a) (G b) := by
  obtain ⟨c, d, hpair⟩ := mobius_loxodromic_attracting_repelling _
    (compact_deck_intertwiner_loxodromic hp A D hD F hAD ⟨b, hA⟩)
  have hc := boundary_forward_limit A D F G hG hAD ha hA.2.2.2.1 hpair.2.2.2.1
  have hADinv (z : ℍ) : F (A⁻¹ • z) = D⁻¹ • F z := by
    apply eq_inv_smul_iff.mpr
    have h := hAD (A⁻¹ • z)
    rw [smul_inv_smul] at h
    exact h.symm
  have hd := boundary_forward_limit A⁻¹ D⁻¹ F G hG hADinv hb
    (by simpa only [map_inv] using hA.2.2.2.2)
    (by simpa only [map_inv] using hpair.2.2.2.2)
  rw [hc, hd]
  exact hpair

end LowDimensionalTopology.Geometry.Teichmuller
