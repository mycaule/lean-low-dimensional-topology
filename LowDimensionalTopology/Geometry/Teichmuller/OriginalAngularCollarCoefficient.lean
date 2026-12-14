/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularCuffSupport
public import LowDimensionalTopology.Geometry.Teichmuller.AngularTwistCanonicalCoefficientCurve
public import LowDimensionalTopology.Geometry.Teichmuller.ElementaryAngularTwistQuasiconformal

/-! On the whole actual canonical cuff strip, every nonidentity
projective right-coset coefficient vanishes. Thus the full raw coefficient
there is exactly the elementary angular coefficient, including the regions
outside its support. This uses actual full-period fibers, not only the
weaker assertion that two nonzero supports coincide. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- In the actual normalized full canonical strip, a nonzero coset term
must be the identity coset, even where the elementary term itself is zero. -/
theorem normalizedAngular_support_eq_identity_on_canonical_strip
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hfib : ∀ z ∈ hCanonicalRegion A, ∀ w ∈ hCanonicalRegion A,
      p z = p w ↔ ∃ n : ℤ, w = A ^ n • z)
    (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    ∀ u : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s)),
      rightCosetInfinitesimalZeroExtension (canonicalBandWidth s hs) ΓQ s u z ≠ 0 →
        u = Quotient.mk _ (1 : ΓQ) := by
  classical
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  change ∀ u : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s)),
    rightCosetInfinitesimalZeroExtension θ ΓQ s u (z : ℂ) ≠ 0 → u = Quotient.mk _ (1 : ΓQ)
  intro u
  refine Quotient.inductionOn u ?_
  intro γ hν
  change pullbackInfinitesimalZeroExtension θ γ.val (z : ℂ) ≠ 0 at hν
  have hband : γ.val • z ∈ closedAngularBand θ := by
    by_contra hn
    have hn' : Complex.arg ((γ.val • z : ℍ) : ℂ) ∉ interval θ := hn
    apply hν
    rw [pullbackInfinitesimalZeroExtension_coe, infinitesimal, ite_eq_right hn', zero_mul]
  have hgz : γ.val • z ∈ hCanonicalRegion (hLogDilationSL s) :=
    closedAngularBand_canonicalBandWidth_subset_hCanonicalRegion s hs hband
  have hcan (w : ℍ) (hw : w ∈ hCanonicalRegion (hLogDilationSL s)) :
      Q⁻¹ • w ∈ hCanonicalRegion A := by
    rw [← hCanonicalRegion_congr _ _ hQA] at hw
    apply (hCanonicalRegion_conjugation_mem A Q (Q⁻¹ • w)).mp
    simpa only [smul_inv_smul] using hw
  obtain ⟨d, hd, hdQ⟩ := Subgroup.mem_map.mp γ.property
  change Q * d * Q⁻¹ = γ.val at hdQ
  let x := Q⁻¹ • z
  have hx : x ∈ hCanonicalRegion A := hcan z hz
  have hy : d • x ∈ hCanonicalRegion A := by
    simpa only [← hdQ, mul_smul, inv_smul_smul, x] using hcan (γ.val • z) hgz
  obtain ⟨n, hn⟩ := (hfib x hx (d • x) hy).mp
    (LiZhongQC.s30a_p_smul hp hd x).symm
  let E := (A ^ n)⁻¹ * d
  have hE : E ∈ Γ := Γ.mul_mem (Γ.inv_mem (Γ.zpow_mem hA n)) hd
  have hfix : E • x = x := by
    dsimp only [E]
    rw [mul_smul, hn, inv_smul_smul]
  have he : realSLMobius E = 1 := by
    rcases LiZhongQC.s27g_actsFreely hp E hE x hfix with h | h
    · rw [h, map_one]
    · rw [h, realSLMobius_neg, map_one]
  have hdproj : (realSLMobius A) ^ n = realSLMobius d := by
    apply inv_mul_eq_one.mp
    simpa only [E, map_mul, map_inv, map_zpow] using he
  have hpow : (realSLMobius (hLogDilationSL s)) ^ n = realSLMobius γ.val := by
    calc
      _ = (realSLMobius Q * realSLMobius A * (realSLMobius Q)⁻¹) ^ n := by
        rw [← hQA, map_mul, map_mul, map_inv]
      _ = realSLMobius Q * (realSLMobius A) ^ n * (realSLMobius Q)⁻¹ := by
        simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
          (((MulAut.conj (realSLMobius Q)).toMonoidHom).map_zpow (realSLMobius A) n).symm
      _ = _ := by rw [hdproj, ← map_inv, ← map_mul, ← map_mul, hdQ]
  have hγ : γ ∈ projectiveDilationSubgroup ΓQ s :=
    Subgroup.mem_zpowers_iff.mpr ⟨n, hpow⟩
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa only [one_mul] using (projectiveDilationSubgroup ΓQ s).inv_mem hγ

/-- The whole raw angular coefficient equals the literal elementary
coefficient at every point of the actual canonical strip, for every real
parameter. In particular this includes the zero elementary support region. -/
theorem normalizedAngular_coefficient_eq_elementary_on_canonical_strip
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hfib : ∀ z ∈ hCanonicalRegion A, ∀ w ∈ hCanonicalRegion A,
      p z = p w ↔ ∃ n : ℤ, w = A ^ n • z)
    (t : ℝ) (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
    rightCosetCoefficientSum (canonicalBandWidth s hs)
      (Γ.map (MulAut.conj Q).toMonoidHom) s t z = coefficientCurve (canonicalBandWidth s hs) t z := by
  classical
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  let e : Quotient (QuotientGroup.rightRel (projectiveDilationSubgroup ΓQ s)) :=
    Quotient.mk _ (1 : ΓQ)
  change rightCosetCoefficientSum θ ΓQ s t (z : ℂ) = coefficientCurve θ t z
  have hzero (u) (hu : u ≠ e) : rightCosetInfinitesimalZeroExtension θ ΓQ s u (z : ℂ) = 0 := by
    by_contra hn
    exact hu (normalizedAngular_support_eq_identity_on_canonical_strip hp
      A Q s hs hA hQA hfib z hz u hn)
  have hsum : (∑' u, rightCosetInfinitesimalZeroExtension θ ΓQ s u (z : ℂ)) =
      infinitesimal θ z := by
    rw [tsum_eq_single e hzero]
    simp only [e, rightCosetInfinitesimalZeroExtension_mk, Subgroup.coe_one,
      pullbackInfinitesimalZeroExtension_one, infinitesimalZeroExtension_coe]
  rw [rightCosetCoefficientSum_eq_scalar, hsum]
  by_cases hb : Complex.arg (z : ℂ) ∈ interval θ
  · simp only [coefficientCurve, infinitesimal, ite_eq_left hb, div_eq_mul_inv]
    ring
  · simp only [coefficientCurve, infinitesimal, ite_eq_right hb, mul_zero]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
