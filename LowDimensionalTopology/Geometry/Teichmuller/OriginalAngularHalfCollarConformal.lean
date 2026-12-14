/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularHalfCollarCorrections

/-! Explicit conformal half-collar charts for the same actual canonical
angular solution. The inverse is the literal elementary map at `-t`,
rather than an unspecified inverse function. Both the right correction
and the left correction with its full negative dilation are holomorphic
on the actual whole canonical collar. Global pants gluing is separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem positive_radial_mem_canonical_strip_iff
    (s : ℝ) (a : {r : ℝ // 0 < r}) (z : ℍ) :
    a • z ∈ hCanonicalRegion (hLogDilationSL s) ↔ z ∈ hCanonicalRegion (hLogDilationSL s) := by
  rw [hCanonicalRegion_logDilation]
  have hre : (a • z).re = (a : ℝ) * z.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re]
  have him : (a • z).im = (a : ℝ) * z.im := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
  change |Real.sinh s * (a • z).re| < (a • z).im ↔ |Real.sinh s * z.re| < z.im
  rw [hre, him, show Real.sinh s * ((a : ℝ) * z.re) = (a : ℝ) * (Real.sinh s * z.re) by ring,
    abs_mul, abs_of_pos a.property]
  exact mul_lt_mul_iff_right₀ a.property

theorem elementaryMap_mem_canonical_strip_iff (θ : Width) (t s : ℝ) (z : ℍ) :
    elementaryMap θ t z ∈ hCanonicalRegion (hLogDilationSL s) ↔
      z ∈ hCanonicalRegion (hLogDilationSL s) := by
  obtain ⟨a, ha⟩ := elementaryMap_exists_positive_radial_factor θ t z
  rw [ha]
  exact positive_radial_mem_canonical_strip_iff s a z

theorem elementaryMapPlane_image_canonical_collar (θ : Width) (t s : ℝ) :
    elementaryMapPlane θ t '' normalizedCanonicalCollarPlane s = normalizedCanonicalCollarPlane s := by
  apply subset_antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨elementaryMap θ t z, (elementaryMap_mem_canonical_strip_iff θ t s z).mpr hz,
      (elementaryMapPlane_coe θ t z).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(elementaryMap θ (-t) z : ℂ),
      ⟨elementaryMap θ (-t) z, (elementaryMap_mem_canonical_strip_iff θ (-t) s z).mpr hz, rfl⟩, ?_⟩
    rw [elementaryMapPlane_coe, (elementaryMap_inverse_continuous θ t).2.2.1]

theorem elementaryMapPlane_invFunOn_canonical_collar (θ : Width) (t s : ℝ)
    {z : ℂ} (hz : z ∈ normalizedCanonicalCollarPlane s) :
    Function.invFunOn (elementaryMapPlane θ t) (normalizedCanonicalCollarPlane s) z =
      elementaryMapPlane θ (-t) z := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hinj : InjOn (elementaryMapPlane θ t) (normalizedCanonicalCollarPlane s) :=
    (elementaryMap_inverse_continuous θ t).2.2.2.2.1.mono
      (normalizedCanonicalCollarPlane_subset_upperHalf s)
  have hinv := hinj.leftInvOn_invFunOn (show (elementaryMap θ (-t) w : ℂ) ∈
      normalizedCanonicalCollarPlane s from
    ⟨elementaryMap θ (-t) w, (elementaryMap_mem_canonical_strip_iff θ (-t) s w).mpr hw, rfl⟩)
  rw [elementaryMapPlane_coe, (elementaryMap_inverse_continuous θ t).2.2.1] at hinv
  exact hinv.trans (elementaryMapPlane_coe θ (-t) w).symm

/-- Both actual half-collar corrections produce holomorphic charts for
the same canonical raw angular solution. All input normalization data are
the prescribed original full cuff data; no conformal comparison is assumed. -/
theorem originalCuff_canonical_half_corrections_holomorphic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (t : ℝ) :
    let θ := canonicalBandWidth s hs
    let U := normalizedCanonicalCollarPlane s
    let G := LiZhongQC.s27u_fSym
      (rightCosetCoefficientSum θ (Γ.map (MulAut.conj Q).toMonoidHom) s t)
    DifferentiableOn ℂ (G ∘ elementaryMapPlane θ (-t)) U ∧
      DifferentiableOn ℂ
        (fun z => G (elementaryMapPlane θ (-t) ((Real.exp (-t) : ℂ) * z))) U := by
  let θ := canonicalBandWidth s hs
  let U := normalizedCanonicalCollarPlane s
  let G := LiZhongQC.s27u_fSym
    (rightCosetCoefficientSum θ (Γ.map (MulAut.conj Q).toMonoidHom) s t)
  have hconf := originalCuff_canonical_solution_conformal_on_collar q hq hp A Q s hs hA hcov hQA t
  change LiZhongQC.IsConformalOnto
    (G ∘ Function.invFunOn (elementaryMapPlane θ t) U) (elementaryMapPlane θ t '' U) (G '' U) at hconf
  rw [elementaryMapPlane_image_canonical_collar] at hconf
  have he : EqOn (G ∘ elementaryMapPlane θ (-t))
      (G ∘ Function.invFunOn (elementaryMapPlane θ t) U) U := by
    intro z hz
    exact congrArg G (elementaryMapPlane_invFunOn_canonical_collar θ t s hz).symm
  have hright : DifferentiableOn ℂ (G ∘ elementaryMapPlane θ (-t)) U := hconf.1.congr he
  refine ⟨hright, ?_⟩
  have hm : MapsTo (fun z : ℂ => (Real.exp (-t) : ℂ) * z) U U := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(⟨Real.exp (-t), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • z,
      (positive_radial_mem_canonical_strip_iff s _ z).mpr hz, ?_⟩
    rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  have hd : DifferentiableOn ℂ (fun z : ℂ => (Real.exp (-t) : ℂ) * z) U :=
    (((Real.exp (-t) : ℂ) • ContinuousLinearMap.id ℂ ℂ).differentiable).differentiableOn
  exact hright.comp hd hm

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
