module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicCoordinates
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Bounded holomorphic separation on the original Gamma quotient

The existing global Bers map is injective and its entire image is bounded.
A scalar coordinate, divided by a strict positive bound, is a global
holomorphic map into the unit disk separating any two distinct points.
The ordinary separation conclusion is the exact third conjunct of the
original Gamma Stein statement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "E" => gammaEquiv R hg hgenus hP hΓ hfree hp
local notation "mΓ" => gammaQCMetricSpace R hg hgenus hΓ hfree hp
local notation "CG" => gammaBersChartedSpace R hg hgenus hΓ hfree hp

/-- The actual global Bers coordinates supply a bounded scalar holomorphic
separator in the same original Gamma QC topology and Bers atlas. -/
theorem gamma_exists_bounded_holomorphic_separator :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := mΓ
    letI := CG
    ∀ a b : LiZhongQC.TeichGamma Γ, a ≠ b →
      ∃ χ : LiZhongQC.TeichGamma Γ → ℂ,
        ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ) ω χ ∧
        (∀ z, ‖χ z‖ < 1) ∧ χ a ≠ χ b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := mΓ
  let := CG
  have hGopen := gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp
  have hGbound : Bornology.IsBounded (Set.range G) := by
    apply (isBounded_range_bersCoordinates R hg hgenus hP hΓ hfree hp).subset
    rintro z ⟨a, rfl⟩
    exact ⟨(E).symm a, rfl⟩
  obtain ⟨C, hC, hCbound⟩ := hGbound.exists_pos_norm_lt
  intro a b hab
  have hcoord : ∃ i, G a i ≠ G b i := by
    by_contra! h
    exact hab (hGopen.injective (funext h))
  obtain ⟨i, hi⟩ := hcoord
  let χ : LiZhongQC.TeichGamma Γ → ℂ := fun z => G z i / (C : ℂ)
  have hχnorm (z : LiZhongQC.TeichGamma Γ) : ‖χ z‖ < 1 := by
    dsimp only [χ]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
    exact (div_lt_one hC).mpr
      ((norm_le_pi_norm (G z) i).trans_lt (hCbound _ (Set.mem_range_self z)))
  have hχhol : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ) ω χ := by
    have hlin : ContDiff ℂ ω (fun v : Z => v i / (C : ℂ)) := by fun_prop
    exact hlin.comp_contMDiff (gammaBersCoordinates_contMDiff R hg hgenus hΓ hp)
  refine ⟨χ, hχhol, hχnorm, ?_⟩
  intro heq
  exact hi ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr hC.ne')).mp heq)

/-- The point-separation conjunct of the original Gamma Stein statement. -/
theorem gamma_holomorphic_points_separated :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := mΓ
    letI := CG
    ∀ a b : LiZhongQC.TeichGamma Γ, a ≠ b →
      ∃ χ : LiZhongQC.TeichGamma Γ → ℂ,
        ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ) ω χ ∧ χ a ≠ χ b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := mΓ
  let := CG
  intro a b hab
  obtain ⟨χ, hχhol, _hχnorm, hχsep⟩ :=
    gamma_exists_bounded_holomorphic_separator R hg hgenus hΓ hp a b hab
  exact ⟨χ, hχhol, hχsep⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
