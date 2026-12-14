module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeAhlforsWeillNeighborhood
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Global holomorphic coordinates on the original Gamma quotient

The existing actual Gamma Bers map defines its singleton complex atlas.
It is therefore globally holomorphic and its genuine manifold derivative
is bijective at every point. The same map supplies the global coordinate
functions in the last clause of the original Gamma Stein statement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "I" => 𝓘(ℂ, Z)
local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "mΓ" => gammaQCMetricSpace R hg hgenus hΓ hfree hp
local notation "CG" => gammaBersChartedSpace R hg hgenus hΓ hfree hp
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp

/-- The same global Bers coordinate map is holomorphic for the original
Gamma QC topology and its original Bers atlas. -/
theorem gammaBersCoordinates_contMDiff :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := mΓ
    letI := CG
    ContMDiff I I ω G := by
  let := R.toRiemannAtlas.toChartedSpace
  let := mΓ
  let := CG
  let : Nonempty (LiZhongQC.TeichGamma Γ) := ⟨LiZhongQC.TeichGamma.origin Γ⟩
  exact contMDiff_isOpenEmbedding
    (gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp)

/-- The genuine manifold derivative of these same global coordinates is
bijective at every original Gamma point. -/
theorem gammaBersCoordinates_mfderiv_bijective :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := mΓ
    letI := CG
    ∀ a : LiZhongQC.TeichGamma Γ, Function.Bijective (mfderiv I I G a) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := mΓ
  let := CG
  let : Nonempty (LiZhongQC.TeichGamma Γ) := ⟨LiZhongQC.TeichGamma.origin Γ⟩
  let : IsManifold I ω (LiZhongQC.TeichGamma Γ) :=
    gammaBers_isManifold R hg hgenus hΓ hfree hp
  intro a
  change Function.Bijective (mfderiv I I (extChartAt I a) a)
  rw [mfderiv_extChartAt_self]
  exact Function.bijective_id

/-- The exact global-holomorphic-local-coordinates clause in the original
Gamma Stein statement, witnessed by the existing global Bers map. -/
theorem gamma_global_holomorphic_local_coordinates :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := mΓ
    letI := CG
    ∀ a : LiZhongQC.TeichGamma Γ,
      ∃ F : LiZhongQC.TeichGamma Γ → Z,
        ContMDiff I I ω F ∧ Function.Bijective (mfderiv I I F a) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := mΓ
  let := CG
  intro a
  exact ⟨G, gammaBersCoordinates_contMDiff R hg hgenus hΓ hp,
    gammaBersCoordinates_mfderiv_bijective R hg hgenus hΓ hp a⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
