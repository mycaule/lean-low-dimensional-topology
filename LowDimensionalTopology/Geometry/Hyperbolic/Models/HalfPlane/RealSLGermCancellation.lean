/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RealSLGermContinuation

/-! Actual local chart squares determine the same positive real Mobius
lift. The target chart germ comes from its native cover and the source
chart square comes from the actual map; continuity pulls the former back
and matrix cancellation gives the lift germ. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Cancel two genuine positive Mobius chart germs through a continuous
map. The resulting matrix is the literal target inverse times source. -/
theorem realSL_germ_of_chart_comp {F T : ℍ → ℍ} {x : ℍ}
    (hF : ContinuousAt F x) (A B : SL(2, ℝ))
    (hT : T =ᶠ[𝓝 (F x)] fun w : ℍ => A • w)
    (hTF : (fun z => T (F z)) =ᶠ[𝓝 x] fun z : ℍ => B • z) :
    F =ᶠ[𝓝 x] fun z : ℍ => (A⁻¹ * B) • z := by
  have hnear := hF.tendsto.eventually hT
  filter_upwards [hnear, hTF] with z hz hcomp
  have heq : A • F z = B • z := hz.symm.trans hcomp
  calc
    F z = A⁻¹ • (A • F z) := (inv_smul_smul A (F z)).symm
    _ = A⁻¹ • (B • z) := by rw [heq]
    _ = (A⁻¹ * B) • z := (mul_smul _ _ _).symm

universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- A genuine cover lift has a positive Mobius germ when the source
map and the actual target cover have their given raw chart germs. -/
theorem realSL_germ_of_cover_chart_germs
    (p : ℍ → X) (T : ι → OpenPartialHomeomorph X ℍ) (f : ℍ → X)
    {U : Set ℍ} (hU : IsOpen U) (G : ℍ → ℍ) (hG : ContinuousOn G U)
    (hcov : ∀ z ∈ U, p (G z) = f z)
    (hnative : ∀ i w, p w ∈ (T i).source →
      ∃ A : SL(2, ℝ), (fun z => T i (p z)) =ᶠ[𝓝 w] fun z : ℍ => A • z)
    {x : ℍ} (hx : x ∈ U)
    (hsource : ∃ i, f x ∈ (T i).source ∧
      ∃ B : SL(2, ℝ), (fun z => T i (f z)) =ᶠ[𝓝 x] fun z : ℍ => B • z) :
    ∃ C : SL(2, ℝ), (fun z : ℍ => C • z) =ᶠ[𝓝 x] G := by
  obtain ⟨i, hi, B, hB⟩ := hsource
  have hpi : p (G x) ∈ (T i).source := (hcov x hx).symm ▸ hi
  obtain ⟨A, hA⟩ := hnative i (G x) hpi
  have hcomp : (fun z => T i (p (G z))) =ᶠ[𝓝 x] fun z : ℍ => B • z := by
    filter_upwards [hU.mem_nhds hx, hB] with z hz hBz
    rw [hcov z hz]
    exact hBz
  exact ⟨A⁻¹ * B,
    (realSL_germ_of_chart_comp ((hG x hx).continuousAt (hU.mem_nhds hx)) A B hA hcomp).symm⟩

/-- The same continuous lift on a connected open canonical region is
one actual determinant-one real action. All local chart and covering
squares are retained, rather than replacing the original map or model. -/
theorem exists_realSL_eqOn_of_cover_chart_germs
    (p : ℍ → X) (T : ι → OpenPartialHomeomorph X ℍ) (f : ℍ → X)
    {U : Set ℍ} (hU : IsOpen U) (hcon : IsPreconnected U) (hne : U.Nonempty)
    (G : ℍ → ℍ) (hG : ContinuousOn G U)
    (hcov : ∀ z ∈ U, p (G z) = f z)
    (hnative : ∀ i w, p w ∈ (T i).source →
      ∃ A : SL(2, ℝ), (fun z => T i (p z)) =ᶠ[𝓝 w] fun z : ℍ => A • z)
    (hsource : ∀ x ∈ U, ∃ i, f x ∈ (T i).source ∧
      ∃ B : SL(2, ℝ), (fun z => T i (f z)) =ᶠ[𝓝 x] fun z : ℍ => B • z) :
    ∃ A : SL(2, ℝ), EqOn (fun z : ℍ => A • z) G U := by
  apply exists_realSL_eqOn_of_germs hcon hne G
  intro x hx
  exact realSL_germ_of_cover_chart_germs p T f hU G hG hcov hnative hx (hsource x hx)

end LowDimensionalTopology.Geometry.Hyperbolic
