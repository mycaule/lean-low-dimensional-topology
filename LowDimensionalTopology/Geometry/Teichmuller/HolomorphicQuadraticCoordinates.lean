module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Tactic.Module

/-!
# Local holomorphic coordinates with a prescribed quadratic term

A symmetric complex bilinear map gives the quadratic correction to an
invertible complex linear frame. The inverse function theorem supplies a
genuine local biholomorphism inside any prescribed open target neighborhood.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The local coordinate polynomial with the connection's quadratic term. -/
def quadraticMap (t : E) (B : E →L[ℂ] E →L[ℂ] E) (L : E ≃L[ℂ] E) (z : E) : E :=
  t + L z - (1 / 2 : ℂ) • B (L z) (L z)

@[simp] theorem quadraticMap_zero (t : E) (B : E →L[ℂ] E →L[ℂ] E)
    (L : E ≃L[ℂ] E) : quadraticMap t B L 0 = t := by
  simp [quadraticMap]

/-- The polynomial is complex smooth on its entire vector space. -/
theorem quadraticMap_contDiff (t : E) (B : E →L[ℂ] E →L[ℂ] E)
    (L : E ≃L[ℂ] E) : ContDiff ℂ ∞ (quadraticMap t B L) := by
  unfold quadraticMap
  fun_prop

/-- Symmetry makes the derivative of the quadratic correction linear in
the point, with the prescribed full bilinear coefficient. -/
theorem quadraticMap_hasFDerivAt (t : E) (B : E →L[ℂ] E →L[ℂ] E)
    (hB : ∀ u v : E, B u v = B v u) (L : E ≃L[ℂ] E) (z : E) :
    HasFDerivAt (quadraticMap t B L)
      (L.toContinuousLinearMap - (B (L z)).comp L.toContinuousLinearMap) z := by
  have hq := (B.hasFDerivAt_of_bilinear (L.hasFDerivAt (x := z))
    (L.hasFDerivAt (x := z))).const_smul
    (1 / 2 : ℂ)
  have hd := (L.hasFDerivAt.const_add t).sub hq
  have hcorr : (1 / 2 : ℂ) •
      (B.precompR E (L z) L.toContinuousLinearMap +
        B.precompL E L.toContinuousLinearMap (L z)) =
      (B (L z)).comp L.toContinuousLinearMap := by
    ext v
    change (1 / 2 : ℂ) • (B (L z) (L v) + B (L v) (L z)) = B (L z) (L v)
    rw [hB (L v) (L z)]
    module
  rw [hcorr] at hd
  exact hd

/-- The actual derivative at the center is exactly the original frame. -/
theorem quadraticMap_hasFDerivAt_zero (t : E) (B : E →L[ℂ] E →L[ℂ] E)
    (hB : ∀ u v : E, B u v = B v u) (L : E ≃L[ℂ] E) :
    HasFDerivAt (quadraticMap t B L) L.toContinuousLinearMap 0 := by
  simpa only [map_zero, zero_sub, ContinuousLinearMap.zero_comp, sub_zero] using
    quadraticMap_hasFDerivAt t B hB L 0

variable [CompleteSpace E]

/-- Restricting the inverse-function chart to its complex C1 locus and
the desired open target gives a genuine local biholomorphism. -/
theorem quadraticMap_localBiholomorph (t : E) (B : E →L[ℂ] E →L[ℂ] E)
    (hB : ∀ u v : E, B u v = B v u) (L : E ≃L[ℂ] E)
    {U : Set E} (hU : IsOpen U) (ht : t ∈ U) :
    ∃ χ : OpenPartialHomeomorph E E,
      (χ : E → E) = quadraticMap t B L ∧
      0 ∈ χ.source ∧ χ 0 = t ∧ χ.target ⊆ U ∧
      DifferentiableOn ℂ (χ : E → E) χ.source ∧
      DifferentiableOn ℂ (χ.symm : E → E) χ.target := by
  let f := quadraticMap t B L
  have hf : ContDiff ℂ 1 f := (quadraticMap_contDiff t B L).of_le (by simp)
  have hd : HasFDerivAt f L.toContinuousLinearMap 0 :=
    quadraticMap_hasFDerivAt_zero t B hB L
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd (by norm_num)
  have he0 : (0 : E) ∈ e.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by norm_num)
  have heinv : ContDiffAt ℂ 1 (e.symm : E → E) (e 0) :=
    hf.contDiffAt.to_localInverse hd (by norm_num)
  let e₁ := e.restrContDiff ℂ 1 (by norm_num)
  have he₁0 : (0 : E) ∈ e₁.source := ⟨he0, hf.contDiffAt, heinv⟩
  let χ := e₁.trans (OpenPartialHomeomorph.ofSet U hU)
  have hχ : (χ : E → E) = f := rfl
  have hχinv : (χ.symm : E → E) = e.symm := rfl
  have hχSource : χ.source ⊆ e₁.source := fun _ hx => hx.1
  have hχTarget : χ.target ⊆ e₁.target := fun _ hx => hx.2
  refine ⟨χ, hχ, ⟨he₁0, ?_⟩, quadraticMap_zero t B L, ?_, ?_, ?_⟩
  · change quadraticMap t B L 0 ∈ U
    simpa only [quadraticMap_zero] using ht
  · exact fun _ hx => hx.1
  · exact ((e.contDiffOn_restrContDiff_source (𝕜 := ℂ) (by norm_num : (1 : ℕ∞ω) ≠ ∞)).differentiableOn
      (by norm_num)).mono hχSource
  · exact ((e.contDiffOn_restrContDiff_target (𝕜 := ℂ) (by norm_num : (1 : ℕ∞ω) ≠ ∞)).differentiableOn
      (by norm_num)).mono hχTarget

end LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates
