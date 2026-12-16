module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeArcLengthParameter
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The common monotone arc of two original native paths

The first path's natural parametrization is an injective Lipschitz arc.
Its inverse on the compact image supplies the second continuous clock.
The second path's interval fibers and fixed endpoints make that clock
monotone by the intermediate value theorem. Both original parametrizations
and their possible constant intervals are retained in the factorizations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Two native Lipschitz paths with interval fibers and the same image
factor through one injective Lipschitz arc by continuous monotone clocks. -/
theorem nativeCommonMonotoneArc :
    ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
      (∃ K : NNReal, LipschitzOnWith K (fun u : ℝ => (α.extend u : ℂ)) (Icc 0 1)) →
      (∃ K : NNReal, LipschitzOnWith K (fun u : ℝ => (β.extend u : ℂ)) (Icc 0 1)) →
      NativePathHasIntervalFibers α → NativePathHasIntervalFibers β →
      Set.range α = Set.range β →
      ∃ (κ : Path a b) (K : NNReal) (σ τ : unitInterval → unitInterval)
        (hσ : Continuous σ) (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
        (hτ : Continuous τ) (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1),
        Function.Injective κ ∧
        LipschitzOnWith K (fun u : ℝ => (κ.extend u : ℂ)) (Icc 0 1) ∧
        Monotone σ ∧ Monotone τ ∧
        α = κ.reparam σ hσ hσ0 hσ1 ∧ β = κ.reparam τ hτ hτ0 hτ1 := by
  classical
  intro a b α β hab hαLip _hβLip hαFib hβFib hRange
  obtain ⟨κ, K, σ, hσ, hσ0, hσ1, hκinj, hK, hσmono, hαEq⟩ :=
    native_path_injective_arclength_parameter α hab hαLip hαFib
  have hβRange : Set.range β = Set.range κ := by
    rw [← hRange, hαEq, Path.range_reparam]
  let hemb := (κ.continuous.isClosedEmbedding hκinj).isEmbedding
  let e : unitInterval ≃ₜ Set.range κ := hemb.toHomeomorph
  have hecoe (u : unitInterval) : (e u : UpperHalfPlane) = κ u :=
    hemb.toHomeomorph_apply_coe u
  let B : unitInterval → Set.range κ := fun u =>
    ⟨β u, hβRange ▸ Set.mem_range_self u⟩
  have hBc : Continuous B := by
    apply Continuous.subtype_mk
    exact β.continuous
  let τ : unitInterval → unitInterval := fun u => e.symm (B u)
  have hτ : Continuous τ := e.symm.continuous.comp hBc
  have hβPoint (u : unitInterval) : κ (τ u) = β u := by
    calc
      κ (τ u) = (e (e.symm (B u)) : UpperHalfPlane) := (hecoe (τ u)).symm
      _ = (B u : UpperHalfPlane) := congrArg Subtype.val (e.apply_symm_apply (B u))
      _ = β u := rfl
  have hτ0 : τ 0 = 0 := by
    apply hκinj
    rw [hβPoint, β.source, κ.source]
  have hτ1 : τ 1 = 1 := by
    apply hκinj
    rw [hβPoint, β.target, κ.target]
  have hτmono : Monotone τ := by
    intro s t hst
    by_contra h
    have hlt : τ t < τ s := lt_of_not_ge h
    have hmem : τ t ∈ Icc (τ 0) (τ s) := by
      rw [hτ0]
      exact ⟨(τ t).property.1, hlt.le⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc
      (show (0 : unitInterval) ≤ s from s.property.1) hτ.continuousOn hmem
    have hrs : β r = β t := by
      rw [← hβPoint r, ← hβPoint t, he]
    have hsval : β s = β r := hβFib r t (hr.2.trans hst) hrs s ⟨hr.2, hst⟩
    have hsame : τ s = τ t := hκinj
      ((hβPoint s).trans (hsval.trans (hrs.trans (hβPoint t).symm)))
    exact hlt.ne hsame.symm
  refine ⟨κ, K, σ, τ, hσ, hσ0, hσ1, hτ, hτ0, hτ1,
    hκinj, hK, hσmono, hτmono, hαEq, ?_⟩
  apply Path.ext
  funext u
  exact (hβPoint u).symm

end LowDimensionalTopology.Geometry.Teichmuller
