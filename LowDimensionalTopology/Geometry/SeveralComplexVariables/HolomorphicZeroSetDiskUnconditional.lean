/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.SeveralComplexVariables.HolomorphicPlaneZeroSetDisk
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# An actual holomorphic disk in the original scalar zero set

Two original coordinates determine an affine complex plane through a given
zero. The two-coordinate disk theorem applies to the inverse image of the
same original open domain, and the affine inclusion retains the original
scalar function and produces an injective disk in its actual zero set.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.SeveralComplexVariables

/-- A nonempty proper scalar analytic zero set in finite complex dimension
at least two contains an injective analytic unit disk in the same domain. -/
theorem holomorphicZeroSetContainsDisk :
    ∀ (n : ℕ), 2 ≤ n → ∀ (D : Set (Fin n → ℂ)),
      IsOpen D → IsPreconnected D → ∀ (g : (Fin n → ℂ) → ℂ),
        AnalyticOnNhd ℂ g D →
        (∃ z ∈ D, g z = 0) →
        (∃ z ∈ D, g z ≠ 0) →
        ∃ γ : ℂ → (Fin n → ℂ),
          AnalyticOnNhd ℂ γ (Metric.ball (0 : ℂ) 1) ∧
          Set.InjOn γ (Metric.ball (0 : ℂ) 1) ∧
          Set.MapsTo γ (Metric.ball (0 : ℂ) 1) {z | z ∈ D ∧ g z = 0} := by
  classical
  intro n hn D hD _hDc g hg hzero _hproper
  obtain ⟨p, hp, hgp⟩ := hzero
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i, j] at hv
    omega
  let T : ((Fin 1 → ℂ) × ℂ) → (Fin n → ℂ) :=
    fun q l => if l = i then q.1 0 else if l = j then q.2 else p l
  have hTinj : Function.Injective T := by
    intro q s hqs
    apply Prod.ext
    · funext l
      have hl : l = (0 : Fin 1) := Subsingleton.elim _ _
      subst l
      have hi := congrFun hqs i
      simpa [T] using hi
    · have hj := congrFun hqs j
      simpa [T, hij.symm] using hj
  have hTanalytic (q : (Fin 1 → ℂ) × ℂ) : AnalyticAt ℂ T q := by
    apply AnalyticAt.pi
    intro l
    by_cases hli : l = i
    · simp only [ite_eq_left hli]
      exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1) :
        (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt q.1).comp
          ((ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ).analyticAt q)
    · by_cases hlj : l = j
      · simp only [ite_eq_right hli, ite_eq_left hlj]
        exact (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).analyticAt q
      · simp only [ite_eq_right hli, ite_eq_right hlj]
        exact analyticAt_const
  have hTcontinuous : Continuous T :=
    continuous_iff_continuousAt.mpr (fun q => (hTanalytic q).continuousAt)
  let U : Set ((Fin 1 → ℂ) × ℂ) := T ⁻¹' D
  let p₀ : (Fin 1 → ℂ) × ℂ := (fun _ => p i, p j)
  have hTp : T p₀ = p := by
    funext l
    by_cases hli : l = i
    · subst l
      simp [T, p₀]
    · by_cases hlj : l = j
      · subst l
        simp [T, p₀, hij.symm]
      · simp [T, hli, hlj]
  have hU : IsOpen U := hD.preimage hTcontinuous
  have hcomp : AnalyticOnNhd ℂ (g ∘ T) U :=
    fun q hq => (hg (T q) hq).comp (hTanalytic q)
  have hzeroU : ∃ q ∈ U, (g ∘ T) q = 0 := by
    refine ⟨p₀, ?_, ?_⟩
    · change T p₀ ∈ D
      rwa [hTp]
    · change g (T p₀) = 0
      rwa [hTp]
  obtain ⟨γ, hγ, hγinj, hγmaps⟩ := holomorphic_plane_zero_set_contains_disk hU hcomp hzeroU
  refine ⟨T ∘ γ, ?_, ?_, ?_⟩
  · intro z hz
    exact (hTanalytic (γ z)).comp (hγ z hz)
  · intro z hz w hw heq
    exact hγinj hz hw (hTinj heq)
  · intro z hz
    exact hγmaps hz

end LowDimensionalTopology.Geometry.SeveralComplexVariables
