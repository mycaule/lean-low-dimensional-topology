module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothArcPath
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticSmoothTrans
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic

/-!
# Finite gluing of the actual smooth quadratic arc traces

The first supplied arc is the base of the induction. Each subsequent arc
is concatenated only at its common endpoint with the preceding trace.
Thus no constant initial piece is introduced. Injectivity of the original
path controls the intersections, and the compact-image inverse then gives
the original parameter as an exact continuous monotone clock.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- Two embedded native paths whose traces meet only at their common
endpoint concatenate to an embedded path. -/
theorem native_path_trans_injective_of_intersection
    {a b c : UpperHalfPlane} (α : Path a b) (β : Path b c)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (hinter : Set.range α ∩ Set.range β ⊆ {b}) :
    Function.Injective (α.trans β) := by
  have hmeet (s t : unitInterval) (he : α s = β t) : s = 1 ∧ t = 0 := by
    have hb : α s = b := Set.mem_singleton_iff.mp
      (hinter ⟨Set.mem_range_self s, ⟨t, he.symm⟩⟩)
    exact ⟨hα (hb.trans α.target.symm), hβ (he.symm.trans (hb.trans β.source.symm))⟩
  let left (u : unitInterval) (hu : (u : ℝ) ≤ 1 / 2) : unitInterval :=
    ⟨2 * (u : ℝ), by constructor <;> linarith only [u.property.1, hu]⟩
  let right (u : unitInterval) (hu : 1 / 2 ≤ (u : ℝ)) : unitInterval :=
    ⟨2 * (u : ℝ) - 1, by constructor <;> linarith only [hu, u.property.2]⟩
  have hleft (u : unitInterval) (hu : (u : ℝ) ≤ 1 / 2) :
      (α.trans β) u = α (left u hu) := by
    rw [Path.trans_apply, dite_eq_left hu]
  have hright (u : unitInterval) (hu : 1 / 2 ≤ (u : ℝ)) :
      (α.trans β) u = β (right u hu) := by
    rw [← Path.extend_apply (α.trans β) u.property,
      Path.extend_trans_of_half_le α β hu, Path.extend_apply β (right u hu).property]
  intro s t he
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hleft s hs, hleft t ht] at he
      have hv := congrArg (fun u : unitInterval => (u : ℝ)) (hα he)
      change 2 * (s : ℝ) = 2 * (t : ℝ) at hv
      apply Subtype.ext
      linarith only [hv]
    · rw [hleft s hs, hright t (lt_of_not_ge ht).le] at he
      have hv := congrArg (fun u : unitInterval => (u : ℝ))
        (hmeet (left s hs) (right t (lt_of_not_ge ht).le) he).2
      change 2 * (t : ℝ) - 1 = 0 at hv
      exact (ht (by linarith only [hv])).elim
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hright s (lt_of_not_ge hs).le, hleft t ht] at he
      have hv := congrArg (fun u : unitInterval => (u : ℝ))
        (hmeet (left t ht) (right s (lt_of_not_ge hs).le) he.symm).2
      change 2 * (s : ℝ) - 1 = 0 at hv
      exact (hs (by linarith only [hv])).elim
    · rw [hright s (lt_of_not_ge hs).le, hright t (lt_of_not_ge ht).le] at he
      have hv := congrArg (fun u : unitInterval => (u : ℝ)) (hβ he)
      change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hv
      apply Subtype.ext
      linarith only [hv]

/-- A nonempty finite family of smooth embedded arcs tracing successive
subintervals of one injective path gives a smooth embedded path on their union. -/
theorem native_piecewiseSmooth_injective_path_of_finite_arcs
    {a b : UpperHalfPlane} (γ : Path a b) (hγ : Function.Injective γ)
    (n : ℕ) (τ : Fin (n + 2) → unitInterval) (hτ : StrictMono τ)
    (F : ∀ i : Fin (n + 1), Path (γ (τ i.castSucc)) (γ (τ i.succ)))
    (hF : ∀ i : Fin (n + 1),
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface (F i) ∧
      Function.Injective (F i) ∧
      Set.range (F i) = γ '' Icc (τ i.castSucc) (τ i.succ)) :
    ∃ δ : Path (γ (τ 0)) (γ (τ (Fin.last (n + 1)))),
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
      Function.Injective δ ∧
      Set.range δ = γ '' Icc (τ 0) (τ (Fin.last (n + 1))) := by
  induction n with
  | zero =>
      exact ⟨F 0, (hF 0).1, (hF 0).2.1, (hF 0).2.2⟩
  | succ n ih =>
      let ρ : Fin (n + 2) → unitInterval := fun i => τ i.castSucc
      have hρ : StrictMono ρ := hτ.comp Fin.strictMono_castSucc
      let G : ∀ i : Fin (n + 1), Path (γ (ρ i.castSucc)) (γ (ρ i.succ)) :=
        fun i => F i.castSucc
      have hG (i : Fin (n + 1)) :
          HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface (G i) ∧
          Function.Injective (G i) ∧
          Set.range (G i) = γ '' Icc (ρ i.castSucc) (ρ i.succ) := hF i.castSucc
      obtain ⟨α, hαsm, hαi, hαtrace⟩ := ih ρ hρ G hG
      let β := F (Fin.last (n + 1))
      have hβsm : HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface β :=
        (hF (Fin.last (n + 1))).1
      have hβi : Function.Injective β := (hF (Fin.last (n + 1))).2.1
      have hβtrace : Set.range β =
          γ '' Icc (ρ (Fin.last (n + 1))) (τ (Fin.last (n + 2))) :=
        (hF (Fin.last (n + 1))).2.2
      have hinter : Set.range α ∩ Set.range β ⊆ {γ (ρ (Fin.last (n + 1)))} := by
        intro z hz
        rw [hαtrace] at hz
        obtain ⟨s, hs, hsz⟩ := hz.1
        have hzβ : z ∈ γ '' Icc (ρ (Fin.last (n + 1))) (τ (Fin.last (n + 2))) := by
          rw [← hβtrace]
          exact hz.2
        obtain ⟨t, ht, htz⟩ := hzβ
        have hst : s = t := hγ (hsz.trans htz.symm)
        have hjs : ρ (Fin.last (n + 1)) ≤ s := by simpa only [hst] using ht.1
        have hsj : s = ρ (Fin.last (n + 1)) := le_antisymm hs.2 hjs
        exact Set.mem_singleton_iff.mpr (hsz.symm.trans (congrArg γ hsj))
      refine ⟨α.trans β, hαsm.trans hβsm,
        native_path_trans_injective_of_intersection α β hαi hβi hinter, ?_⟩
      refine (Path.trans_range α β).trans ?_
      rw [hαtrace, hβtrace, ← Set.image_union]
      change γ '' (Icc (τ 0) (τ (Fin.last (n + 1)).castSucc) ∪
        Icc (τ (Fin.last (n + 1)).castSucc) (τ (Fin.last (n + 2)))) =
        γ '' Icc (τ 0) (τ (Fin.last (n + 2)))
      rw [Set.Icc_union_Icc_eq_Icc
        (hτ.monotone (Fin.zero_le (Fin.last (n + 1)).castSucc))
        (hτ.monotone (Fin.le_last (Fin.last (n + 1)).castSucc))]

/-- Finite actual arcs from the first endpoint to the last give a smooth
non-pausing carrier and the exact original increasing parameter clock. -/
theorem native_smooth_trace_of_finite_same_trace_arcs
    {a b : UpperHalfPlane} (γ : Path a b) (hγ : Function.Injective γ)
    (n : ℕ) (τ : Fin (n + 2) → unitInterval) (hτ : StrictMono τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ (Fin.last (n + 1)) = 1)
    (F : ∀ i : Fin (n + 1), Path (γ (τ i.castSucc)) (γ (τ i.succ)))
    (hF : ∀ i : Fin (n + 1),
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface (F i) ∧
      Function.Injective (F i) ∧
      Set.range (F i) = γ '' Icc (τ i.castSucc) (τ i.succ)) :
    ∃ δ : Path a b,
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
      NativePathHasNoPause δ ∧
      ∃ (σ : unitInterval → unitInterval) (hσ : Continuous σ)
        (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
        Monotone σ ∧ γ = δ.reparam σ hσ hσ0 hσ1 := by
  obtain ⟨κ, hκsm, hκi, hκtrace⟩ :=
    native_piecewiseSmooth_injective_path_of_finite_arcs γ hγ n τ hτ F hF
  have ha : a = γ (τ 0) := by rw [hτ0, γ.source]
  have hb : b = γ (τ (Fin.last (n + 1))) := by rw [hτ1, γ.target]
  let δ : Path a b := κ.cast ha hb
  have hδsm : HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ := hκsm
  have hδi : Function.Injective δ := hκi
  have hI : Icc (0 : unitInterval) 1 = Set.univ := by
    ext u
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    exact u.property
  have htrace : Set.range γ = Set.range δ := by
    change Set.range γ = Set.range κ
    rw [hκtrace, hτ0, hτ1, hI, Set.image_univ]
  obtain ⟨σ, hσ, hσ0, hσ1, hmono, hγeq⟩ :=
    native_injective_same_trace_monotone_reparam γ δ hγ hδi htrace
  exact ⟨δ, hδsm, nativePathHasNoPause_of_injective δ hδi,
    σ, hσ, hσ0, hσ1, hmono.monotone, hγeq⟩

end LowDimensionalTopology.Geometry.Teichmuller
