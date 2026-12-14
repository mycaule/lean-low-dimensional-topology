module

public import LowDimensionalTopology.Geometry.Teichmuller.DECoverDescent
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothPath
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual native paths and clocks from smooth arcs

A smooth complex arc whose trace stays in the upper half-plane is an actual
one-piece smooth path in the original native atlas. An injective path with
the same trace and endpoints as another injective path supplies its exact
continuous increasing reparametrization through the compact-image inverse.

These are the path and clock steps used when assembling the finitely many
regular and zero-endpoint quadratic arcs. They impose no speed assumption.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

private theorem smoothArc_native_chart (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    chartAt ℂ x = UpperHalfPlane.ofComplex.symm := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  exact Set.mem_singleton_iff.mp hx

/-- A supplied smooth embedded complex arc in the upper half-plane gives
an actual path with one smooth piece in the original native chart. -/
theorem exists_native_piecewiseSmooth_path_of_complex_arc
    {a b : UpperHalfPlane} {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 1)) (hci : InjOn c (Icc 0 1))
    (hc0 : c 0 = (a : ℂ)) (hc1 : c 1 = (b : ℂ))
    (hupper : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im) :
    ∃ δ : Path a b,
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
      Function.Injective δ ∧ ∀ t : unitInterval, (δ t : ℂ) = c (t : ℝ) := by
  have hIm (u : unitInterval) : 0 < (c (u : ℝ)).im := hupper u u.property
  have hcont : Continuous (fun u : unitInterval => c (u : ℝ)) :=
    hc.continuousOn.comp_continuous continuous_subtype_val (fun u => u.property)
  let δ : Path a b :=
    ⟨⟨fun u => ⟨c (u : ℝ), hIm u⟩, hcont.upperHalfPlaneMk hIm⟩,
      by apply UpperHalfPlane.coe_injective; exact hc0,
      by apply UpperHalfPlane.coe_injective; exact hc1⟩
  have hδcoe (u : unitInterval) : (δ u : ℂ) = c (u : ℝ) := rfl
  have hext (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (δ.extend u : ℂ) = c u := by
    rw [δ.extend_apply hu]
    exact hδcoe ⟨u, hu⟩
  refine ⟨δ, ?_, ?_, hδcoe⟩
  · let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    let τ : Fin 2 → ℝ := fun i => (i.val : ℝ)
    have hτ : StrictMono τ := by
      intro i j hij
      change (i.val : ℝ) < (j.val : ℝ)
      exact_mod_cast (show i.val < j.val from hij)
    refine ⟨1, τ, fun _ => a, by norm_num [τ], by norm_num [τ, Fin.last], hτ, ?_, ?_⟩
    · intro i
      rw [smoothArc_native_chart]
      change δ.extend '' Icc (τ i.castSucc) (τ i.succ) ⊆ Set.univ
      exact Set.subset_univ _
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      have hcut0 : τ ((0 : Fin 1).castSucc) = 0 := by norm_num [τ]
      have hcut1 : τ ((0 : Fin 1).succ) = 1 := by norm_num [τ]
      rw [hcut0, hcut1]
      change ContDiffOn ℝ ∞ (fun v : ℝ => chartAt ℂ a (δ.extend v)) (Icc 0 1)
      rw [smoothArc_native_chart]
      exact hc.congr (fun u hu => hext u hu)
  · intro s t he
    apply Subtype.ext
    exact hci s.property t.property (congrArg UpperHalfPlane.coe he)

/-- Preserve the literal trace and endpoints when turning a local complex
arc into an original native smooth path. This also covers reversed zero tails. -/
theorem exists_native_piecewiseSmooth_path_of_same_trace_arc
    {F : ℝ → UpperHalfPlane} {s t : ℝ} {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ ∞ c (Icc 0 1)) (hci : InjOn c (Icc 0 1))
    (hc0 : c 0 = (F s : ℂ)) (hc1 : c 1 = (F t : ℂ))
    (htrace : c '' Icc (0 : ℝ) 1 = (fun u : ℝ => (F u : ℂ)) '' Icc s t) :
    ∃ δ : Path (F s) (F t),
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
      Function.Injective δ ∧ Set.range δ = F '' Icc s t := by
  have hupper (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : 0 < (c v).im := by
    have hmem : c v ∈ c '' Icc (0 : ℝ) 1 := ⟨v, hv, rfl⟩
    rw [htrace] at hmem
    obtain ⟨u, _hu, he⟩ := hmem
    rw [← he]
    exact (F u).im_pos
  obtain ⟨δ, hδsm, hδi, hδcoe⟩ :=
    exists_native_piecewiseSmooth_path_of_complex_arc hc hci hc0 hc1 hupper
  refine ⟨δ, hδsm, hδi, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    have hmem : c (v : ℝ) ∈ c '' Icc (0 : ℝ) 1 := ⟨v, v.property, rfl⟩
    rw [htrace] at hmem
    obtain ⟨u, hu, he⟩ := hmem
    exact ⟨u, hu, UpperHalfPlane.coe_injective (he.trans (hδcoe v).symm)⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hmem : (F u : ℂ) ∈ (fun v : ℝ => (F v : ℂ)) '' Icc s t := ⟨u, hu, rfl⟩
    rw [← htrace] at hmem
    obtain ⟨v, hv, he⟩ := hmem
    exact ⟨⟨v, hv⟩, UpperHalfPlane.coe_injective ((hδcoe ⟨v, hv⟩).trans he)⟩

/-- The compact-image inverse recovers the exact increasing clock between
two injective native paths with the same endpoints and literal trace. -/
theorem native_injective_same_trace_monotone_reparam
    {a b : UpperHalfPlane} (γ δ : Path a b)
    (hγi : Function.Injective γ) (hδi : Function.Injective δ)
    (htrace : Set.range γ = Set.range δ) :
    ∃ (σ : unitInterval → unitInterval) (hσ : Continuous σ)
      (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
      StrictMono σ ∧ γ = δ.reparam σ hσ hσ0 hσ1 := by
  let hemb := (δ.continuous.isClosedEmbedding hδi).isEmbedding
  let e : unitInterval ≃ₜ Set.range δ := hemb.toHomeomorph
  have hecoe (u : unitInterval) : (e u : UpperHalfPlane) = δ u :=
    hemb.toHomeomorph_apply_coe u
  let B : unitInterval → Set.range δ := fun u =>
    ⟨γ u, htrace ▸ Set.mem_range_self u⟩
  have hBc : Continuous B := by
    apply Continuous.subtype_mk
    exact γ.continuous
  let σ : unitInterval → unitInterval := fun u => e.symm (B u)
  have hσ : Continuous σ := e.symm.continuous.comp hBc
  have hpoint (u : unitInterval) : δ (σ u) = γ u := by
    calc
      δ (σ u) = (e (e.symm (B u)) : UpperHalfPlane) := (hecoe (σ u)).symm
      _ = (B u : UpperHalfPlane) := congrArg Subtype.val (e.apply_symm_apply (B u))
      _ = γ u := rfl
  have hσ0 : σ 0 = 0 := by
    apply hδi
    rw [hpoint, γ.source, δ.source]
  have hσ1 : σ 1 = 1 := by
    apply hδi
    rw [hpoint, γ.target, δ.target]
  have hσi : Function.Injective σ := by
    intro s t he
    apply hγi
    rw [← hpoint s, ← hpoint t, he]
  have hσmono : Monotone σ := by
    intro s t hst
    by_contra h
    have hlt : σ t < σ s := lt_of_not_ge h
    have hmem : σ t ∈ Icc (σ 0) (σ s) := by
      rw [hσ0]
      exact ⟨(σ t).property.1, hlt.le⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc
      (show (0 : unitInterval) ≤ s from s.property.1) hσ.continuousOn hmem
    have hrt : r = t := hσi he
    have hts : t ≤ s := hrt ▸ hr.2
    exact hlt.ne (congrArg σ (le_antisymm hts hst))
  refine ⟨σ, hσ, hσ0, hσ1, hσmono.strictMono_of_injective hσi, ?_⟩
  apply Path.ext
  funext u
  exact (hpoint u).symm

end LowDimensionalTopology.Geometry.Teichmuller
