/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredNaturalChartData

/-! Affine changes of measured coordinates from local plaque equivalence and true arc masses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


variable {p : X} {U V : Set X} {u v : X → ℝ} {f : X ≃ₜ X} {a : ℝ}

theorem trivial_homothety (F : SingularMeasuredFoliation R) :
    IsMeasuredFoliationHomothety F (Homeomorph.refl X) 1 := by
  refine ⟨zero_lt_one, by simp, ?_, fun α => ⟨α, fun _ => rfl⟩, fun β => ⟨β, fun _ => rfl⟩, ?_⟩
  · intro y hy
    obtain ⟨e, he, hem⟩ := F.atlas.cover y hy
    exact ⟨e, he, e, he, e.source, e.open_source, hem, fun _ hz => ⟨hz, hz⟩, fun _ _ _ _ => Iff.rfl⟩
  · intro α β he
    have hm := F.transverse.reparametrize α β (Homeomorph.refl _) he
    simpa using hm

theorem PlaqueKey.local (hu : PlaqueKey F u U) (hU : U ∈ 𝓝 p) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ F.atlas.charts) (hp : p ∈ e.source) :
    ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W, u x = u y ↔ (e x).im = (e y).im := by
  obtain ⟨d, hd, V, hv, hs, hkey⟩ := hu _ (mem_of_mem_nhds hU)
  rw [nhdsWithin_eq_nhds.mpr hU] at hv
  obtain ⟨W, ho, hW, _, h⟩ := F.atlas.compatible _ hd _ he p ⟨hs (mem_of_mem_nhds hv), hp⟩
  exact ⟨_, inter_mem hv (ho.mem_nhds hW), fun _ hx _ hy =>
    (hkey _ hx.1 _ hy.1).symm.trans (h _ hx.2 _ hy.2)⟩

theorem PlaqueKey.regular (hu : PlaqueKey F u U) (hp : p ∈ U) : p ∉ F.atlas.singular := by
  obtain ⟨e, he, _, hv, hs, _⟩ := hu p hp
  exact F.atlas.chart_regular _ he (hs (mem_of_mem_nhdsWithin hp hv))

theorem local_fibers (hf : IsMeasuredFoliationHomothety F f a)
    (hu : PlaqueKey F u U) (hv : PlaqueKey F v V)
    (hU : U ∈ 𝓝 p) (hV : V ∈ 𝓝 (f p)) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∩ f ⁻¹' V ∧
      ∀ x ∈ W, ∀ y ∈ W, u x = u y ↔ v (f x) = v (f y) := by
  obtain ⟨e, he, d, hd, W, ho, hp, hs, heq⟩ :=
    hf.2.2.1 p (hu.regular (mem_of_mem_nhds hU))
  obtain ⟨A, hA, h₁⟩ := hu.local hU he (hs hp).1
  obtain ⟨B, hB, h₂⟩ := hv.local hV hd (hs hp).2
  refine ⟨_, inter_mem (inter_mem hU (f.continuous.continuousAt.preimage_mem_nhds hV))
    (inter_mem (ho.mem_nhds hp) (inter_mem hA (f.continuous.continuousAt.preimage_mem_nhds hB))),
    inter_subset_left, ?_⟩
  exact fun _ hx _ hy => (h₁ _ hx.2.2.1 _ hy.2.2.1).trans ((heq _ hx.2.1 _ hy.2.1).trans
    (h₂ _ hx.2.2.2 _ hy.2.2.2).symm)

theorem chord_law (hf : IsMeasuredFoliationHomothety F f a)
    (hu : Calibrated F u U) (hv : Calibrated F v V)
    {W : Set X} (hs : W ⊆ U ∩ f ⁻¹' V)
    (h : ∀ x ∈ W, ∀ y ∈ W, u x = u y ↔ v (f x) = v (f y))
    (c : unitInterval → X) (hc : Continuous c) (hm : ∀ t, c t ∈ W)
    (hi : Function.Injective (u ∘ c)) :
    |v (f (c 1)) - v (f (c 0))| = a * |u (c 1) - u (c 0)| := by
  obtain ⟨α, hα⟩ := hu.1.exists_arc c hc (fun t => (hs (hm t)).1) hi
  obtain ⟨β, hβ⟩ := hf.2.2.2.1 α
  have hβ' (t) : β.curve t = f (c t) := by rw [hβ, hα]
  have hma : mass F α = |u (c 1) - u (c 0)| := by
    rw [hu.2 α (fun t => hα t ▸ (hs (hm t)).1) (by
      rw [show (α.curve : unitInterval → X) = c from funext hα]
      exact hi), hα, hα]
  have hmb : mass F β = |v (f (c 1)) - v (f (c 0))| := by
    rw [hv.2 β (fun t => by rw [hβ']; exact (hs (hm t)).2) (by
      intro x y hxy
      simp only [Function.comp_apply, hβ'] at hxy
      exact hi ((h _ (hm x) _ (hm y)).mpr hxy)), hβ', hβ']
  rw [← hmb, mass_image hf α β hβ, hma]


end LowDimensionalTopology.Geometry.Teichmuller.Measured
