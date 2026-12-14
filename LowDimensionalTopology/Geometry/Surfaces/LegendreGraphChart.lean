/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import LowDimensionalTopology.Geometry.Surfaces.OriginalLegendreIntegralData
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifold

/-! Local coordinates of the nonsingular affine cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter}


/-- Two-sided inverse germs give an actual open chart after shrinking both domains. -/
theorem chart_of_inverse {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {g : ℂ → X} {a : X}
    (hf : Continuous f) (hs : ∀ᶠ x in 𝓝 a, g (f x) = x)
    (ht : ∀ᶠ z in 𝓝 (f a), f (g z) = z ∧ ContinuousAt g z) :
    ∃ e : OpenPartialHomeomorph X ℂ, a ∈ e.source ∧ ⇑e = f ∧ ⇑e.symm = g := by
  let s := interior {x | g (f x) = x}
  let t := interior {z | f (g z) = z ∧ ContinuousAt g z}
  have hsa : a ∈ s := mem_interior_iff_mem_nhds.mpr hs
  have hta : f a ∈ t := mem_interior_iff_mem_nhds.mpr ht
  have hs' (x : X) (hx : x ∈ s) : g (f x) = x := interior_subset hx
  have ht' (z : ℂ) (hz : z ∈ t) : f (g z) = z ∧ ContinuousAt g z := interior_subset hz
  have hc : ContinuousOn g t := fun z hz => (ht' z hz).2.continuousWithinAt
  let e : OpenPartialHomeomorph X ℂ :=
    { toFun := f
      invFun := g
      source := s ∩ f ⁻¹' t
      target := t ∩ g ⁻¹' s
      map_source' := fun x hx => ⟨hx.2, by change g (f x) ∈ s; rw [hs' x hx.1]; exact hx.1⟩
      map_target' := fun z hz => ⟨hz.2, by change f (g z) ∈ t; rw [(ht' z hz.1).1]; exact hz.1⟩
      left_inv' := fun x hx => hs' x hx.1
      right_inv' := fun z hz => (ht' z hz.1).1
      open_source := isOpen_interior.inter (isOpen_interior.preimage hf)
      open_target := hc.isOpen_inter_preimage isOpen_interior isOpen_interior
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hc.mono inter_subset_left }
  exact ⟨e, ⟨hsa, hta⟩, rfl, rfl⟩

/-- Construct a graph chart on the locus f(x) = g(y) by inverting g. -/
theorem graph_chart {X : Type*} [TopologicalSpace X]
    (x y : X → ℂ) (f g : ℂ → ℂ)
    (hx : Continuous x) (hy : Continuous y)
    (he : ∀ a, f (x a) = g (y a))
    (hxy : ∀ a b, x a = x b → y a = y b → a = b)
    (hex : ∀ z w, f z = g w → ∃ a, x a = z ∧ y a = w)
    (hc : ∀ (b : ℂ → X) z, ContinuousAt (x ∘ b) z → ContinuousAt (y ∘ b) z → ContinuousAt b z)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (a : X) (ha : deriv g (y a) ≠ 0) :
    ∃ e : OpenPartialHomeomorph X ℂ, a ∈ e.source ∧ ⇑e = x ∧
      AnalyticAt ℂ (y ∘ e.symm) (e a) := by
  let i := (hg (y a)).hasStrictDerivAt.localInverse g _ _ ha
  have hi : AnalyticAt ℂ i (g (y a)) := (hg _).analyticAt_localInverse ha
  have hri : ∀ᶠ z in 𝓝 (g (y a)), g (i z) = z :=
    (hg _).hasStrictDerivAt.eventually_right_inverse ha
  have hli : ∀ᶠ w in 𝓝 (y a), i (g w) = w :=
    (hg _).hasStrictDerivAt.eventually_left_inverse ha
  let w := i ∘ f
  have hw : AnalyticAt ℂ w (x a) := (show AnalyticAt ℂ i (f (x a)) by rw [he]; exact hi).comp (hf _)
  have hs : ∀ᶠ z in 𝓝 (x a), f z = g (w z) := by
    have ht : Tendsto f (𝓝 (x a)) (𝓝 (g (y a))) := he a ▸ (hf (x a)).continuousAt
    exact (ht.eventually hri).mono fun _ h => h.symm
  classical
  let b (z : ℂ) := if h : f z = g (w z) then (hex z (w z) h).choose else a
  have hb : ∀ᶠ z in 𝓝 (x a), x (b z) = z ∧ y (b z) = w z := by
    filter_upwards [hs] with z hz
    simp only [b, dite_eq_left hz]
    exact (hex z (w z) hz).choose_spec
  have h1 : ∀ᶠ t in 𝓝 a, b (x t) = t := by
    filter_upwards [hx.continuousAt.eventually hb, hy.continuousAt.eventually hli] with t ht ht'
    apply hxy _ _ ht.1
    rw [ht.2, show w (x t) = i (g (y t)) by rw [← he]; rfl, ht']
  have h2 : ∀ᶠ z in 𝓝 (x a), x (b z) = z ∧ ContinuousAt b z := by
    filter_upwards [eventually_eventually_nhds.mpr hb, hw.eventually_analyticAt] with z hz hz'
    exact ⟨hz.self_of_nhds.1, hc b z (continuousAt_id.congr (hz.mono fun _ h => h.1.symm))
      (hz'.continuousAt.congr (hz.mono fun _ h => h.2.symm))⟩
  obtain ⟨e, he', hex', hey⟩ := chart_of_inverse hx h1 h2
  exact ⟨e, he', hex', by rw [hey, hex']; exact hw.congr (hb.mono fun _ h => h.2.symm)⟩

end LowDimensionalTopology.Geometry.Surfaces.Legendre
