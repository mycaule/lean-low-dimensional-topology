/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreAtlas

/-! The implicit differential at ramification points and the reciprocal coordinate change. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter}

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f g : X → ℂ} {p : X}

abbrev d (f : X → ℂ) (p : X) : TangentSpace 𝓘(ℂ) p →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f p

theorem d_germ (h : f =ᶠ[𝓝 p] g) : d f p = d g p := by
  exact h.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))

theorem d_chain {F : ℂ → ℂ} {b : ℂ} (hF : HasDerivAt F b (f p))
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    d (F ∘ f) p = b • d f p := by
  unfold d
  rw [mfderiv_comp p (mdifferentiableAt_iff_differentiableAt.mpr hF.differentiableAt) hf,
    mfderiv_eq_fderiv, hF.hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  exact mul_comm (d f p v) b

theorem implicit_derivative (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g p)
    (he : (fun z : ℂ => z ^ 2) ∘ g =ᶠ[𝓝 p] cubic l ∘ f) :
    (2 * g p) • d g p = slope l (f p) • d f p := by
  have h2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * g p) (g p) := by
    simpa using! (hasDerivAt_id' (g p)).pow 2
  rw [← d_chain h2 hg, ← d_chain (hasDerivAt_cubic _) hf]
  exact d_germ he

theorem reciprocal_derivative (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (h0 : f p ≠ 0) (he : g =ᶠ[𝓝 p] (fun z : ℂ => l.val / z) ∘ f) :
    d g p = (-l.val / (f p)^2) • d f p := by
  rw [d_germ he]
  apply d_chain _ hf
  simpa using! (hasDerivAt_const (f p) l.val).div (hasDerivAt_id' (f p)) h0

end

variable (J : Reciprocal l) {r : Map l} {p : Cmp l}

theorem patch_apply {a : LegendreAffineCurve l} (ha : r p = ↑a)
    (F : LegendreAffineCurve l → ℂ) : patch r F p = F a := by
  rw [patch, ha, inc_symm]

theorem patch_cubic (r : Map l) (p : Cmp l) : patch r W p ^ 2 = cubic l (patch r Z p) :=
  ((inc l).symm (r p)).property

theorem patch_implicit (hr : r = 1 ∨ r = J.j) (hp : r p ≠ OnePoint.infty) :
    let := (atlas J).toChartedSpace
    (2 * patch r W p) • d (patch r W) p = slope l (patch r Z p) • d (patch r Z) p := by
  let := (atlas J).toChartedSpace
  obtain ⟨hz, hw⟩ := patch_mdiff J hr hp
  exact implicit_derivative hz hw (Eventually.of_forall (patch_cubic r))

theorem patch_open (r : Map l) : IsOpen {p | r p ≠ OnePoint.infty} := by
  have h : {p : Cmp l | p ≠ OnePoint.infty} = range OnePoint.some := by
    ext x
    exact OnePoint.ne_infty_iff_exists
  exact (show IsOpen {p : Cmp l | p ≠ OnePoint.infty} by
    rw [h]; exact OnePoint.isOpenEmbedding_coe.isOpen_range).preimage r.continuous

theorem on_overlap (hp : p ≠ OnePoint.infty) (hJ : J.j p ≠ OnePoint.infty) :
    patch (1 : Map l) Z p ≠ 0 ∧ patch J.j Z p = l.val / patch (1 : Map l) Z p ∧
      patch J.j W p = l.val * patch (1 : Map l) W p / (patch (1 : Map l) Z p)^2 := by
  obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hn : Z a ≠ 0 := fun h => hJ (J.zero a h)
  obtain ⟨b, he, hz, hw⟩ := J.coe a hn
  simp only [patch, show (1 : Map l) ↑a = ↑a from rfl, he, inc_symm]
  exact ⟨hn, hz, hw⟩

end LowDimensionalTopology.Geometry.Surfaces.Legendre
