/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.HorizontalLoopRegularImages
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumZeroSubdivision
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCompactTraceZeros

/-! The normalized trace of a horizontal Jordan leaf is smooth on its finitely many sides. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open Metric Auxiliary.RegularArc

open LowDimensionalTopology.Unproved.Teichmuller

variable {a : ℍ} (C : Path a a)

theorem regular_horizontal_velocity {ψ : ℂ → ℂ} (hC : IsActualHorizontalLeafLoop ψ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ (fun u : ℝ => (C.extend u : ℂ)) t)
    (hd' : deriv (fun u : ℝ => (C.extend u : ℂ)) t ≠ 0)
    (hne : ψ (C.extend t : ℂ) ≠ 0) :
    let f := fun u : ℝ => (C.extend u : ℂ)
    (ψ (f t) * deriv f t ^ 2).im = 0 ∧ 0 < (ψ (f t) * deriv f t ^ 2).re := by
  let f := fun u : ℝ => (C.extend u : ℂ)
  change ψ (f t) ≠ 0 at hne
  have he : f t = (C ⟨t, ht⟩ : ℂ) := by simp only [f, C.extend_apply ht]
  obtain ⟨e, _, hm, ha, hs, hn⟩ := hC.2 ⟨t, ht⟩ (he ▸ hne)
  rw [← he] at hm
  have he' := ha _ hm
  have hsq := hs _ hm
  have hv : deriv e (f t) ≠ 0 := fun h => hne (by rw [← hsq, h, zero_pow (by decide : 2 ≠ 0)])
  have hnear : (fun u => (e (f u)).im) =ᶠ[𝓝 t] fun _ => (e (f t)).im := by
    have ht' : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
    rw [← ht'] at hn
    filter_upwards [(continuous_projIcc.tendsto t).eventually hn] with u hu
    exact hu.2
  have hd₁ := he'.differentiableAt.hasDerivAt.comp t hd.hasDerivAt
  let v := deriv e (f t) * deriv f t
  have hd₂ : HasDerivAt (fun u => (e (f u)).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd₁
  have hi : v.im = 0 := hd₂.unique
    ((hasDerivAt_const t (e (f t)).im).congr_of_eventuallyEq hnear)
  have hvr : (v.re : ℂ) = v := Complex.ext rfl (by simp [hi])
  have hvr' : v.re ≠ 0 := by
    have hv' : v ≠ 0 := mul_ne_zero hv hd'
    exact fun h => hv' (hvr.symm.trans (by simp only [h, Complex.ofReal_zero]))
  change (ψ (f t) * deriv f t ^ 2).im = 0 ∧ 0 < (ψ (f t) * deriv f t ^ 2).re
  rw [← hsq, ← mul_pow]
  change (v ^ 2).im = 0 ∧ 0 < (v ^ 2).re
  rw [← hvr, ← Complex.ofReal_pow]
  exact ⟨Complex.ofReal_im _, sq_pos_of_ne_zero hvr'⟩

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}


theorem loop_arc_horizontal {l : ℝ} (hl : 0 < l)
    (hBV : BoundedVariationOn (fun u : ℝ => (C.extend u : ℂ)) (Icc 0 1))
    (hlen : ∀ x ∈ Icc (0 : ℝ) 1, variationOnFromTo
      (fun u : ℝ => (C.extend u : ℂ)) (Icc 0 1) 0 x = l * x)
    (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      IsActualHorizontalLeafLoop ψ C →
      ∀ s t : unitInterval, s < t → (∀ u ∈ Ioo s t, ψ (C u : ℂ) ≠ 0) →
        IsHorizontalArc ψ (fun u : ℝ => (C.extend u : ℂ)) s t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp ψ hC s t hst hreg x hx
  have hx' := Ioo_subset_Icc_self hx
  have hx₀ : x ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc s.property.1 t.property.2 hx'
  obtain ⟨a, b, r, g, ha, hb, hm, hn, hr, hs, hf, hg⟩ :=
    loop_arc_regular_image C R q hq hp hC s t hst hreg x hx'
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at hn
  have hi : x ∈ Ioo a b := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hn
  obtain ⟨v, hv, hd⟩ := derivative_coordinate hBV hl hlen ha hb hf hr hs
    (fun _ hy => ⟨(hg _ hy).1.of_le (by simp), (hg _ hy).2⟩) hi
  have hru : r x ∈ Icc (r a) (r b) := by
    rw [← ContinuousOn.image_Icc_of_monotoneOn (hi.1.trans hi.2).le hr hs]
    exact mem_image_of_mem _ hm
  let f := fun u : ℝ => (C.extend u : ℂ)
  have hdf : HasDerivAt f (v • deriv g (r x)) x :=
    (((hg _ hru).1.differentiableAt (by simp)).hasDerivAt.scomp x hd).congr_of_eventuallyEq
      (hf.eventuallyEq_of_mem hn)
  have hne : deriv f x ≠ 0 := hdf.deriv.symm ▸ smul_ne_zero hv.ne' (hg _ hru).2
  have hψ : ψ (f x) ≠ 0 := by
    simp only [f, C.extend_apply hx₀]
    exact hreg ⟨x, hx₀⟩ hx
  exact ⟨hdf.differentiableAt, hne, hψ,
    regular_horizontal_velocity C hC hx₀ hdf.differentiableAt hne hψ⟩


end LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
