/-
Copyright (c) 2026 The PaperLib contributors and the gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from google-deepmind/formal-papers, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Analysis/Calculus/AnalyticImplicit.lean, implicitProdEquiv and
AnalyticAt.exists_analyticOnNhd_implicit. Original source:
https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Calculus/AnalyticImplicit.lean
Only the complex analytic local implicit-function construction is retained.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! An analytic implicit function at the origin from an invertible vertical derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private def implicitProdEquiv (D : E × F →L[ℂ] F) (L : F ≃L[ℂ] F)
    (hL : D ∘L ContinuousLinearMap.inr ℂ E F = (L : F →L[ℂ] F)) :
    (E × F) ≃L[ℂ] (E × F) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℂ E F).prod D)
    ((ContinuousLinearMap.fst ℂ E F).prod
      ((L.symm : F →L[ℂ] F) ∘L
        (ContinuousLinearMap.snd ℂ E F -
          D ∘L ContinuousLinearMap.inl ℂ E F ∘L ContinuousLinearMap.fst ℂ E F)))
    (fun p => by
      rcases p with ⟨dx, dy⟩
      have hsplit : (dx, dy) = (dx, (0 : F)) + ((0 : E), dy) := by ext <;> simp
      have h2 : D ((0 : E), dy) = L dy := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearEquiv.coe_coe] using DFunLike.congr_fun hL dy
      have hD : D (dx, dy) = D (dx, 0) + L dy := by rw [hsplit, map_add, h2]
      ext
      · rfl
      · simp [hD])
    (fun p => by
      rcases p with ⟨dx, dz⟩
      let w : F := L.symm (dz - D (dx, 0))
      have hsplit : (dx, w) = (dx, (0 : F)) + ((0 : E), w) := by ext <;> simp
      have h2 : D ((0 : E), w) = dz - D (dx, 0) := by
        simpa [ContinuousLinearMap.inr_apply, w] using DFunLike.congr_fun hL w
      have hD : D (dx, w) = dz := by rw [hsplit, map_add, h2, add_sub_cancel]
      ext
      · rfl
      · exact hD)

theorem exists_analytic_implicit_zero [CompleteSpace E] [CompleteSpace F]
    {f : E × F → F} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (L : F ≃L[ℂ] F)
    (hL : HasFDerivAt (fun y : F => f (0, y)) (L : F →L[ℂ] F) 0) :
    ∃ c : E → F, AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧ ∀ᶠ x in 𝓝 0, f (x, c x) = 0 := by
  let D := fderiv ℂ f 0
  have hfstrict : HasStrictFDerivAt f D 0 := hf.hasStrictFDerivAt
  have hinr : HasStrictFDerivAt (fun y : F => ((0 : E), y))
      (ContinuousLinearMap.inr ℂ E F) 0 :=
    (hasStrictFDerivAt_const (0 : E) (0 : F)).prodMk (hasStrictFDerivAt_id (0 : F))
  have hcomp : HasFDerivAt (fun y : F => f (0, y))
      (D ∘L ContinuousLinearMap.inr ℂ E F) 0 := (hfstrict.comp 0 hinr).hasFDerivAt
  let M := implicitProdEquiv D L (hcomp.unique hL)
  let Φ : E × F → E × F := fun p => (p.1, f p)
  have hΦ : AnalyticAt ℂ Φ 0 := analyticAt_fst.prod hf
  have hΦstrict : HasStrictFDerivAt Φ (M : E × F →L[ℂ] E × F) 0 :=
    hasStrictFDerivAt_fst.prodMk hfstrict
  let e := hΦstrict.toOpenPartialHomeomorph Φ
  have he : (e : E × F → E × F) = Φ := hΦstrict.toOpenPartialHomeomorph_coe
  have hsource : (0 : E × F) ∈ e.source := hΦstrict.mem_toOpenPartialHomeomorph_source
  have he0 : e 0 = 0 := by
    change (0, f 0) = (0, 0)
    exact Prod.ext rfl hf0
  have htarget : (0 : E × F) ∈ e.target := he0 ▸ e.map_source hsource
  have hinv0 : e.symm 0 = 0 := by
    have h := e.left_inv hsource
    rwa [he0] at h
  obtain ⟨p, hp⟩ := hΦ
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℂ (E × F) (E × F)).symm M := by
    have hd := hΦstrict.hasFDerivAt.fderiv
    rw [hp.fderiv_eq] at hd
    exact (continuousMultilinearCurryFin1 ℂ (E × F) (E × F)).eq_symm_apply.mpr hd
  have hinv : AnalyticAt ℂ e.symm 0 := by
    rw [← he0]
    exact (e.hasFPowerSeriesAt_symm hsource hp hp1).analyticAt
  let c : E → F := fun x => (e.symm (x, 0)).2
  have hslice : AnalyticAt ℂ (fun x : E => (x, (0 : F))) 0 := analyticAt_id.prod analyticAt_const
  have hc : AnalyticAt ℂ (fun x : E => e.symm (x, 0)) 0 := hinv.comp_of_eq hslice rfl
  refine ⟨c, analyticAt_snd.comp (f := fun x : E => e.symm (x, 0)) hc, ?_, ?_⟩
  · exact congrArg Prod.snd hinv0
  filter_upwards [hslice.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget)] with x hx
  have hr := e.right_inv hx
  have hfst : (e.symm (x, 0)).1 = x := by simpa only [he, Φ] using congrArg Prod.fst hr
  have hpair : e.symm (x, 0) = (x, c x) := Prod.ext hfst rfl
  have hsnd := congrArg Prod.snd hr
  change f (e.symm (x, 0)) = 0 at hsnd
  rwa [hpair] at hsnd

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
