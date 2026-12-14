/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.LegendreDifferentialIdentities

/-! Regular expressions for the Legendre differential at all four ramification points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped OnePoint Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces.Legendre


variable {l : LegendreParameter} (J : Reciprocal l)


def localForm (r : Map l) (p : Cmp l) :
    let := (atlas J).toChartedSpace
    TangentSpace 𝓘(ℂ) p →L[ℂ] ℂ := by
  let := (atlas J).toChartedSpace
  exact if patch r W p = 0 then (2 / slope l (patch r Z p)) • d (patch r W) p
  else (patch r W p)⁻¹ • d (patch r Z) p

def form (p : Cmp l) :
    let := (atlas J).toChartedSpace
    TangentSpace 𝓘(ℂ) p →L[ℂ] ℂ := by
  let := (atlas J).toChartedSpace
  classical
  exact if p = OnePoint.infty then -localForm J J.j p else localForm J 1 p

variable {p : Cmp l} {r : Map l}

theorem localForm_nonzero (hw : patch r W p ≠ 0) :
    let := (atlas J).toChartedSpace
    localForm J r p = (patch r W p)⁻¹ • d (patch r Z) p := by
  let := (atlas J).toChartedSpace
  simp [localForm, hw]

theorem localForm_slope (hr : r = 1 ∨ r = J.j) (hp : r p ≠ OnePoint.infty)
    (hs : slope l (patch r Z p) ≠ 0) :
    let := (atlas J).toChartedSpace
    localForm J r p = (2 / slope l (patch r Z p)) • d (patch r W) p := by
  let := (atlas J).toChartedSpace
  dsimp only [localForm]
  split
  · rfl
  · rename_i hw
    have h := patch_implicit J hr hp
    have he := congrArg ((patch r W p * slope l (patch r Z p))⁻¹ • ·) h.symm
    rw [smul_smul, smul_smul] at he
    convert he using 2 <;> field_simp

theorem localForm_change (hp : p ≠ OnePoint.infty) (hj : J.j p ≠ OnePoint.infty)
    (hw : patch J.j W p ≠ 0) :
    let := (atlas J).toChartedSpace
    localForm J 1 p = -localForm J J.j p := by
  let := (atlas J).toChartedSpace
  dsimp only
  obtain ⟨hz, _, hy⟩ := on_overlap J hp hj
  have h1 : patch (1 : Map l) W p ≠ 0 := by
    intro h
    exact hw (by rw [hy, h, mul_zero, zero_div])
  have ha : patch J.j Z =ᶠ[𝓝 p] (fun z => l.val / z) ∘ patch (1 : Map l) Z := by
    filter_upwards [(patch_open (1 : Map l)).mem_nhds hp, (patch_open J.j).mem_nhds hj] with a ha hb
    exact (on_overlap J ha hb).2.1
  have he := reciprocal_derivative (patch_mdiff J (Or.inl rfl) hp).1 hz ha
  rw [localForm_nonzero J h1, localForm_nonzero J hw, he, smul_smul, hy]
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, neg_apply, smul_eq_mul]
  have hl := l.property.1
  field_simp

theorem at_infty : J.j OnePoint.infty = ↑(zeroPoint l) := by
  have h := J.inv (↑(zeroPoint l))
  rwa [J.zero (zeroPoint l) rfl] at h

theorem form_near_infty :
    let := (atlas J).toChartedSpace
    ∀ᶠ p in 𝓝 (OnePoint.infty : Cmp l), form J p = -localForm J J.j p := by
  let := (atlas J).toChartedSpace
  have hj : J.j OnePoint.infty ≠ OnePoint.infty :=
    (at_infty J) ▸ OnePoint.coe_ne_infty (zeroPoint l)
  have hx : patch J.j Z OnePoint.infty = 0 := patch_apply (at_infty J) Z
  have hcont := (patch_mdiff J (Or.inr rfl) hj).1.continuousAt
  filter_upwards [(patch_open J.j).mem_nhds hj, hcont.eventually_ne (show patch J.j Z OnePoint.infty ≠ 1
    by rw [hx]; exact zero_ne_one), hcont.eventually_ne (show patch J.j Z OnePoint.infty ≠ l.val
    by rw [hx]; exact l.property.1.symm)] with p hJ h1 hl
  unfold form
  split
  · rfl
  · rename_i hp
    apply localForm_change J hp hJ
    obtain ⟨hz, he, _⟩ := on_overlap J hp hJ
    have hn := div_ne_zero l.property.1 hz
    rw [← he] at hn
    intro h
    have h' := patch_cubic J.j p
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h'
    exact mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr hl) h'.symm

end LowDimensionalTopology.Geometry.Surfaces.Legendre
