/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.NegativeCircleCayleyGerm

/-! The local actual ambient circle square has positive degree when
its same actual Cayley expression preserves the two physical sides and
positive local homology. The negative-degree branch, its actual local
axis reversal, and the open-ball excision restriction are all proved
internally. The boundary square is required only near the actual anchor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology ContinuousMap CategoryTheory
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

set_option backward.isDefEq.respectTransparency false in
private theorem positive_localHomology_restrict
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hzero : (0 : ℂ) ∈ V) (f : C(U, ℂ))
    (hf : IsOpenEmbedding f) (hfzero : f ⟨0, hVU hzero⟩ = 0)
    (hor : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
      (S := {⟨0, hVU hzero⟩}) (T := {0})
      (fun _z hz => hf.injective (hz.trans hfzero.symm)) 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hVU hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)).val = (complexStandardLocalOrientation 0).val) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (f.comp (ContinuousMap.inclusion hVU))
      (S := {⟨0, hzero⟩}) (T := {0})
      (by
        intro z hz
        apply Subtype.ext
        have he := congrArg (fun q : U => q.val) (hf.injective (hz.trans hfzero.symm))
        change z.val = 0 at he
        exact he) 2
      ((hV.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)).val = (complexStandardLocalOrientation 0).val := by
  let ι := ContinuousMap.inclusion hVU
  have hι : ι ⁻¹' {(⟨0, hVU hzero⟩ : U)} ⊆ {(⟨0, hzero⟩ : V)} :=
    fun z hz => Subtype.ext (congrArg (fun q : U => q.val) (show ι z = ⟨0, hVU hzero⟩ from hz))
  have hinc := hU.localHomologyMap_inclusion_localOrientationEquiv_symm hV hVU hzero
    (complexStandardLocalOrientation 0) hι
  have hFpre : f ⁻¹' {0} ⊆ {⟨0, hVU hzero⟩} :=
    fun _z hz => hf.injective (hz.trans hfzero.symm)
  have hm := localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) ι f hι hFpre 2
  have hv := ConcreteCategory.congr_hom hm
    ((hV.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
      (complexStandardLocalOrientation 0)).val
  rw [ConcreteCategory.comp_apply, hinc, hor] at hv
  exact hv.symm

/-- The same actual ambient circle square has positive boundary degree
as soon as its genuine Cayley expression preserves the two physical sides
and the actual positive local generator. No boundary-degree or local-axis
direction premise is supplied. -/
theorem circleOrientation_eq_one_of_positive_cayley_germ
    (F : ℂ → ℂ) (h : Circle ≃ₜ Circle)
    (hcircle : ∀ᶠ v : Circle in 𝓝 1, F (v : ℂ) = (h v : ℂ))
    {U : Set ℂ} (hU : IsOpen U) (hzero : (0 : ℂ) ∈ U) (f : C(U, ℂ))
    (hsquare : ∀ z : U, f z = circleCayleyCoordinateMap F h z.val)
    (hf : IsOpenEmbedding f) (hfzero : f ⟨0, hzero⟩ = 0)
    (hpos : ∀ z : U, 0 < z.val.re → 0 < (f z).re)
    (hneg : ∀ z : U, z.val.re < 0 → (f z).re < 0)
    (hor : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f
      (S := {⟨0, hzero⟩}) (T := {0})
      (fun _z hz => hf.injective (hz.trans hfzero.symm)) 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, hzero⟩ 2).symm
        (complexStandardLocalOrientation 0)).val = (complexStandardLocalOrientation 0).val) :
    Homeomorph.circleOrientationHom h = 1 := by
  rcases Int.units_eq_one_or (Homeomorph.circleOrientationHom h) with hp | hn
  · exact hp
  · exfalso
    have hev := negative_circle_restriction_locally_reverses_axis F h hcircle hn
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU.mem_nhds hzero) hev)
    let V := Metric.ball (0 : ℂ) r
    have hV : IsOpen V := Metric.isOpen_ball
    have hzV : (0 : ℂ) ∈ V := Metric.mem_ball_self hr
    have hVU : V ⊆ U := fun z hz => (hb hz).1
    let ι := ContinuousMap.inclusion hVU
    let fV := f.comp ι
    have hi : IsOpenEmbedding ι := IsOpenEmbedding.inclusion hVU (hV.preimage continuous_subtype_val)
    have hfV : IsOpenEmbedding fV := hf.comp hi
    have hfVz : fV ⟨0, hzV⟩ = 0 := hfzero
    have horV := positive_localHomology_restrict hU hV hVU hzV f hf hfzero hor
    apply halfplane_axis_not_reversed_of_positive_localHomology hV hzV fV hfV hfVz
      (fun z hz => hpos (ι z) hz) (fun z hz => hneg (ι z) hz) horV
    constructor
    · intro z hz hzi
      have hh := ((hb z.property).2 hz).1 hzi
      change (f (ι z)).im < 0
      rw [hsquare]
      exact hh
    · intro z hz hzi
      have hh := ((hb z.property).2 hz).2 hzi
      change 0 < (f (ι z)).im
      rw [hsquare]
      exact hh

end LowDimensionalTopology.Geometry.Surfaces
