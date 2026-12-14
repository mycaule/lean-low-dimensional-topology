/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.Cusp.CuspConjugacyPaths
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalRetainedRoundBoundary
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent

/-! An arbitrary parabolic element translates sufficiently deep horizontal paths into a specified cusp neighborhood. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

open Fuchsian DiscreteGroups DiscreteGroups.Action.Actions
open scoped OnePoint
variable {H : Subgroup complexMobiusGroup} (D : FuchsianDisc H)

/-- A parabolic period, including an arbitrary power of the primitive
generator, acts by an integral horizontal translation in a genuine cusp
coordinate. The chosen lift may be a translate of the chosen cusp. -/
theorem exists_cusp_translate_of_parabolic (f : H) (hf : MobiusParabolic f.val) :
    ∃ (k : FuchsianCyclicConjugacyClasses D .parabolic) (g : H) (n : ℤ),
      let C := (fuchsianCuspChartNormalization D k).normalizer
      ∀ z : ℂ, f.val.val (g.val.val (C.val.symm z)) =
        g.val.val (C.val.symm ((z + n : ℂ) : ExtendedComplex)) := by
  obtain ⟨p, hfix⟩ := hf.2
  let q : fuchsianCyclicFixedPoints D .parabolic :=
    ⟨p, (fun h => nomatch h), f.val, f.property, hf, (hfix p).mpr rfl⟩
  obtain ⟨k, g, hg⟩ := fuchsianParabolicPointRepresentative_orbit_cover D q
  let a := (g⁻¹ * f * g : H)
  let C := fuchsianCuspChartNormalization D k
  have ha : a.val ∈ (fuchsianCuspChartSubset D k).stabilizer := by
    apply fuchsianCuspChart_full_stabilizer D k _ a.property
    let y := (fuchsianParabolicPointRepresentative D k).val
    change g.val.val.symm (f.val.val (g.val.val y)) = y
    have hfy := (hfix (g.val.val y)).mpr hg
    rw [hfy, Equiv.symm_apply_apply]
  have hstab : C.normalizer * a.val * C.normalizer⁻¹ ∈ stableTranslationGroup := by
    rw [← C.stabilizer_eq]
    exact ⟨a.val, ha, rfl⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hstab
  rw [stableTranslation_zpow] at hn
  refine ⟨k, g, n, ?_⟩
  intro B z
  have he : C.normalizer.val (g.val.val.symm (f.val.val
      (g.val.val (C.normalizer.val.symm z)))) = ((z + n : ℂ) : ExtendedComplex) := by
    rw [← mobiusTranslation_coe, hn]
    rfl
  exact (g.val.val.apply_symm_apply _).symm.trans
    (congrArg g.val.val (C.normalizer.val.symm_apply_eq.mpr he.symm).symm)

/-- The entire lifted region above some height lies over the given
neighborhood. This upgrades the sequence criterion to a uniform bound. -/
theorem cusp_height_bound_for_neighborhood
    (k : FuchsianCyclicConjugacyClasses D .parabolic) (g : H)
    (V : Set (FuchsianCuspCompletion D)) (hv : V ∈ 𝓝 (fuchsianCuspCompletionPoint D k)) :
    ∃ b : ℕ, ∀ (p : D.domain.carrier) (z : ℂ),
      (fuchsianCuspChartNormalization D k).normalizer.val (g.val.val.symm p.val) =
        (z : ExtendedComplex) → (b : ℝ) < z.im →
      fuchsianCuspCompletionOld D (mobiusDomainProjection D.domain p) ∈ V := by
  by_contra! h
  choose p z he ht hnot using h
  have hlim := fuchsianCuspCompletionOld_tendsto_of_height D k g p z he
    (tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (hlim.eventually hv).exists
  exact hnot n hn

/-- Each parabolic deck element is realized by a path between a point
and its own translate, with the whole projection inside any prescribed
neighborhood of the actual cusp. -/
theorem exists_parabolic_path_in_cusp (f : H) (hf : MobiusParabolic f.val) :
    ∃ k : FuchsianCyclicConjugacyClasses D .parabolic,
      ∀ V ∈ 𝓝 (fuchsianCuspCompletionPoint D k),
      ∃ p : C(I, D.domain.carrier), (p 1).val = f.val.val (p 0).val ∧
        ∀ a : I, fuchsianCuspCompletionOld D (mobiusDomainProjection D.domain (p a)) ∈ V := by
  obtain ⟨k, g, n, hn⟩ := exists_cusp_translate_of_parabolic D f hf
  refine ⟨k, fun V hv => ?_⟩
  obtain ⟨b, hb⟩ := cusp_height_bound_for_neighborhood D k g V hv
  let C := fuchsianCuspChartNormalization D k
  let t := max C.height (b : ℝ) + 1
  have ht : C.height < t := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hbt : (b : ℝ) < t := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  let z : I → ℂ := fun a => (a.val : ℂ) * n + (t : ℂ) * Complex.I
  have hz (a : I) : (z a).im = t := by simp [z]
  have hzc : Continuous z := by unfold z; fun_prop
  let p : I → ExtendedComplex := fun a => g.val.val (C.normalizer.val.symm (z a))
  have hc : Continuous p := (continuous_mobiusBoundary g.val).comp
    ((continuous_mobiusBoundary C.normalizer⁻¹).comp (OnePoint.continuous_coe.comp hzc))
  have hm (a : I) : p a ∈ D.domain.carrier := by
    apply D.domain.invariant g
    apply C.finiteTail_subset_domain C.height le_rfl
    exact ⟨z a, show C.height < (z a).im from (hz a).symm ▸ ht, (C.normalizer.val.apply_symm_apply _).symm⟩
  refine ⟨⟨fun a => ⟨p a, hm a⟩, hc.subtype_mk _⟩, ?_, fun a => ?_⟩
  · have he : z 1 = z 0 + n := by simp [z, add_comm]
    change p 1 = f.val.val (p 0)
    unfold p
    rw [he]
    exact (hn (z 0)).symm
  · apply hb _ (z a) _ (by rw [hz]; exact hbt)
    change C.normalizer.val (g.val.val.symm (p a)) = _
    rw [show p a = _ from rfl, Equiv.symm_apply_apply, Equiv.apply_symm_apply]


end LowDimensionalTopology.Geometry.Surfaces
