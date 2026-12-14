/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteMultiplicityLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength

/-! Twofold fibers over a projected segment control its measured extent in any one-Lipschitz coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {x y : X}

open MeasureTheory

theorem HyperbolicSurfaceModel.projected_segment_volume_le (M : HyperbolicSurfaceModel R)
    (K U : Set ℍ) (hK : IsCompact K) (hU : MeasurableSet U) (hUK : U ⊆ K)
    (hm : ∀ x, (U ∩ M.halfPlaneCover ⁻¹' {x}).encard ≤ 2)
    (f : ℍ → ℝ) (hf : LipschitzWith 1 f) (γ : ℝ → ℍ) (hγ : Isometry γ)
    (T : Set ℝ) (hT : IsCompact T) :
    volume (f '' (U ∩ M.halfPlaneCover ⁻¹' (M.halfPlaneCover '' (γ '' T)))) ≤
      2 * volume T := by
  classical
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  let p := M.halfPlaneCover
  let A := {δ : ℝ → ℍ // Isometry δ ∧ p ∘ δ = p ∘ γ}
  let tr (g : Γ) : A :=
    ⟨fun s => g.val • γ s, (hSLIsometry g.val).isometry.comp hγ,
      funext fun s => LiZhongQC.s30a_p_smul hp g.property (γ s)⟩
  have hfin := (LiZhongQC.s30b_locallyFinite (LiZhongQC.utm_x2_isFuchsian hp)
    (hT.image hγ.continuous)).finite_nonempty_inter_compact hK
  let F := hfin.toFinset.image tr
  let S (δ : A) := T ∩ δ.val ⁻¹' U
  let v (δ : A) := f ∘ δ.val
  have hcov : f '' (U ∩ p ⁻¹' (p '' (γ '' T))) ⊆ ⋃ δ ∈ F, v δ '' S δ := by
    rintro _ ⟨z, ⟨hz, w, ⟨s, hst, rfl⟩, hw⟩, rfl⟩
    obtain ⟨g, hg, hg'⟩ := (hp.2.2.2 (γ s) z).mp hw
    let a : Γ := ⟨g, hg⟩
    have ha : a ∈ hfin.toFinset := by
      apply hfin.mem_toFinset.mpr
      exact ⟨z, ⟨γ s, mem_image_of_mem _ hst, hg'⟩, hUK hz⟩
    have he : (tr a).val s = z := hg'
    refine mem_biUnion (Finset.mem_image_of_mem tr ha) ?_
    exact ⟨s, ⟨hst, show (tr a).val s ∈ U by rwa [he]⟩, congrArg f he⟩
  have hmult (t : ℝ) : {δ | δ ∈ F ∧ t ∈ S δ}.encard ≤ 2 := by
    have ht : MapsTo (fun δ : A => δ.val t) {δ | δ ∈ F ∧ t ∈ S δ}
        (U ∩ p ⁻¹' {p (γ t)}) := fun δ hδ => ⟨hδ.2.2, congrFun δ.property.2 t⟩
    refine (encard_le_encard_of_injOn ht ?_).trans (hm _)
    intro δ _ η _ he
    exact Subtype.ext (M.halfPlaneCover_covering.eq_of_comp_eq δ.property.1.continuous
      η.property.1.continuous (δ.property.2.trans η.property.2.symm) t he)
  exact (measure_mono hcov).trans (volume_union_contractions_le F v
    (fun δ => by simpa only [one_mul] using hf.comp δ.property.1.lipschitzWith) S T hT.measurableSet
    (fun δ _ => hT.measurableSet.inter (hU.preimage δ.property.1.continuous.measurable))
    (fun _ _ => inter_subset_left) hmult)

end LowDimensionalTopology.Geometry.Surfaces
