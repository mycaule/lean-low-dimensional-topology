/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawInverseAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCollars

/-! Every actual simple cuff disjoint from the twisted cuff misses the
true compact angular support. Its unchanged full marked curve is then
straight in genuine exterior charts of the same raw target atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
variable (q r : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
variable (hdisj : Disjoint (range q.curve) (range r.curve))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))

include hq hr hdisj hp hs hAΓ hcov hQA in
/-- The actual compact projected support misses the entire other cuff,
by the genuine original collar disjointness theorem. -/
theorem originalCuff_compact_support_disjoint_other_cuff :
    Disjoint (LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s)
      (range r.curve) := by
  have hsub : LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s ⊆
      q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
    rw [← originalCuff_normalized_strip_image q hp A Q s hs hAΓ hcov hQA]
    exact image_mono (closedCanonicalSlopeBand_subset_strip s)
  exact (q.disjoint_tubularNeighborhood_collarHalfWidth r hq hr hdisj).mono hsub
    (r.trace_subset_tubularNeighborhood _ (collarHalfWidth_pos r.length_toReal_pos))

include hq hr hdisj hp hs hAΓ hcov hQA in
set_option backward.isDefEq.respectTransparency false in
/-- Every other actual simple disjoint cuff is straight in the actual
exterior inverse charts, with its original full parameter untouched. -/
theorem originalOtherCuff_raw_inverse_atlas_straight (m : X ≃ₜ Y) (t : ℝ) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let T := angularRawInverseChart pQ m (canonicalBandWidth s hs) s t
    ∀ a : ℝ, ∃ i, ∃ L : Set ℍ, m (r.curve a) ∈ (T i).source ∧ IsHalfPlaneHLine L ∧
      ∀ᶠ b in 𝓝 a, T i (m (r.curve b)) ∈ L := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  obtain ⟨f, L, hproj, hL, hfL⟩ := r.locallyMinimizing.exists_hLine_lift
  obtain ⟨J, hJ⟩ := exists_halfPlaneLine_of_isHLine hL
  obtain ⟨K, hK⟩ := LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
    (show Isometry (fun z : ℍ => Q • z) from isometry_smul ℍ Q) J
  let v : C(ℝ, ℍ) := ⟨fun a => Q • f a, (continuous_const_smul Q).comp f.continuous⟩
  have hvp (a : ℝ) : pQ (v a) = r.curve a := by
    change M.halfPlaneCover (Q⁻¹ • (Q • f a)) = _
    rw [inv_smul_smul, hproj]
  have hvK (a : ℝ) : v a ∈ K.carrier := by
    rw [← hK]
    exact ⟨f a, hJ.symm ▸ hfL (mem_range_self a), rfl⟩
  have hdis := originalCuff_compact_support_disjoint_other_cuff q r hq hr hdisj
    hp A Q s hs hAΓ hcov hQA
  have hvU (a : ℝ) : v a ∈ angularChartDomain pQ s 0 := by
    change pQ (v a) ∉ pQ '' closedCanonicalSlopeBand s
    rw [hvp]
    exact fun ha => disjoint_left.mp hdis ha (mem_range_self a)
  have hcurve (a : ℝ) : angularRawChartMap pQ m θ t 0 (v a) = m (r.curve a) := by
    change m (pQ (v a)) = _
    rw [hvp]
  obtain ⟨htop, _hcover⟩ := originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA m t
  dsimp only
  intro a
  obtain ⟨l, hvl, hl⟩ := (htop 0).2 (v a)
  let Lc := l.restrOpen (angularChartDomain pQ s 0) (htop 0).1
  have hLq : angularRawChartMap pQ m θ t 0 = (Lc : ℍ → Y) := hl
  let i : AngularRawInverseIndex pQ m θ s t := ⟨0, ⟨Lc, hLq, inter_subset_right⟩⟩
  have hva : v a ∈ Lc.source := ⟨hvl, hvU a⟩
  refine ⟨i, K.carrier, ?_, K.isHLine, ?_⟩
  · have hh := Lc.map_source hva
    have he : Lc (v a) = m (r.curve a) := by rw [← hLq]; exact hcurve a
    exact he ▸ hh
  · have hnear := v.continuous.continuousAt.eventually (Lc.open_source.mem_nhds hva)
    filter_upwards [hnear] with b hb
    have he : Lc (v b) = m (r.curve b) := by rw [← hLq]; exact hcurve b
    change Lc.symm (m (r.curve b)) ∈ K.carrier
    rw [← he, Lc.left_inv hb]
    exact hvK b

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
