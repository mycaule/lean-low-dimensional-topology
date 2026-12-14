/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSourceChartGerms
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularActivePieceCoverage
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConvexLift

/-! The actual finite completed pants correction has positive real Mobius
coordinates in the raw target atlas at every source-kernel point. Native
own-cover deck transformations align arbitrary lifts with each actual
collar; outside the global support the unchanged projection supplies the
source matrix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

private theorem angularBookChartTransition_mem_strip
    (s t : ℝ) (side : Fin 2) {z : ℍ}
    (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
    angularBookChartTransition t 0 side • z ∈ hCanonicalRegion (hLogDilationSL s) := by
  classical
  by_cases h : side = 0
  · have he : verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z =
        (⟨Real.exp (-t), Real.exp_pos _⟩ : {a : ℝ // 0 < a}) • z := by
      apply UpperHalfPlane.ext
      rw [verticalDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [angularBookChartTransition, ite_eq_left h]
    rw [he]
    exact (positive_radial_mem_canonical_strip_iff _ _ _).mpr hz
  · simpa only [angularBookChartTransition, ite_eq_right h, one_smul] using hz

/-- Every local source coordinate of the SAME completed correction is
constructed from its actual collar formulas and coverage, without an
input asserting that the corrected map is locally isometric. -/
theorem correctedPantsCoverMap_raw_source_germ
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (P : OriginalFNIntrinsicPants M C global) (Q : Deck) (s : ℝ) (hs : 0 < s)
    (t : ℝ) (m : X ≃ₜ Y) (active : Fin 3 → Prop) (S : Fin 3 → Deck)
    (side : Fin 3 → Fin 2) (H : closure P.kernel ≃ₜ closure P.kernel)
    (hproject : ∀ i, active i → ∀ z, P.projection
      (LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z)
    (hUi : ∀ i, active i → LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) ''
      hCanonicalRegion (hLogDilationSL s) =
        (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal))
    (hH : ∀ i, active i → ∀ (z : hCanonicalRegion (hLogDilationSL s)) (hz :
      LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z ∈ closure P.kernel),
      (H ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) z, hz⟩).val =
        LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i)
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 (side i) z))
    (hoff : ∀ y, P.projection y.val ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      closedCanonicalSlopeBand s → H y = y)
    (hcoverage : ∀ y ∈ P.kernel, P.projection y ∈
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
      ∃ i, active i ∧ y ∈ (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal))
    (hC : IsClosed (LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s))
    (x : ℍ) (hx : P.model.halfPlaneCover x ∈ P.kernel) :
    ∃ b : Fin 2, ∃ B : Deck,
      B • x ∈ angularChartDomain (LiZhongQC.adjustProjection M.halfPlaneCover Q) s b ∧
      correctedPantsCoverMap P H m =ᶠ[𝓝 x] fun z =>
        angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
          (canonicalBandWidth s hs) t b (B • z) := by
  let := P.riemannSurface.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let U := P.model.halfPlaneCover ⁻¹' P.kernel
  have hxU : x ∈ U := hx
  have hU : IsOpen U := (OriginalFNIntrinsicPants.native_kernel_lift_geometry P).1
  have hnearU := hU.mem_nhds hxU
  by_cases hsupp : P.projection (P.model.halfPlaneCover x) ∈ pQ '' closedCanonicalSlopeBand s
  · obtain ⟨i, hi, hxi⟩ := hcoverage _ hx hsupp
    rw [← hUi i hi] at hxi
    obtain ⟨z, hz, hzx⟩ := hxi
    obtain ⟨Γ, _hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
    obtain ⟨γ, hγ, hγx⟩ := (hp.2.2.2 x ((Q * S i)⁻¹ • z)).mp hzx.symm
    let K : Deck := (Q * S i) * γ
    let δ := angularBookChartTransition t 0 (side i)
    let B : Deck := δ * K
    have hKx : K • x = z := by
      dsimp only [K]
      rw [mul_smul, hγx, smul_inv_smul]
    have hBx : B • x ∈ hCanonicalRegion (hLogDilationSL s) := by
      dsimp only [B]
      rw [mul_smul, hKx]
      exact angularBookChartTransition_mem_strip s t (side i) hz
    refine ⟨1, B, hBx, ?_⟩
    have hSo : IsOpen (hCanonicalRegion (hLogDilationSL s)) := by
      rw [hCanonicalRegion_logDilation]
      exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
    have hnearS := (hSLIsometry K).continuous.continuousAt.eventually
      (hSo.mem_nhds (hKx.symm ▸ hz))
    filter_upwards [hnearU, hnearS] with w hwU hwS
    have hwcl : P.model.halfPlaneCover w ∈ closure P.kernel := subset_closure hwU
    have hpoint : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) (K • w) =
        P.model.halfPlaneCover w := by
      change P.model.halfPlaneCover ((Q * S i)⁻¹ • (((Q * S i) * γ) • w)) = _
      rw [mul_smul (Q * S i) γ w, inv_smul_smul]
      exact LiZhongQC.s30a_p_smul hp hγ w
    have hzcl : LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) (K • w) ∈
        closure P.kernel := hpoint.symm ▸ hwcl
    rw [correctedPantsCoverMap_apply P H m w hwcl]
    have hsub : (⟨P.model.halfPlaneCover w, hwcl⟩ : closure P.kernel) =
        ⟨LiZhongQC.adjustProjection P.model.halfPlaneCover (Q * S i) (K • w), hzcl⟩ :=
      Subtype.ext hpoint.symm
    rw [hsub]
    simpa only [B, mul_smul, δ] using completed_pants_correction_raw_collar_square
      P Q (S i) s hs (hproject i hi) t 0 (side i) H (hH i hi) m ⟨K • w, hwS⟩ hzcl
  · obtain ⟨E, hE⟩ := P.exists_projection_realSL
    let B : Deck := Q * E
    have hframe (z : ℍ) : pQ (B • z) = P.projection (P.model.halfPlaneCover z) := by
      change M.halfPlaneCover (Q⁻¹ • ((Q * E) • z)) = _
      rw [mul_smul, inv_smul_smul, hE]
    refine ⟨0, B, ?_, ?_⟩
    · change pQ (B • x) ∉ pQ '' closedCanonicalSlopeBand s
      rwa [hframe]
    · have hc : Continuous (fun z => P.projection (P.model.halfPlaneCover z)) :=
        P.projection.continuous.comp P.model.halfPlaneCover_covering.continuous
      have hnearC := hc.continuousAt.eventually (hC.isOpen_compl.mem_nhds hsupp)
      filter_upwards [hnearU, hnearC] with w hwU hwC
      have hwcl : P.model.halfPlaneCover w ∈ closure P.kernel := subset_closure hwU
      rw [correctedPantsCoverMap_apply P H m w hwcl, hoff _ hwC]
      change m (P.projection (P.model.halfPlaneCover w)) = m (pQ (B • w))
      rw [hframe]

/-- Every actual source pants carries its own completed correction whose
raw target coordinates have positive real SL germs everywhere in the open
kernel. All frames, collars, local occurrences and inverse sheets are
constructed from the original realization and its selected full period. -/
theorem OriginalFNRealization.exists_actual_piece_source_chart_germs
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (a : Fin (2 * g - 2)) (t : ℝ) (m : X ≃ₜ Y) :
    let P := D.pants a
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let θ := canonicalBandWidth s hs
    let T := angularRawInverseChart pQ m θ s t
    ∃ H : closure P.kernel ≃ₜ closure P.kernel,
      (∀ y, (H y).val ∈ P.kernel ↔ y.val ∈ P.kernel) ∧
      ∀ x : ℍ, P.model.halfPlaneCover x ∈ P.kernel →
        ∃ i : AngularRawInverseIndex pQ m θ s t,
          correctedPantsCoverMap P H m x ∈ (T i).source ∧
          ∃ B : Deck, (fun z => T i (correctedPantsCoverMap P H m z)) =ᶠ[𝓝 x]
            fun z : ℍ => B • z := by
  let := R.t2Space
  let P := D.pants a
  let active := fun i : Fin 3 => (inc.copy.symm (a, i)).1 = j
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  obtain ⟨S, hproject, _haxis, hUi, hfamily⟩ :=
    OriginalFNRealization.exists_actual_piece_corrections D j hp A Q s hs hAΓ hcov hQA a
  obtain ⟨side, H, _hside, hH, hoff, hopen⟩ := hfamily t
  refine ⟨H, hopen, ?_⟩
  intro x hx
  have hcoverage : ∀ y ∈ P.kernel, P.projection y ∈ pQ '' closedCanonicalSlopeBand s →
      ∃ i, active i ∧ y ∈ (P.cuff i).tubularNeighborhood (collarHalfWidth (P.cuff i).length.toReal) := by
    intro y hy hsupp
    exact OriginalFNRealization.active_collar_covers_angular_support D j hp A Q s hs hAΓ hcov hQA a y hy hsupp
  have hC : IsClosed (pQ '' closedCanonicalSlopeBand s) :=
    (originalCuff_projected_slopeBand_isCompact (D.cuff j) (D.simple j)
      hp A Q s hs hAΓ hcov hQA).isClosed
  obtain ⟨b, B, hBx, hraw⟩ := correctedPantsCoverMap_raw_source_germ
    P Q s hs t m active S side H hproject hUi hH hoff hcoverage hC x hx
  have htop := (originalCuff_raw_chart_topology (D.cuff j) (D.simple j)
    hp A Q s hs hAΓ hcov hQA m t).1
  obtain ⟨i, hix, hi⟩ := angularRawInverseChart_germ_of_source_square
    pQ m θ s t htop (correctedPantsCoverMap P H m) x b B hBx hraw
  exact ⟨i, hix, B, hi⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
