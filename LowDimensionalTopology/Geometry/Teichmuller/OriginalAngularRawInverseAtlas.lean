/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawChartOverlap
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticLocalHalfPlaneInverseCharts

/-! A genuine native half-plane chart family on the actual raw angular
marked target. Every chart is the inverse of an actual local sheet of one
of the two explicit point maps, restricted to its proved native domain.
Coverage and real-SL overlap germs are constructed, not supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

/-- All actual local sheets of the two literal point maps, on their
proved domains. No chart or overlap witness is an input to the atlas. -/
def AngularRawInverseIndex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℍ → X) (m : X ≃ₜ Y) (θ : Width) (s t : ℝ) : Type :=
  Σ b : Fin 2, {l : OpenPartialHomeomorph ℍ Y //
    angularRawChartMap p m θ t b = (l : ℍ → Y) ∧ l.source ⊆ angularChartDomain p s b}

/-- The unchanged actual inverse sheet, in its native half-plane coordinate. -/
def angularRawInverseChart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℍ → X) (m : X ≃ₜ Y) (θ : Width) (s t : ℝ)
    (i : AngularRawInverseIndex p m θ s t) : OpenPartialHomeomorph Y ℍ := i.2.val.symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual local-sheet charts cover the WHOLE actual marked surface. -/
theorem originalCuff_raw_inverse_atlas_covers
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (m : X ≃ₜ Y) (t : ℝ) (y : Y) :
    ∃ i : AngularRawInverseIndex (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
      (canonicalBandWidth s hs) s t,
      y ∈ (angularRawInverseChart (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
        (canonicalBandWidth s hs) s t i).source := by
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  obtain ⟨htop, hcover⟩ := originalCuff_raw_chart_topology q hq hp A Q s hs hAΓ hcov hQA m t
  obtain ⟨b, z, hz, hzy⟩ := hcover y
  obtain ⟨l, hzl, hl⟩ := (htop b).2 z
  let L := l.restrOpen (angularChartDomain pQ s b) (htop b).1
  have hLq : angularRawChartMap pQ m θ t b = (L : ℍ → Y) := hl
  have hLU : L.source ⊆ angularChartDomain pQ s b := inter_subset_right
  let i : AngularRawInverseIndex pQ m θ s t := ⟨b, ⟨L, hLq, hLU⟩⟩
  refine ⟨i, ?_⟩
  have hzL : z ∈ L.source := ⟨hzl, hz⟩
  have hm := L.map_source hzL
  have he : L z = y := (congrFun hLq z).symm.trans hzy
  exact he ▸ hm

set_option backward.isDefEq.respectTransparency false in
/-- Every overlap of these actual raw inverse charts has a genuine
real-SL germ, derived from the prescribed full period and literal maps. -/
theorem originalCuff_raw_inverse_atlas_overlap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (m : X ≃ₜ Y) (t : ℝ) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let T := angularRawInverseChart pQ m (canonicalBandWidth s hs) s t
    ∀ i j x, x ∈ (T i).source → x ∈ (T j).source →
      ∃ B : Deck, (T j : Y → ℍ) =ᶠ[𝓝 x] fun y => B • T i y := by
  dsimp only
  intro i j x hxi hxj
  exact originalCuff_raw_inverse_charts_realSL_overlap q hq hp A Q s hs hAΓ hcov hQA m t
    i.1 j.1 i.2.val.symm j.2.val.symm i.2.property.2 j.2.property.2
    (fun z => congrFun i.2.property.1.symm z) (fun z => congrFun j.2.property.1.symm z) x hxi hxj

set_option backward.isDefEq.respectTransparency false in
/-- The same actual inverse charts are analytic in every original
native target chart as soon as their literal point maps are holomorphic
on the proved domains. No inverse regularity is added as a premise. -/
theorem angularRawInverseChart_analytic
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface Y) (p : ℍ → X) (m : X ≃ₜ Y)
    (θ : Width) (s t : ℝ)
    (hmd : letI := R.toRiemannAtlas.toChartedSpace
      ∀ b z, z ∈ angularChartDomain p s b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (angularRawChartMap p m θ t b) z)
    (i : AngularRawInverseIndex p m θ s t) (e : OriginalComplexChart R) :
    AnalyticOnNhd ℂ (fun z => (angularRawInverseChart p m θ s t i (e.val.symm z) : ℂ))
      (e.val.symm.trans (angularRawInverseChart p m θ s t i)).source := by
  exact analytic_halfPlane_sheet_inverse R (angularRawChartMap p m θ t i.1)
    (angularChartDomain p s i.1) (hmd i.1) i.2.val i.2.property.1 i.2.property.2 e

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
