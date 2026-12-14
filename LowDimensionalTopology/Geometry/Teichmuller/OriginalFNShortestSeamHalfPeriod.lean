/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnnularModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamTransport
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalSelectedSeamPhase

/-! On an arbitrary given intrinsic FN pants record, any two independently
selected original ALL-rectifiable shortest seams at the same cuff have phase
square one at their actual starting feet. The original model, both clocks and
independent target-cuff labels are retained; all annular comparison geometry
and all target competitors are produced through the actual whole analytic map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- On the SAME arbitrary given intrinsic FN cuff, two independently
selected original ALL-rectifiable shortest seams have a starting-foot difference
that is an integer multiple of the half-period. Their other cuff labels may differ. The given independent
model and both original clocks are retained. -/
theorem OriginalFNIntrinsicPants.shortest_rectifiable_seam_feet_phase_sq_eq_one
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (p r : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (D.cuff i).curve) (hr₁ : r.curve 1 ∈ range (D.cuff k).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        D.model.rectifiableCurveLength p ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff k).curve →
        D.model.rectifiableCurveLength r ≤ D.model.rectifiableCurveLength s) :
    originalCuffTwistPhase (D.cuff i) (D.simple i) ⟨p.curve 0, hp₀⟩ ⟨r.curve 0, hr₀⟩ ^ 2 = 1 := by
  classical
  obtain ⟨E, ρ, x, hE, hρ, hin, hout, f, A, hf, hK, _hcl, hcover, _hdist, _hlabels⟩ :=
    D.exists_annular_whole_model
  let G := (annularPairReflectionHalfPlaneData E ρ x hE hρ hin hout).cayleyData
  let hNE := annularPairReflectionDiscGroup_nonElementary E ρ x hE hρ hin
  let N := threeBoundaryQuotientModel G
    (annularPairReflectionDiscGroup_noElliptic E ρ x hE hρ hin hout)
  let U := threeBoundaryOpenCore G hNE
  obtain ⟨q, hqpoint, _hqprefix, _hqlen⟩ := D.model.exists_image_original_closed_geodesic
    N f (hSLIsometry A) hcover (D.cuff i)
  have hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient G.domain) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply D.simple i
    change (D.cuff i).curve s = (D.cuff i).curve t
    apply f.injective
    rw [← hqpoint, ← hqpoint]
    exact hst
  have hqtrace : range q.curve = f '' range (D.cuff i).curve := by
    rw [← range_comp]
    exact congrArg range (funext hqpoint)
  have hcomp (a : Fin 3) : ∃ u ∈ frontier U,
      connectedComponentIn (frontier U) u = f '' range (D.cuff a).curve := by
    have ha : range (D.cuff a).curve ∈
        {T | ∃ y ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) y = T} :=
      D.frontier_census ▸ mem_range_self a
    have hh := mem_image_of_mem (fun T : Set D.Extension => f '' T) ha
    rw [frontier_component_census_image, hK] at hh
    exact hh
  have hqcomp : ∃ u ∈ frontier U, connectedComponentIn (frontier U) u = range q.curve := by
    rw [hqtrace]
    exact hcomp i
  have hneq (a : Fin 3) (hia : i ≠ a) : range q.curve ≠ f '' range (D.cuff a).curve := by
    intro he
    have hsame : f '' range (D.cuff i).curve = f '' range (D.cuff a).curve := hqtrace.symm.trans he
    exact (D.distinct.ne hia) (Set.image_injective.mpr f.injective hsame)
  obtain ⟨p', hp, _hplen, hpmin⟩ := D.model.exists_analyticHomeomorph_shortest_image N f hf
    D.kernel (range (D.cuff i).curve) (range (D.cuff j).curve) p hminp
  obtain ⟨r', hr, _hrlen, hrmin⟩ := D.model.exists_analyticHomeomorph_shortest_image N f hf
    D.kernel (range (D.cuff i).curve) (range (D.cuff k).curve) r hminr
  have hp₀' : p'.curve 0 ∈ range q.curve := by
    rw [hp, hqtrace]
    exact mem_image_of_mem f hp₀
  have hp₁' : p'.curve 1 ∈ f '' range (D.cuff j).curve := by
    rw [hp]
    exact mem_image_of_mem f hp₁
  have hr₀' : r'.curve 0 ∈ range q.curve := by
    rw [hr, hqtrace]
    exact mem_image_of_mem f hr₀
  have hr₁' : r'.curve 1 ∈ f '' range (D.cuff k).curve := by
    rw [hr]
    exact mem_image_of_mem f hr₁
  rw [hK, ← hqtrace] at hpmin hrmin
  have hphase := annularOriginal_shortest_seam_feet_phase_sq_eq_one E ρ x hE hρ hin hout
    q hq hqcomp (f '' range (D.cuff j).curve) (f '' range (D.cuff k).curve)
    (hcomp j) (hcomp k) (hneq j hij) (hneq k hik) p' r' hp₀' hp₁' hr₀' hr₁' hpmin hrmin
  have htransport := (originalCuffTwistPhase_of_covering_isometry (D.cuff i) q (D.simple i) hq
    f (hSLIsometry A) hcover hqpoint).2 ⟨p.curve 0, hp₀⟩ ⟨r.curve 0, hr₀⟩
  have hpfoot : originalCuffMappedFoot (D.cuff i) q f hqpoint ⟨p.curve 0, hp₀⟩ =
      ⟨p'.curve 0, hp₀'⟩ := Subtype.ext (hp 0).symm
  have hrfoot : originalCuffMappedFoot (D.cuff i) q f hqpoint ⟨r.curve 0, hr₀⟩ =
      ⟨r'.curve 0, hr₀'⟩ := Subtype.ext (hr 0).symm
  rw [hpfoot, hrfoot] at htransport
  rwa [htransport] at hphase

/-- Direct consumer of the exact original FN C1 seam-minimality fields,
allowing the two given seams to end on different other intrinsic cuffs. -/
theorem OriginalFNIntrinsicPants.shortest_c1_seam_feet_phase_sq_eq_one
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (p r : HyperbolicSurfaceC1CurvePiece D.model)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (D.cuff i).curve) (hr₁ : r.curve 1 ∈ range (D.cuff k).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff k).curve →
        ENNReal.ofReal r.length ≤ D.model.rectifiableCurveLength s) :
    originalCuffTwistPhase (D.cuff i) (D.simple i) ⟨p.curve 0, hp₀⟩ ⟨r.curve 0, hr₀⟩ ^ 2 = 1 := by
  apply D.shortest_rectifiable_seam_feet_phase_sq_eq_one i j k hij hik p.toRectifiable r.toRectifiable
    hp₀ hp₁ hr₀ hr₁
  · intro s hsC hs₀ hs₁
    rw [p.toRectifiable_length]
    exact hminp s hsC hs₀ hs₁
  · intro s hsC hs₀ hs₁
    rw [r.toRectifiable_length]
    exact hminr s hsC hs₀ hs₁

end LowDimensionalTopology.Geometry.Teichmuller
