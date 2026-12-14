/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeamHalfPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTracePhase

/-! The actual intrinsic cuff projection preserves all full BV foot
phases or inverts all of them, hence preserves the condition that their
phase square is one. Only the actual cuff circle is injective; the whole
projection may identify other points or distinct cuff copies. Independently
chosen original shortest seams therefore give the same half-period condition
on the prescribed original global cuff, including self-gluing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- The actual projection of an intrinsic cuff to its prescribed global
cuff preserves ALL original foot phases or reverses ALL of them, according
to the two given full clocks. The projection may identify other cuffs and
other points of the intrinsic extension. -/
theorem OriginalFNIntrinsicPants.cuffMap_phase_eq_or_inv
    (D : OriginalFNIntrinsicPants M C globalCuff) (i : Fin 3)
    (hq : Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X)) :
    (∀ a b : range (D.cuff i).curve,
      originalCuffTwistPhase (globalCuff i) hq (D.cuffMap i a) (D.cuffMap i b) =
        originalCuffTwistPhase (D.cuff i) (D.simple i) a b) ∨
    (∀ a b : range (D.cuff i).curve,
      originalCuffTwistPhase (globalCuff i) hq (D.cuffMap i a) (D.cuffMap i b) =
        (originalCuffTwistPhase (D.cuff i) (D.simple i) a b)⁻¹) := by
  obtain ⟨A, hA⟩ := D.exists_projection_realSL
  have hcover (u : ℍ) : M.halfPlaneCover (A • u) = D.projection (D.model.halfPlaneCover u) := (hA u).symm
  obtain ⟨q, hqpoint, _hprefix, _hlen⟩ := D.model.exists_image_original_closed_geodesic
    M D.projection (hSLIsometry A) hcover (D.cuff i)
  have hqsimple : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro s t hst
    apply D.projection_periodic_cuff_injective i
    change D.projection ((D.cuff i).curve s) = D.projection ((D.cuff i).curve t)
    rw [← hqpoint, ← hqpoint]
    exact hst
  have hqtrace : range q.curve = range (globalCuff i).curve := by
    calc
      range q.curve = range ((D.projection : D.Extension → X) ∘ (D.cuff i).curve) :=
        congrArg range (funext hqpoint)
      _ = D.projection '' range (D.cuff i).curve := range_comp _ _
      _ = range (globalCuff i).curve := D.projection_image_cuff i
  let htrace := hqtrace.symm
  have hfoot (a : range (D.cuff i).curve) :
      originalCuffSameTraceFoot (globalCuff i) q htrace (D.cuffMap i a) =
        originalCuffMappedFoot (D.cuff i) q D.projection hqpoint a :=
    Subtype.ext (D.cuffMap_val i a)
  have hphase := (originalCuffTwistPhase_of_covering_isometry (D.cuff i) q (D.simple i) hqsimple
    D.projection (hSLIsometry A) hcover hqpoint).2
  rcases (globalCuff i).phase_eq_or_inv_of_simple_trace_eq q hq hqsimple htrace with h | h
  · left
    intro a b
    rw [h, hfoot a, hfoot b]
    exact hphase a b
  · right
    intro a b
    rw [h, hfoot a, hfoot b, hphase a b]

/-- The BV half-period condition of two actual intrinsic feet is exactly
the half-period condition of their actual prescribed global projections. -/
theorem OriginalFNIntrinsicPants.cuffMap_phase_sq_eq_one_iff
    (D : OriginalFNIntrinsicPants M C globalCuff) (i : Fin 3)
    (hq : Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (a b : range (D.cuff i).curve) :
    originalCuffTwistPhase (D.cuff i) (D.simple i) a b ^ 2 = 1 ↔
      originalCuffTwistPhase (globalCuff i) hq (D.cuffMap i a) (D.cuffMap i b) ^ 2 = 1 := by
  rcases D.cuffMap_phase_eq_or_inv i hq with h | h
  · rw [h]
  · rw [h, inv_pow, inv_eq_one]

/-- Two independently chosen original C1 shortest seams at the same
intrinsic copy produce feet whose displacement is an integer multiple of the half-period on the prescribed global
cuff. Their two other target cuff indices may differ, and no injectivity of
the whole projection or distinction of different global cuff images is used. -/
theorem OriginalFNIntrinsicPants.projected_shortest_c1_seam_feet_phase_sq_eq_one
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hq : Function.Injective ((globalCuff i).periodic.lift : AddCircle (1 : ℝ) → X))
    (p r : HyperbolicSurfaceC1CurvePiece D.model)
    (hp₀ : p.curve 0 ∈ range (D.cuff i).curve) (hp₁ : p.curve 1 ∈ range (D.cuff j).curve)
    (hr₀ : r.curve 0 ∈ range (D.cuff i).curve) (hr₁ : r.curve 1 ∈ range (D.cuff k).curve)
    (hminp : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength s)
    (hminr : ∀ s : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range s.curve ⊆ closure D.kernel → s.curve 0 ∈ range (D.cuff i).curve → s.curve 1 ∈ range (D.cuff k).curve →
        ENNReal.ofReal r.length ≤ D.model.rectifiableCurveLength s) :
    originalCuffTwistPhase (globalCuff i) hq
      (D.cuffMap i ⟨p.curve 0, hp₀⟩) (D.cuffMap i ⟨r.curve 0, hr₀⟩) ^ 2 = 1 :=
  (D.cuffMap_phase_sq_eq_one_iff i hq _ _).mp
    (D.shortest_c1_seam_feet_phase_sq_eq_one i j k hij hik p r hp₀ hp₁ hr₀ hr₁ hminp hminr)

end LowDimensionalTopology.Geometry.Teichmuller
