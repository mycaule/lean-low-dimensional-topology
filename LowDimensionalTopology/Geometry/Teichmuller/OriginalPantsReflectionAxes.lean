module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLocalBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffAxisNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionOrientation
/-!
# Align the actual negative reflection lift with an original boundary axis

The original simple cuff produces its actual full-period covering matrix and
canonical strip. A genuine own deck element aligns one point of the image
axis; the real isolated frontier inside the open strip gives a second point,
forcing equality of the complete lines. No same-axis premise is supplied.
The FN consumer treats the fixed intrinsic-copy case of the actual permutation;
the geometric side and clock-direction conclusions remain separate steps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

/-- Align an actual negative lift with any complete original boundary axis. -/
theorem HyperbolicSurfaceModel.exists_negative_geodesic_axis_normalization
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) {P : Set X} (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic M) {x : X} (_hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x)
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (F : X ≃ₜ X) (hFq : F '' range q.curve = range q.curve)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ z, M.halfPlaneCover (g • z) = F (M.halfPlaneCover z)) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ z, M.halfPlaneCover (B • z) = M.halfPlaneCover z) ∧
      (Matrix.SpecialLinearGroup.mapGL ℝ B * g).val.det < 0 ∧
      (∀ z, M.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ B * g) • z) =
        F (M.halfPlaneCover z)) ∧
      L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B * g) = L :=
  M.exists_negative_line_normalization (range q.curve) (frontier P)
    (fun _y hy => connectedComponentIn_subset (frontier P) x (htrace ▸ hy))
    (fun u hu => hP.halfPlane_frontier_isolated_line M P u hu)
    L haxis F hFq g hg hcover

/-- A whole-cuff-preserving actual negative covering lift can be aligned
with the actual original full-period axis by a genuine same-cover deck move. -/
theorem HyperbolicSurfaceModel.exists_negative_boundary_axis_normalization
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) {P : Set X} (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x)
    (F : X ≃ₜ X) (hFq : F '' range q.curve = range q.curve)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ z, M.halfPlaneCover (g • z) = F (M.halfPlaneCover z)) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
      (B : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ z, M.halfPlaneCover (A • z) = M.halfPlaneCover z) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      (∀ z, M.halfPlaneCover (B • z) = M.halfPlaneCover z) ∧
      (Matrix.SpecialLinearGroup.mapGL ℝ B * g).val.det < 0 ∧
      (∀ z, M.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ B * g) • z) =
        F (M.halfPlaneCover z)) ∧
      (hHyperbolicAxis A hA ht).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B * g) =
        hHyperbolicAxis A hA ht := by
  obtain ⟨A, hA, ht, hdeckA, hcov, haxis, _hO, _hLO, _hstrip⟩ :=
    hP.exists_boundary_canonical_strip q hq hx htrace
  obtain ⟨B, hdeckB, hkneg, hkcover, hKL⟩ :=
    M.exists_negative_geodesic_axis_normalization hP q hx htrace
      (hHyperbolicAxis A hA ht) haxis F hFq g hg hcover
  exact ⟨A, hA, ht, B, hdeckA, hcov, haxis, hdeckB, hkneg, hkcover, hKL⟩
end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- The fixed-copy branch of the actual intrinsic permutation derives a
negative lift preserving the full original cuff axis, without an axis certificate. -/
theorem OriginalFNIntrinsicPants.negative_axis_normalization_of_fixed_copy
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3))
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ z, D.model.halfPlaneCover (g • z) = F (D.model.halfPlaneCover z))
    (i : Fin 3) (hi : perm i = i) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
      (B : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ z, D.model.halfPlaneCover (A • z) = D.model.halfPlaneCover z) ∧
      LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop ∧
      range (D.cuff i).curve = D.model.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      (∀ z, D.model.halfPlaneCover (B • z) = D.model.halfPlaneCover z) ∧
      (Matrix.SpecialLinearGroup.mapGL ℝ B * g).val.det < 0 ∧
      (∀ z, D.model.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ B * g) • z) =
        F (D.model.halfPlaneCover z)) ∧
      (hHyperbolicAxis A hA ht).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B * g) =
        hHyperbolicAxis A hA ht := by
  have hm : range (D.cuff i).curve ∈ range (fun j => range (D.cuff j).curve) := mem_range_self i
  rw [D.frontier_census] at hm
  obtain ⟨x, hx, htrace⟩ := hm
  exact D.model.exists_negative_boundary_axis_normalization D.kernel_isHyperbolicPairOfPants
    (D.cuff i) (D.simple i) hx htrace.symm F (by simpa only [hi] using hcopies i) g hg hcover
end LowDimensionalTopology.Geometry.Teichmuller
