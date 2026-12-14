module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutLiftGeometry

/-! Full lifts of an actual simple multicurve are uniquely determined by
one common point, including when their cuff labels are compared. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem HalfPlaneLine.exists_SL_axis_frame (L : HalfPlaneLine) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      range (fun r : ℝ => A • imaginaryAxisParam r) = L.carrier := by
  obtain ⟨Q, hQ⟩ := L.exists_SL_normalizer
  have hmap : (Q • · : ℍ → ℍ) '' L.carrier = (HalfPlaneLine.vertical 0).carrier := by
    have h := congrArg HalfPlaneLine.carrier hQ
    rwa [HalfPlaneLine.realGLMap_carrier] at h
  refine ⟨Q⁻¹, ?_⟩
  rw [translated_imaginaryAxisParam_range, HalfPlaneLine.realGLMap_carrier, ← hmap, image_image]
  change (fun z : ℍ => Q⁻¹ • (Q • z)) '' L.carrier = L.carrier
  simp only [inv_smul_smul, image_id']

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem complete_multicut_lift_line_eq_of_mem
    {ι : Type*} {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : ι → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdis : Pairwise (fun i j => Disjoint (range (q i).curve) (range (q j).curve)))
    (i j : ι) (L K : HalfPlaneLine)
    (hL : M.halfPlaneCover '' L.carrier ⊆ range (q i).curve)
    (hK : M.halfPlaneCover '' K.carrier ⊆ range (q j).curve)
    (u : ℍ) (huL : u ∈ L.carrier) (huK : u ∈ K.carrier) : L = K := by
  by_cases hij : i = j
  · subst j
    exact (q i).complete_lift_line_unique (hq i) L K u huL huK hL hK
  · exact (disjoint_left.mp (hdis hij) (hL ⟨u, huL, rfl⟩) (hK ⟨u, huK, rfl⟩)).elim

end LowDimensionalTopology.Geometry.Surfaces
