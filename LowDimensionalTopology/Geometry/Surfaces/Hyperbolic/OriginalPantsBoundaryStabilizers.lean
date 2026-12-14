module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryLifts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftConvexity
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.AxisPeriodPath

/-! Actual full-period boundary transformations preserve every original lift
component adjacent to their axis. This follows from the original covering and
the genuine path inside its isolated canonical strip; side preservation is not
an additional certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R} {P : Set X}

private theorem isolated_boundary_period_component
    (hP : IsOpen P) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hdeck : ∀ u : ℍ, M.halfPlaneCover (A • u) = M.halfPlaneCover u)
    (hstrip : hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' frontier P =
      (hHyperbolicAxis A hA ht).carrier)
    (z : M.halfPlaneCover ⁻¹' P)
    (hmeet : (hCanonicalRegion A ∩ connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val).Nonempty) :
    (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
      connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val := by
  let V := M.halfPlaneCover ⁻¹' P
  let C := connectedComponentIn V z.val
  let E := (hSLIsometry A).toHomeomorph
  have hV : IsOpen V := hP.preimage M.halfPlaneCover_covering.continuous
  have hfront : M.halfPlaneCover ⁻¹' frontier P = frontier V :=
    M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P
  have hEV : E '' V = V := by
    apply subset_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      change M.halfPlaneCover (A • u) ∈ P
      rw [hdeck]
      exact hu
    · intro u hu
      refine ⟨A⁻¹ • u, ?_, smul_inv_smul A u⟩
      have he : M.halfPlaneCover (A⁻¹ • u) = M.halfPlaneCover u := by
        simpa only [smul_inv_smul] using (hdeck (A⁻¹ • u)).symm
      change M.halfPlaneCover (A⁻¹ • u) ∈ P
      rw [he]
      exact hu
  obtain ⟨u, huN, huC⟩ := hmeet
  have huV : u ∈ V := connectedComponentIn_subset V z.val huC
  have huF : u ∉ frontier V := by
    rw [hV.frontier_eq]
    exact fun h => h.2 huV
  have huL : u ∉ (hHyperbolicAxis A hA ht).carrier := by
    intro huL
    have huB := (Set.ext_iff.mp hstrip u).mpr huL
    exact huF (hfront ▸ huB.2)
  obtain ⟨γ, hγ⟩ := hHyperbolic_canonicalStrip_joined_period A hA ht u huN huL
  have hγF : range γ ⊆ (frontier V)ᶜ := by
    rintro _ ⟨t, rfl⟩ htF
    apply (hγ t).2
    rw [← hstrip]
    exact ⟨(hγ t).1, hfront.symm ▸ htF⟩
  have hstay : range γ ⊆ connectedComponentIn (frontier V)ᶜ u :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ hγF
  have hAu : A • u ∈ C := by
    have h := hstay ⟨1, γ.target⟩
    rw [← connectedComponentIn_open_eq_compl_frontier hV huV,
      ← connectedComponentIn_eq huC] at h
    exact h
  change E '' C = C
  calc
    E '' C = E '' connectedComponentIn V u := congrArg (fun T => E '' T) (connectedComponentIn_eq huC)
    _ = connectedComponentIn (E '' V) (E u) := E.image_connectedComponentIn huV
    _ = connectedComponentIn V (A • u) := by rw [hEV]; rfl
    _ = C := (connectedComponentIn_eq hAu).symm

/-- The same original full boundary period preserves each chosen component
whose closure meets its genuine axis. The matrix, strip, and component action
are all produced from the original simple cuff, with its full traversal. -/
theorem IsHyperbolicPairOfPants.exists_boundary_period_stabilizes_adjacent_components
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
      (∀ u : ℍ, M.halfPlaneCover (A • u) = M.halfPlaneCover u) ∧
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      range q.curve = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
      ∀ z : M.halfPlaneCover ⁻¹' P,
        (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) ∩
          (hHyperbolicAxis A hA ht).carrier).Nonempty →
        (A • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
          connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val := by
  obtain ⟨A, hA, ht, hdeck, hcov, haxis, hopen, hsub, hstrip⟩ :=
    hP.exists_boundary_canonical_strip q hq hx htrace
  refine ⟨A, hA, ht, hdeck, hcov, haxis, ?_⟩
  intro z hmeet
  obtain ⟨u, huC, huL⟩ := hmeet
  exact isolated_boundary_period_component hP.1 A hA ht hdeck hstrip z
    (mem_closure_iff.mp huC (hCanonicalRegion A) hopen (hsub huL))

end LowDimensionalTopology.Geometry.Surfaces
