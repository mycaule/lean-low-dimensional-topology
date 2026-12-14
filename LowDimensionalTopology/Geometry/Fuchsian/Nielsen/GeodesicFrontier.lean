module

public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreGeodesicBoundary

/-! The actual frontier of a finitely generated, elliptic-free Nielsen core
has simple original closed geodesics. No signature or boundary count is assumed.
The cycles and primitive axes are those of this same original group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Surfaces

/-- Every entire frontier component of the actual projected open core is the
image of a single-traversal original closed geodesic on the same quotient. -/
theorem finitelyGenerated_openCore_geodesicFrontier
    {H : Subgroup complexMobiusGroup} (P : UnitDiscFuchsianGroup H)
    (hno : ∀ g ∈ H, g ≠ 1 → ¬ MobiusElliptic g)
    (hNE : DiscreteGroups.IsNonElementary H) (hFG : H.FG) :
    ∀ x ∈ frontier (threeBoundaryOpenCore P hNE),
      ∃ q : OriginalClosedGeodesic (threeBoundaryQuotientModel P hno),
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient P.domain) ∧
        range q.curve = connectedComponentIn (frontier (threeBoundaryOpenCore P hNE)) x := by
  intro x hx
  obtain ⟨w, hw, hwN, _n, _S, _hr, _hS⟩ := finitelyGenerated_nielsenCore_polygon P hNE hFG
  let hD := dirichletDomain_isConvexFuchsianPolygon P w hw
  let hfin := finitelyGenerated_dirichlet_sides_finite P hNE hFG w hw
  let hwD := dirichletDomain_center_mem P w hw
  obtain ⟨J, hc, hv⟩ := nielsenCore_actual_marked_cyclic_boundary hD hNE hFG hfin w hwD hwN
  rw [← nielsenProjectedBoundaryCycles_eq_openCore_frontier hD hNE hFG hfin w hwD hwN J hc hv] at hx
  obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
  obtain ⟨b, rfl⟩ := Quotient.exists_rep c
  let side := nielsenCyclicBoundaryUnpairedSide hD hNE hFG hfin w hwD hwN J hc hv b
  obtain ⟨q, hcircle, htrace⟩ :=
    nielsenBoundaryLine_original_simple_closed_geodesic P hno hNE hFG side.val side.property.1
  refine ⟨q, hcircle, htrace.trans ?_⟩
  exact (nielsenProjectedBoundaryCycle_eq_completeLine hD hNE hFG hfin w hwD hwN J hc hv b).symm.trans
    (nielsenProjectedBoundaryCycle_eq_connectedComponentIn hD hNE hFG hfin w hwD hwN J hc hv
      (Quotient.mk _ b) hxc).symm

end LowDimensionalTopology.Geometry.Fuchsian
