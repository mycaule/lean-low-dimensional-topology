module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenMetricDouble

/-! The actual complete metric double requires only the original complete
geodesic-boundary metric and a nonempty boundary. Finite area, finite
presentation and a finite-CW Euler characteristic are not prerequisites. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Two copies of a connected space glued along a nonempty subset form
a connected literal double, with the actual quotient topology. -/
theorem boundaryDouble_connectedSpace_of_nonempty
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    (B : Set S) (hB : B.Nonempty) : ConnectedSpace (BoundaryDouble S B) := by
  let q₁ : S → BoundaryDouble S B := fun x => Quotient.mk (boundaryDoubleSetoid S B) (true, x)
  let q₂ : S → BoundaryDouble S B := fun x => Quotient.mk (boundaryDoubleSetoid S B) (false, x)
  have hq₁ : Continuous q₁ := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have hq₂ : Continuous q₂ := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx⟩ := hB
  have hglue : q₁ x = q₂ x := Quotient.sound ⟨rfl, Or.inr hx⟩
  have hmeet : (range q₁ ∩ range q₂).Nonempty := ⟨q₁ x, ⟨x, rfl⟩, x, hglue.symm⟩
  have hconn : IsConnected (range q₁ ∪ range q₂) :=
    (isConnected_range hq₁).union hmeet (isConnected_range hq₂)
  have hcover : range q₁ ∪ range q₂ = univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      rcases z with ⟨b, y⟩
      cases b
      · exact Or.inr ⟨y, rfl⟩
      · exact Or.inl ⟨y, rfl⟩
  exact connectedSpace_iff_univ.mpr (hcover ▸ hconn)

/-- The original complete metric has a real complete metric double on
the same literal two-sheet quotient. Each original sheet is isometric;
no area or finite-topology hypothesis is inserted into this construction. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_complete_metric_double
    {S : Type} [tS : TopologicalSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hB : ((U : Set S)ᶜ).Nonempty) :
    ∃ m : MetricSpace (BoundaryDouble S (U : Set S)ᶜ),
      m.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (BoundaryDouble S (U : Set S)ᶜ)) ∧
      @CompleteSpace (BoundaryDouble S (U : Set S)ᶜ) m.toUniformSpace ∧
      ConnectedSpace (BoundaryDouble S (U : Set S)ᶜ) ∧
      (letI : MetricSpace S := G.metric.replaceTopology G.topology_eq
       letI : MetricSpace (BoundaryDouble S (U : Set S)ᶜ) := m
       ∀ b : Bool, Isometry (β := BoundaryDouble S (U : Set S)ᶜ) (fun s : S =>
         (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ))) := by
  let := G.metric.replaceTopology G.topology_eq
  let : CompleteSpace S := by
    change @CompleteSpace S (G.metric.replaceTopology G.topology_eq).toUniformSpace
    exact (congrArg (fun m : MetricSpace S => @CompleteSpace S m.toUniformSpace)
      (MetricSpace.replaceTopology_eq G.metric G.topology_eq)).mpr G.complete
  let := G.connected
  let : Nonempty {s : S // s ∉ U} := hB.to_subtype
  refine ⟨boundaryDoubleMetric (U : Set S)ᶜ U.isOpen.isClosed_compl,
    boundaryDoubleMetric_topology _ _, boundaryDoubleMetric_complete _ _,
    boundaryDouble_connectedSpace_of_nonempty _ hB, ?_⟩
  intro b
  exact boundaryDoubleMetric_sheet_isometry (U : Set S)ᶜ U.isOpen.isClosed_compl b

end LowDimensionalTopology.Geometry.Surfaces
