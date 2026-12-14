module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCircleImage

/-! Actual geodesic circles pulled back to the same original metric surface
through its isometric inclusion in a whole hyperbolic model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- The exact embedded source circle is geodesic in its original metric
whenever its image is an actual simple geodesic of the ambient model. The
whole source need not itself be that ambient model. -/
theorem originalGeodesicCircleImage_of_isometric_embedding
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
    (j : S → Y) (hj : IsEmbedding j)
    (hmetric : ∀ x y : S, G.metric.dist x y = M.distance (j x) (j y))
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (c : C(Circle, S)) (htrace : range (j ∘ c) = range q.curve) :
    OriginalGeodesicCircleImage G c := by
  let := G.metric.replaceTopology G.topology_eq
  obtain ⟨r, hrinj, hrtrace, ell, hell, hlocal⟩ := q.exists_constantSpeed_circle hq
  have hrt : range r = range (j ∘ c) := hrtrace.trans htrace.symm
  have hrj (z : Circle) : r z ∈ range j := by
    have hz : r z ∈ range (j ∘ c) := hrt ▸ mem_range_self z
    obtain ⟨w, hw⟩ := hz
    exact ⟨c w, hw⟩
  let H : S ≃ₜ range j := hj.toHomeomorph
  let rS : C(Circle, S) :=
    ⟨fun z => H.symm ⟨r z, hrj z⟩, H.symm.continuous.comp (r.continuous.subtype_mk _)⟩
  have hrS (z : Circle) : j (rS z) = r z :=
    congrArg Subtype.val (H.apply_symm_apply ⟨r z, hrj z⟩)
  have hrSinj : Function.Injective rS := by
    intro z w h
    apply hrinj
    rw [← hrS, ← hrS, h]
  have hrSrange : range rS = range c := by
    apply hj.injective.image_injective
    rw [← range_comp, ← range_comp]
    exact (congrArg range (funext hrS)).trans hrt
  refine ⟨rS, hrSinj, hrSrange, ell, hell, ?_⟩
  intro t
  obtain ⟨eps, heps, hd⟩ := hlocal t
  refine ⟨eps, heps, ?_⟩
  intro s hs u hu
  change G.metric.dist _ _ = _
  rw [hmetric, hrS, hrS]
  exact hd s hs u hu

end LowDimensionalTopology.Geometry.Surfaces
