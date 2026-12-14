module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryEssential

/-!
# Original boundary components and their exact complete native line images

A finite disjoint closed circle census determines the genuine topological
components of the original retained boundary. The actual native line component
projects into the same circle by connectedness; every circle point projects
from that same line by lifting an actual circle path from the prescribed lift.
No primitive-axis or projected-geodesic certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- A finite disjoint family of closed connected sets gives its actual
connected components, including their original topology. -/
theorem connectedComponentIn_iUnion_finite_disjoint_closed
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) (hconn : ∀ i, IsPreconnected (C i))
    (hdis : Pairwise (fun i j => Disjoint (C i) (C j))) (i : ι) (x : X) (hx : x ∈ C i) :
    connectedComponentIn (⋃ j, C j) x = C i := by
  classical
  let B := ⋃ j, C j
  let D := ⋃ j : {j : ι // j ≠ i}, C j.val
  have hD : IsClosed D := isClosed_iUnion_of_finite (fun j => hC j.val)
  have hrel : IsClopen ((Subtype.val : B → X) ⁻¹' C i) := by
    refine ⟨(hC i).preimage continuous_subtype_val, ?_⟩
    have he : (Subtype.val : B → X) ⁻¹' C i = (Subtype.val : B → X) ⁻¹' Dᶜ := by
      ext y
      constructor
      · intro hy hother
        obtain ⟨j, hj⟩ := mem_iUnion.mp hother
        exact disjoint_left.mp (hdis j.property.symm) hy hj
      · intro hy
        obtain ⟨j, hj⟩ := mem_iUnion.mp y.property
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact False.elim (hy (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩))
    rw [he]
    exact hD.isOpen_compl.preimage continuous_subtype_val
  have hxB : x ∈ B := mem_iUnion.mpr ⟨i, hx⟩
  apply subset_antisymm
  · rw [connectedComponentIn_eq_image hxB]
    rintro y ⟨v, hv, rfl⟩
    exact hrel.connectedComponent_subset (show (⟨x, hxB⟩ : B).val ∈ C i from hx) hv
  · exact (hconn i).subset_connectedComponentIn hx (subset_iUnion C i)

end LowDimensionalTopology.Geometry.Auxiliary.Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- Each original boundary circle is the exact projection of one actual
complete native frontier line. Both directions use the same real cover. -/
theorem OriginalGeodesicBoundaryInput.stabilizerBoundaryCircle_native_component
    {n : ℕ} (c : Fin n → EssentialSimpleCircle input.stabilizerSurface)
    (hdis : Pairwise (fun i j => Disjoint (range (c i).val) (range (c j).val)))
    (hfront : input.stabilizerModel.discCover '' frontier input.stabilizerRegion = ⋃ i, range (c i).val)
    (i : Fin n) (z : ℍ) (hz : input.stabilizerModel.halfPlaneCover z = (c i).val 1) :
    ∃ L : HalfPlaneLine, z ∈ L.carrier ∧
      connectedComponentIn (frontier input.doubleOriginalLift) z = L.carrier ∧
      input.stabilizerModel.halfPlaneCover '' L.carrier = range (c i).val := by
  let := input.stabilizerRiemannSurface.t2Space
  let B := input.stabilizerInclusion '' (U : Set S)ᶜ
  have hB : B = ⋃ j, range (c j).val := input.stabilizerRegion_frontier_image.symm.trans hfront
  have hCi (j : Fin n) : IsClosed (range (c j).val) :=
    (isCompact_range (c j).val.continuous).isClosed
  have hCc (j : Fin n) : IsPreconnected (range (c j).val) := isPreconnected_range (c j).val.continuous
  have hcomp : connectedComponentIn B ((c i).val 1) = range (c i).val := by
    rw [hB]
    exact Auxiliary.Topology.connectedComponentIn_iUnion_finite_disjoint_closed
      (fun j => range (c j).val) hCi hCc hdis i _ (mem_range_self 1)
  have hmem (j : Fin n) (t : Circle) : (c j).val t ∈ B := hB.symm ▸ mem_iUnion.mpr ⟨j, mem_range_self t⟩
  have hzF : z ∈ frontier input.doubleOriginalLift := by
    rw [input.stabilizerHalfPlane_frontier_preimage]
    change input.stabilizerModel.halfPlaneCover z ∈ B
    exact hz.symm ▸ hmem i 1
  obtain ⟨L, hzL, hL⟩ := exists_line_component_of_closed_locally_lines isClosed_frontier
    input.stabilizerFrontier_native_line_germ z hzF
  have hLF : L.carrier ⊆ frontier input.doubleOriginalLift :=
    hL ▸ connectedComponentIn_subset _ _
  have hLc : IsPreconnected L.carrier := by
    obtain ⟨γ, hγ, hγr⟩ := L.exists_isometric_param
    exact hγr ▸ isPreconnected_range hγ.continuous
  have himageB : input.stabilizerModel.halfPlaneCover '' L.carrier ⊆ B := by
    rintro y ⟨w, hw, rfl⟩
    have h := hLF hw
    rw [input.stabilizerHalfPlane_frontier_preimage] at h
    exact h
  have hsub : input.stabilizerModel.halfPlaneCover '' L.carrier ⊆ range (c i).val := by
    rw [← hcomp]
    exact (hLc.image _
      input.stabilizerModel.halfPlaneCover_covering.continuous.continuousOn).subset_connectedComponentIn
       ⟨z, hzL, hz⟩ himageB
  refine ⟨L, hzL, hL, subset_antisymm hsub ?_⟩
  rintro y ⟨t, rfl⟩
  let θ := ((PathConnectedSpace.somePath (1 : Circle) t).map (c i).val.continuous).toContinuousMap
  have hθ₀ : θ 0 = input.stabilizerModel.halfPlaneCover z :=
    (congrArg (c i).val (PathConnectedSpace.somePath (1 : Circle) t).source).trans hz.symm
  obtain ⟨f, hf, h₀⟩ := input.stabilizerModel.halfPlaneCover_covering.exists_path_lifts θ z hθ₀
  have hfmem (r : I) : f r ∈ frontier input.doubleOriginalLift := by
    rw [input.stabilizerHalfPlane_frontier_preimage]
    change input.stabilizerModel.halfPlaneCover (f r) ∈ B
    have he : input.stabilizerModel.halfPlaneCover (f r) = θ r := congrFun hf r
    exact he.symm ▸ hmem i ((PathConnectedSpace.somePath (1 : Circle) t) r)
  have hfsub : range f ⊆ connectedComponentIn (frontier input.doubleOriginalLift) z :=
    (isPreconnected_range f.continuous).subset_connectedComponentIn
      ⟨0, h₀⟩ (fun _ hw => by obtain ⟨r, rfl⟩ := hw; exact hfmem r)
  have hf₁ : f 1 ∈ L.carrier := hL ▸ hfsub (mem_range_self 1)
  refine ⟨f 1, hf₁, ?_⟩
  exact (congrFun hf 1).trans (congrArg (c i).val (PathConnectedSpace.somePath (1 : Circle) t).target)

end LowDimensionalTopology.Geometry.Surfaces
