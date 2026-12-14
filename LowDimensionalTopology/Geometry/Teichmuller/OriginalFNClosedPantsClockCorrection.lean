/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsClockExtension
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsClockHomeomorphs
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNLabelledClosedPants
/-! Boundary clock correction on the actual original closed pants kernels.
Actual finite-cut half-space charts produce every collar internally. The
result is an ambient isotopy with exact labelled boundary values and an
unchanged open neighbourhood of the original interior point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti Hyperbolic

/-- Conjugating a genuine ambient isotopy by the unchanged whole
homeomorphism retains every time slice and its inverse. -/
def closedPantsConjugateIsotopy
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (E : Y ≃ₜ Z) (Φ : AmbientIsotopy Z) : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => E.symm (Φ.toContinuousMap (p.1, E p.2)), by fun_prop⟩
  isHomeomorph_total' := by
    let K := ((Homeomorph.refl I).prodCongr E).trans
      (Φ.totalHomeomorph.trans ((Homeomorph.refl I).prodCongr E.symm))
    convert K.isHomeomorph using 1
    ext p <;> cases p <;> simp [K, Homeomorph.trans_apply]
  map_zero_left' y := by
    change E.symm (Φ.toContinuousMap (0, E y)) = y
    rw [Φ.map_zero_left, E.symm_apply_apply]

@[simp]
theorem closedPantsConjugateIsotopy_apply
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (E : Y ≃ₜ Z) (Φ : AmbientIsotopy Z) (t : I) (y : Y) :
    (closedPantsConjugateIsotopy E Φ).toContinuousMap (t, y) =
      E.symm (Φ.toContinuousMap (t, E y)) := rfl

@[simp]
theorem closedPantsConjugateIsotopy_final_apply
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (E : Y ≃ₜ Z) (Φ : AmbientIsotopy Z) (y : Y) :
    (closedPantsConjugateIsotopy E Φ).finalHomeomorph y =
      E.symm (Φ.finalHomeomorph (E y)) := by
  simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
    closedPantsConjugateIsotopy_apply]

/-- The corrected homeomorphism acts on the original whole closed core,
keeps its exact three pulled-back clocks, and is the identity near its actual
interior point corresponding to the standard origin. -/
theorem exists_closed_pants_clock_correction
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (E : Y ≃ₜ pantsClosedPlanarRegion) (h : Fin 3 → Circle ≃ₜ Circle)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom (h i) = 1) :
    ∃ Ψ : AmbientIsotopy Y,
      (∀ i x, Ψ.finalHomeomorph (E.symm (pantsBoundaryClock i x)) =
        E.symm (pantsBoundaryClock i (h i x))) ∧
      ∃ V : Set Y, IsOpen V ∧ E.symm pantsClosedOrigin ∈ V ∧
        ∀ t y, y ∈ V → Ψ.toContinuousMap (t, y) = y := by
  obtain ⟨Φ, hb, V, hV, h0V, hfix⟩ :=
    exists_standard_pants_clock_isotopy_of_closed_comparison E h hdeg
  refine ⟨closedPantsConjugateIsotopy E Φ, ?_, E ⁻¹' V,
    hV.preimage E.continuous, ?_, ?_⟩
  · intro i x
    rw [closedPantsConjugateIsotopy_final_apply, E.apply_symm_apply, hb]
  · change E (E.symm pantsClosedOrigin) ∈ V
    rwa [E.apply_symm_apply]
  · intro t y hy
    rw [closedPantsConjugateIsotopy_apply, hfix t (E y) hy, E.symm_apply_apply]


/-- The original labelled boundary subset receives its actual circle
coordinate from the given whole closed-core comparison. -/
def closedPantsLabelledBoundaryCircleHomeomorph
    {Y : Type*} [TopologicalSpace Y] (E : Y ≃ₜ pantsClosedPlanarRegion)
    (A : Fin 3 → Set Y)
    (hA : ∀ i y, y ∈ A i ↔ (E y).val ∈ pantsModelBoundaryCircle i) (i : Fin 3) :
    A i ≃ₜ Circle :=
  (E.subtype (hA i)).trans (pantsBoundaryClockHomeomorph i).symm

@[simp]
theorem closedPantsLabelledBoundaryCircleHomeomorph_symm_val
    {Y : Type*} [TopologicalSpace Y] (E : Y ≃ₜ pantsClosedPlanarRegion)
    (A : Fin 3 → Set Y)
    (hA : ∀ i y, y ∈ A i ↔ (E y).val ∈ pantsModelBoundaryCircle i) (i : Fin 3) (v : Circle) :
    ((closedPantsLabelledBoundaryCircleHomeomorph E A hA i).symm v).val =
      E.symm (pantsBoundaryClock i v) := rfl

/-- Arbitrary positive changes on the three actual labelled boundary
subsets extend simultaneously. There is no supplied collar certificate,
and the actual original boundary maps occur literally in the conclusion. -/
theorem exists_labelled_closed_pants_boundary_correction
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    (E : Y ≃ₜ pantsClosedPlanarRegion) (A : Fin 3 → Set Y)
    (hA : ∀ i y, y ∈ A i ↔ (E y).val ∈ pantsModelBoundaryCircle i)
    (h : ∀ i, A i ≃ₜ A i)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom
      ((closedPantsLabelledBoundaryCircleHomeomorph E A hA i).symm.trans
        ((h i).trans (closedPantsLabelledBoundaryCircleHomeomorph E A hA i))) = 1) :
    ∃ Ψ : AmbientIsotopy Y,
      (∀ i (x : A i), Ψ.finalHomeomorph x.val = (h i x).val) ∧
      ∃ V : Set Y, IsOpen V ∧ E.symm pantsClosedOrigin ∈ V ∧
        ∀ t y, y ∈ V → Ψ.toContinuousMap (t, y) = y := by
  let K := closedPantsLabelledBoundaryCircleHomeomorph E A hA
  obtain ⟨Ψ, hb, hV⟩ := exists_closed_pants_clock_correction E
    (fun i => (K i).symm.trans ((h i).trans (K i))) hdeg
  refine ⟨Ψ, ?_, hV⟩
  intro i x
  have hh := hb i (K i x)
  rw [← closedPantsLabelledBoundaryCircleHomeomorph_symm_val E A hA i,
    ← closedPantsLabelledBoundaryCircleHomeomorph_symm_val E A hA i] at hh
  simpa only [K, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using hh

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic TauCeti
open LowDimensionalTopology.Unproved.Teichmuller

/-- The original reference closed kernel receives its actual half-space
atlas from the original finite geodesic cut. Its arbitrary recorded model
is not identified with a newly chosen canonical cover. -/
@[instance_reducible]
def OriginalFNRealization.closedPantsChartedSpace
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    ChartedSpace (EuclideanHalfSpace 2) (closure (D.pants a).kernel) := by
  let L := range (fun j => range (D.cuff j).curve)
  have hL : L.Finite := finite_range _
  let : ChartedSpace (EuclideanHalfSpace 2)
      (HubbardCut M (D.component a).val (D.pants a).seed) :=
    M.geodesicComplementCut_chartedSpace L hL D.decomposing.pairwise_disjoint
      (fun _ hC => D.decomposing.exists_geodesic hC)
      (D.component a).val (D.component a).property (D.pants a).seed
  exact (hubbardCutClosedKernelHomeomorph M (D.component a).val (D.pants a).seed).chartedSpace

/-- Clock correction on the SAME actual reference pants kernel. All
collars are produced internally; the chosen original model and both labels
of a later self-gluing remain unchanged. -/
theorem OriginalFNRealization.exists_closed_pants_clock_correction
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (E : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion)
    (h : Fin 3 → Circle ≃ₜ Circle)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom (h i) = 1) :
    ∃ Ψ : AmbientIsotopy (closure (D.pants a).kernel),
      (∀ i x, Ψ.finalHomeomorph (E.symm (pantsBoundaryClock i x)) =
        E.symm (pantsBoundaryClock i (h i x))) ∧
      ∃ V : Set (closure (D.pants a).kernel), IsOpen V ∧ E.symm pantsClosedOrigin ∈ V ∧
        ∀ t y, y ∈ V → Ψ.toContinuousMap (t, y) = y := by
  let := D.closedPantsChartedSpace a
  exact Surfaces.exists_closed_pants_clock_correction E h hdeg

/-- The same original closed label comparison restricts to the actual
original open kernel, with no connectivity premise on an arbitrary model's
whole inverse image. -/
def OriginalFNRealization.closedPantsOpenHomeomorph
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (E : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion) :
    (D.pants a).kernel ≃ₜ pantsPlanarRegion := by
  let := (D.pants a).riemannSurface.toRiemannAtlas.toChartedSpace
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, he⟩ := D.decomposing.exists_geodesic hC
    exact ⟨q, he⟩
  have hreg := M.geodesicComplement_kernel_regular L (finite_range _) hgeo
    (D.component a).val (D.component a).property (D.pants a).seed
  have hi (q : closure (D.pants a).kernel) :
      q.val ∈ (D.pants a).kernel ↔ (E q).val ∈ pantsPlanarRegion := by
    have hh := GraphMinor.Surface.isInteriorPoint_homeomorph_iff E q
    rw [complexChartedSpace_isInteriorPoint_subtype_iff,
      complexChartedSpace_isInteriorPoint_subtype_iff, interior_pantsClosedPlanarRegion, hreg] at hh
    exact hh.symm
  exact (openSubsetClosedCarrierHomeomorph _ _ subset_closure).trans
    ((E.subtype hi).trans pantsOpenClosedInteriorHomeomorph.symm)

@[simp]
theorem OriginalFNRealization.closedPantsOpenHomeomorph_apply
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2))
    (E : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion) (u : (D.pants a).kernel) :
    (D.closedPantsOpenHomeomorph a E u).val = (E ⟨u.val, subset_closure u.property⟩).val := rfl

end LowDimensionalTopology.Geometry.Teichmuller
