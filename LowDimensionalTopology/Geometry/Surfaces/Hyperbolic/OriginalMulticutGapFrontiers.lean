module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutGapPieces
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutChamberIntersection

/-! The two original complete cuff lifts bordering a crossing gap belong
to the frontier of its actual native chamber. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem HyperbolicSurfaceModel.complete_cut_line_subset_frontier_of_mem
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (C : nativeGeodesicCutChamber M L) (A : HalfPlaneLine)
    (hA : A.carrier ⊆ M.halfPlaneCover ⁻¹' ⋃₀ L)
    (u : ℍ) (huA : u ∈ A.carrier) (huC : u ∈ frontier C.val) :
    A.carrier ⊆ frontier C.val := by
  let := R.t2Space
  let K := M.halfPlaneCover ⁻¹' ⋃₀ L
  have hK : IsClosed K :=
    (hL.isCompact_sUnion (fun D hD => by
      obtain ⟨q, _hq, rfl⟩ := hgeo D hD
      exact q.isCompact_trace)).isClosed.preimage M.halfPlaneCover_covering.continuous
  have hlocal : ∀ z ∈ frontier C.val, ∃ l : HalfPlaneLine, z ∈ l.carrier ∧
      ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧ frontier C.val ∩ W = l.carrier ∩ W := by
    obtain ⟨v, _hv, hvC⟩ := C.property
    intro z hz
    rw [← hvC] at hz ⊢
    exact M.halfPlane_geodesicCut_frontier_line_germ L hL hdis hgeo v z hz
  obtain ⟨N, huN, hCN⟩ :=
    exists_line_component_of_closed_locally_lines isClosed_frontier hlocal u huC
  have hNC : N.carrier ⊆ frontier C.val := hCN ▸ connectedComponentIn_subset _ _
  have hNK : N.carrier ⊆ K := hNC.trans (C.frontier_subset hK)
  obtain ⟨B, O, hO, huO, _hBO, hOK⟩ :=
    M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u (hA huA)
  have hAB : A = B := halfPlaneLine_eq_of_open_segment B A O hO ⟨u, huA, huO⟩ (by
    intro w hw
    exact hOK ▸ And.intro hw.2 (hA hw.1))
  have hNB : N = B := halfPlaneLine_eq_of_open_segment B N O hO ⟨u, huN, huO⟩ (by
    intro w hw
    exact hOK ▸ And.intro hw.2 (hNK hw.1))
  rwa [hAB, ← hNB]

namespace NativeMulticutCrossingPeriodData

variable {ι : Type*} [Fintype ι] {X : Type} [TopologicalSpace X]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {Z : ι → Set X} {reference : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}

def nativeGapChamber
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ Z reference b T n) (i : Fin n) :
    nativeGeodesicCutChamber M (range Z) :=
  ⟨d.liftedGapPiece i, d.clock (d.gapMiddle i), by
    simpa only [mem_compl_iff, mem_preimage, sUnion_range] using d.gap i _ (d.gapMiddle_mem i), by
    simp only [liftedGapPiece, sUnion_range]⟩

theorem bordering_lines_subset_gap_frontier
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ Z reference b T n)
    (hdis : Pairwise (fun i j => Disjoint (Z i) (Z j)))
    (hgeo : ∀ j, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = Z j)
    (i : Fin n) :
    range (fun r : ℝ => d.normalizer i.castSucc • imaginaryAxisParam r) ⊆
        frontier (d.liftedGapPiece i) ∧
      range (fun r : ℝ => d.normalizer i.succ • imaginaryAxisParam r) ⊆
        frontier (d.liftedGapPiece i) := by
  have hfinite : (range Z).Finite := finite_range Z
  have hpair : (range Z).Pairwise Disjoint := by
    rintro A ⟨j, rfl⟩ B ⟨k, rfl⟩ hne
    exact hdis (fun h => hne (congrArg Z h))
  have hgeos : ∀ C ∈ range Z, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C := by
    rintro C ⟨j, rfl⟩
    exact hgeo j
  have hline (j : Fin (n + 1)) := translated_imaginaryAxisParam_range (d.normalizer j)
  have hsub (j : Fin (n + 1)) :
      ((HalfPlaneLine.vertical 0).realGLMap
        (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizer j))).carrier ⊆
          M.halfPlaneCover ⁻¹' ⋃₀ range Z := by
    intro u hu
    rw [sUnion_range]
    apply mem_iUnion.mpr
    refine ⟨d.label j, ?_⟩
    rw [← d.trace j]
    exact ⟨u, (hline j).symm ▸ hu, rfl⟩
  have hcross (j : Fin (n + 1)) : d.clock (d.cuts j) ∈
      ((HalfPlaneLine.vertical 0).realGLMap
        (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizer j))).carrier :=
    hline j ▸ d.crossing j
  have hends := d.lifted_gap_endpoints_mem_frontier i
  constructor
  · rw [hline]
    exact M.complete_cut_line_subset_frontier_of_mem (range Z) hfinite hpair hgeos
      (d.nativeGapChamber i) _ (hsub i.castSucc) _ (hcross i.castSucc) hends.1
  · rw [hline]
    exact M.complete_cut_line_subset_frontier_of_mem (range Z) hfinite hpair hgeos
      (d.nativeGapChamber i) _ (hsub i.succ) _ (hcross i.succ) hends.2

end NativeMulticutCrossingPeriodData
end LowDimensionalTopology.Geometry.Surfaces
