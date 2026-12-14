/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedPantsCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCircleImage
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIntrinsicBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCompletedCuffs

/-! All retained cuffs of the same genuine original metric completion.
Their projections are simple actual original geodesic circles. Distinct
intrinsic cuffs remain distinct even when their original images coincide. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller
open LowDimensionalTopology.Unproved.Teichmuller

/-- Construct all cuff maps on the very same original metric completed
piece and its actual three-ended core model. Every retained boundary point
is covered, and every projected cuff is an actual original simple geodesic
belonging to the prescribed cut family. No boundary-copy data are inputs. -/
theorem IsGeodesicDecomposingSystem.exists_original_completed_pants_piece_with_cuffs
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∃ (m : OriginalGeneralizedPantsModel) (V : OriginalIntrinsicCutCompletion G P)
      (e : V.Completed ≃ₜ m.Core) (c : Fin m.cuffs → C(Circle, V.Completed)),
      m.cusps = 0 ∧ m.cuffs = 3 ∧
      (letI := V.completedMetric
       ∀ a b : V.Completed, edist a b = m.lengthInf (e a) (e b)) ∧
      e '' range V.inclusion = m.openCore ∧
      (∀ i, Function.Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ i, range (c i)) = (range V.inclusion)ᶜ ∧
      (∀ i, Function.Injective (V.project.comp (c i)) ∧
        OriginalGeodesicCircleImage G (V.project.comp (c i))) ∧
      (∀ i, range (V.project.comp (c i)) ∈ L) ∧
      ∃ (W : HubbardCutCompletion M P s) (E : V.Completed ≃ₜ HubbardCut M P s)
        (b : Fin m.cuffs ≃
          {T : Set (HubbardCut M P s) // T ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)}),
        (∀ x, V.project x = W.projection (E x)) ∧
        (∀ a : P, E (V.inclusion a) = W.inclusion a) ∧
        ∀ i, E '' range (c i) = (b i).val := by
  classical
  let := R.compactSpace
  have hfinite := original_simpleGeodesicFamily_finite R hg hgenus hL.1
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C :=
    fun _ hC => hL.exists_geodesic hC
  obtain ⟨m, V, e, _hgroup, hcusps, hcuffs, hdist, hinterior, W, E, hproject, hinclusion⟩ :=
    hL.exists_original_completed_pants_piece R hg hgenus G hmetric P hP s
  obtain ⟨n, d, hinj, hdis, hcover, hcensus, _hfront⟩ :=
    M.geodesicComplementCut_boundary_circle_census L hfinite hL.pairwise_disjoint hgeo
      P hP s isClosed_closure.isCompact W
  have hdinj : Function.Injective (fun i => range (d i)) := by
    intro i j hij
    change range (d i) = range (d j) at hij
    by_contra hne
    have hx : d i 1 ∈ range (d j) := by
      rw [← hij]
      exact mem_range_self 1
    exact disjoint_left.mp (hdis hne) (mem_range_self 1) hx
  have hn : n = m.cuffs := by
    have hthree := M.geodesicComplementCut_pants_cuffs_ncard_eq_three L hfinite
      hgeo P hP s W (hL.isHyperbolicPairOfPants_of_mem R hg hgenus P hP)
    rw [← hcensus, Set.ncard_range_of_injective hdinj] at hthree
    simpa only [hcuffs, Nat.card_fin] using hthree
  let σ : Fin m.cuffs ≃ Fin n := (finCongr hn).symm
  let c (i : Fin m.cuffs) : C(Circle, V.Completed) :=
    (ContinuousMap.ofClass E.symm).comp (d (σ i))
  have hpoint (i : Fin m.cuffs) (z : Circle) : E (c i z) = d (σ i) z := E.apply_symm_apply _
  have hcinj (i : Fin m.cuffs) : Function.Injective (c i) :=
    E.symm.injective.comp (hinj (σ i))
  have hcdis : Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have heq : d (σ j) w = d (σ i) z := by
      simpa only [hpoint] using congrArg E hw
    exact disjoint_left.mp (hdis (fun h => hij (σ.injective h)))
      (mem_range_self z) ⟨w, heq⟩
  have hccover : (⋃ i, range (c i)) = (range V.inclusion)ᶜ := by
    ext x
    constructor
    · intro hx hxV
      obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨a, ha⟩ := hxV
      have hex : d (σ i) z ∈ range W.inclusion :=
        ⟨a, (hinclusion a).symm.trans ((congrArg E ha).trans (hpoint i z))⟩
      have hnot : d (σ i) z ∈ (range W.inclusion)ᶜ :=
        hcover ▸ mem_iUnion.mpr ⟨σ i, mem_range_self z⟩
      exact hnot hex
    · intro hx
      have hnot : E x ∉ range W.inclusion := by
        rintro ⟨a, ha⟩
        exact hx ⟨a, E.injective ((hinclusion a).trans ha)⟩
      have hm : E x ∈ ⋃ i, range (d i) := hcover.symm ▸ hnot
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hm
      apply mem_iUnion.mpr
      refine ⟨σ.symm i, z, E.injective ?_⟩
      rw [hpoint, σ.apply_symm_apply]
      exact hz
  have hproj (i : Fin m.cuffs) :
      Function.Injective (V.project.comp (c i)) ∧
      OriginalGeodesicCircleImage G (V.project.comp (c i)) ∧
      range (V.project.comp (c i)) ∈ L := by
    have hdcuff : range (d (σ i)) ∈ GraphMinor.Surface.cuffs (HubbardCut M P s) :=
      hcensus ▸ mem_range_self (σ i)
    obtain ⟨T, hTL, H, hH⟩ := M.geodesicComplementCut_cuff_projection_homeomorph
      L hfinite hL.pairwise_disjoint hgeo P hP s isClosed_closure.isCompact W
      (range (d (σ i))) hdcuff
    have hp (z : Circle) : V.project (c i z) =
        (H ⟨d (σ i) z, mem_range_self z⟩).val := by
      rw [hproject, hpoint]
      exact (hH ⟨d (σ i) z, mem_range_self z⟩).symm
    have hprange : range (V.project.comp (c i)) = T := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        change V.project (c i z) ∈ T
        rw [hp]
        exact (H _).property
      · intro hx
        let a := H.symm ⟨x, hx⟩
        obtain ⟨z, hz⟩ := a.property
        refine ⟨z, ?_⟩
        change V.project (c i z) = x
        rw [hp]
        have hza : (⟨d (σ i) z, mem_range_self z⟩ : range (d (σ i))) = a := Subtype.ext hz
        rw [hza]
        exact congrArg Subtype.val (H.apply_symm_apply _)
    obtain ⟨q, hq, hqtrace⟩ := hgeo T hTL
    refine ⟨?_, originalGeodesicCircleImage_of_simple_originalGeodesic M G hmetric q hq
      (V.project.comp (c i)) (hprange.trans hqtrace.symm), hprange.symm ▸ hTL⟩
    intro z w hzw
    apply hinj (σ i)
    have hEq : H ⟨d (σ i) z, mem_range_self z⟩ = H ⟨d (σ i) w, mem_range_self w⟩ :=
      Subtype.ext ((hp z).symm.trans (hzw.trans (hp w)))
    exact congrArg Subtype.val (H.injective hEq)
  let b : Fin m.cuffs ≃
      {T : Set (HubbardCut M P s) // T ∈ GraphMinor.Surface.cuffs (HubbardCut M P s)} :=
    Equiv.ofBijective (fun i => ⟨range (d (σ i)), hcensus ▸ mem_range_self (σ i)⟩) (by
      constructor
      · intro i j hij
        exact σ.injective (hdinj (congrArg Subtype.val hij))
      · intro T
        have hT : T.val ∈ range (fun i => range (d i)) := hcensus.symm ▸ T.property
        obtain ⟨i, hi⟩ := hT
        refine ⟨σ.symm i, Subtype.ext ?_⟩
        change range (d (σ (σ.symm i))) = T.val
        rw [σ.apply_symm_apply]
        exact hi)
  refine ⟨m, V, e, c, hcusps, hcuffs, hdist, hinterior, hcinj, hcdis, hccover,
    fun i => ⟨(hproj i).1, (hproj i).2.1⟩, fun i => (hproj i).2.2,
    W, E, b, hproject, hinclusion, ?_⟩
  intro i
  change E '' range (c i) = range (d (σ i))
  rw [← range_comp]
  exact congrArg range (funext (hpoint i))

end LowDimensionalTopology.Geometry.Surfaces
