module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutKernelDistance
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteAreaCutStabilizerNonElementary
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexLengthMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCompletedCuffs

/-! Identification of one actual completed finite-area cut piece with its
own three-ended core, including every retained original boundary circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian
open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

namespace OriginalFiniteCutAmbient

set_option backward.isDefEq.respectTransparency false in
theorem exists_piece_model (D : OriginalFiniteCutAmbient G C M L i)
    (hfin : C.Finite) (j : HubbardPieceIndex C) (V : D.Realization hfin j) :
    ∃ (m : OriginalGeneralizedPantsModel) (e : V.V.Completed ≃ₜ m.Core),
      (letI := V.V.completedMetric
       ∀ a b : V.V.Completed, edist a b = m.lengthInf (e a) (e b)) ∧
      e '' (V.V.inclusion '' {x : j.val | x.val ∈ U}) = m.openCore ∧
      (GraphMinor.Surface.cuffs
        (HubbardCut M (D.openPiece j) (D.lift hfin j))).ncard = m.cuffs := by
  let : MeasurableSpace Y := borel _
  let : BorelSpace Y := ⟨rfl⟩
  let P := D.openPiece j
  let s := D.lift hfin j
  let W := D.cut hfin j
  have hP := D.openPiece_mem hfin j
  have hNE := M.finiteCut_stabilizer_nonElementary_of_finite_area D.non_elementary
    L D.finite D.disjoint D.geodesic P hP s (D.openPiece_area j)
  obtain ⟨hFG, u, v, hSig, huv, hcore⟩ := M.finiteCut_pants_signature
    L D.finite D.disjoint D.geodesic P hP s (D.openPiece_area j) hNE
    (D.openPiece_maximal hfin j)
  let N := pantsNielsenExtensionModel M P s
  let F := originalHyperbolicDiscGroup N
  let m : OriginalGeneralizedPantsModel :=
    { group := pantsNielsenStabilizer M P s
      disc := F
      non_elementary := hNE
      finitely_generated := hFG
      no_elliptic := N.no_elliptic
      cusps := u
      cuffs := v
      total_ends := huv
      signature := hSig }
  have hcl : closure (pantsNielsenKernel M P s) = threeBoundaryClosedCore F hNE := by
    rw [hcore, closure_threeBoundaryOpenCore]
  let := V.V.completedMetric
  let := W.cutMetric
  let H := hubbardCutClosedKernelHomeomorph M P s
  let e : V.V.Completed ≃ₜ m.Core :=
    V.E.toHomeomorph.trans (H.trans (Homeomorph.setCongr hcl))
  have hinterior : e '' (V.V.inclusion '' {x : j.val | x.val ∈ U}) = m.openCore := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hVa : V.E a ∈ range W.inclusion := V.interior ▸ ⟨a, ha, rfl⟩
      have hKa := (HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W (V.E a)).mp hVa
      change (H (V.E a)).val ∈ threeBoundaryOpenCore F hNE
      rwa [← hcore]
    · intro hx
      let a := e.symm x
      have hpoint : (H (V.E a)).val = x.val :=
        congrArg Subtype.val (e.apply_symm_apply x)
      have hVa : V.E a ∈ range W.inclusion := by
        rw [HubbardCutCompletion.mem_inclusion_range_iff_kernel M P s W, hpoint, hcore]
        exact hx
      have ha : a ∈ V.V.inclusion '' {x : j.val | x.val ∈ U} := by
        rw [← V.interior, V.E.injective.mem_set_image] at hVa
        exact hVa
      exact ⟨a, ha, e.apply_symm_apply x⟩
  have hdist : letI := V.V.completedMetric
      ∀ a b : V.V.Completed, edist a b = m.lengthInf (e a) (e b) := by
    let Nm := threeBoundaryQuotientModel F N.no_elliptic
    have hc := M.geodesicComplement_kernel_preimage_hConvex L D.traces P hP s
    have hc' : HConvex (Nm.halfPlaneCover ⁻¹' threeBoundaryClosedCore F hNE) := by
      change HConvex (N.halfPlaneCover ⁻¹' threeBoundaryClosedCore F hNE)
      rw [← hcl, N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        N.halfPlaneCover_covering.continuous]
      exact hc.closure
    intro a b
    change edist a b = hubbardPieceLengthInf Nm (threeBoundaryClosedCore F hNE) (e a) (e b)
    rw [Nm.hubbardPieceLengthInf_eq_distance_of_hConvex_preimage _ hc']
    calc
      edist a b = edist (V.E a) (V.E b) := (V.E.isometry.edist_eq a b).symm
      _ = ENNReal.ofReal (Nm.distance (e a).val (e b).val) := by
        rw [edist_dist]
        have hd : Nm.distance (e a).val (e b).val = N.distance (e a).val (e b).val :=
          N.distance_eq_of_injective_cover_square Nm id Function.injective_id
            (fun _ => rfl) (e a).val (e b).val
        rw [hd]
        exact congrArg ENNReal.ofReal (D.cut_dist hfin j (V.E a) (V.E b))
  exact ⟨m, e, hdist, hinterior,
    M.finiteCut_cuff_count L D.finite D.geodesic P hP s W hNE hSig hcore⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_identifiedPiece (D : OriginalFiniteCutAmbient G C M L i)
    (hfin : C.Finite) (j : HubbardPieceIndex C) (V : D.Realization hfin j) :
    Nonempty (D.IdentifiedPiece hfin j) := by
  classical
  let W := D.cut hfin j
  let := V.V.completedMetric
  let := W.cutMetric
  let E := V.E.toHomeomorph
  obtain ⟨m, e, hdist, hinterior, hcount⟩ := D.exists_piece_model hfin j V
  obtain ⟨n, d, hinj, hdis, hcover, hcensus, _hfront⟩ :=
    M.finiteCut_boundary_circle_census L D.finite D.disjoint D.geodesic
      (D.openPiece j) (D.openPiece_mem hfin j) (D.lift hfin j) W
  have hdinj : Function.Injective (fun k => range (d k)) := by
    intro k l hkl
    change range (d k) = range (d l) at hkl
    by_contra hne
    have hx : d k 1 ∈ range (d l) := hkl ▸ mem_range_self 1
    exact disjoint_left.mp (hdis hne) (mem_range_self 1) hx
  have hn : n = m.cuffs := by
    rw [← hcensus, Set.ncard_range_of_injective hdinj, Nat.card_fin] at hcount
    exact hcount
  let σ : Fin m.cuffs ≃ Fin n := (finCongr hn).symm
  let c (k : Fin m.cuffs) : C(Circle, V.V.Completed) :=
    (ContinuousMap.ofClass E.symm).comp (d (σ k))
  have hpoint (k : Fin m.cuffs) (z : Circle) : E (c k z) = d (σ k) z := E.apply_symm_apply _
  have hcinj (k : Fin m.cuffs) : Function.Injective (c k) :=
    E.symm.injective.comp (hinj (σ k))
  have hcdis : Pairwise (fun k l => Disjoint (range (c k)) (range (c l))) := by
    intro k l hkl
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have heq : d (σ l) w = d (σ k) z := by
      simpa only [hpoint] using congrArg E hw
    exact disjoint_left.mp (hdis (fun h => hkl (σ.injective h)))
      (mem_range_self z) ⟨w, heq⟩
  have hEinterior (a : V.V.Completed) :
      E a ∈ range W.inclusion ↔ a ∈ V.V.inclusion '' {x : j.val | x.val ∈ U} := by
    rw [← V.interior]
    exact E.injective.mem_set_image
  have hccover : (⋃ k, range (c k)) =
      (V.V.inclusion '' {x : j.val | x.val ∈ U})ᶜ := by
    ext x
    constructor
    · intro hx hxV
      obtain ⟨k, z, rfl⟩ := mem_iUnion.mp hx
      have hex : d (σ k) z ∈ range W.inclusion := by
        rw [← hpoint]
        exact (hEinterior _).mpr hxV
      have hnot : d (σ k) z ∈ (range W.inclusion)ᶜ :=
        hcover ▸ mem_iUnion.mpr ⟨σ k, mem_range_self z⟩
      exact hnot hex
    · intro hx
      have hnot : E x ∉ range W.inclusion := fun h => hx ((hEinterior x).mp h)
      have hm : E x ∈ ⋃ k, range (d k) := hcover.symm ▸ hnot
      obtain ⟨k, z, hz⟩ := mem_iUnion.mp hm
      apply mem_iUnion.mpr
      refine ⟨σ.symm k, z, E.injective ?_⟩
      rw [hpoint, σ.apply_symm_apply]
      exact hz
  have hproj (k : Fin m.cuffs) :
      Function.Injective (V.V.project.comp (c k)) ∧
      OriginalGeodesicCircleImage G (V.V.project.comp (c k)) ∧
      i '' range (V.V.project.comp (c k)) ∈ L := by
    have hdcuff : range (d (σ k)) ∈ GraphMinor.Surface.cuffs
        (HubbardCut M (D.openPiece j) (D.lift hfin j)) :=
      hcensus ▸ mem_range_self (σ k)
    obtain ⟨hTL, hbij⟩ := M.finiteCut_cuff_projection_bijOn
      L D.finite D.disjoint D.geodesic (D.openPiece j) (D.openPiece_mem hfin j)
        (D.lift hfin j) W (range (d (σ k))) hdcuff
    have hp (z : Circle) : i (V.V.project (c k z)) = W.projection (d (σ k) z) :=
      (V.project _).trans (congrArg W.projection (hpoint k z))
    have hprange : range (i ∘ (V.V.project.comp (c k))) =
        W.projection '' range (d (σ k)) := by
      rw [← range_comp]
      exact congrArg range (funext hp)
    obtain ⟨q, hq, hqtrace⟩ := D.geodesic _ hTL
    refine ⟨?_, originalGeodesicCircleImage_of_isometric_embedding G M i
      D.embedding.isEmbedding (fun x y => (D.distance x y).symm) q hq
      (V.V.project.comp (c k)) (hprange.trans hqtrace.symm), ?_⟩
    · intro z w hzw
      apply hinj (σ k)
      apply hbij (mem_range_self z) (mem_range_self w)
      exact (hp z).symm.trans ((congrArg i hzw).trans (hp w))
    · rw [← range_comp]
      exact hprange ▸ hTL
  let B : OriginalFinitePantsPiece G L i j :=
    { piece := V.V
      model := m
      equivalence := e
      distance_eq := hdist
      interior_eq := hinterior
      cuffs := c
      cuffs_injective := hcinj
      cuffs_disjoint := hcdis
      cuffs_cover := hccover
      projection_geodesic := fun k => ⟨(hproj k).1, (hproj k).2.1⟩
      label := fun k => (hproj k).2.2 }
  exact ⟨{ B := B, e := E, project := V.project }⟩

end OriginalFiniteCutAmbient
end LowDimensionalTopology.Geometry.Surfaces
