module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.EnvelopeIncidence
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CountableBranches
public import Mathlib.Topology.Connected.LocallyConnected

/-! # Analytic continuation on a heavy line (`lem:FH-heavy-branches`) -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope

open AnalyticZeroLines StraightRestrictions ZeroCurvature

abbrev Vec := Fin 2 → ℝ

structure Branch where
  domain : Set Vec
  isOpen : IsOpen domain
  connected : IsPreconnected domain
  map : Vec → Vec
  analytic : AnalyticOnNhd ℝ map domain

def Branch.atPoint (b : Branch) (x : Point) : Point := coords (b.map (coords.symm x))
def Branch.selected {T : Type*} (b : Branch) (X D' : Set Point) (F π' : Point → T) : Set Point :=
  {x | x ∈ X ∧ coords.symm x ∈ b.domain ∧ b.atPoint x ∈ D' ∧ F x = π' (b.atPoint x)}

def Heavy (A : Set Point) (L : AffineLine) : Prop := ¬ (line L ∩ A).Countable

theorem Heavy.points {A : Set Point} {L : AffineLine} (h : Heavy A L) : (line L ∩ A).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro he
  apply h
  rw [he]
  exact countable_empty

def Branch.realizes (b : Branch) (A : Matrix3) : Prop :=
  ∀ x ∈ b.domain, ActsAt A (coords x) (coords (b.map x))

def Branch.flatImage (b : Branch) : Prop := ∃ M : AffineLine, ∀ z ∈ b.domain, coords (b.map z) ∈ line M

theorem heavy_of_cover {ι : Type*} [Countable ι] {X : Set Point} {A : ι → Set Point} {L : AffineLine}
    (h : Heavy X L) (hc : X ⊆ ⋃ i, A i) : ∃ i, Heavy (A i) L := by
  obtain ⟨i, hi⟩ := exists_not_countable_inter_of_subset_iUnion h (inter_subset_right.trans hc)
  have hsub : (line L ∩ X) ∩ A i ⊆ line L ∩ A i := fun _ hx => ⟨hx.1.1, hx.2⟩
  exact ⟨i, fun he => hi (he.mono hsub)⟩

theorem countable_connected_cover {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E]
    [HereditarilyLindelofSpace E] {O : Set E} (hO : IsOpen O) :
    ∃ C : Set (Set E), C.Countable ∧ (∀ I ∈ C, IsOpen I ∧ IsPreconnected I ∧ I ⊆ O) ∧ O ⊆ ⋃₀ C := by
  let K (x : O) := connectedComponentIn O x.1
  have hcov : O ⊆ ⋃ x : O, K x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponentIn hx⟩
  obtain ⟨S, hS, hs⟩ := (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover K
    (fun _ => hO.connectedComponentIn) hcov
  refine ⟨K '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨hO.connectedComponentIn, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _⟩
  · intro x hx
    obtain ⟨z, hz, hK⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_sUnion.mpr ⟨K z, ⟨z, hz, rfl⟩, hK⟩

theorem Branch.nonconstant_segment {b : Branch} {A : Set Point} {L : AffineLine}
    (hheavy : Heavy A L) (hdom : ∀ x ∈ A, coords.symm x ∈ b.domain)
    (hi : InjOn b.atPoint A) {M : Set AffineLine} (hM : M.Countable)
    (hcover : ∀ x ∈ line L ∩ A, ∃ N ∈ M, b.atPoint x ∈ line N) :
    ∃ N ∈ M, ∃ I : Set ℝ, IsOpen I ∧ IsPreconnected I ∧
      (∀ t ∈ I, coords.symm (linePoint L t) ∈ b.domain ∧ b.atPoint (linePoint L t) ∈ line N) ∧
      ∃ u ∈ I, ∃ v ∈ I, b.map (coords.symm (linePoint L u)) ≠ b.map (coords.symm (linePoint L v)) := by
  classical
  let W := linePoint L ⁻¹' A
  have hW : ¬ W.Countable := by
    intro h
    apply hheavy
    apply (h.image (linePoint L)).mono
    rintro p ⟨⟨t, rfl⟩, hp⟩
    exact ⟨t, hp, rfl⟩
  let O := (fun t => coords.symm (linePoint L t)) ⁻¹' b.domain
  have hc (t : ℝ) : AnalyticAt ℝ (fun u => coords.symm (linePoint L u)) t :=
    (coords.symm.toContinuousLinearMap.analyticAt _).comp (linePoint_analytic L t)
  have ho : IsOpen O := b.isOpen.preimage (continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt)
  obtain ⟨C, hC, hCI, hO⟩ := countable_connected_cover ho
  let : Countable M := hM
  let : Countable C := hC
  let G (i : M × C) : Set ℝ := {t | t ∈ i.2.1 ∧ b.atPoint (linePoint L t) ∈ line i.1.1}
  have hcov : W ⊆ ⋃ i, G i := by
    intro t ht
    obtain ⟨I, hI, htI⟩ := mem_sUnion.mp (hO (hdom _ ht))
    obtain ⟨N, hN, hn⟩ := hcover _ ⟨mem_range_self t, ht⟩
    exact mem_iUnion.mpr ⟨(⟨N, hN⟩, ⟨I, hI⟩), htI, hn⟩
  obtain ⟨⟨⟨N, hN⟩, ⟨I, hI⟩⟩, hmany⟩ := exists_not_countable_inter_of_subset_iUnion hW hcov
  obtain ⟨hopen, hconnected, hsub⟩ := hCI I hI
  let K (t : ℝ) := incidentForm N (lift (b.atPoint (linePoint L t)))
  have hK : AnalyticOnNhd ℝ K I := by
    intro t ht
    have hm := (b.analytic _ (hsub ht)).comp (f := fun s : ℝ => coords.symm (linePoint L s))
      (hc t)
    exact (analytic_incident N _).comp ((coords.toContinuousLinearMap.analyticAt _).comp hm)
  have hall (t : ℝ) (ht : t ∈ I) : K t = 0 := by
    by_contra hn
    apply hmany
    refine (countable_zeros_of_analyticOnNhd hK hconnected ⟨t, ht, hn⟩).mono ?_
    exact fun u hu => ⟨hu.2.1, (mem_line_iff N _).mp hu.2.2⟩
  refine ⟨N, hN, I, hopen, hconnected, fun t ht => ⟨hsub ht, (mem_line_iff N _).mpr (hall t ht)⟩, ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := not_subsingleton_iff.mp (fun h => hmany h.countable)
  refine ⟨u, hu.2.1, v, hv.2.1, ?_⟩
  intro he
  apply huv
  exact linePoint_inj L (hi hu.1 hv.1 (congrArg coords he))

theorem Branch.straight_of_nonconstant_segment {b : Branch} {L N : AffineLine} {I : Set ℝ}
    (ho : IsOpen I)
    (hseg : ∀ t ∈ I, coords.symm (linePoint L t) ∈ b.domain ∧ b.atPoint (linePoint L t) ∈ line N)
    {t : ℝ} (ht : t ∈ I) : HasStraightSegment b.domain b.map L := by
  refine ⟨N, t, ?_⟩
  filter_upwards [ho.mem_nhds ht] with s hs
  exact hseg s hs

theorem Branch.flat_of_rank_one_segment {b : Branch} {L N : AffineLine} {I : Set ℝ}
    (hr : ∀ x ∈ b.domain, jacobian b.map x = 0) (ho : IsOpen I) (hc : IsPreconnected I)
    (hseg : ∀ t ∈ I, coords.symm (linePoint L t) ∈ b.domain ∧ b.atPoint (linePoint L t) ∈ line N)
    (hn : ∃ u ∈ I, ∃ v ∈ I, b.map (coords.symm (linePoint L u)) ≠ b.map (coords.symm (linePoint L v))) :
    b.flatImage :=
  ⟨N, RankOne.image_subset_line_of_rank_le_one b.isOpen b.connected b.analytic hr ho hc L N hseg hn⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope
