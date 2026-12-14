module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.HeavyAnalytic
public import Mathlib.Analysis.Real.Cardinality

/-! # Heavy branches and the images of full projected chords -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope

open AnalyticZeroLines StraightRestrictions ZeroCurvature

def carrier {S : Type*} (D : Set Point) (π : Point → S) (L : AffineLine) : Set S := π '' (line L ∩ D)

structure DeckLifts {S : Type*} (D : Set Point) (π : Point → S) : Prop where
  fibers : ∀ s, {p ∈ D | π p = s}.Countable
  lines : ∀ L : AffineLine, ∃ K : Set AffineLine, K.Countable ∧
    (∀ M ∈ K, carrier D π M = carrier D π L) ∧
    ∀ p ∈ D, π p ∈ carrier D π L → ∃ M ∈ K, p ∈ line M

theorem deckLifts_of_deck {S Γ : Type*} [Countable Γ] {D : Set Point} {π : Point → S}
    (move : Γ → Point → Point)
    (horbit : ∀ p ∈ D, ∀ q ∈ D, π p = π q ↔ ∃ g, move g p = q)
    (hchord : ∀ g L, ∃ M : AffineLine, move g '' (line L ∩ D) = line M ∩ D) : DeckLifts D π := by
  classical
  constructor
  · intro s
    rcases ({p ∈ D | π p = s}).eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he]
      exact countable_empty
    · apply (countable_range (fun g => move g a)).mono
      intro p hp
      exact (horbit a ha.1 p hp.1).mp (ha.2.trans hp.2.symm)
  · intro L
    choose M hM using fun g => hchord g L
    refine ⟨range M, countable_range _, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩
      unfold carrier
      rw [← hM, image_image]
      apply image_congr
      intro x hx
      have hy : move g x ∈ line (M g) ∩ D := hM g ▸ mem_image_of_mem (move g) hx
      exact ((horbit x hx.2 (move g x) hy.2).mpr ⟨g, rfl⟩).symm
    · rintro p hp ⟨q, hq, he⟩
      obtain ⟨g, hg⟩ := (horbit q hq.2 p hp).mp he
      have hy : p ∈ line (M g) ∩ D := hM g ▸ ⟨q, hq, hg⟩
      exact ⟨M g, mem_range_self g, hy.1⟩

theorem line_open_not_countable {D : Set Point} (hd : IsOpen D) {L : AffineLine}
    (hn : (line L ∩ D).Nonempty) : ¬ (line L ∩ D).Countable := by
  rintro hh
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hn
  have hop := hd.preimage (continuous_iff_continuousAt.mpr fun r => (linePoint_analytic L r).continuousAt)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds ht)
  have hc := hh.preimage (linePoint_inj L)
  have hsub : ball t e ⊆ linePoint L ⁻¹' (line L ∩ D) :=
    fun r hr => ⟨mem_range_self r, hball hr⟩
  have hi := hc.mono hsub
  rw [Real.ball_eq_Ioo, Cardinal.Real.Ioo_countable_iff] at hi
  linarith

theorem DeckLifts.inter_countable {S : Type*} {D : Set Point} {π : Point → S} (h : DeckLifts D π)
    {L M : AffineLine} (hn : carrier D π L ≠ carrier D π M) :
    (carrier D π L ∩ carrier D π M).Countable := by
  obtain ⟨K, hc, he, hcov⟩ := h.lines M
  have hs (N) (hN : N ∈ K) := (line_inter_subsingleton (L := L) (M := N)
    (fun h => hn ((congrArg (carrier D π) h).trans (he N hN)))).countable
  apply ((hc.biUnion hs).image π).mono
  rintro s ⟨⟨p, hp, rfl⟩, hM⟩
  obtain ⟨N, hN, hy⟩ := hcov p hp.2 hM
  exact ⟨p, mem_iUnion₂.mpr ⟨N, hN, hp.1, hy⟩, rfl⟩

theorem DeckLifts.countable_carrier_lifts {S : Type*} {D : Set Point} {π : Point → S}
    (h : DeckLifts D π) (ho : IsOpen D) (M : AffineLine) :
    {L : AffineLine | (line L ∩ D).Nonempty ∧ carrier D π L = carrier D π M}.Countable := by
  obtain ⟨K, hc, _, hcov⟩ := h.lines M
  apply hc.mono
  intro L hL
  by_contra hn
  have hi (N) (hN : N ∈ K) :=
    (line_inter_subsingleton (L := L) (M := N) (fun he => hn (he.symm ▸ hN))).countable
  apply line_open_not_countable ho hL.1
  refine (hc.biUnion hi).mono ?_
  intro p hp
  obtain ⟨N, hN, hx⟩ := hcov p hp.2 (hL.2 ▸ mem_image_of_mem π hp)
  exact mem_iUnion₂.mpr ⟨N, hN, hp.1, hx⟩

structure Setting (S T : Type*) where
  D : Set Point
  D' : Set Point
  U : Set Point
  openD : IsOpen D
  openU : IsOpen U
  subD : U ⊆ D
  π : Point → S
  π' : Point → T
  f : S ≃ T
  embedded : InjOn π U
  source : DeckLifts D π
  target : DeckLifts D' π'
  full : ∀ L, (line L ∩ D).Nonempty → ∃ M, f '' carrier D π L = carrier D' π' M

variable {S T : Type*} (K : Setting S T)

abbrev Setting.F (x : Point) : T := K.f (K.π x)
abbrev Setting.agree (X : Set Point) (b : Branch) := b.selected (K.U ∩ X) K.D' K.F K.π'
abbrev Setting.matrixAgree (A : Matrix3) := {x ∈ K.U | ∃ y ∈ K.D', ActsAt A x y ∧ K.F x = K.π' y}

theorem Setting.F_injOn : InjOn K.F K.U := fun _ hx _ hy he => K.embedded hx hy (K.f.injective he)

theorem Setting.heavy_segment {X : Set Point} {b : Branch} {L : AffineLine} (h : Heavy (K.agree X b) L) :
    ∃ N : AffineLine, ∃ I : Set ℝ, IsOpen I ∧ IsPreconnected I ∧
      (∀ t ∈ I, coords.symm (linePoint L t) ∈ b.domain ∧ b.atPoint (linePoint L t) ∈ line N) ∧
      ∃ u ∈ I, ∃ v ∈ I, b.map (coords.symm (linePoint L u)) ≠ b.map (coords.symm (linePoint L v)) := by
  obtain ⟨p, hp⟩ := h.points
  obtain ⟨M, hM⟩ := K.full L ⟨p, hp.1, K.subD hp.2.1.1⟩
  obtain ⟨N, hN, _, hcov⟩ := K.target.lines M
  obtain ⟨n, _, hseg⟩ := b.nonconstant_segment h (fun x hx => hx.2.1)
    (fun x hx y hy he => K.F_injOn hx.1.1 hy.1.1 (hx.2.2.2.trans ((congrArg K.π' he).trans hy.2.2.2.symm)))
    hN (fun x hx => hcov _ hx.2.2.2.1 (by
      rw [← hx.2.2.2.2, ← hM]
      exact ⟨K.π x, ⟨x, ⟨hx.1, K.subD hx.2.1.1⟩, rfl⟩, rfl⟩))
  exact ⟨n, hseg⟩

theorem Setting.carrier_of_heavy_values {A : Set Point} {L M : AffineLine} (h : Heavy A L)
    (hU : A ⊆ K.U) (hM : ∀ x ∈ line L ∩ A, K.F x ∈ carrier K.D' K.π' M) :
    K.f '' carrier K.D K.π L = carrier K.D' K.π' M := by
  classical
  obtain ⟨p, hp⟩ := h.points
  obtain ⟨N, hn⟩ := K.full L ⟨p, hp.1, K.subD (hU hp.2)⟩
  rw [hn]
  by_contra hne
  apply h
  apply countable_of_injective_of_countable_image (K.F_injOn.mono (inter_subset_right.trans hU))
  refine (K.target.inter_countable hne).mono ?_
  rintro y ⟨x, hx, rfl⟩
  refine ⟨?_, hM x hx⟩
  rw [← hn]
  exact ⟨K.π x, ⟨x, ⟨hx.1, K.subD (hU hx.2)⟩, rfl⟩, rfl⟩

theorem Setting.countable_flat_heavy {X : Set Point} {b : Branch} (hb : b.flatImage) :
    {L : AffineLine | Heavy (K.agree X b) L}.Countable := by
  classical
  obtain ⟨M, hM⟩ := hb
  let A := K.agree X b
  have eqc (L) (hL : Heavy A L) : K.f '' carrier K.D K.π L = carrier K.D' K.π' M :=
    K.carrier_of_heavy_values hL (fun x hx => hx.1.1) fun x hx =>
      ⟨b.atPoint x, ⟨hM _ hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2.symm⟩
  rcases ({L : AffineLine | Heavy A L}).eq_empty_or_nonempty with he | ⟨L, hL⟩
  · rw [show {L : AffineLine | Heavy (K.agree X b) L} = ∅ from he]
    exact countable_empty
  · refine (K.source.countable_carrier_lifts K.openD L).mono ?_
    intro N hN
    obtain ⟨p, hp⟩ := Heavy.points (show Heavy A N from hN)
    exact ⟨⟨p, hp.1, K.subD hp.2.1.1⟩, K.f.injective.image_injective ((eqc N hN).trans (eqc L hL).symm)⟩

theorem Setting.no_heavy_constant {X : Set Point} {b : Branch} {v : Vec}
    (hc : ∀ x ∈ b.domain, b.map x = v) (L : AffineLine) : ¬ Heavy (K.agree X b) L := by
  intro hh
  obtain ⟨_, _, _, _, hseg, s, hs, t, ht, hst⟩ := K.heavy_segment hh
  exact hst ((hc _ (hseg s hs).1).trans (hc _ (hseg t ht).1).symm)

theorem Setting.no_heavy_rank_one {X : Set Point} {b : Branch}
    (hr : ∀ x ∈ b.domain, jacobian b.map x = 0) (hf : ¬ b.flatImage) (L : AffineLine) :
    ¬ Heavy (K.agree X b) L := by
  intro h
  obtain ⟨_, _, ho, hc, hseg, hn⟩ := K.heavy_segment h
  exact hf (Branch.flat_of_rank_one_segment hr ho hc hseg hn)

theorem Setting.countable_heavy_of_flat_family {ι : Type*} [Countable ι] (b : ι → Branch) (X : Set Point) :
    {L : AffineLine | ∃ i, (b i).flatImage ∧ Heavy (K.agree X (b i)) L}.Countable := by
  let J := {i : ι | (b i).flatImage}
  refine (countable_iUnion fun i : J => K.countable_flat_heavy (X := X) i.2).mono ?_
  rintro L ⟨i, hi, hh⟩
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hh⟩

def Setting.formula (A : Matrix3) (L : AffineLine) : Prop :=
  ∃ M : AffineLine, (line M ∩ K.D').Nonempty ∧
    (∀ z, z ∈ line M ↔ incidentForm L (pull A z) = 0) ∧
    K.f '' carrier K.D K.π L = carrier K.D' K.π' M

theorem Setting.formula_of_heavy_matrix {A : Matrix3} {L : AffineLine} (h : Heavy (K.matrixAgree A) L) :
    K.formula A L := by
  obtain ⟨x, hx⟩ := h.points
  obtain ⟨y, hy, hxy, _⟩ := hx.2.2
  have hinc := on_image_line_of_acts hx.1 hxy
  obtain ⟨M, hm⟩ := exists_image_line hinc
  refine ⟨M, ⟨y, (hm y).mpr hinc, hy⟩, hm, K.carrier_of_heavy_values h (fun x hx => hx.1) ?_⟩
  rintro x ⟨hl, _, y, hy, hxy, he⟩
  exact ⟨y, ⟨(hm y).mpr (on_image_line_of_acts hl hxy), hy⟩, he.symm⟩

theorem Setting.formula_of_heavy_branch {X : Set Point} {b : Branch} {A : Matrix3} {L : AffineLine}
    (hr : b.realizes A) (h : Heavy (K.agree X b) L) : K.formula A L := by
  apply K.formula_of_heavy_matrix
  intro hc
  apply h
  have hsub : line L ∩ K.agree X b ⊆ line L ∩ K.matrixAgree A := by
    intro x hx
    have hacts := hr (coords.symm x) hx.2.2.1
    rw [ContinuousLinearEquiv.apply_symm_apply] at hacts
    exact ⟨hx.1, hx.2.1.1, b.atPoint x, hx.2.2.2.1, hacts, hx.2.2.2.2⟩
  exact hc.mono hsub

end LowDimensionalTopology.Geometry.GeodesicRigidity.Envelope
