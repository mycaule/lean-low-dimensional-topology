module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.SymmetricAnnulusNeighborhood

/-! An actual regular closed region chooses exactly one side of its
embedded circular frontier; complex reciprocation puts that side outside. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Metric
namespace LowDimensionalTopology.Geometry.Surfaces

private theorem annular_image_side
    {Y : Type} [TopologicalSpace Y] (K W : Set Y) (hk : IsClosed K)
    (e : OpenPartialHomeomorph ℂ Y)
    (he : sphere (0 : ℂ) 1 ⊆ e.source)
    (hb : frontier K ∩ W = e '' sphere (0 : ℂ) 1)
    (a : ℝ) (hsource : LiZhongQC.annulus a⁻¹ a ⊆ e.source)
    (hW : e '' LiZhongQC.annulus a⁻¹ a ⊆ W)
    (r s : ℝ) (hr : 0 ≤ r)
    (hsub : LiZhongQC.annulus r s ⊆ LiZhongQC.annulus a⁻¹ a)
    (hneq : ∀ z ∈ LiZhongQC.annulus r s, ‖z‖ ≠ 1) :
    (∀ z ∈ LiZhongQC.annulus r s, e z ∈ K) ∨
      (∀ z ∈ LiZhongQC.annulus r s, e z ∉ K) := by
  have hc : IsPreconnected (e '' LiZhongQC.annulus r s) :=
    (LiZhongQC.isPreconnected_annulus hr).image e (e.continuousOn.mono (hsub.trans hsource))
  have hcover : e '' LiZhongQC.annulus r s ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hK : e z ∈ K
    · left
      by_contra hni
      have hf : e z ∈ frontier K := ⟨subset_closure hK, hni⟩
      have hx : e z ∈ e '' sphere (0 : ℂ) 1 :=
        hb.subset ⟨hf, hW ⟨z, hsub hz, rfl⟩⟩
      obtain ⟨w, hw, hwz⟩ := hx
      have heq : w = z := e.injOn (he hw) (hsource (hsub hz)) hwz
      exact hneq z hz (heq ▸ mem_sphere_zero_iff_norm.mp hw)
    · exact Or.inr hK
  rcases hc.subset_or_subset isOpen_interior hk.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with h | h
  · exact Or.inl (fun z hz => interior_subset (h ⟨z, hz, rfl⟩))
  · exact Or.inr (fun z hz => h ⟨z, hz, rfl⟩)

private theorem regularClosed_annular_side_dichotomy
    {Y : Type} [TopologicalSpace Y] (K W : Set Y) (hk : IsClosed K)
    (hreg : K ⊆ closure (interior K)) (e : OpenPartialHomeomorph ℂ Y)
    (he : sphere (0 : ℂ) 1 ⊆ e.source)
    (hb : frontier K ∩ W = e '' sphere (0 : ℂ) 1)
    (a : ℝ) (ha : 1 < a)
    (hsource : LiZhongQC.annulus a⁻¹ a ⊆ e.source)
    (hW : e '' LiZhongQC.annulus a⁻¹ a ⊆ W) :
    (∀ z ∈ LiZhongQC.annulus a⁻¹ a, e z ∈ K ↔ 1 ≤ ‖z‖) ∨
      (∀ z ∈ LiZhongQC.annulus a⁻¹ a, e z ∈ K ↔ ‖z‖ ≤ 1) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hai : a⁻¹ < 1 := (inv_lt_one₀ ha0).mpr ha
  have hunit (z : ℂ) (hz : ‖z‖ = 1) : e z ∈ frontier K :=
    (hb.symm.subset ⟨z, mem_sphere_zero_iff_norm.mpr hz, rfl⟩).1
  have hunitK (z : ℂ) (hz : ‖z‖ = 1) : e z ∈ K := by
    have h := (hunit z hz).1
    rwa [hk.closure_eq] at h
  have hinner := annular_image_side K W hk e he hb a hsource hW a⁻¹ 1 (inv_nonneg.mpr ha0.le)
    (fun _ h => ⟨h.1, h.2.trans ha⟩) (fun _ h => h.2.ne)
  have houter := annular_image_side K W hk e he hb a hsource hW 1 a zero_le_one
    (fun _ h => ⟨hai.trans h.1, h.2⟩) (fun _ h => h.1.ne')
  have hopen : IsOpen (e '' LiZhongQC.annulus a⁻¹ a) :=
    e.isOpen_image_of_subset_source (LiZhongQC.isOpen_annulus _ _) hsource
  have hone : (1 : ℂ) ∈ LiZhongQC.annulus a⁻¹ a := by
    change a⁻¹ < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < a
    simpa only [norm_one] using And.intro hai ha
  have heone : e (1 : ℂ) ∈ e '' LiZhongQC.annulus a⁻¹ a := ⟨1, hone, rfl⟩
  rcases hinner with hi | hi <;> rcases houter with ho | ho
  · exfalso
    have hsub : e '' LiZhongQC.annulus a⁻¹ a ⊆ K := by
      rintro _ ⟨z, hz, rfl⟩
      rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact hi z ⟨hz.1, h⟩
      · exact hunitK z h
      · exact ho z ⟨h, hz.2⟩
    have hint : e (1 : ℂ) ∈ interior K :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds heone) hsub)
    exact (hunit 1 (norm_one : ‖(1 : ℂ)‖ = 1)).2 hint
  · right
    intro z hz
    constructor
    · intro hK
      by_contra! hn
      exact ho z ⟨hn, hz.2⟩ hK
    · intro hn
      rcases hn.lt_or_eq with h | h
      · exact hi z ⟨hz.1, h⟩
      · exact hunitK z h
  · left
    intro z hz
    constructor
    · intro hK
      by_contra! hn
      exact hi z ⟨hz.1, hn⟩ hK
    · intro hn
      rcases hn.lt_or_eq with h | h
      · exact ho z ⟨h, hz.2⟩
      · exact hunitK z h.symm
  · exfalso
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.mp
      (hreg (hunitK 1 (norm_one : ‖(1 : ℂ)‖ = 1))) _ hopen heone
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · exact hi z ⟨hz.1, h⟩ (interior_subset hy)
    · exact (hunit z h).2 hy
    · exact ho z ⟨h, hz.2⟩ (interior_subset hy)


/-- A regular closed region bounded in the given open neighbourhood by the
actual circle image admits an analytic-compatible annular chart whose
outer side is exactly the region. -/
theorem exists_outer_regularClosed_annular_chart
    {Y : Type} [TopologicalSpace Y] (K W : Set Y) (hk : IsClosed K)
    (hreg : K ⊆ closure (interior K)) (hw : IsOpen W)
    (e : OpenPartialHomeomorph ℂ Y) (he : sphere (0 : ℂ) 1 ⊆ e.source)
    (hb : frontier K ∩ W = e '' sphere (0 : ℂ) 1) :
    ∃ (g : OpenPartialHomeomorph ℂ Y) (r : ℝ), 1 < r ∧ g.target ⊆ W ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ r → z ∈ g.source) ∧
      (∀ z ∈ g.source, g z ∈ K ↔ 1 ≤ ‖z‖) ∧
      g '' sphere (0 : ℂ) 1 = e '' sphere (0 : ℂ) 1 ∧
      (∀ c : OpenPartialHomeomorph Y ℂ,
        AnalyticOnNhd ℂ (e.trans c) (e.trans c).source →
          AnalyticOnNhd ℂ (g.trans c) (g.trans c).source) := by
  let V := e.source ∩ e ⁻¹' W
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hw
  have hunit : sphere (0 : ℂ) 1 ⊆ V := by
    intro z hz
    exact ⟨he hz, (hb.symm.subset ⟨z, hz, rfl⟩).2⟩
  obtain ⟨a, ha, hA⟩ := exists_symmetric_annulus_subset_open V hV hunit
  let A := LiZhongQC.annulus a⁻¹ a
  have hsource : A ⊆ e.source := fun z hz => (hA hz).1
  have hW : e '' A ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hA hz).2
  let E := e.restrOpen A (LiZhongQC.isOpen_annulus _ _)
  have hEs : E.source = A := inter_eq_right.mpr hsource
  have hEt : E.target ⊆ W := by
    intro y hy
    exact hW ⟨E.symm y, hEs ▸ E.map_target hy, E.right_inv hy⟩
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hai : a⁻¹ < 1 := (inv_lt_one₀ ha0).mpr ha
  suffices h : ∃ g : OpenPartialHomeomorph ℂ Y, g.source = A ∧ g.target ⊆ W ∧
      (∀ z ∈ g.source, g z ∈ K ↔ 1 ≤ ‖z‖) ∧
      g '' sphere (0 : ℂ) 1 = e '' sphere (0 : ℂ) 1 ∧
      (∀ c : OpenPartialHomeomorph Y ℂ,
        AnalyticOnNhd ℂ (e.trans c) (e.trans c).source →
          AnalyticOnNhd ℂ (g.trans c) (g.trans c).source) by
    obtain ⟨g, hgs, hgt, hgK, hgc, hga⟩ := h
    refine ⟨g, (1 + a) / 2, by linarith, hgt, ?_, hgK, hgc, hga⟩
    intro z hz₁ hz₂
    rw [hgs]
    exact ⟨hai.trans_le hz₁, by linarith⟩
  rcases regularClosed_annular_side_dichotomy K W hk hreg e he hb a ha hsource hW with hout | hin
  · refine ⟨E, hEs, hEt, ?_, rfl, ?_⟩
    · intro z hz
      exact hout z hz.2
    · intro c hc
      exact hc.mono (fun z hz => ⟨hz.1.1, hz.2⟩)
  · let g := complexReciprocalChart.trans E
    have hgs : g.source = A := by
      ext z
      change z ≠ 0 ∧ z⁻¹ ∈ E.source ↔ z ∈ A
      rw [hEs, mem_symmetric_annulus_inv_iff ha z]
      constructor
      · exact And.right
      · intro hz
        exact ⟨norm_pos_iff.mp ((inv_pos.mpr ha0).trans hz.1), hz⟩
    refine ⟨g, hgs, fun _ hy => hEt hy.1, ?_, ?_, ?_⟩
    · intro z hz
      have hz0 : z ≠ 0 := hz.1
      change e z⁻¹ ∈ K ↔ 1 ≤ ‖z‖
      rw [hin z⁻¹ hz.2.2, norm_inv, inv_le_one₀ (norm_pos_iff.mpr hz0)]
    · apply subset_antisymm
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨z⁻¹, ?_, rfl⟩
        apply mem_sphere_zero_iff_norm.mpr
        rw [norm_inv, mem_sphere_zero_iff_norm.mp hz, inv_one]
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨z⁻¹, ?_, ?_⟩
        · apply mem_sphere_zero_iff_norm.mpr
          rw [norm_inv, mem_sphere_zero_iff_norm.mp hz, inv_one]
        · change e (z⁻¹)⁻¹ = e z
          rw [inv_inv]
    · intro c hc z hz
      have hz0 : z ≠ 0 := hz.1.1
      have hze : z⁻¹ ∈ (e.trans c).source := ⟨hz.1.2.1, hz.2⟩
      exact (hc z⁻¹ hze).comp (x := z) (analyticAt_inv hz0)

end LowDimensionalTopology.Geometry.Surfaces
