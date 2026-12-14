/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualClockPolygonCorner

/-! The true corner traces can be chosen inside any original parameter
neighborhood of the corner. This retains exact side tails at the two
joining times of a literal two-arc bigon. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- Any interior cut on each actual side provides the exact original
corner trace, with the actual corresponding tail lengths. -/
theorem followsActualPolygonCorner_of_actual_clock_cuts
    {a b : UpperHalfPlane} (γ : Path a b)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    (c₀ : ℂ) (r : ℝ) (σL σR : unitInterval → unitInterval)
    (hσL : Continuous σL) (hσR : Continuous σR)
    (hmL : StrictMono σL) (hmR : StrictMono σR) (hjoin : σL 1 = σR 0)
    (hpointL : ∀ u : unitInterval, c₀ + (r : ℂ) * P.side (j - 1) (u : ℝ) = (γ (σL u) : ℂ))
    (hpointR : ∀ u : unitInterval, c₀ + (r : ℂ) * P.side j (u : ℝ) = (γ (σR u) : ℂ))
    (α β : unitInterval) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {l v : ℝ} (hl : l ≤ (σL α : ℝ)) (hv : (σR β : ℝ) ≤ v) :
    FollowsActualPolygonCorner γ l v c₀ r P j := by
  let s := σL α
  let u := σR 0
  let t := σR β
  have hsu : s < u := (hmL hα1).trans_eq hjoin
  have hut : u < t := hmR hβ0
  have hLtrace := actual_clock_partial_trace γ
    (fun z => c₀ + (r : ℂ) * P.side (j - 1) z) σL hσL hmL.monotone hpointL α 1 hα1.le
  have hRtrace := actual_clock_partial_trace γ
    (fun z => c₀ + (r : ℂ) * P.side j z) σR hσR hmR.monotone hpointR 0 β hβ0.le
  have hα0R : (0 : ℝ) < α := hα0
  have hα1R : (α : ℝ) < 1 := hα1
  refine ⟨(s : ℝ), (u : ℝ), (t : ℝ), 1 - (α : ℝ), (β : ℝ), s.property.1,
    hl, hsu, hut, hv, t.property.2, by linarith,
    by linarith, hβ0, hβ1, ?_, Or.inl ⟨?_, ?_⟩⟩
  · change (γ.extend (u : ℝ) : ℂ) = c₀ + (r : ℂ) * P.vert j
    rw [γ.extend_apply u.property]
    simpa [P.side_start j] using (hpointR 0).symm
  · rw [actual_path_extend_partial_trace γ s u]
    have hh : σL 1 = u := hjoin
    rw [hh] at hLtrace
    rw [← hLtrace, Set.image_image, sub_sub_cancel]
    norm_num
  · rw [actual_path_extend_partial_trace γ u t, ← hRtrace, Set.image_image]
    norm_num

/-- The actual side tails can be chosen inside any prescribed open
original-time neighborhood of their common vertex. -/
theorem followsActualPolygonCorner_of_actual_clocks_within
    {a b : UpperHalfPlane} (γ : Path a b)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    (c₀ : ℂ) (r : ℝ) (σL σR : unitInterval → unitInterval)
    (hσL : Continuous σL) (hσR : Continuous σR)
    (hmL : StrictMono σL) (hmR : StrictMono σR) (hjoin : σL 1 = σR 0)
    (hpointL : ∀ u : unitInterval, c₀ + (r : ℂ) * P.side (j - 1) (u : ℝ) = (γ (σL u) : ℂ))
    (hpointR : ∀ u : unitInterval, c₀ + (r : ℂ) * P.side j (u : ℝ) = (γ (σR u) : ℂ))
    {l v : ℝ} (hl : l < (σL 1 : ℝ)) (hv : (σR 0 : ℝ) < v) :
    FollowsActualPolygonCorner γ l v c₀ r P j := by
  let L : ℝ → ℝ := fun t => (σL (projIcc 0 1 zero_le_one t) : ℝ)
  let R : ℝ → ℝ := fun t => (σR (projIcc 0 1 zero_le_one t) : ℝ)
  have hL : Continuous L := continuous_subtype_val.comp (hσL.comp continuous_projIcc)
  have hR : Continuous R := continuous_subtype_val.comp (hσR.comp continuous_projIcc)
  have hL1 : L 1 = (σL 1 : ℝ) := by
    dsimp only [L]
    rw [projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have hR0 : R 0 = (σR 0 : ℝ) := by
    dsimp only [R]
    rw [projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hLeft : ∀ᶠ t : ℝ in 𝓝[<] 1, l < L t :=
    (hL.continuousAt.eventually (lt_mem_nhds (by rwa [hL1]))).filter_mono nhdsWithin_le_nhds
  have hRight : ∀ᶠ t : ℝ in 𝓝[>] 0, R t < v :=
    (hR.continuousAt.eventually (gt_mem_nhds (by rwa [hR0]))).filter_mono nhdsWithin_le_nhds
  have hLI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hRI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨α, hαI, hα⟩ := (hLI.and hLeft).exists
  obtain ⟨β, hβI, hβ⟩ := (hRI.and hRight).exists
  let α' : unitInterval := ⟨α, Ioo_subset_Icc_self hαI⟩
  let β' : unitInterval := ⟨β, Ioo_subset_Icc_self hβI⟩
  have hα' : l ≤ (σL α' : ℝ) := by
    dsimp only [L] at hα
    rw [projIcc_of_mem zero_le_one α'.property] at hα
    exact hα.le
  have hβ' : (σR β' : ℝ) ≤ v := by
    dsimp only [R] at hβ
    rw [projIcc_of_mem zero_le_one β'.property] at hβ
    exact hβ.le
  exact followsActualPolygonCorner_of_actual_clock_cuts γ P j c₀ r σL σR
    hσL hσR hmL hmR hjoin hpointL hpointR α' β' hαI.1 hαI.2 hβI.1 hβI.2 hα' hβ'

/-- Every actual corner away from the unchanged half-time is genuinely
followed inside one of the two original halves of the path. -/
theorem followsActualPolygonCorner_in_one_half
    {a b : UpperHalfPlane} (γ : Path a b)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    (c₀ : ℂ) (r : ℝ) (σL σR : unitInterval → unitInterval)
    (hσL : Continuous σL) (hσR : Continuous σR)
    (hmL : StrictMono σL) (hmR : StrictMono σR) (hjoin : σL 1 = σR 0)
    (hpointL : ∀ u : unitInterval, c₀ + (r : ℂ) * P.side (j - 1) (u : ℝ) = (γ (σL u) : ℂ))
    (hpointR : ∀ u : unitInterval, c₀ + (r : ℂ) * P.side j (u : ℝ) = (γ (σR u) : ℂ))
    (haway : c₀ + (r : ℂ) * P.vert j ≠ (γ ⟨1 / 2, by norm_num⟩ : ℂ)) :
    FollowsActualPolygonCorner γ 0 (1 / 2) c₀ r P j ∨
      FollowsActualPolygonCorner γ (1 / 2) 1 c₀ r P j := by
  have hu0 : (0 : ℝ) < σL 1 := (σL 0).property.1.trans_lt (hmL zero_lt_one)
  have hu1 : (σR 0 : ℝ) < 1 :=
    (show (σR 0 : ℝ) < σR 1 from hmR zero_lt_one).trans_le (σR 1).property.2
  have huaway : (σR 0 : ℝ) ≠ 1 / 2 := by
    intro he
    apply haway
    have htime : σR 0 = ⟨1 / 2, by norm_num⟩ := Subtype.ext he
    simpa [htime, P.side_start j] using hpointR 0
  rcases lt_or_gt_of_ne huaway with hu | hu
  · left
    exact followsActualPolygonCorner_of_actual_clocks_within γ P j c₀ r σL σR
      hσL hσR hmL hmR hjoin hpointL hpointR hu0 hu
  · right
    have hLeft : (1 / 2 : ℝ) < σL 1 := by rwa [hjoin]
    exact followsActualPolygonCorner_of_actual_clocks_within γ P j c₀ r σL σR
      hσL hσR hmL hmR hjoin hpointL hpointR hLeft hu1

end LowDimensionalTopology.Geometry.Teichmuller
