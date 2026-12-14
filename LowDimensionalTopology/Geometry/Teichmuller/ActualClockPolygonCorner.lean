/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularClosedChain
public import LowDimensionalTopology.Statements.Teichmuller.QuadraticGeodesicPolygonInputs

/-! Exact original corner traces from two actual increasing side clocks.
A fixed half-side is used on each side; the original path and its actual
parameter interval remain unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- An actual side clock identifies every closed partial side trace. -/
theorem actual_clock_partial_trace
    {a b : UpperHalfPlane} (γ : Path a b) (c : ℝ → ℂ)
    (σ : unitInterval → unitInterval) (hσ : Continuous σ) (hm : Monotone σ)
    (hpoint : ∀ u : unitInterval, c (u : ℝ) = (γ (σ u) : ℂ))
    (α β : unitInterval) (hαβ : α ≤ β) :
    c '' Icc (α : ℝ) (β : ℝ) =
      (fun u : unitInterval => (γ u : ℂ)) '' Icc (σ α) (σ β) := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨α.property.1.trans hu.1, hu.2.trans β.property.2⟩
    refine ⟨σ ⟨u, huI⟩, ⟨hm hu.1, hm hu.2⟩, ?_⟩
    exact (hpoint ⟨u, huI⟩).symm.trans he
  · rintro z ⟨u, hu, he⟩
    obtain ⟨v, hv, hvu⟩ := intermediate_value_Icc hαβ hσ.continuousOn hu
    exact ⟨(v : ℝ), ⟨hv.1, hv.2⟩, (hpoint v).trans (by rw [hvu]; exact he)⟩

/-- Literal extension and subtype parameters describe the same original
closed interval trace in the complex plane. -/
theorem actual_path_extend_partial_trace
    {a b : UpperHalfPlane} (γ : Path a b) (s t : unitInterval) :
    (fun u : ℝ => (γ.extend u : ℂ)) '' Icc (s : ℝ) (t : ℝ) =
      (fun u : unitInterval => (γ u : ℂ)) '' Icc s t := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    refine ⟨⟨u, huI⟩, ⟨hu.1, hu.2⟩, ?_⟩
    change (γ.extend u : ℂ) = z at he
    rwa [γ.extend_apply huI] at he
  · rintro z ⟨u, hu, he⟩
    refine ⟨(u : ℝ), ⟨hu.1, hu.2⟩, ?_⟩
    change (γ.extend (u : ℝ) : ℂ) = z
    rwa [γ.extend_apply u.property]

/-- Exact side clocks prove the original `FollowsActualPolygonCorner`
contract at the common original time, with no new side or path chosen. -/
theorem followsActualPolygonCorner_of_actual_clocks
    {a b : UpperHalfPlane} (γ : Path a b)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    (c₀ : ℂ) (r : ℝ)
    (σL σR : unitInterval → unitInterval)
    (hσL : Continuous σL) (hσR : Continuous σR)
    (hmL : StrictMono σL) (hmR : StrictMono σR)
    (hjoin : σL 1 = σR 0)
    (hpointL : ∀ u : unitInterval,
      c₀ + (r : ℂ) * P.side (j - 1) (u : ℝ) = (γ (σL u) : ℂ))
    (hpointR : ∀ u : unitInterval,
      c₀ + (r : ℂ) * P.side j (u : ℝ) = (γ (σR u) : ℂ))
    {l v : ℝ} (hl : l ≤ (σL 0 : ℝ)) (hv : (σR 1 : ℝ) ≤ v) :
    FollowsActualPolygonCorner γ l v c₀ r P j := by
  let h : unitInterval := ⟨1 / 2, by norm_num⟩
  have h0 : (0 : unitInterval) < h := by change (0 : ℝ) < 1 / 2; norm_num
  have h1 : h < (1 : unitInterval) := by change (1 : ℝ) / 2 < 1; norm_num
  let s := σL h
  let u := σR 0
  let t := σR h
  have hsu : s < u := (hmL h1).trans_eq hjoin
  have hut : u < t := hmR h0
  have hLtrace := actual_clock_partial_trace γ
    (fun z => c₀ + (r : ℂ) * P.side (j - 1) z) σL hσL hmL.monotone hpointL h 1 h1.le
  have hRtrace := actual_clock_partial_trace γ
    (fun z => c₀ + (r : ℂ) * P.side j z) σR hσR hmR.monotone hpointR 0 h h0.le
  refine ⟨(s : ℝ), (u : ℝ), (t : ℝ), 1 / 2, 1 / 2, s.property.1,
    hl.trans (hmL.monotone h0.le), hsu, hut,
    (show (t : ℝ) ≤ σR 1 from hmR.monotone h1.le).trans hv, t.property.2,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, Or.inl ⟨?_, ?_⟩⟩
  · change (γ.extend (u : ℝ) : ℂ) = c₀ + (r : ℂ) * P.vert j
    rw [γ.extend_apply u.property]
    have hh := hpointR 0
    simpa [P.side_start j] using hh.symm
  · rw [actual_path_extend_partial_trace γ s u]
    have hL : σL 1 = u := hjoin
    rw [hL] at hLtrace
    rw [← hLtrace]
    change (fun z : ℝ => c₀ + (r : ℂ) * P.side (j - 1) z) '' Icc (1 / 2 : ℝ) 1 = _
    rw [Set.image_image]
    norm_num
  · rw [actual_path_extend_partial_trace γ u t, ← hRtrace]
    change (fun z : ℝ => c₀ + (r : ℂ) * P.side j z) '' Icc (0 : ℝ) (1 / 2) = _
    rw [Set.image_image]

end LowDimensionalTopology.Geometry.Teichmuller
