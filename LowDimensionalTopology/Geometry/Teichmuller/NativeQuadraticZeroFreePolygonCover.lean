/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularQuadraticArcCover
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticRegularIntervalPolygonArcs
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroPolygonSmallTail

/-! Finite regular quadratic covers of the actual zero-free-interior
minimum. This retains the original clocks as well as nonzero endpoint
velocities and true quadratic phases, including actual zero endpoints.
The endpoint decomposition follows the existing project module
`NativeQuadraticZeroFreeSmooth`, with these stronger conclusions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem polygonCover_extend_image {a b : UpperHalfPlane}
    (L : Path a b) (s t : unitInterval) :
    (fun u : ℝ => (L.extend u : ℂ)) '' Icc (s : ℝ) (t : ℝ) =
      (fun u : unitInterval => (L u : ℂ)) '' Icc s t := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    refine ⟨⟨u, huI⟩, ⟨hu.1, hu.2⟩, ?_⟩
    change (L.extend u : ℂ) = z at he
    rwa [L.extend_apply huI] at he
  · rintro z ⟨u, hu, he⟩
    refine ⟨(u : ℝ), ⟨hu.1, hu.2⟩, ?_⟩
    change (L.extend (u : ℝ) : ℂ) = z
    rwa [L.extend_apply u.property]

/-- The same actual minimum, with either endpoint allowed to be a zero,
has a finite cover by regular true-phase sides with exact original clocks. -/
theorem native_quadratic_minimum_zero_free_polygon_cover
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause L →
        (∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 → ψ (L u : ℂ) ≠ 0) →
        HasFiniteActualRegularQuadraticCover ψ L 0 1 := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hfinite hmin hclock hfree
  have hLi := (native_quadratic_nonpausing_minimum_injective_zero_times
    R q hq hp L hfinite hmin hclock).1
  have regularCover (s t : unitInterval) (hst : s < t)
      (hreg : ∀ u ∈ Icc s t, ψ (L u : ℂ) ≠ 0) :
      HasFiniteActualRegularQuadraticCover ψ L s t := by
    obtain ⟨n, τ, hτ0, hτ1, hτ, hside⟩ :=
      native_quadratic_minimum_regular_interval_polygon_arcs
        R q hq hp L hfinite hmin hclock s t hst hreg
    have hside' (i : Fin (n + 1)) :
        HasActualRegularQuadraticArc ψ L (τ i.castSucc) (τ i.succ) := by
      obtain ⟨c, hc, hc0, hc1, htrace⟩ := hside i
      exact hasActualRegularQuadraticArc_of_same_trace L _ _
        (hτ Fin.castSucc_lt_succ) hLi.injOn c hc hc0 hc1 htrace
    have h := hasFiniteActualRegularQuadraticCover_of_subdivision n τ hτ hside'
    rwa [hτ0, hτ1] at h
  have hleft : ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) ≤ 1 / 4 ∧
      HasFiniteActualRegularQuadraticCover ψ L 0 s := by
    by_cases hz : ψ (a : ℂ) = 0
    · obtain ⟨e, he, heq, c, hc, hci, hdn, hphase, hc0, hc1, htrace⟩ :=
        native_quadratic_minimum_zero_endpoint_small_polygon_tail
          R q hq hp L hfinite hmin hclock hfree true hz
      change c 0 = (a : ℂ) at hc0
      change c 1 = (L.extend e : ℂ) at hc1
      change c '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => (L.extend u : ℂ)) '' Icc 0 e at htrace
      let s : unitInterval := ⟨e, he.le, heq.trans (by norm_num)⟩
      have hs : (0 : unitInterval) < s := he
      have hc0' : c 0 = (L 0 : ℂ) := by simpa only [L.source] using hc0
      have hc1' : c 1 = (L s : ℂ) := by rwa [L.extend_apply s.property] at hc1
      have htrace' : c '' Icc (0 : ℝ) 1 =
          (fun u : unitInterval => (L u : ℂ)) '' Icc 0 s :=
        htrace.trans (polygonCover_extend_image L 0 s)
      have h := hasActualRegularQuadraticArc_of_same_trace L 0 s hs hLi.injOn c
        ⟨hc, hci, hdn, hphase⟩ hc0' hc1' htrace'
      exact ⟨s, he, heq, h.finiteCover hs⟩
    · let s : unitInterval := ⟨1 / 4, by norm_num⟩
      have h0s : (0 : unitInterval) < s := by change (0 : ℝ) < 1 / 4; norm_num
      have hs1 : (s : ℝ) < 1 := by change (1 : ℝ) / 4 < 1; norm_num
      have hreg (u : unitInterval) (hu : u ∈ Icc 0 s) : ψ (L u : ℂ) ≠ 0 := by
        by_cases hu0 : u = 0
        · simpa only [hu0, L.source] using hz
        · have h0u : (0 : unitInterval) < u := lt_of_le_of_ne bot_le (Ne.symm hu0)
          exact hfree u h0u ((show (u : ℝ) ≤ s from hu.2).trans_lt hs1)
      exact ⟨s, h0s, le_rfl, regularCover 0 s h0s hreg⟩
  have hright : ∃ t : unitInterval, (3 : ℝ) / 4 ≤ (t : ℝ) ∧ (t : ℝ) < 1 ∧
      HasFiniteActualRegularQuadraticCover ψ L t 1 := by
    by_cases hz : ψ (b : ℂ) = 0
    · obtain ⟨e, he, heq, c, hc, hci, hdn, hphase, hc0, hc1, htrace⟩ :=
        native_quadratic_minimum_zero_endpoint_small_polygon_tail
          R q hq hp L hfinite hmin hclock hfree false hz
      change c 0 = (b : ℂ) at hc0
      change c 1 = (L.extend (1 - e) : ℂ) at hc1
      change c '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => (L.extend (1 - u) : ℂ)) '' Icc 0 e at htrace
      let t : unitInterval := ⟨1 - e, by constructor <;> linarith only [he, heq]⟩
      have ht1 : t < (1 : unitInterval) := by change 1 - e < 1; linarith only [he]
      have hreg : IsRegularQuadraticArc ψ c := ⟨hc, hci, hdn, hphase⟩
      let c' : ℝ → ℂ := fun u => c (1 - u)
      have hc' := hreg.reverse.1
      have hc'0 : c' 0 = (L t : ℂ) := by
        change c (1 - 0) = _
        rw [sub_zero, hc1, L.extend_apply t.property]
      have hc'1 : c' 1 = (L 1 : ℂ) := by
        simpa only [c', sub_self, L.target] using hc0
      have htrace' : c' '' Icc (0 : ℝ) 1 =
          (fun u : unitInterval => (L u : ℂ)) '' Icc t 1 := by
        rw [hreg.reverse.2, htrace]
        rw [← polygonCover_extend_image L t 1]
        apply Set.Subset.antisymm
        · rintro z ⟨u, hu, rfl⟩
          refine ⟨1 - u, ?_, rfl⟩
          change 1 - e ≤ 1 - u ∧ 1 - u ≤ (1 : ℝ)
          constructor <;> linarith only [hu.1, hu.2]
        · rintro z ⟨u, hu, rfl⟩
          change 1 - e ≤ u ∧ u ≤ (1 : ℝ) at hu
          refine ⟨1 - u, ?_, ?_⟩
          · constructor <;> linarith only [hu.1, hu.2]
          · simp only [sub_sub_cancel]
      have h := hasActualRegularQuadraticArc_of_same_trace L t 1 ht1 hLi.injOn c'
        hc' hc'0 hc'1 htrace'
      refine ⟨t, ?_, ht1, h.finiteCover ht1⟩
      change 3 / 4 ≤ 1 - e
      linarith only [heq]
    · let t : unitInterval := ⟨3 / 4, by norm_num⟩
      have ht0 : 0 < (t : ℝ) := by change (0 : ℝ) < 3 / 4; norm_num
      have ht1 : t < (1 : unitInterval) := by change (3 : ℝ) / 4 < 1; norm_num
      have hreg (u : unitInterval) (hu : u ∈ Icc t 1) : ψ (L u : ℂ) ≠ 0 := by
        by_cases hu1 : u = 1
        · simpa only [hu1, L.target] using hz
        · have huLt : u < (1 : unitInterval) := lt_of_le_of_ne le_top hu1
          exact hfree u (ht0.trans_le hu.1) huLt
      exact ⟨t, le_rfl, ht1, regularCover t 1 ht1 hreg⟩
  obtain ⟨s, hs0, hsq, hs⟩ := hleft
  obtain ⟨t, htq, ht1, ht⟩ := hright
  have hst : s < t := by change (s : ℝ) < (t : ℝ); linarith only [hsq, htq]
  have hmid (u : unitInterval) (hu : u ∈ Icc s t) : ψ (L u : ℂ) ≠ 0 :=
    hfree u (hs0.trans_le hu.1) ((show (u : ℝ) ≤ t from hu.2).trans_lt ht1)
  exact (hs.trans (regularCover s t hst hmid) hs0.le hst.le).trans ht
    (hs0.le.trans hst.le) ht1.le

end LowDimensionalTopology.Geometry.Teichmuller
