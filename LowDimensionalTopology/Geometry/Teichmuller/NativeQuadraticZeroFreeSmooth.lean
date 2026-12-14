module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticRegularIntervalSmooth
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroSmoothSmallTail
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Smooth representatives of the actual zero-free-interior minimum

The first and last quarters supply two embedded smooth tails. At a regular
endpoint the regular-interval theorem applies directly; at a zero endpoint
the actual small zero tail is used. The remaining closed middle interval is
regular. The three literal traces are joined by the proved finite gluing
theorem, retaining the original endpoints and entire original range.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem zeroFree_extend_image_Icc {a b : UpperHalfPlane}
    (L : Path a b) (s t : unitInterval) :
    L.extend '' Icc (s : ℝ) (t : ℝ) = L '' Icc s t := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    refine ⟨⟨u, huI⟩, ⟨hu.1, hu.2⟩, ?_⟩
    rw [L.extend_apply huI] at he
    exact he
  · rintro z ⟨u, hu, he⟩
    refine ⟨(u : ℝ), ⟨hu.1, hu.2⟩, ?_⟩
    rw [L.extend_apply u.property]
    exact he

/-- A finite non-pausing actual minimum whose open interior avoids zeros
has a finite smooth embedded representative of exactly the same trace,
including either or both endpoints being actual quadratic zeros. -/
theorem native_quadratic_minimum_zero_free_smooth_path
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
        ∃ κ : Path a b,
          HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface κ ∧
          Function.Injective κ ∧ Set.range κ = Set.range L := by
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
  have hleft : ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) ≤ 1 / 4 ∧
      ∃ A : Path (L 0) (L s),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface A ∧
        Function.Injective A ∧ Set.range A = L '' Icc 0 s := by
    by_cases hz : ψ (a : ℂ) = 0
    · obtain ⟨e, he, heq, c, hc, hci, hc0, hc1, hctrace⟩ :=
        native_quadratic_minimum_zero_endpoint_small_smooth_tail
          R q hq hp L hfinite hmin hclock hfree true hz
      change c 0 = (a : ℂ) at hc0
      change c 1 = (L.extend e : ℂ) at hc1
      change c '' Icc (0 : ℝ) 1 = (fun u : ℝ => (L.extend u : ℂ)) '' Icc 0 e at hctrace
      obtain ⟨A, hAsm, hAi, hAtrace⟩ :=
        exists_native_piecewiseSmooth_path_of_same_trace_arc
          (F := L.extend) hc hci (by simpa only [Path.extend_zero] using hc0) hc1 hctrace
      let s : unitInterval := ⟨e, he.le, heq.trans (by norm_num)⟩
      have ha : L 0 = L.extend 0 := (L.extend_apply (0 : unitInterval).property).symm
      have hb : L s = L.extend e := (L.extend_apply s.property).symm
      refine ⟨s, he, heq, A.cast ha hb, hAsm, hAi, ?_⟩
      change Set.range A = L '' Icc 0 s
      exact hAtrace.trans (zeroFree_extend_image_Icc L 0 s)
    · let s : unitInterval := ⟨1 / 4, by norm_num⟩
      have h0s : (0 : unitInterval) < s := by change (0 : ℝ) < 1 / 4; norm_num
      have hs1 : (s : ℝ) < 1 := by change (1 : ℝ) / 4 < 1; norm_num
      have hreg (u : unitInterval) (hu : u ∈ Icc 0 s) : ψ (L u : ℂ) ≠ 0 := by
        by_cases hu0 : u = 0
        · simpa only [hu0, L.source] using hz
        · have h0u : (0 : unitInterval) < u := lt_of_le_of_ne bot_le (Ne.symm hu0)
          exact hfree u h0u
            ((show (u : ℝ) ≤ (s : ℝ) from hu.2).trans_lt hs1)
      obtain ⟨A, hAsm, hAi, hAtrace⟩ :=
        native_quadratic_minimum_regular_interval_smooth_path
          R q hq hp L hfinite hmin hclock 0 s h0s hreg
      exact ⟨s, h0s, le_rfl, A, hAsm, hAi, hAtrace⟩
  have hright : ∃ t : unitInterval, (3 : ℝ) / 4 ≤ (t : ℝ) ∧ (t : ℝ) < 1 ∧
      ∃ C : Path (L t) (L 1),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface C ∧
        Function.Injective C ∧ Set.range C = L '' Icc t 1 := by
    by_cases hz : ψ (b : ℂ) = 0
    · obtain ⟨e, he, heq, c, hc, hci, hc0, hc1, hctrace⟩ :=
        native_quadratic_minimum_zero_endpoint_small_smooth_tail
          R q hq hp L hfinite hmin hclock hfree false hz
      change c 0 = (b : ℂ) at hc0
      change c 1 = (L.extend (1 - e) : ℂ) at hc1
      change c '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => (L.extend (1 - u) : ℂ)) '' Icc 0 e at hctrace
      let A : ℝ → ℝ := fun u => 1 - u
      have hAmem : MapsTo A (Icc (0 : ℝ) 1) (Icc 0 1) := by
        intro u hu
        dsimp only [A]
        constructor <;> linarith only [hu.1, hu.2]
      have hAcont : ContDiff ℝ ∞ A := by dsimp only [A]; fun_prop
      let c' : ℝ → ℂ := c ∘ A
      have hc' : ContDiffOn ℝ ∞ c' (Icc 0 1) := hc.comp hAcont.contDiffOn hAmem
      have hci' : InjOn c' (Icc 0 1) := by
        intro u hu v hv heq
        have h := hci (hAmem hu) (hAmem hv) heq
        dsimp only [A] at h
        linarith only [h]
      have hc'0 : c' 0 = (L.extend (1 - e) : ℂ) := by simpa only [c', A, Function.comp_apply, sub_zero] using hc1
      have hc'1 : c' 1 = (L.extend 1 : ℂ) := by
        simpa only [c', A, Function.comp_apply, sub_self, Path.extend_one] using hc0
      have hreverse : c' '' Icc (0 : ℝ) 1 = c '' Icc 0 1 := by
        apply Set.Subset.antisymm
        · rintro z ⟨u, hu, rfl⟩
          exact ⟨A u, hAmem hu, rfl⟩
        · rintro z ⟨u, hu, rfl⟩
          refine ⟨A u, hAmem hu, ?_⟩
          change c (A (A u)) = c u
          congr 1
          dsimp only [A]
          ring
      have hctrace' : c' '' Icc (0 : ℝ) 1 =
          (fun u : ℝ => (L.extend u : ℂ)) '' Icc (1 - e) 1 := by
        rw [hreverse, hctrace]
        apply Set.Subset.antisymm
        · rintro z ⟨u, hu, rfl⟩
          refine ⟨1 - u, ?_, rfl⟩
          constructor <;> linarith only [hu.1, hu.2]
        · rintro z ⟨u, hu, rfl⟩
          refine ⟨1 - u, ?_, ?_⟩
          · constructor <;> linarith only [hu.1, hu.2]
          · simp only [sub_sub_cancel]
      obtain ⟨C, hCsm, hCi, hCtrace⟩ :=
        exists_native_piecewiseSmooth_path_of_same_trace_arc
          (F := L.extend) hc' hci' hc'0 hc'1 hctrace'
      let t : unitInterval := ⟨1 - e, by constructor <;> linarith only [he, heq]⟩
      have htq : (3 : ℝ) / 4 ≤ (t : ℝ) := by change 3 / 4 ≤ 1 - e; linarith only [heq]
      have ht1 : (t : ℝ) < 1 := sub_lt_self _ he
      have ha : L t = L.extend (1 - e) := (L.extend_apply t.property).symm
      have hb : L 1 = L.extend 1 := (L.extend_apply (1 : unitInterval).property).symm
      refine ⟨t, htq, ht1, C.cast ha hb, hCsm, hCi, ?_⟩
      change Set.range C = L '' Icc t 1
      exact hCtrace.trans (zeroFree_extend_image_Icc L t 1)
    · let t : unitInterval := ⟨3 / 4, by norm_num⟩
      have ht0 : 0 < (t : ℝ) := by change (0 : ℝ) < 3 / 4; norm_num
      have ht1 : t < (1 : unitInterval) := by change (3 : ℝ) / 4 < 1; norm_num
      have hreg (u : unitInterval) (hu : u ∈ Icc t 1) : ψ (L u : ℂ) ≠ 0 := by
        by_cases hu1 : u = 1
        · simpa only [hu1, L.target] using hz
        · have huLt : u < (1 : unitInterval) := lt_of_le_of_ne le_top hu1
          exact hfree u (ht0.trans_le hu.1) huLt
      obtain ⟨C, hCsm, hCi, hCtrace⟩ :=
        native_quadratic_minimum_regular_interval_smooth_path
          R q hq hp L hfinite hmin hclock t 1 ht1 hreg
      exact ⟨t, le_rfl, ht1, C, hCsm, hCi, hCtrace⟩
  obtain ⟨s, hs0, hsq, A, hAsm, hAi, hAtrace⟩ := hleft
  obtain ⟨t, htq, ht1, C, hCsm, hCi, hCtrace⟩ := hright
  have hst : s < t := by change (s : ℝ) < (t : ℝ); linarith only [hsq, htq]
  have hmid (u : unitInterval) (hu : u ∈ Icc s t) : ψ (L u : ℂ) ≠ 0 :=
    hfree u (hs0.trans_le hu.1)
      ((show (u : ℝ) ≤ (t : ℝ) from hu.2).trans_lt ht1)
  obtain ⟨B, hBsm, hBi, hBtrace⟩ :=
    native_quadratic_minimum_regular_interval_smooth_path
      R q hq hp L hfinite hmin hclock s t hst hmid
  let τ : Fin 4 → unitInterval := ![0, s, t, 1]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · simpa [τ] using (show (0 : unitInterval) < s from hs0)
    · simpa [τ] using hst
    · simpa [τ] using (show t < (1 : unitInterval) from ht1)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ1 : τ (Fin.last 3) = 1 := by norm_num [τ, Fin.last]
  let F : ∀ i : Fin 3, Path (L (τ i.castSucc)) (L (τ i.succ)) := by
    refine Fin.cases ?_ ?_
    · exact A
    · refine Fin.cases ?_ ?_
      · exact B
      · refine Fin.cases ?_ ?_
        · exact C
        · exact fun i => Fin.elim0 i
  have hF0 : F 0 = A := Fin.cases_zero
  have hF1 : F (0 : Fin 2).succ = B :=
    (Fin.cases_succ (0 : Fin 2)).trans Fin.cases_zero
  have hF2 : F (0 : Fin 1).succ.succ = C :=
    (Fin.cases_succ (0 : Fin 1).succ).trans
      ((Fin.cases_succ (0 : Fin 1)).trans Fin.cases_zero)
  have hF (i : Fin 3) :
      HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface (F i) ∧
      Function.Injective (F i) ∧ Set.range (F i) = L '' Icc (τ i.castSucc) (τ i.succ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hF0]
      refine ⟨hAsm, hAi, ?_⟩
      change Set.range A = L '' Icc 0 s
      exact hAtrace
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [hF1]
        refine ⟨hBsm, hBi, ?_⟩
        change Set.range B = L '' Icc s t
        exact hBtrace
      · refine Fin.cases ?_ (fun l => ?_) k
        · rw [hF2]
          refine ⟨hCsm, hCi, ?_⟩
          change Set.range C = L '' Icc t 1
          exact hCtrace
        · exact Fin.elim0 l
  obtain ⟨κ, hκsm, hκi, hκtrace⟩ :=
    native_piecewiseSmooth_injective_path_of_finite_arcs L hLi 2 τ hτ F hF
  have ha : a = L (τ 0) := by rw [hτ0, L.source]
  have hb : b = L (τ (Fin.last 3)) := by rw [hτ1, L.target]
  have hI : Icc (0 : unitInterval) 1 = Set.univ := by
    ext u
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    exact u.property
  refine ⟨κ.cast ha hb, hκsm, hκi, ?_⟩
  change Set.range κ = Set.range L
  rw [hκtrace, hτ0, hτ1, hI, Set.image_univ]

end LowDimensionalTopology.Geometry.Teichmuller
