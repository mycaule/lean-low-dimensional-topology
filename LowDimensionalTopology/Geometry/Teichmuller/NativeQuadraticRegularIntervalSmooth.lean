module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticRegularSmoothArc
public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothArcGluing
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Smooth same-trace paths on compact regular subintervals of a quadratic minimum

The local natural-coordinate arcs of the same supplied minimum cover a
closed regular parameter interval. Mathlib's metric Lebesgue number gives
a uniform finite mesh subordinate to that cover. The actual local arcs
are converted into original-atlas paths and concatenated without a pause.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Every closed parameter subinterval avoiding the lifted coefficient's
zeros has a finite smooth embedded representative with exactly its original
trace and endpoints, for the same finite non-pausing all-path minimum. -/
theorem native_quadratic_minimum_regular_interval_smooth_path
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause δ →
        ∀ (s t : unitInterval), s < t →
          (∀ u ∈ Icc s t, ψ (δ u : ℂ) ≠ 0) →
          ∃ κ : Path (δ s) (δ t),
            HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface κ ∧
            Function.Injective κ ∧ Set.range κ = δ '' Icc s t := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b δ hfinite hmin hclock s t hst hreg
  have hδi := (native_quadratic_nonpausing_minimum_injective_zero_times
    R q hq hp δ hfinite hmin hclock).1
  let J : Set ℝ := Icc (s : ℝ) (t : ℝ)
  have hJI : J ⊆ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
  have hreg' (u : ℝ) (hu : u ∈ J) : ψ (δ.extend u : ℂ) ≠ 0 := by
    rw [δ.extend_apply (hJI hu)]
    exact hreg ⟨u, hJI hu⟩ ⟨hu.1, hu.2⟩
  have hex (x : J) := native_quadratic_minimum_regular_smooth_arc
    R q hq hp δ hfinite hmin hclock (x : ℝ) (hJI x.property) (hreg' x x.property)
  choose ε hε harc using hex
  let U : J → Set ℝ := fun x => Ioo ((x : ℝ) - ε x) ((x : ℝ) + ε x)
  have hUopen (x : J) : IsOpen (U x) := isOpen_Ioo
  have hUcover : J ⊆ ⋃ x : J, U x := by
    intro v hv
    refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ?_⟩
    exact ⟨sub_lt_self _ (hε ⟨v, hv⟩), lt_add_of_pos_right _ (hε ⟨v, hv⟩)⟩
  obtain ⟨r, hr, hcover⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact J from isCompact_Icc) hUopen hUcover
  let L : ℝ := (t : ℝ) - (s : ℝ)
  have hL : 0 < L := sub_pos.mpr hst
  have hsL : (s : ℝ) + L = (t : ℝ) := by dsimp only [L]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (L / r)
  let d : ℝ := (N : ℝ) + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hmesh : L / d < r := by
    have hNd : L / r < d := by dsimp only [d]; linarith only [hN]
    have hLd : L < d * r := (div_lt_iff₀ hr).mp hNd
    exact (div_lt_iff₀ hd).mpr (by simpa only [mul_comm] using hLd)
  let T : Fin (N + 2) → ℝ := fun i => (s : ℝ) + L * (i.val : ℝ) / d
  have hbound (i : Fin (N + 2)) : T i ∈ J := by
    have hi : i.val ≤ N + 1 := by have := i.is_lt; omega
    have hiR : (i.val : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hi
    have hlo : 0 ≤ L * (i.val : ℝ) / d :=
      div_nonneg (mul_nonneg hL.le (Nat.cast_nonneg _)) hd.le
    have hhi : L * (i.val : ℝ) / d ≤ L :=
      (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hiR hL.le)
    change (s : ℝ) ≤ (s : ℝ) + L * (i.val : ℝ) / d ∧
      (s : ℝ) + L * (i.val : ℝ) / d ≤ (t : ℝ)
    constructor <;> linarith only [hlo, hhi, hsL]
  let τ : Fin (N + 2) → unitInterval := fun i => ⟨T i, hJI (hbound i)⟩
  have hτ : StrictMono τ := by
    intro i j hij
    change T i < T j
    dsimp only [T]
    rw [add_lt_add_iff_left]
    apply div_lt_div_of_pos_right _ hd
    apply mul_lt_mul_of_pos_left _ hL
    exact_mod_cast (show i.val < j.val from hij)
  have hτ0 : τ 0 = s := by
    apply Subtype.ext
    change T 0 = (s : ℝ)
    norm_num [T]
  have hτ1 : τ (Fin.last (N + 1)) = t := by
    apply Subtype.ext
    change T (Fin.last (N + 1)) = (t : ℝ)
    dsimp only [T]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    change (s : ℝ) + L * d / d = (t : ℝ)
    rw [mul_div_cancel_right₀ _ hd.ne', hsL]
  have hpiece (i : Fin (N + 1)) :
      ∃ κ : Path (δ (τ i.castSucc)) (δ (τ i.succ)),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface κ ∧
        Function.Injective κ ∧
        Set.range κ = δ '' Icc (τ i.castSucc) (τ i.succ) := by
    have hstep : (τ i.succ : ℝ) - (τ i.castSucc : ℝ) = L / d := by
      change T i.succ - T i.castSucc = L / d
      simp only [T, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have huv : τ i.castSucc < τ i.succ := hτ (by change i.val < i.val + 1; omega)
    obtain ⟨x, hx⟩ := hcover (τ i.castSucc : ℝ) (hbound i.castSucc)
    have huU : (τ i.castSucc : ℝ) ∈ U x := hx (Metric.mem_ball_self hr)
    have hvU : (τ i.succ : ℝ) ∈ U x := by
      apply hx
      rw [Metric.mem_ball, Real.dist_eq, hstep, abs_of_pos (div_pos hL hd)]
      exact hmesh
    obtain ⟨c, hc, hci, hc0, hc1, hctrace⟩ :=
      harc x (τ i.castSucc : ℝ) (τ i.castSucc).property
        (τ i.succ : ℝ) (τ i.succ).property huU.1 huv hvU.2
    obtain ⟨κ, hκsm, hκi, hκtrace⟩ :=
      exists_native_piecewiseSmooth_path_of_same_trace_arc
        (F := δ.extend) hc hci hc0 hc1 hctrace
    have ha : δ (τ i.castSucc) = δ.extend (τ i.castSucc : ℝ) :=
      (δ.extend_apply (τ i.castSucc).property).symm
    have hb : δ (τ i.succ) = δ.extend (τ i.succ : ℝ) :=
      (δ.extend_apply (τ i.succ).property).symm
    refine ⟨κ.cast ha hb, hκsm, hκi, ?_⟩
    change Set.range κ = δ '' Icc (τ i.castSucc) (τ i.succ)
    rw [hκtrace]
    apply Set.Subset.antisymm
    · rintro z ⟨u, hu, he⟩
      have huI : u ∈ Icc (0 : ℝ) 1 :=
        ⟨(τ i.castSucc).property.1.trans hu.1, hu.2.trans (τ i.succ).property.2⟩
      refine ⟨⟨u, huI⟩, ⟨hu.1, hu.2⟩, ?_⟩
      rw [δ.extend_apply huI] at he
      exact he
    · rintro z ⟨u, hu, he⟩
      refine ⟨(u : ℝ), ⟨hu.1, hu.2⟩, ?_⟩
      rw [δ.extend_apply u.property]
      exact he
  choose F hFsm hFi hFtrace using hpiece
  obtain ⟨κ, hκsm, hκi, hκtrace⟩ :=
    native_piecewiseSmooth_injective_path_of_finite_arcs δ hδi N τ hτ F
      (fun i => ⟨hFsm i, hFi i, hFtrace i⟩)
  have ha : δ s = δ (τ 0) := congrArg δ hτ0.symm
  have hb : δ t = δ (τ (Fin.last (N + 1))) := congrArg δ hτ1.symm
  refine ⟨κ.cast ha hb, hκsm, hκi, ?_⟩
  change Set.range κ = δ '' Icc s t
  simpa only [hτ0, hτ1] using hκtrace

end LowDimensionalTopology.Geometry.Teichmuller
