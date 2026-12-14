module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Forward metric equality rigidity implies uniqueness of complete lines and betweenness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Auxiliary
universe u
variable {M : Type u} [MetricSpace M]

/-- In the forward direction determined by two distinct anchors, distance from
the first anchor determines an equality point. -/
def ForwardMetricRigidity (M : Type u) [MetricSpace M] : Prop :=
  ∀ p q x y : M, p ≠ q → dist p x = dist p y →
    (dist p x + dist x q = dist p q ∨ dist p q + dist q x = dist p x) →
    (dist p y + dist y q = dist p q ∨ dist p q + dist q y = dist p y) → x = y

theorem isometry_forward_triangle (ℓ : ℝ → M) (hℓ : Isometry ℓ)
    {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) :
    dist (ℓ 0) (ℓ t) + dist (ℓ t) (ℓ D) = dist (ℓ 0) (ℓ D) ∨
      dist (ℓ 0) (ℓ D) + dist (ℓ D) (ℓ t) = dist (ℓ 0) (ℓ t) := by
  simp only [hℓ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht, abs_of_pos hD]
  by_cases htD : t ≤ D
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr htD)]
    ring
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge htD)))]
    ring

theorem isometry_backward_triangle (ℓ : ℝ → M) (hℓ : Isometry ℓ)
    {D t : ℝ} (hD : 0 < D) (ht : t ≤ 0) :
    dist (ℓ D) (ℓ 0) + dist (ℓ 0) (ℓ t) = dist (ℓ D) (ℓ t) := by
  rw [hℓ.dist_eq, hℓ.dist_eq, hℓ.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    sub_zero, abs_of_pos hD, zero_sub, abs_neg, abs_of_nonpos ht,
    abs_of_nonneg (by linarith : 0 ≤ D - t)]
  ring

/-- Any two anchors on a complete line admit its normalized arclength parameter. -/
theorem normalize_isometric_line (ℓ : ℝ → M) (hℓ : Isometry ℓ)
    (p q : M) (hp : p ∈ range ℓ) (hq : q ∈ range ℓ) :
    ∃ k : ℝ → M, Isometry k ∧ k 0 = p ∧ k (dist p q) = q ∧ range k = range ℓ := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  by_cases hab : a ≤ b
  · refine ⟨fun t => ℓ (a + t), ?_, by simp, ?_, ?_⟩
    · apply Isometry.of_dist_eq
      intro s t
      rw [hℓ.dist_eq, Real.dist_eq, Real.dist_eq]
      congr 1
      ring
    · rw [hℓ.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
      apply congrArg ℓ
      ring
    · apply Subset.antisymm
      · rintro z ⟨t, rfl⟩
        exact ⟨a + t, rfl⟩
      · rintro z ⟨t, rfl⟩
        refine ⟨t - a, ?_⟩
        apply congrArg ℓ
        ring
  · refine ⟨fun t => ℓ (a - t), ?_, by simp, ?_, ?_⟩
    · apply Isometry.of_dist_eq
      intro s t
      rw [hℓ.dist_eq, Real.dist_eq, Real.dist_eq,
        show (a - s) - (a - t) = -(s - t) by ring, abs_neg]
    · rw [hℓ.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hab)))]
      apply congrArg ℓ
      ring
    · apply Subset.antisymm
      · rintro z ⟨t, rfl⟩
        exact ⟨a - t, rfl⟩
      · rintro z ⟨t, rfl⟩
        refine ⟨a - t, ?_⟩
        apply congrArg ℓ
        ring

theorem isometries_eq_of_forward_rigidity (hforward : ForwardMetricRigidity M)
    (ℓ k : ℝ → M) (hℓ : Isometry ℓ) (hk : Isometry k)
    {D : ℝ} (hD : 0 < D) (hzero : ℓ 0 = k 0) (hend : ℓ D = k D) : ℓ = k := by
  have hne : ℓ 0 ≠ ℓ D := fun he => hD.ne' (hℓ.injective he).symm
  funext t
  by_cases ht : 0 ≤ t
  · apply hforward (ℓ 0) (ℓ D) (ℓ t) (k t) hne
    · calc
        dist (ℓ 0) (ℓ t) = dist (0 : ℝ) t := hℓ.dist_eq _ _
        _ = dist (k 0) (k t) := (hk.dist_eq _ _).symm
        _ = dist (ℓ 0) (k t) := by rw [hzero]
    · exact isometry_forward_triangle ℓ hℓ hD ht
    · simpa only [hzero, hend] using isometry_forward_triangle k hk hD ht
  · apply hforward (ℓ D) (ℓ 0) (ℓ t) (k t) (Ne.symm hne)
    · calc
        dist (ℓ D) (ℓ t) = dist D t := hℓ.dist_eq _ _
        _ = dist (k D) (k t) := (hk.dist_eq _ _).symm
        _ = dist (ℓ D) (k t) := by rw [hend]
    · exact Or.inr (isometry_backward_triangle ℓ hℓ hD (le_of_lt (lt_of_not_ge ht)))
    · exact Or.inr (by simpa only [hzero, hend] using
        isometry_backward_triangle k hk hD (le_of_lt (lt_of_not_ge ht)))

/-- Two complete metric lines sharing two distinct points have the same image. -/
theorem isometry_ranges_eq_of_forward_rigidity (hforward : ForwardMetricRigidity M)
    (ℓ k : ℝ → M) (hℓ : Isometry ℓ) (hk : Isometry k)
    (p q : M) (hpq : p ≠ q) (hpℓ : p ∈ range ℓ) (hqℓ : q ∈ range ℓ)
    (hpk : p ∈ range k) (hqk : q ∈ range k) : range ℓ = range k := by
  obtain ⟨L, hL, hL0, hLD, hLrange⟩ := normalize_isometric_line ℓ hℓ p q hpℓ hqℓ
  obtain ⟨K, hK, hK0, hKD, hKrange⟩ := normalize_isometric_line k hk p q hpk hqk
  have heq := isometries_eq_of_forward_rigidity hforward L K hL hK (dist_pos.mpr hpq)
    (hL0.trans hK0.symm) (hLD.trans hKD.symm)
  exact hLrange.symm.trans ((congrArg range heq).trans hKrange)

/-- A metric equality point between points on a complete line lies on that line. -/
theorem isometry_betweenness_of_forward_rigidity (hforward : ForwardMetricRigidity M)
    (ℓ : ℝ → M) (hℓ : Isometry ℓ) (s t : ℝ) (x : M)
    (hx : dist (ℓ s) x + dist x (ℓ t) = dist (ℓ s) (ℓ t)) : x ∈ range ℓ := by
  by_cases hst : s = t
  · subst t
    have hzero : dist (ℓ s) x = 0 := by
      rw [dist_self] at hx
      linarith [dist_nonneg (x := x) (y := ℓ s), dist_nonneg (x := ℓ s) (y := x)]
    exact ⟨s, dist_eq_zero.mp hzero⟩
  have hpq : ℓ s ≠ ℓ t := fun h => hst (hℓ.injective h)
  obtain ⟨L, hL, hL0, hLD, hLrange⟩ := normalize_isometric_line ℓ hℓ (ℓ s) (ℓ t)
    ⟨s, rfl⟩ ⟨t, rfl⟩
  let d := dist (ℓ s) x
  let D := dist (ℓ s) (ℓ t)
  have hd0 : 0 ≤ d := dist_nonneg
  have hdD : d ≤ D := by dsimp only [d, D]; linarith [dist_nonneg (x := x) (y := ℓ t)]
  have hfirst : dist (ℓ s) (L d) = d := by
    calc
      _ = dist (L 0) (L d) := by rw [hL0]
      _ = dist (0 : ℝ) d := hL.dist_eq _ _
      _ = d := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hd0]
  have hsecond : dist (L d) (ℓ t) = D - d := by
    calc
      _ = dist (L d) (L D) := by rw [hLD]
      _ = dist d D := hL.dist_eq _ _
      _ = D - d := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdD)]; ring
  have hbetween : dist (ℓ s) (L d) + dist (L d) (ℓ t) = dist (ℓ s) (ℓ t) := by
    rw [hfirst, hsecond]
    change d + (D - d) = D
    ring
  have heq : x = L d := hforward (ℓ s) (ℓ t) x (L d) hpq hfirst.symm (Or.inl hx) (Or.inl hbetween)
  have hmem : x ∈ range L := ⟨d, heq.symm⟩
  rwa [hLrange] at hmem

end LowDimensionalTopology.Geometry.Auxiliary
