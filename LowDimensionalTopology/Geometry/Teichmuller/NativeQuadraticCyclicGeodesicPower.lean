/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticCyclicPrepend

/-! A locally minimizing cyclic path realizes the displacement per period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


namespace CyclicQuadratic
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {q : S → ℂ → ℂ}

theorem power_lower [IsManifold 𝓘(ℂ) ω S] (hq : IsHolQuadDiff q)
    (hglobal : ∀ {a b : S} (δ : Path a b), IsNativeQuadraticLocalGeodesic q δ →
      ∀ η : Path a b, phiLengthPath q δ ≤ phiLengthPath q η)
    (T : S ≃ₜ S) (hT : ∀ {a b : S} (δ : Path a b),
      phiLengthPath q (δ.map T.continuous) = phiLengthPath q δ)
    (hgeom : ∀ {a b : S} (δ : Path a b),
      IsPhiGeodesicRS q δ → IsPhiGeodesicRS q (δ.map T.continuous))
    {z : S} (γ : Path z (T z)) (hf : phiLengthPath q γ < ⊤)
    (hn : NativePathHasNoPause γ) (hc : IsPhiGeodesicRS q (γ.trans (γ.map T.continuous))) :
    ∀ n : ℕ, ((n + 2 : ℕ) : ℝ≥0∞) * phiLengthPath q γ ≤ phiDistRS q z ((T ^ (n+2)) z) := by
  have hfin : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ≥0∞) * phiLengthPath q γ < ⊤ :=
    fun _ => ENNReal.mul_lt_top (by finiteness) hf
  have hpair := short_of_minimum hq
    (γ := γ.trans (γ.map T.continuous))
    (by rw [quadratic_lengthPath_trans, hT]; exact ENNReal.add_lt_top.mpr ⟨hf, hf⟩)
    (hglobal _ ⟨hc, Or.inr (hn.trans (hn.map_homeomorph T))⟩)
  have hchain (n : ℕ) : ∃ (y : S) (η : Path (T z) y), y = (T ^ (n+2)) z ∧
      phiLengthPath q (γ.trans η) = ((n + 2 : ℕ) : ℝ≥0∞) * phiLengthPath q γ ∧
      IsPhiGeodesicRS q (γ.trans η) ∧ NativePathHasNoPause (γ.trans η) := by
    induction n with
    | zero =>
      refine ⟨_, γ.map T.continuous, ?_, ?_, hc, hn.trans (hn.map_homeomorph T)⟩
      · rw [show (0:ℕ)+2 = 2 by rfl, pow_two]
        rfl
      · rw [quadratic_lengthPath_trans, hT]
        simp [two_mul]
    | succ n ih =>
      obtain ⟨y, η, hy, he, hg, hnp⟩ := ih
      have hfinite : phiLengthPath q ((γ.trans η).map T.continuous) < ⊤ := by
        rw [hT, he]
        exact hfin n
      have hseg := short_of_minimum hq hfinite
        (hglobal _ ⟨hgeom _ hg, Or.inr (hnp.map_homeomorph T)⟩)
      refine ⟨_, (γ.trans η).map T.continuous, ?_, ?_, ?_, hn.trans (hnp.map_homeomorph T)⟩
      · rw [hy, show n.succ + 2 = (n+2)+1 by omega, pow_succ' T (n+2), Homeomorph.mul_apply]
      · rw [quadratic_lengthPath_trans, hT, he, show n.succ + 2 = (n+2)+1 by omega]
        push_cast
        ring
      · rw [Path.map_trans] at hseg ⊢
        exact prepend hpair hseg
  intro n
  obtain ⟨y, η, hy, he, hg, hnp⟩ := hchain n
  rw [← hy, ← he]
  exact le_iInf (hglobal _ ⟨hg, Or.inr hnp⟩)

theorem power_upper (T : S ≃ₜ S) (hi : ∀ a b, phiDistRS q (T a) (T b) = phiDistRS q a b)
    (w : S) : ∀ n : ℕ, 0 < n → phiDistRS q w ((T ^ n) w) ≤ n * phiDistRS q w (T w) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ', Homeomorph.mul_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine (s25s_dist_triangle _ (T w) _).trans (add_le_add le_rfl ?_)
    rw [hi]
    exact ih

theorem per_period {l c x : ℝ≥0∞} (hl : l < ⊤) (hc : c < ⊤)
    (h : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ≥0∞) * l ≤ c + ((n + 2 : ℕ) : ℝ≥0∞) * x) :
    l ≤ x := by
  by_cases hx : x = ⊤
  · rw [hx]
    exact le_top
  rw [← ENNReal.toReal_le_toReal hl.ne hx]
  by_contra! hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (c.toReal / (l.toReal - x.toReal))
  have hh := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr (h n)
  rw [ENNReal.toReal_add hc.ne (by finiteness)] at hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hh
  push_cast at hh
  nlinarith [(div_lt_iff₀ (sub_pos.mpr hn)).mp hn']

end CyclicQuadratic

/-- A lifted cyclic geodesic minimizes deck displacement. Comparing long
periods uses only the two endpoint costs to move the base point. -/
theorem native_quadratic_cyclicGeodesic_length_le_displacement
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      let Q := (qH : ℍ → ℂ → ℂ)
      (∀ {a b : ℍ} (δ : Path a b), IsNativeQuadraticLocalGeodesic Q δ →
        ∀ η : Path a b, phiLengthPath Q δ ≤ phiLengthPath Q η) →
      ∀ (A : deck p) {z : ℍ} (γ : Path z (A • z)),
        phiLengthPath Q γ < ⊤ → NativePathHasNoPause γ →
        IsPhiGeodesicRS Q (γ.trans (γ.map A.val.continuous)) →
        ∀ w, phiLengthPath Q γ ≤ phiDistRS Q w (A • w) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  let Q := (qH : ℍ → ℂ → ℂ)
  dsimp only
  intro hg A z γ hf hn hc w
  let T := A.val
  have hT (x y : ℍ) : phiDistRS Q (T x) (T y) = phiDistRS Q x y :=
    native_quadratic_deck_invariant R q hp A x y
  have hL {a b : ℍ} (δ : Path a b) : phiLengthPath Q (δ.map T.continuous) = phiLengthPath Q δ :=
    native_quadratic_deck_lengthOn R q hp A δ 0 1 zero_le_one
  have hi (n : ℕ) : phiDistRS Q ((T^n) w) ((T^n) z) = phiDistRS Q w z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Homeomorph.mul_apply, Homeomorph.mul_apply, hT, ih]
  have hc' : phiDistRS Q z w < ⊤ := by
    obtain ⟨δ, hd, _⟩ := exists_native_lifted_finite_minimum R q hq hp z w
    exact (s25s_dist_le_length δ).trans_lt hd
  have hh := CyclicQuadratic.power_lower qH.property hg T hL
    (fun δ => native_quadratic_deck_isPhiGeodesic R q hp A δ) γ hf hn hc
  refine CyclicQuadratic.per_period hf (ENNReal.add_lt_top.mpr
    ⟨hc', show phiDistRS Q w z < ⊤ by rwa [phiDistRS_comm]⟩) ?_
  intro n
  let k := n+2
  refine (hh n).trans ((s25s_dist_triangle _ w _).trans ?_)
  calc
    _ ≤ phiDistRS Q z w + (phiDistRS Q w ((T ^ k) w) + phiDistRS Q ((T ^ k) w) ((T ^ k) z)) :=
      add_le_add le_rfl (s25s_dist_triangle _ _ _)
    _ ≤ phiDistRS Q z w + (k * phiDistRS Q w (T w) + phiDistRS Q w z) := by
      rw [hi]
      exact add_le_add le_rfl (add_le_add
        (CyclicQuadratic.power_upper T hT w k (by unfold k; omega)) le_rfl)
    _ = _ := by rw [add_comm ((k : ℝ≥0∞) * _), add_assoc]; rfl


end LowDimensionalTopology.Geometry.Teichmuller
