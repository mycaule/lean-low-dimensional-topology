module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Dimension
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Models
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.SectionalScale
public import LowDimensionalTopology.Unproved.GeodesicRigidityWP.Curvature
public import Mathlib.Tactic.Linarith

/-!
# Scalar curvature on the two models of complexity one

On a real surface scalar curvature is twice the sectional curvature of the
tangent plane. We take the supremum over all points and all representatives
of that plane. The proof transports the entire set of values and does not
assume the supremum is attained. No curvature bound for the sphere is needed.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Kahler.MetricGeometry Unproved.GeodesicRigidityWP

variable {T S : Type*} [MetricSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ∞ T]
  [MetricSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

local notation "I" => 𝓘(ℝ, ℂ)

/-- The values of scalar curvature on a WP space of real dimension two. -/
def scalarValues {g n : ℕ} (W : WP ℂ T g n) : Set ℝ :=
  {s | ∃ (p : T) (x y : TangentSpace I p),
    x ≠ 0 ∧ y ≠ 0 ∧ W.metric.inner p x y = 0 ∧ 2 * sectionalCurvatureAt W.metric p x y = s}

/-- The scalar-curvature supremum in complex dimension one. -/
def sigma {g n : ℕ} (W : WP ℂ T g n) : ℝ := sSup (scalarValues W)

theorem scalarValues_nonempty {g n : ℕ} (W : WP ℂ T g n) : (scalarValues W).Nonempty := by
  obtain ⟨x, y, hx, hy, ho⟩ := W.exists_plane W.basePoint
  exact ⟨_, W.basePoint, x, y, hx, hy, ho, rfl⟩

theorem torus_negative (W : WP ℂ T 1 1) (h : WengTorusBound W) :
    BddAbove (scalarValues W) ∧ sigma W < 0 := by
  obtain ⟨k, hk, h⟩ := h
  have hu : 2 * k ∈ upperBounds (scalarValues W) := by
    rintro _ ⟨p, x, y, hx, hy, ho, rfl⟩
    exact mul_le_mul_of_nonneg_left (h p x y hx hy ho) (by norm_num)
  exact ⟨⟨_, hu⟩, lt_of_le_of_lt (csSup_le (scalarValues_nonempty W) hu) (by linarith)⟩

theorem scalarValues_scale {g n g' n' : ℕ} (W : WP ℂ T g n) (V : WP ℂ S g' n')
    (F : T ≃ₘ⟮I, I⟯ S) {c : ℝ} (hc : 0 < c)
    (ht : ∀ p v w, V.metric.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
      c * W.metric.inner p v w) :
    scalarValues V = (fun s => s / c) '' scalarValues W := by
  have hn (p : T) (v : TangentSpace I p) : mfderiv I I F p v ≠ 0 ↔ v ≠ 0 := by
    rw [← F.mfderivToContinuousLinearEquiv_coe (by decide)]
    simp
  have ho (p : T) (x y : TangentSpace I p) :
      V.metric.inner (F p) (mfderiv I I F p x) (mfderiv I I F p y) = 0 ↔
        W.metric.inner p x y = 0 := by
    rw [ht, mul_eq_zero, or_iff_right hc.ne']
  have he (p : T) (x y : TangentSpace I p) := sectional_scale W.metric V.metric F hc ht p x y
  ext s
  constructor
  · rintro ⟨q, u, v, hu, hv, huv, rfl⟩
    obtain ⟨p, rfl⟩ := F.surjective q
    have hs : Function.Surjective (mfderiv I I F p) := by
      rw [← F.mfderivToContinuousLinearEquiv_coe (by decide)]
      exact (F.mfderivToContinuousLinearEquiv (by decide) p).surjective
    obtain ⟨x, rfl⟩ := hs u
    obtain ⟨y, rfl⟩ := hs v
    refine ⟨_, ⟨p, x, y, (hn p x).mp hu, (hn p y).mp hv, (ho p x y).mp huv, rfl⟩, ?_⟩
    exact (mul_div_assoc 2 _ c).trans (congrArg (2 * ·) (he p x y).symm)
  · rintro ⟨_, ⟨p, x, y, hx, hy, hxy, rfl⟩, rfl⟩
    refine ⟨F p, _, _, (hn p x).mpr hx, (hn p y).mpr hy, (ho p x y).mpr hxy, ?_⟩
    exact (congrArg (2 * ·) (he p x y)).trans (mul_div_assoc 2 _ c).symm

theorem sigma_scale {g n g' n' : ℕ} (W : WP ℂ T g n) (V : WP ℂ S g' n')
    (F : T ≃ₘ⟮I, I⟯ S) {c : ℝ} (hc : 0 < c)
    (ht : ∀ p v w, V.metric.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
      c * W.metric.inner p v w) (hb : BddAbove (scalarValues W)) :
    sigma V = sigma W / c := by
  have h := isLUB_csSup (scalarValues_nonempty W) hb
  apply IsLUB.csSup_eq _ (scalarValues_nonempty V)
  rw [scalarValues_scale W V F hc ht]
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact div_le_div_of_nonneg_right (h.1 hs) hc.le
  · intro a ha
    apply (div_le_iff₀ hc).mpr
    apply h.2
    exact fun s hs => (div_le_iff₀ hc).mp (ha ⟨s, hs, rfl⟩)

/-- The comparison in the manuscript, including both strict inequalities. -/
theorem complexity_one_scalar {O : Type*} [TopologicalSpace O] [ChartedSpace ℂ O]
    (A : WP ℂ T 1 1) (B : WP ℂ S 0 4) (D : Orbifold.BeltramiPresentation I O ℍ)
    (h : BrockMargalitOrbifoldPullback I D A.beltrami B.beltrami) (hW : WengTorusBound A) :
    sigma A < sigma B ∧ sigma B = sigma A / 2 ∧ sigma B < 0 := by
  obtain ⟨F, hF⟩ := complexity_one_pullback A B D h
  obtain ⟨hb, hn⟩ := torus_negative A hW
  have he := sigma_scale A B F (by norm_num : (0 : ℝ) < 2) hF hb
  exact ⟨by linarith, he, by linarith⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
