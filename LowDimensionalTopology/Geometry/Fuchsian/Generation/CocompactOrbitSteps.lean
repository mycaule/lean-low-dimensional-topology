/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.SynchronizedContraction

/-! Short elements of a cobounded free isometric orbit generate the
group. Synchronized radial chains compare every two neighbouring endpoints
using only a larger bounded set of products. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Fuchsian

open scoped UpperHalfPlane
open Filter Metric Hyperbolic

/-- The data of one free orbit, with an explicit covering radius. -/
structure CocompactOrbit (G : Type) [Group G] (D : ℝ) where
  point : G → ℍ
  base : point 1 = UpperHalfPlane.I
  injective : Function.Injective point
  invariant : ∀ a b c, dist (point (a * b)) (point (a * c)) = dist (point b) (point c)
  dense : ∀ z : ℍ, ∃ g, dist z (point g) ≤ D

namespace CocompactOrbit
variable {G : Type} [Group G] {D : ℝ} (A : CocompactOrbit G D)

/-- Displacement at the marked origin. -/
def disp (g : G) : ℝ := dist (A.point 1) (A.point g)

@[simp] theorem disp_one : A.disp 1 = 0 := dist_self _

theorem disp_inv_mul (g h : G) : A.disp (g⁻¹ * h) = dist (A.point g) (A.point h) := by
  unfold disp
  rw [← A.invariant g, mul_one, mul_inv_cancel_left]

theorem disp_mul_le (g h : G) : A.disp (g * h) ≤ A.disp g + A.disp h := by
  have e := A.disp_inv_mul g (g * h)
  rw [inv_mul_cancel_left] at e
  rw [e]
  exact dist_triangle _ _ _

theorem exists_retraction :
    ∃ r : ℍ → G, (∀ g, r (A.point g) = g) ∧ ∀ z, dist z (A.point (r z)) ≤ D := by
  have hD : 0 ≤ D := by
    obtain ⟨a, ha⟩ := A.dense (A.point 1)
    exact dist_nonneg.trans ha
  have hs (z : ℍ) : ∃ g, (∀ h, z = A.point h → g = h) ∧ dist z (A.point g) ≤ D := by
    by_cases hz : z ∈ range A.point
    · obtain ⟨a, rfl⟩ := hz
      exact ⟨a, fun _ he => A.injective he, by rwa [dist_self]⟩
    · obtain ⟨g, hg⟩ := A.dense z
      exact ⟨g, fun h he => (hz ⟨h, he.symm⟩).elim, hg⟩
  choose r he hr using hs
  exact ⟨r, fun g => he _ g rfl, hr⟩

/-- Retract all contraction nodes to the same orbit, leaving all actual
orbit points at the two ends unchanged. -/
theorem exists_chains :
    ∃ c : G → ℕ → ℕ → G,
      (∀ g n, c g n 0 = 1) ∧ (∀ g n, c g n (n + 1) = g) ∧
      (∀ n i, c 1 n i = 1) ∧
      (∀ g, ∀ᶠ n : ℕ in atTop, ∀ i, A.disp ((c g n i)⁻¹ * c g n (i + 1)) ≤ 2 * D + 1) ∧
      ∀ g h n i, A.disp ((c g n i)⁻¹ * c h n i) ≤ 2 * D + A.disp (g⁻¹ * h) := by
  obtain ⟨r, he, hr⟩ := A.exists_retraction
  let v := fun g n i => radialNode (A.point 1) (A.point g) n i
  have h (z w : ℍ) : A.disp ((r z)⁻¹ * r w) ≤ 2 * D + dist z w := by
    rw [A.disp_inv_mul]
    have h₁ := dist_triangle (A.point (r z)) z (A.point (r w))
    rw [dist_comm _ z] at h₁
    linarith [hr z, hr w, dist_triangle z w (A.point (r w))]
  refine ⟨fun g n i => r (v g n i), ?_, ?_, ?_, ?_, ?_⟩
  · intro g n; simp [v, he]
  · intro g n; simp [v, he]
  · intro n i; simp [v, radialNode, halfPlaneStraightContraction_base, he]
  · intro g
    filter_upwards [eventually_radialNode_step (A.point 1) (A.point g)] with n hn i
    exact (h _ _).trans (by gcongr; exact hn i)
  · intro g k n i
    rw [A.disp_inv_mul g k]
    exact (h _ _).trans (add_le_add le_rfl (radialNode_dist_le _ _ _ _ _))

/-- Induction by right multiplication by elements moving the origin at
most twice the covering radius plus one. -/
theorem short_induction {P : G → Prop} (h1 : P 1)
    (hstep : ∀ g s, A.disp s ≤ 2 * D + 1 → P g → P (g * s)) (g : G) : P g := by
  obtain ⟨c, hs, he, _, hsmall, _⟩ := A.exists_chains
  obtain ⟨n, hn⟩ := (hsmall g).exists
  have hp (i : ℕ) : P (c g n i) := by
    induction i with
    | zero => rwa [hs]
    | succ i hi =>
      simpa only [mul_inv_cancel_left] using hstep _ _ (hn i) hi
  simpa only [he] using hp (n + 1)

end CocompactOrbit

end LowDimensionalTopology.Geometry.Fuchsian
