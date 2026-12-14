module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLoopMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticFiniteMinimumSubpath
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLocalMinimumSubdivision
import all LowDimensionalTopology.Geometry.Teichmuller.QuadraticLocalMinimumSubdivision

/-! The exact distance across a seam of a minimum-displacement quadratic axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Every original interval of a finite all-path minimum realizes its
actual endpoint distance, including degenerate intervals. -/
theorem quadratic_finite_minimum_interval_eq_distance
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q) {a b : S} (γ : Path a b)
    (hfinite : phiLengthPath q γ < ⊤)
    (hmin : ∀ η : Path a b, phiLengthPath q γ ≤ phiLengthPath q η)
    (s t : unitInterval) (hst : s ≤ t) :
    phiLengthOn q γ (s : ℝ) (t : ℝ) = phiDistRS q (γ s) (γ t) := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    rw [quadratic_lengthOn_same γ (s : ℝ), local_quadratic_distance_self hq]
  · obtain ⟨_, hsubmin⟩ := quadratic_finite_minimum_subpath γ hfinite hmin s t hst
    rw [← quadratic_subpath_length_eq γ s t hst]
    exact le_antisymm (le_iInf hsubmin) (s25s_dist_le_length (γ.subpath s t))

/-- The two original pieces across the cyclic seam are distance minimizing.
The comparison uses the minimum displacement at the other starting point. -/
theorem native_quadratic_axis_seam_distance
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (A : deck p) (z : ℍ) (γ : Path z (A • z)),
        phiLengthPath (qH : ℍ → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path z (A • z), phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
          phiLengthPath (qH : ℍ → ℂ → ℂ) η) →
        (∀ w : ℍ, phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
          phiDistRS (qH : ℍ → ℂ → ℂ) w (A • w)) →
        ∀ s t : unitInterval, s ≤ t →
          phiDistRS (qH : ℍ → ℂ → ℂ) (γ t) (A • γ s) =
            phiLengthOn (qH : ℍ → ℂ → ℂ) γ (t : ℝ) 1 +
              phiLengthOn (qH : ℍ → ℂ → ℂ) γ 0 (s : ℝ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro A z γ hfinite hmin haxis s t hst
  let D := phiDistRS (qH : ℍ → ℂ → ℂ)
  let P := phiLengthOn (qH : ℍ → ℂ → ℂ) γ 0 (s : ℝ)
  let M := phiLengthOn (qH : ℍ → ℂ → ℂ) γ (s : ℝ) (t : ℝ)
  let T := phiLengthOn (qH : ℍ → ℂ → ℂ) γ (t : ℝ) 1
  have hd (u v : unitInterval) (huv : u ≤ v) :
      phiLengthOn (qH : ℍ → ℂ → ℂ) γ (u : ℝ) (v : ℝ) = D (γ u) (γ v) :=
    quadratic_finite_minimum_interval_eq_distance qH.property γ hfinite hmin u v huv
  have hP : P = D z (γ s) := by
    simpa only [P, Set.Icc.coe_zero, Path.source] using hd 0 s (unitInterval.nonneg _)
  have hM : M = D (γ s) (γ t) := hd s t hst
  have hT : T = D (γ t) (A • z) := by
    simpa only [T, Set.Icc.coe_one, Path.target] using hd t 1 (unitInterval.le_one _)
  have hsplit : P + M + T = phiLengthPath (qH : ℍ → ℂ → ℂ) γ := by
    have he₁ := le_antisymm (s25i_split_le (q := (qH : ℍ → ℂ → ℂ)) γ s.property.1 hst)
      (s25i_split_ge (q := (qH : ℍ → ℂ → ℂ)) γ s.property.1 hst)
    have he₂ := le_antisymm (s25i_split_le (q := (qH : ℍ → ℂ → ℂ)) γ t.property.1 t.property.2)
      (s25i_split_ge (q := (qH : ℍ → ℂ → ℂ)) γ t.property.1 t.property.2)
    change P + M + T = phiLengthOn (qH : ℍ → ℂ → ℂ) γ 0 1
    rw [he₂, he₁]
  have hMfinite : M ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfinite.ne
    rw [← hsplit]
    exact (le_add_self : M ≤ P + M).trans le_self_add
  apply le_antisymm
  · have htriangle := s25s_dist_triangle (q := (qH : ℍ → ℂ → ℂ))
      (γ t) (A • z) (A • γ s)
    rw [native_quadratic_deck_invariant R q hp A z (γ s)] at htriangle
    change D (γ t) (A • γ s) ≤ D (γ t) (A • z) + D z (γ s) at htriangle
    rw [← hP, ← hT] at htriangle
    exact htriangle
  · have hbound := (haxis (γ s)).trans
      (s25s_dist_triangle (q := (qH : ℍ → ℂ → ℂ)) (γ s) (γ t) (A • γ s))
    rw [← hsplit] at hbound
    change P + M + T ≤ D (γ s) (γ t) + D (γ t) (A • γ s) at hbound
    rw [← hM] at hbound
    apply (ENNReal.add_le_add_iff_left hMfinite).mp
    calc
      M + (T + P) = P + M + T := by ac_rfl
      _ ≤ M + D (γ t) (A • γ s) := hbound

end LowDimensionalTopology.Geometry.Teichmuller
