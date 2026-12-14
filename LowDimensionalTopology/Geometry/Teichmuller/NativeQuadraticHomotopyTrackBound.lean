module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.HolomorphicQuadraticDifferential
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedUniqueness

/-!
# One quadratic length bound for the actual homotopy-track classes

The minimum is taken in the fixed endpoint homotopy class of each original
track. Its continuity and finiteness are the existing LiZhongQC theorems of
Wu Xiaobin. Compactness gives one constant before any uniformization is
selected. No projected point distance replaces this class minimum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u

/-- The same original differential gives uniformly bounded representatives
of all tracks of the supplied homotopy from the identity. The constant is
chosen on the original compact surface, without a covering presentation. -/
theorem exists_native_quadratic_bounded_homotopy_tracks
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X)
      (F : ContinuousMap.Homotopy (ContinuousMap.id X) (f : C(X, X))),
      ∃ M : ℝ, 0 < M ∧ ∀ x : X, ∃ β : Path x (f x),
        β.Homotopic (F.evalAt x) ∧
          phiLengthPath (q : X → ℂ → ℂ) β ≤ ENNReal.ofReal M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  intro f F
  have hqfun : (q : X → ℂ → ℂ) ≠ 0 := fun h => hq (Subtype.ext h)
  let T : X → ℝ≥0∞ := fun x =>
    ⨅ (β : Path x (f x)) (_ : β.Homotopic (F.evalAt x)),
      phiLengthPath (q : X → ℂ → ℂ) β
  have hfinite (x : X) : T x < ⊤ :=
    (s26tc_class_minimum q.property hqfun (F.evalAt x)).1
  obtain ⟨hcontinuous, hmin⟩ :=
    LiZhongQC.lemma26_1_track_length_continuous f F q.property hqfun
  change Continuous T at hcontinuous
  have hreal : Continuous (fun x => (T x).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ENNReal.continuousAt_toReal (hfinite x).ne).comp hcontinuous.continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hreal.continuousOn
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hbound (x : X) : T x ≤ ENNReal.ofReal M := by
    have hx : (T x).toReal ≤ C :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC x (mem_univ x))
    calc
      T x = ENNReal.ofReal (T x).toReal := (ENNReal.ofReal_toReal (hfinite x).ne).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by
        dsimp only [M]
        exact hx.trans ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one)))
  refine ⟨M, hM, fun x => ?_⟩
  obtain ⟨β, hβ, hlength⟩ := hmin x
  change β.Homotopic (F.evalAt x) at hβ
  change phiLengthPath (q : X → ℂ → ℂ) β = T x at hlength
  exact ⟨β, hβ, hlength.trans_le (hbound x)⟩

end LowDimensionalTopology.Geometry.Teichmuller
