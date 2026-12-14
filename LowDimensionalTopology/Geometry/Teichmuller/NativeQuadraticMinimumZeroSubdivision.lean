module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumZeroTimes
public import Mathlib.Data.Finset.Sort

/-!
# Finite zero cuts of an actual non-pausing quadratic minimum

The cuts are the actual zero times together with the two endpoints, listed
in increasing order. Each intervening open interval avoids the coefficient
zeros. Smoothness of its representative remains a separate construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Subdivide precisely at the actual zeros, allowing both endpoints to coincide. -/
theorem quadratic_zero_times_subdivision {a b : UpperHalfPlane}
    (γ : Path a b) (ψ : ℂ → ℂ)
    (hzero : {t : unitInterval | ψ (γ t : ℂ) = 0}.Finite) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → unitInterval),
      τ 0 = 0 ∧ τ (Fin.last n) = 1 ∧ StrictMono τ ∧
      (∀ i : Fin (n + 1), 0 < i.val → i.val < n → ψ (γ (τ i) : ℂ) = 0) ∧
      (∀ t : unitInterval, ψ (γ t : ℂ) = 0 → t ∈ Set.range τ) ∧
      ∀ i : Fin n, ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ψ (γ t : ℂ) ≠ 0 := by
  classical
  let cuts : Finset unitInterval := insert 0 (insert 1 hzero.toFinset)
  have h0 : (0 : unitInterval) ∈ cuts := by simp only [cuts, Finset.mem_insert, true_or]
  have h1 : (1 : unitInterval) ∈ cuts := by simp only [cuts, Finset.mem_insert, true_or, or_true]
  have hcardpos : 0 < cuts.card := Finset.card_pos.mpr ⟨0, h0⟩
  let n : ℕ := cuts.card - 1
  have hcard : cuts.card = n + 1 := by dsimp only [n]; omega
  let e : Fin (n + 1) ↪o unitInterval := cuts.orderEmbOfFin hcard
  have hrange : Set.range e = (cuts : Set unitInterval) :=
    Finset.range_orderEmbOfFin cuts hcard
  have he0 : e 0 = 0 := by
    have hm : (0 : unitInterval) ∈ Set.range e := by rw [hrange]; exact h0
    obtain ⟨j, hj⟩ := hm
    apply le_antisymm
    · exact (e.monotone (Fin.zero_le j)).trans_eq hj
    · exact bot_le
  have he1 : e (Fin.last n) = 1 := by
    have hm : (1 : unitInterval) ∈ Set.range e := by rw [hrange]; exact h1
    obtain ⟨j, hj⟩ := hm
    apply le_antisymm
    · exact le_top
    · exact hj ▸ e.monotone (Fin.le_last j)
  have hzerorange (t : unitInterval) (ht : ψ (γ t : ℂ) = 0) : t ∈ Set.range e := by
    rw [hrange]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hzero.mem_toFinset.mpr ht))
  have hz (i : Fin (n + 1)) (hi : 0 < i.val) (hi' : i.val < n) :
      ψ (γ (e i) : ℂ) = 0 := by
    have hx : e i ∈ cuts := hrange.subset (mem_range_self i)
    have hleft : 0 < e i := he0 ▸ e.strictMono (show 0 < i from hi)
    have hright : e i < 1 := he1 ▸ e.strictMono (show i < Fin.last n from hi')
    simpa only [cuts, Finset.mem_insert, hleft.ne', hright.ne, false_or,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hx
  refine ⟨n, e, he0, he1, e.strictMono, hz, hzerorange, ?_⟩
  intro i t ht hz
  obtain ⟨j, hj⟩ := hzerorange t hz
  have hleft : i.castSucc < j := e.lt_iff_lt.mp (by rw [hj]; exact ht.1)
  have hright : j < i.succ := e.lt_iff_lt.mp (by rw [hj]; exact ht.2)
  have hleft' : i.val < j.val := hleft
  have hright' : j.val < i.val + 1 := hright
  omega

/-- A supplied finite non-pausing minimum has a finite increasing list of
its actual zero times; each open piece has nonzero lifted coefficient. -/
theorem native_quadratic_nonpausing_minimum_zero_subdivision
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause γ →
        ∃ (n : ℕ) (τ : Fin (n + 1) → unitInterval),
          τ 0 = 0 ∧ τ (Fin.last n) = 1 ∧ StrictMono τ ∧
          (∀ t : unitInterval, utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) = 0 →
            t ∈ Set.range τ) ∧
          ∀ i : Fin n, ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ),
            utm_liftQD (q : X → ℂ → ℂ) p (γ t : ℂ) ≠ 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hfinite hmin hclock
  have hzero := (native_quadratic_nonpausing_minimum_injective_zero_times
    R q hq hp γ hfinite hmin hclock).2
  obtain ⟨n, τ, h0, hn, hτ, _, hrest⟩ :=
    quadratic_zero_times_subdivision γ (utm_liftQD (q : X → ℂ → ℂ) p) hzero
  exact ⟨n, τ, h0, hn, hτ, hrest⟩

end LowDimensionalTopology.Geometry.Teichmuller
