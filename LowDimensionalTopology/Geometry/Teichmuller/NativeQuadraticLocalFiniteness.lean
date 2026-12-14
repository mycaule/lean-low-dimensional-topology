/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCompactTraceZeros
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticUpperHalfDistance
public import Mathlib.Topology.SeparatedMap

/-! Local injectivity and finite zero times of the actual supplied local
quadratic geodesic. No global minimum, trace uniqueness, or bigon input is
used. The original path and its entire parameter interval are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Distinct points are separated even when an endpoint is a zero of the differential. -/
theorem local_quadratic_distance_pos [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S} (hab : a ≠ b) :
    0 < phiDistRS q a b := by
  obtain ⟨U, K, ε, _, haU, hUK, hK, hKV, hε, _, hexit⟩ :=
    s25s_radial_compact_shrink hq hne a (compl_singleton_mem_nhds hab)
  refine hε.trans_le (le_iInf fun γ => ?_)
  have ha : γ.extend 0 ∈ U := by simpa only [Path.extend_zero] using haU
  obtain ⟨t, ht0, ht1, htrace, hend⟩ :=
    s25s_first_exit γ K hK.isClosed (s := 0) le_rfl zero_lt_one (hUK ha)
  have hfront : γ.extend t ∈ frontier K := by
    rcases hend with he | he
    · have htK : γ.extend t ∈ K := htrace ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩
      rw [he, Path.extend_one] at htK
      exact (hKV htK rfl).elim
    · exact he
  exact (hexit γ le_rfl ht0 ht1 ha htrace hfront).trans
    (le_self_add.trans
      (s25i_split_ge (q := q) γ (x := 0) (y := t) (z := 1) ht0.le ht1))

theorem local_quadratic_distance_self [IsManifold 𝓘(ℂ) ω S]
    {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q) (x : S) : phiDistRS q x x = 0 := by
  obtain ⟨U, hU, _, C, _, hupper⟩ := s25s_chart_upper hq x
  have hx : x ∈ U := mem_of_mem_nhds hU
  apply le_antisymm
  · simpa only [dist_self, mul_zero, ENNReal.ofReal_zero] using hupper x hx x hx
  · exact zero_le

/-- A local minimizing arc with no pauses cannot return to an earlier
value inside one of its actual minimizing parameter neighborhoods. -/
theorem quadratic_local_minimum_no_return [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S} (γ : Path a b)
    (hclock : NativePathHasNoPause γ) (s t : unitInterval) (hst : s < t)
    (hmin : phiLengthOn q γ (s : ℝ) (t : ℝ) = phiDistRS q (γ s) (γ t)) :
    γ s ≠ γ t := by
  intro heq
  have hzero : phiLengthOn q γ (s : ℝ) (t : ℝ) = 0 := by
    rw [hmin, heq]
    exact local_quadratic_distance_self hq _
  obtain ⟨u, hu, hneus⟩ := hclock s t hst
  have hsu : s < u := lt_of_le_of_ne hu.1 (fun he => hneus (congrArg γ he.symm))
  have hpos := local_quadratic_distance_pos hq hne hneus.symm
  obtain ⟨β, _, hβ⟩ := s25i_subpath_length (q := q) γ s.property.1 hsu u.property.2
  have hdist : phiDistRS q (γ s) (γ u) ≤ phiLengthOn q γ (s : ℝ) (u : ℝ) := by
    have hd : phiDistRS q (γ.extend (s : ℝ)) (γ.extend (u : ℝ)) ≤
        phiLengthOn q γ (s : ℝ) (u : ℝ) :=
      (iInf_le (fun δ => phiLengthPath q δ) β).trans hβ
    simpa only [γ.extend_apply s.property, γ.extend_apply u.property] using
      hd
  have hlength : phiLengthOn q γ (s : ℝ) (u : ℝ) ≤
      phiLengthOn q γ (s : ℝ) (t : ℝ) :=
    le_self_add.trans (s25i_split_ge (q := q) γ hsu.le hu.2)
  exact (not_le_of_gt hpos) ((hdist.trans hlength).trans_eq hzero)

/-- The original non-pausing local quadratic geodesic is locally injective,
including at both ends of its actual unit-interval clock. -/
theorem quadratic_localGeodesic_isLocallyInjective [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S} (γ : Path a b)
    (hgeo : IsPhiGeodesicRS q γ) (hclock : NativePathHasNoPause γ) :
    IsLocallyInjective γ := by
  intro v
  obtain ⟨ε, hε, hshort⟩ := hgeo (v : ℝ) v.property
  let U : Set unitInterval :=
    Subtype.val ⁻¹' Ioo ((v : ℝ) - ε) ((v : ℝ) + ε)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hv : v ∈ U := ⟨by linarith, by linarith⟩
  refine ⟨U, hU, hv, ?_⟩
  intro s hs t ht heq
  by_contra hneST
  rcases lt_or_gt_of_ne hneST with hst | hts
  · apply quadratic_local_minimum_no_return hq hne γ hclock s t hst ?_ heq
    simpa only [γ.extend_apply s.property, γ.extend_apply t.property] using
      hshort (s : ℝ) s.property (t : ℝ) t.property hs.1 hst ht.2
  · apply quadratic_local_minimum_no_return hq hne γ hclock t s hts ?_ heq.symm
    simpa only [γ.extend_apply t.property, γ.extend_apply s.property] using
      hshort (t : ℝ) t.property (s : ℝ) s.property ht.1 hts hs.2

/-- A fiber of the original non-pausing local geodesic is finite. This
uses compactness of the unchanged parameter interval, not trace uniqueness. -/
theorem quadratic_localGeodesic_fiber_finite [T2Space S] [ConnectedSpace S]
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) {a b : S} (γ : Path a b)
    (hgeo : IsPhiGeodesicRS q γ) (hclock : NativePathHasNoPause γ) (x : S) :
    {t : unitInterval | γ t = x}.Finite := by
  have hloc := quadratic_localGeodesic_isLocallyInjective hq hne γ hgeo hclock
  have hclosed : IsClosed {t : unitInterval | γ t = x} :=
    isClosed_eq γ.continuous continuous_const
  apply hclosed.isCompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro t ht
  obtain ⟨U, hU, htU, hinj⟩ := hloc t
  refine ⟨U, hU, ?_⟩
  ext s
  constructor
  · rintro ⟨hsU, hs⟩
    exact mem_singleton_iff.mpr (hinj hsU htU (hs.trans ht.symm))
  · rintro rfl
    exact ⟨htU, ht⟩

/-- Every genuine zero time of the original non-pausing lifted local
geodesic belongs to a finite set; no global-minimum hypothesis is needed. -/
theorem native_quadratic_localGeodesic_zero_times_finite
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ →
        NativePathHasNoPause γ → {t : unitInterval | ψ (γ t : ℂ) = 0}.Finite := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b γ hgeo hclock
  have hqfun : (q : X → ℂ → ℂ) ≠ 0 := fun h => hq (Subtype.ext h)
  obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqfun hp
  have hHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    intro he
    have hzero := congrFun (congrFun he ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at hzero
    rw [Set.indicator_of_mem hz] at hzero
    exact hψz hzero
  let Z : Set UpperHalfPlane := {z | z ∈ range γ ∧ ψ (z : ℂ) = 0}
  have hZ : Z.Finite := by
    apply Set.Finite.of_injOn (f := UpperHalfPlane.coe)
      (t := {z | z ∈ range (fun t : unitInterval => (γ t : ℂ)) ∧ ψ z = 0})
    · rintro z ⟨⟨t, rfl⟩, hz⟩
      exact ⟨⟨t, rfl⟩, hz⟩
    · exact UpperHalfPlane.coe_injective.injOn
    · exact native_quadratic_path_trace_zeros_finite R q hq hp γ
  have htimes : (⋃ z ∈ Z, {t : unitInterval | γ t = z}).Finite :=
    hZ.biUnion fun z _ => quadratic_localGeodesic_fiber_finite
      qH.property hHne γ hgeo hclock z
  apply htimes.subset
  intro t ht
  exact mem_iUnion.mpr ⟨γ t, mem_iUnion.mpr ⟨⟨mem_range_self t, ht⟩, rfl⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
