module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Native quadratic local geodesics without pauses

The local length condition is accompanied by a condition on the actual path
parameter: the whole path is constant, or no nontrivial interval is constant.
This excludes a sharp corner hidden by a positive pause while retaining the
trivial constant path. The upstream parameter-local definition is unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC

variable {X : Type} [TopologicalSpace X] {a b : X}

/-- The actual path is nonconstant on every nontrivial parameter interval. -/
def NativePathHasNoPause (γ : Path a b) : Prop :=
  ∀ s t : unitInterval, s < t → ∃ u ∈ Icc s t, γ u ≠ γ s

/-- The trivial constant path is allowed; every other path has no pauses. -/
def NativeQuadraticPathClock (γ : Path a b) : Prop :=
  (∀ u : unitInterval, γ u = γ 0) ∨ NativePathHasNoPause γ

/-- Local minimization for the actual native quadratic length, with a
non-pausing parameter unless the entire path is constant. -/
def IsNativeQuadraticLocalGeodesic [ChartedSpace ℂ X]
    (q : X → ℂ → ℂ) (γ : Path a b) : Prop :=
  IsPhiGeodesicRS q γ ∧ NativeQuadraticPathClock γ

theorem nativePathHasNoPause_of_injective (γ : Path a b)
    (hγ : Function.Injective γ) : NativePathHasNoPause γ := by
  intro s t hst
  exact ⟨t, ⟨hst.le, le_rfl⟩, fun h => hst.ne (hγ h).symm⟩

/-- A parametrized embedded circle has no pauses, including near its endpoint. -/
theorem nativePathHasNoPause_of_injOn_Ico (γ : Path a b)
    (hγ : InjOn γ (Ico (0 : unitInterval) 1)) : NativePathHasNoPause γ := by
  intro s t hst
  have hstReal : (s : ℝ) < (t : ℝ) := hst
  let u : unitInterval := ⟨((s : ℝ) + (t : ℝ)) / 2,
    by constructor <;> linarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩
  have hsu : s < u := by change (s : ℝ) < ((s : ℝ) + (t : ℝ)) / 2; linarith
  have hut : u < t := by change ((s : ℝ) + (t : ℝ)) / 2 < (t : ℝ); linarith
  refine ⟨u, ⟨hsu.le, hut.le⟩, ?_⟩
  intro heq
  have he := hγ ⟨u.property.1, hut.trans_le t.property.2⟩
    ⟨s.property.1, hst.trans_le t.property.2⟩ heq
  exact hsu.ne he.symm

/-- Nonzero velocity in any scalar observation excludes a constant interval. -/
theorem nativePathHasNoPause_of_deriv_ne_zero (γ : Path a b) (f : X → ℂ)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun u : ℝ => f (γ.extend u)) t ≠ 0) : NativePathHasNoPause γ := by
  classical
  intro s t hst
  have hstReal : (s : ℝ) < (t : ℝ) := hst
  by_contra h
  push Not at h
  let u : ℝ := ((s : ℝ) + (t : ℝ)) / 2
  have hsu : (s : ℝ) < u := by dsimp [u]; linarith
  have hut : u < (t : ℝ) := by dsimp [u]; linarith
  have he : (fun v : ℝ => f (γ.extend v)) =ᶠ[𝓝 u] (fun _ => f (γ s)) := by
    filter_upwards [Icc_mem_nhds hsu hut] with v hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 :=
      ⟨s.property.1.trans hv.1, hv.2.trans t.property.2⟩
    rw [γ.extend_apply hv01]
    exact congrArg f (h ⟨v, hv01⟩ hv)
  apply hderiv u ⟨s.property.1.trans_lt hsu, hut.trans_le t.property.2⟩
  rw [he.deriv_eq, deriv_const]

theorem NativePathHasNoPause.subpath {γ : Path a b} (hγ : NativePathHasNoPause γ)
    (s t : unitInterval) (hst : s < t) : NativePathHasNoPause (γ.subpath s t) := by
  have hmono : StrictMono (Icc.convexComb s t) := by
    intro x y hxy
    change (Icc.convexComb s t x : ℝ) < (Icc.convexComb s t y : ℝ)
    simp only [Icc.coe_convexComb]
    have hpos : 0 < ((t : ℝ) - (s : ℝ)) * ((y : ℝ) - (x : ℝ)) :=
      mul_pos (sub_pos.mpr hst) (sub_pos.mpr hxy)
    nlinarith
  intro x y hxy
  obtain ⟨v, hv, hne⟩ := hγ _ _ (hmono hxy)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hxy.le
    (Icc.continuous_convexComb s t).continuousOn hv
  refine ⟨u, hu, ?_⟩
  change γ (Icc.convexComb s t u) ≠ γ (Icc.convexComb s t x)
  rwa [he]

theorem NativeQuadraticPathClock.subpath {γ : Path a b}
    (hγ : NativeQuadraticPathClock γ) (s t : unitInterval) (hst : s < t) :
    NativeQuadraticPathClock (γ.subpath s t) := by
  rcases hγ with hc | hn
  · exact Or.inl fun u => (hc (Icc.convexComb s t u)).trans
      (hc (Icc.convexComb s t 0)).symm
  · exact Or.inr (hn.subpath s t hst)

theorem IsNativeQuadraticLocalGeodesic.cast [ChartedSpace ℂ X]
    {q : X → ℂ → ℂ} {γ : Path a b} (hγ : IsNativeQuadraticLocalGeodesic q γ)
    {a' b' : X} (ha : a' = a) (hb : b' = b) :
    IsNativeQuadraticLocalGeodesic q (γ.cast ha hb) := by
  simpa only [IsNativeQuadraticLocalGeodesic, IsPhiGeodesicRS, phiLengthOn,
    Path.extend_cast, NativeQuadraticPathClock, NativePathHasNoPause, Path.cast_coe] using hγ

end LowDimensionalTopology.Geometry.Teichmuller
