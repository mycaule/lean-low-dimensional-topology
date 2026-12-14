module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.ProjectiveHessian
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Local coordinates in `lem:FH-rank-one` -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.RankOne

open ZeroCurvature

local notation "Plane" => Fin 2 → ℝ
local notation "P" => ℝ × ℝ

private theorem triangular_bijective (A : P →L[ℝ] ℝ) (ha : A (1, 0) ≠ 0) :
    Bijective (A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  let L := A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have expand (p : P) : A p = p.1 * A (1, 0) + p.2 * A (0, 1) := by
    have hp : p = p.1 • ((1, 0) : P) + p.2 • ((0, 1) : P) := by ext <;> simp
    calc
      A p = A (p.1 • ((1, 0) : P) + p.2 • ((0, 1) : P)) := congrArg A hp
      _ = _ := by rw [A.map_add, A.map_smul, A.map_smul]; rfl
  have hinj : Injective L := by
    intro p q h
    have h₁ : A p = A q := congrArg Prod.fst h
    have hs : (L p).2 = (L q).2 := congrArg Prod.snd h
    have h₂ : p.2 = q.2 := hs
    refine Prod.ext ?_ h₂
    rw [expand p, expand q, h₂] at h₁
    have hmul : (p.1 - q.1) * A (1, 0) = 0 := by linear_combination h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩

private theorem zero_of_det_with_coordinate {u v : Plane} (i : Fin 2)
    (h : det₂ u v = 0) (hu : u i = 1) (hv : v i = 0) : v = 0 := by
  funext j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    first | exact hv | simpa [det₂, hu, hv] using h

theorem local_image_of_axis {f : P → Plane} {q : ℝ} {T : Set Plane} (i : Fin 2)
    (hf : AnalyticAt ℝ f (q, 0))
    (hdu : fderiv ℝ (fun z => f z i) (q, 0) (1, 0) ≠ 0)
    (hrank : ∀ᶠ z in 𝓝 (q, (0 : ℝ)), ∀ v w : P,
      det₂ (fderiv ℝ f z v) (fderiv ℝ f z w) = 0)
    (haxis : ∀ᶠ s in 𝓝 q, f (s, 0) ∈ T) :
    ∀ᶠ z in 𝓝 (q, (0 : ℝ)), f z ∈ T := by
  let πi : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let u (z : P) := f z i
  let G (z : P) := (u z, z.2)
  let p : P := (q, 0)
  let y₀ : P := G p
  let A := fderiv ℝ u p
  let L := A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let e : P ≃L[ℝ] P :=
    (LinearEquiv.ofBijective L.toLinearMap (triangular_bijective A hdu)).toContinuousLinearEquiv
  have hu : AnalyticAt ℝ u p := (πi.analyticAt _).comp hf
  have hG : AnalyticAt ℝ G p := hu.prod analyticAt_snd
  have hG' : HasStrictFDerivAt G (e : P →L[ℝ] P) p :=
    hu.hasStrictFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
  let Φ := hG'.toOpenPartialHomeomorph G
  have hp : p ∈ Φ.source := hG'.mem_toOpenPartialHomeomorph_source
  have hy : y₀ ∈ Φ.target := Φ.map_source hp
  have hleft : Φ.symm y₀ = p := Φ.left_inv hp
  have hψ : AnalyticAt ℝ Φ.symm y₀ :=
    Φ.analyticAt_symm' (i := e) hp hG hG'.hasFDerivAt.fderiv
  have htend : Tendsto Φ.symm (𝓝 y₀) (𝓝 p) := by
    simpa only [hleft] using hψ.continuousAt.tendsto
  let k (z : P) := f (Φ.symm z)
  have hfirst : (fun z => k z i) =ᶠ[𝓝 y₀] Prod.fst := by
    filter_upwards [Φ.open_target.mem_nhds hy] with z hz
    have he := congrArg Prod.fst (Φ.right_inv hz)
    exact he
  have hvert : ∀ᶠ z in 𝓝 y₀, AnalyticAt ℝ k z ∧ fderiv ℝ k z (0, 1) = 0 := by
    filter_upwards [htend.eventually hf.eventually_analyticAt, hψ.eventually_analyticAt,
      htend.eventually hrank, eventually_eventually_nhds.mpr hfirst] with z hF hInv hdet hfst
    have hk : AnalyticAt ℝ k z := hF.comp hInv
    have hd := hF.differentiableAt.hasFDerivAt.comp z hInv.differentiableAt.hasFDerivAt
    have hv (w : P) : fderiv ℝ k z w i = w.1 := by
      have he := (πi.hasFDerivAt.comp z hk.differentiableAt.hasFDerivAt).unique
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq hfst)
      exact congrArg (fun D : P →L[ℝ] ℝ => D w) he
    refine ⟨hk, zero_of_det_with_coordinate i ?_ (hv (1, 0)) (hv (0, 1))⟩
    change det₂ (fderiv ℝ (f ∘ Φ.symm) z (1, 0)) (fderiv ℝ (f ∘ Φ.symm) z (0, 1)) = 0
    rw [hd.fderiv]
    exact hdet _ _
  have hbase : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 y₀.1) (𝓝 y₀) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hparam : Tendsto (fun s : ℝ => (Φ.symm (s, 0)).1) (𝓝 y₀.1) (𝓝 q) :=
    continuous_fst.continuousAt.tendsto.comp (htend.comp hbase)
  have hslice : ∀ᶠ s in 𝓝 y₀.1, k (s, 0) ∈ T := by
    filter_upwards [hparam.eventually haxis, hbase.eventually (Φ.open_target.mem_nhds hy)] with s hs hz
    have hsnd : (Φ.symm (s, 0)).2 = 0 := congrArg Prod.snd (Φ.right_inv hz)
    have he : Φ.symm (s, 0) = ((Φ.symm (s, 0)).1, 0) := Prod.ext rfl hsnd
    exact (congrArg (fun x => f x ∈ T) he).mpr hs
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hvert
  have hkT : ∀ᶠ z in 𝓝 y₀, k z ∈ T := by
    filter_upwards [ball_mem_nhds y₀ hr, continuous_fst.continuousAt.tendsto.eventually hslice]
      with z hz h₀
    have hbox : z.1 ∈ ball y₀.1 r ∧ z.2 ∈ ball (0 : ℝ) r := by
      change z ∈ ball y₀.1 r ×ˢ ball (0 : ℝ) r
      rw [ball_prod_same]
      exact hz
    have hd (j : Fin 2) (t : ℝ) (ht : t ∈ ball (0 : ℝ) r) :
        HasDerivAt (fun w : ℝ => k (z.1, w) j) 0 t := by
      have hzt : (z.1, t) ∈ ball y₀ r := by
        change (z.1, t) ∈ ball (y₀.1, (0 : ℝ)) r
        rw [← ball_prod_same]
        exact ⟨hbox.1, ht⟩
      have h := hb hzt
      let πj : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hj := πj.hasFDerivAt.comp (z.1, t) h.1.differentiableAt.hasFDerivAt
      apply (hj.comp_hasDerivAt t ((hasDerivAt_const t z.1).prodMk (hasDerivAt_id t))).congr_deriv
      exact congrArg (fun v : Plane => v j) h.2
    have heq : k (z.1, z.2) = k (z.1, 0) := by
      funext j
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := fun t : ℝ => k (z.1, t) j)
        Metric.isPreconnected_ball
        (fun t ht => (hd j t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd j t ht).deriv) hbox.2 (Metric.mem_ball_self hr)
    exact (congrArg (fun w => w ∈ T) heq).mpr h₀
  filter_upwards [hG.continuousAt.tendsto.eventually hkT, Φ.open_source.mem_nhds hp] with z h hz
  change f (Φ.symm (Φ z)) ∈ T at h
  rwa [Φ.left_inv hz] at h

end LowDimensionalTopology.Geometry.GeodesicRigidity.RankOne
