module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.IncidencePencils
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.ZeroCurvature
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Exceptional centers of a nonprojective branch (`lem:FH-straight-restrictions`) -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.StraightRestrictions

open AnalyticZeroLines ZeroCurvature

local notation "Plane" => Fin 2 → ℝ
local notation "Params" => ℝ × ℝ

abbrev coords : Plane ≃L[ℝ] Params := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

private def direction (m : ℝ) : Plane := coords.symm (1, m)

private def graphPoint (v : Params) (t : ℝ) : Plane := coords.symm (linePoint (.inr v) t)

def HasStraightSegment (V : Set Plane) (R : Plane → Plane) (l : AffineLine) : Prop :=
  ∃ M : AffineLine, ∃ t : ℝ, ∀ᶠ u in 𝓝 t,
    coords.symm (linePoint l u) ∈ V ∧ coords (R (coords.symm (linePoint l u))) ∈ range (linePoint M)

private def curvature (R : Plane → Plane) (x v : Plane) : ℝ :=
  det₂ (fderiv ℝ R x v) (fderiv ℝ (fderiv ℝ R) x v v)

private def kappa (R : Plane → Plane) (z : Params × ℝ) : ℝ :=
  curvature R (graphPoint z.1 z.2) (direction z.1.1)

private def incidence (V : Set Plane) : Set (Params × ℝ) := {z | graphPoint z.1 z.2 ∈ V}

private theorem analyticAt_eval {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : X → Plane} {A : X → Plane →L[ℝ] F} {z : X}
    (hA : AnalyticAt ℝ A z) (hu : AnalyticAt ℝ u z) : AnalyticAt ℝ (fun w => A w (u w)) z :=
  ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] F)).analyticAt_bilinear _).comp (hA.prod hu)

private theorem analyticAt_curvature {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p v : X → Plane} {R : Plane → Plane} {z : X} (hR : AnalyticAt ℝ R (p z))
    (hp : AnalyticAt ℝ p z) (hv : AnalyticAt ℝ v z) :
    AnalyticAt ℝ (fun w => curvature R (p w) (v w)) z := by
  have hL := analyticAt_eval (hR.fderiv.comp hp) hv
  have hH := analyticAt_eval (analyticAt_eval (hR.fderiv.fderiv.comp hp) hv) hv
  have coord {u : X → Plane} (h : AnalyticAt ℝ u z) (i : Fin 2) :
      AnalyticAt ℝ (fun w => u w i) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt _).comp h
  exact ((coord hL 0).mul (coord hH 1)).sub ((coord hL 1).mul (coord hH 0))

private theorem analyticAt_graphPoint (z : Params × ℝ) :
    AnalyticAt ℝ (fun w : Params × ℝ => graphPoint w.1 w.2) z := by
  have hm : AnalyticAt ℝ (fun w : Params × ℝ => w.1.1) z := analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℝ (fun w : Params × ℝ => w.1.2) z := analyticAt_snd.comp analyticAt_fst
  exact (coords.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_snd.prod ((hm.mul analyticAt_snd).add hb))

private theorem analyticAt_direction (m : ℝ) : AnalyticAt ℝ direction m :=
  (coords.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_const.prod analyticAt_id)

private def toIncidence (p : Plane × ℝ) : Params × ℝ :=
  ((p.2, (coords p.1).2 - p.2 * (coords p.1).1), (coords p.1).1)

private theorem graphPoint_toIncidence (p : Plane × ℝ) :
    graphPoint (toIncidence p).1 (toIncidence p).2 = p.1 := by
  apply coords.injective
  rw [graphPoint, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · change p.2 * (coords p.1).1 + ((coords p.1).2 - p.2 * (coords p.1).1) = (coords p.1).2
    ring

private theorem toIncidence_graphPoint (z : Params × ℝ) :
    toIncidence (graphPoint z.1 z.2, z.1.1) = z := by
  rcases z with ⟨⟨m, b⟩, t⟩
  simp [toIncidence, graphPoint, linePoint]

private theorem continuous_toIncidence : Continuous toIncidence := by
  have hx : Continuous (fun z : Plane × ℝ => (coords z.1).1) := (coords.continuous.comp continuous_fst).fst
  have hy : Continuous (fun z : Plane × ℝ => (coords z.1).2) := (coords.continuous.comp continuous_fst).snd
  exact (continuous_snd.prodMk (hy.sub (continuous_snd.mul hx))).prodMk hx

private theorem curvature_smul (R : Plane → Plane) (x : Plane) (c : ℝ) (v : Plane) :
    curvature R x (c • v) = c ^ 3 * curvature R x v := by
  let L := fderiv ℝ R x
  let H := fderiv ℝ (fderiv ℝ R) x
  have hH : H (c • v) (c • v) = c • (c • H v v) := by
    rw [H.map_smul]
    change c • (H v (c • v)) = _
    rw [(H v).map_smul]
  change det₂ (L (c • v)) (H (c • v) (c • v)) = c ^ 3 * det₂ (L v) (H v v)
  rw [L.map_smul, hH]
  simp only [det₂, Pi.smul_apply, smul_eq_mul]
  ring

private theorem curvature_zero_of_all_slopes {R : Plane → Plane} {x : Plane} (hR : AnalyticAt ℝ R x)
    (h : ∀ m, curvature R x (direction m) = 0) (v : Plane) : curvature R x v = 0 := by
  have hnv (u : Plane) (hu : (coords u).1 ≠ 0) : curvature R x u = 0 := by
    let m := (coords u).2 / (coords u).1
    have he : u = (coords u).1 • direction m := by
      apply coords.injective
      rw [map_smul, direction, ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext
      · change (coords u).1 = (coords u).1 * 1
        rw [mul_one]
      · change (coords u).2 = (coords u).1 * ((coords u).2 / (coords u).1)
        field_simp [hu]
    calc
      curvature R x u = curvature R x ((coords u).1 • direction m) := congrArg (curvature R x) he
      _ = 0 := by rw [curvature_smul, h, mul_zero]
  have hne : (coords (direction 0)).1 ≠ 0 := by simp [direction]
  have he : curvature R x =ᶠ[𝓝 (direction 0)] 0 :=
    ((continuous_fst.comp coords.continuous).continuousAt.eventually_ne hne).mono hnv
  have ha : AnalyticOnNhd ℝ (curvature R x) univ :=
    fun u _ => analyticAt_curvature hR analyticAt_const analyticAt_id
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) he (mem_univ v)

private theorem no_zero_germ {R : Plane → Plane} {V : Set Plane} (hV : IsOpen V)
    (hc : IsPreconnected V) (hR : AnalyticOnNhd ℝ R V) (hr : ∃ x ∈ V, jacobian R x ≠ 0)
    (hn : ¬ ∃ M : Matrix.GeneralLinearGroup (Fin 3) ℝ, ∀ x ∈ V, ∃ t : ℝ, t ≠ 0 ∧
      (M : Matrix (Fin 3) (Fin 3) ℝ).mulVec (affineLift x) = t • affineLift (R x)) :
    ∀ z ∈ incidence V, ¬ kappa R =ᶠ[𝓝 z] 0 := by
  intro z hz he
  let p : Plane × ℝ := (graphPoint z.1 z.2, z.1.1)
  have hp : p ∈ V ×ˢ (univ : Set ℝ) := ⟨hz, mem_univ _⟩
  let K (w : Plane × ℝ) := curvature R w.1 (direction w.2)
  have hK : AnalyticOnNhd ℝ K (V ×ˢ (univ : Set ℝ)) :=
    fun w hw => analyticAt_curvature (hR _ hw.1) analyticAt_fst
      ((analyticAt_direction _).comp analyticAt_snd)
  have he' : ∀ᶠ w in 𝓝 (toIncidence p), kappa R w = 0 := by
    rw [show toIncidence p = z from toIncidence_graphPoint z]
    exact he
  have hnear : K =ᶠ[𝓝 p] 0 := by
    filter_upwards [continuous_toIncidence.continuousAt.tendsto.eventually he'] with w hw
    change curvature R (graphPoint (toIncidence w).1 (toIncidence w).2) (direction w.2) = 0 at hw
    rw [graphPoint_toIncidence] at hw
    exact hw
  have hall := hK.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hc.prod isPreconnected_univ) hp hnear
  apply hn
  apply exists_projective_matrix_of_zero_curvature hR hc hV Subset.rfl ⟨p.1, hz⟩ hr
  intro x hx v
  exact curvature_zero_of_all_slopes (hR x hx)
    (fun m => hall (show (x, m) ∈ V ×ˢ (univ : Set ℝ) from ⟨hx, trivial⟩)) v

private theorem graphPoint_hasDerivAt (v : Params) (t : ℝ) :
    HasDerivAt (graphPoint v) (direction v.1) t := by
  have hy : HasDerivAt (fun u : ℝ => v.1 * u + v.2) v.1 t :=
    (hasDerivAt_const_mul (x := t) v.1).add_const v.2
  exact coords.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hy)

private def normal (l : AffineLine) : Plane →L[ℝ] ℝ :=
  match l with
  | .inl _ => ContinuousLinearMap.proj 0
  | .inr v => ContinuousLinearMap.proj 1 - v.1 • ContinuousLinearMap.proj 0

private def level (l : AffineLine) : ℝ :=
  match l with
  | .inl c => c
  | .inr v => v.2

private theorem normal_eq_level {l : AffineLine} {p : Plane} (h : coords p ∈ range (linePoint l)) :
    normal l p = level l := by
  obtain ⟨t, ht⟩ := h
  cases l with
  | inl c => exact (congrArg Prod.fst ht).symm
  | inr v =>
    have hx : t = p 0 := congrArg Prod.fst ht
    have hy : v.1 * t + v.2 = p 1 := congrArg Prod.snd ht
    change p 1 - v.1 * p 0 = v.2
    rw [← hx, ← hy]
    ring

private theorem det_zero_of_normal {l : AffineLine} {u v : Plane}
    (hu : normal l u = 0) (hv : normal l v = 0) : det₂ u v = 0 := by
  cases l with
  | inl c =>
    change u 0 = 0 at hu
    change v 0 = 0 at hv
    simp [det₂, hu, hv]
  | inr w =>
    change u 1 - w.1 * u 0 = 0 at hu
    change v 1 - w.1 * v 0 = 0 at hv
    rw [det₂, sub_eq_zero.mp hu, sub_eq_zero.mp hv]
    ring

private theorem hasZeroSection_of_straight {V : Set Plane} {R : Plane → Plane}
    (hR : AnalyticOnNhd ℝ R V) {v : Params} (h : HasStraightSegment V R (.inr v)) :
    HasZeroSection (incidence V) (kappa R) v := by
  obtain ⟨M, t, ht⟩ := h
  let c := graphPoint v
  let d := direction v.1
  let speed (u : ℝ) := fderiv ℝ R (c u) d
  let acc (u : ℝ) := fderiv ℝ (fderiv ℝ R) (c u) d d
  have hV : ∀ᶠ u in 𝓝 t, c u ∈ V := ht.mono fun _ h => h.1
  have hlevel : ∀ᶠ u in 𝓝 t, normal M (R (c u)) = level M := ht.mono fun _ h => normal_eq_level h.2
  have hspeed (u : ℝ) (hu : c u ∈ V) : HasDerivAt (fun s => R (c s)) (speed u) u :=
    (hR _ hu).differentiableAt.hasFDerivAt.comp_hasDerivAt u (graphPoint_hasDerivAt v u)
  have hacc (u : ℝ) (hu : c u ∈ V) : HasDerivAt speed (acc u) u :=
    (ContinuousLinearMap.apply ℝ Plane d).hasFDerivAt.comp_hasDerivAt u
      ((hR _ hu).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt u (graphPoint_hasDerivAt v u))
  have hs : ∀ᶠ u in 𝓝 t, normal M (speed u) = 0 := by
    filter_upwards [hV, eventually_eventually_nhds.mpr hlevel] with u hu hconst
    exact ((normal M).hasFDerivAt.comp_hasDerivAt u (hspeed u hu)).unique
      ((hasDerivAt_const u (level M)).congr_of_eventuallyEq hconst)
  refine ⟨t, hV.self_of_nhds, ?_⟩
  filter_upwards [hV, hs, eventually_eventually_nhds.mpr hs] with u hu hs' hconst
  have ha : normal M (acc u) = 0 := ((normal M).hasFDerivAt.comp_hasDerivAt u (hacc u hu)).unique
    ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hconst)
  exact det_zero_of_normal hs' ha

theorem countable_exceptional_centers {R : Plane → Plane} {V U : Set Plane} (hV : IsOpen V)
    (hc : IsPreconnected V) (hR : AnalyticOnNhd ℝ R V) (hr : ∃ x ∈ V, jacobian R x ≠ 0)
    (hn : ¬ ∃ M : Matrix.GeneralLinearGroup (Fin 3) ℝ, ∀ x ∈ V, ∃ t : ℝ, t ≠ 0 ∧
      (M : Matrix (Fin 3) (Fin 3) ℝ).mulVec (affineLift x) = t • affineLift (R x)) :
    ∃ E ⊆ U, E.Countable ∧ ∀ a ∈ U \ E,
      {l : AffineLine | coords a ∈ range (linePoint l) ∧ HasStraightSegment V R l}.Countable := by
  have hD : IsOpen (incidence V) := hV.preimage
    (continuous_iff_continuousAt.mpr fun z => (analyticAt_graphPoint z).continuousAt)
  have hk : AnalyticOnNhd ℝ (kappa R) (incidence V) := fun z hz =>
    analyticAt_curvature (hR _ hz) (analyticAt_graphPoint z)
      ((analyticAt_direction _).comp (analyticAt_fst.comp analyticAt_fst))
  obtain ⟨S, hS, hcount⟩ := countable_centers_of_analytic_sections hD hk (no_zero_germ hV hc hR hr hn)
  refine ⟨U ∩ coords ⁻¹' S, inter_subset_left, (hS.preimage coords.injective).mono inter_subset_right, ?_⟩
  intro a ha
  have hla : coords a ∉ S := fun h => ha.2 ⟨ha.1, h⟩
  have hg := (hcount (coords a) hla).image (Sum.inr : Params → AffineLine)
  apply ((countable_singleton (Sum.inl (coords a).1 : AffineLine)).union hg).mono
  rintro (c | v) ⟨hthrough, hstraight⟩
  · obtain ⟨t, ht⟩ := hthrough
    exact Or.inl (congrArg Sum.inl (congrArg Prod.fst ht))
  · exact Or.inr ⟨v, ⟨hthrough, hasZeroSection_of_straight hR hstraight⟩, rfl⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.StraightRestrictions
