module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutOrderedAxisTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutPeriodExhaustive
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutLiftTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticurveLiftUniqueness

/-! Transported ordered crossings of a genuine simple multicurve exhaust
every open target gap. No new cuff crossing is introduced by straightening. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic Teichmuller.AngularTwist
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
theorem gap_of_ordered_transported_axis_crossings
    {ι : Type*} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : ι → OriginalClosedGeodesic M) (r : ι → OriginalClosedGeodesic N)
    (hq : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : ∀ j, Function.Injective ((r j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (hdisq : Pairwise (fun j k => Disjoint (range (q j).curve) (range (q k).curve)))
    (hdisr : Pairwise (fun j k => Disjoint (range (r j).curve) (range (r k).curve)))
    {Γ : Subgroup Deck} {reference : ι → Deck} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ
      (fun j => range (q j).curve) reference b T n) (hn : 0 < n)
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    (htrace : ∀ j, f '' range (q j).curve = range (r j).curve)
    (A : Fin (n + 1) → Deck)
    (hA : ∀ i, F '' range (fun u : ℝ => d.normalizer i • imaginaryAxisParam u) =
      range (fun u : ℝ => A i • imaginaryAxisParam u))
    (δ : ℝ → ℍ) (hδ : IsHGeodesicParam δ) (τ : Fin (n + 1) ↪o ℝ)
    (hcross : ∀ i, δ (τ i) ∈ range (fun u : ℝ => A i • imaginaryAxisParam u)) :
    ∀ i : Fin n, ∀ t ∈ Ioo (τ i.castSucc) (τ i.succ),
      N.halfPlaneCover (δ t) ∉ ⋃ j, range (r j).curve := by
  let L (i : Fin (n + 1)) := (HalfPlaneLine.vertical 0).realGLMap
    (Matrix.SpecialLinearGroup.mapGL ℝ (A i))
  have hLrange (i : Fin (n + 1)) : range (fun u : ℝ => A i • imaginaryAxisParam u) =
      (L i).carrier := translated_imaginaryAxisParam_range _
  have hLtrace (i : Fin (n + 1)) : N.halfPlaneCover '' (L i).carrier =
      range (r (d.label i)).curve := by
    rw [← hLrange, ← hA i, image_image]
    change (N.halfPlaneCover ∘ F) '' _ = _
    rw [show N.halfPlaneCover ∘ F = f ∘ M.halfPlaneCover from funext hF,
      image_comp, d.trace i, htrace]
  have hdis (i j : Fin (n + 1)) (hij : i ≠ j) : Disjoint (L i).carrier (L j).carrier := by
    rw [← hLrange, ← hLrange, ← hA i, ← hA j]
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
    exact disjoint_left.mp (d.normalizer_ranges_disjoint i j hij) hu (F.injective hve ▸ hv)
  have h0n : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have hsource_end (j : Fin (n + 1)) : F (d.clock (d.cuts j)) ∈
      range (fun u : ℝ => A j • imaginaryAxisParam u) := by
    rw [← hA j]
    exact mem_image_of_mem F (d.crossing j)
  intro i t ht hcut
  have htlo : τ 0 < t := (τ.monotone (Fin.zero_le i.castSucc)).trans_lt ht.1
  have hthi : t < τ (Fin.last n) := ht.2.trans_le (τ.monotone (Fin.le_last i.succ))
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcut
  obtain ⟨B, hB, htB, _hdeckB, _hcovB, hzB, hBtrace⟩ :=
    (r j).exists_actual_axis_through_lift (δ t) hj
  let K := hHyperbolicAxis B hB htB
  have hKtrace : N.halfPlaneCover '' K.carrier = range (r j).curve := hBtrace.symm
  have heq (k : Fin (n + 1)) (u : ℍ) (huK : u ∈ K.carrier) (huL : u ∈ (L k).carrier) : K = L k :=
    complete_multicut_lift_line_eq_of_mem r hr hdisr j (d.label k) K (L k)
      hKtrace.subset (hLtrace k).subset u huK huL
  have hδne : range δ ≠ K.carrier := by
    intro he
    have h0 : K = L 0 := heq 0 _ (he ▸ mem_range_self (τ 0)) (hLrange 0 ▸ hcross 0)
    have hzlast : δ (τ (Fin.last n)) ∈ (L 0).carrier :=
      congrArg HalfPlaneLine.carrier h0 ▸ (he ▸ mem_range_self (τ (Fin.last n)))
    exact disjoint_left.mp (hdis 0 (Fin.last n) h0n) hzlast (hLrange _ ▸ hcross _)
  have honce {a b : ℝ} (ha : δ a ∈ K.carrier) (hb : δ b ∈ K.carrier) : a = b := by
    by_contra hab
    exact hδne (isHLine_eq_of_two_points hδ.2 K.isHLine (hδ.1.injective.ne hab)
      (mem_range_self a) (mem_range_self b) ha hb)
  have hKdis (k : Fin (n + 1)) (hk : t ≠ τ k) : Disjoint K.carrier (L k).carrier := by
    apply disjoint_left.mpr
    intro u huK huL
    have he := heq k u huK huL
    have hz : δ (τ k) ∈ K.carrier := (congrArg HalfPlaneLine.carrier he).symm ▸
      (hLrange k ▸ hcross k)
    exact hk (honce hzB hz)
  obtain ⟨G, hG⟩ := K.exists_SL_axis_frame
  have hGne : range δ ≠ range (stripClock G) := by
    change range δ ≠ range (fun u : ℝ => G • imaginaryAxisParam u)
    rwa [hG]
  have hδt : δ t ∈ range (stripClock G) := hG.symm ▸ hzB
  have hleft : Disjoint (range (stripClock (A 0))) (range (stripClock G)) := by
    change Disjoint (range (fun u : ℝ => A 0 • imaginaryAxisParam u))
      (range (fun u : ℝ => G • imaginaryAxisParam u))
    rw [hLrange, hG]
    exact (hKdis 0 htlo.ne').symm
  have hright : Disjoint (range (stripClock (A (Fin.last n)))) (range (stripClock G)) := by
    change Disjoint (range (fun u : ℝ => A (Fin.last n) • imaginaryAxisParam u))
      (range (fun u : ℝ => G • imaginaryAxisParam u))
    rw [hLrange, hG]
    exact (hKdis (Fin.last n) hthi.ne).symm
  have hFzero : F (d.clock 0) ∈ range (stripClock (A 0)) := by
    have h := hsource_end 0
    rw [d.cuts_zero] at h
    exact h
  have hFlast : F (d.clock T) ∈ range (stripClock (A (Fin.last n))) := by
    obtain ⟨u, hu⟩ := hsource_end (Fin.last n)
    refine ⟨u, ?_⟩
    change A (Fin.last n) • imaginaryAxisParam u = F (d.clock T)
    simpa only [d.cuts_last] using hu
  obtain ⟨s, hs, hFs⟩ := continuous_path_crosses_intermediate_stripClock hδ
    (A 0) G (A (Fin.last n)) htlo hthi (hcross 0) hδt (hcross _) hGne hleft hright
    (F ∘ d.clock) d.period_pos.le (F.continuous.comp d.geodesic.1.continuous).continuousOn hFzero hFlast
  have htraceback : f.symm '' range (r j).curve = range (q j).curve := by
    rw [← htrace j, image_image]
    simp only [f.symm_apply_apply, image_id']
  have hFback (z : ℍ) : M.halfPlaneCover (F.symm z) = f.symm (N.halfPlaneCover z) := by
    have h := hF (F.symm z)
    rw [F.apply_symm_apply] at h
    simpa only [f.symm_apply_apply] using (congrArg f.symm h).symm
  obtain ⟨J, hJ, hJtrace⟩ := (r j).image_complete_lift_line_of_homeomorphic_transport
    (q j) (hr j) (hq j) f.symm F.symm hFback htraceback K hKtrace.subset
  have hsJ : d.clock s ∈ J.carrier := by
    have hmem : F.symm (F (d.clock s)) ∈ F.symm '' K.carrier :=
      mem_image_of_mem F.symm (hG ▸ hFs)
    simpa only [F.symm_apply_apply, hJ] using hmem
  have hsCut : M.halfPlaneCover (d.clock s) ∈ ⋃ k, range (q k).curve := by
    apply mem_iUnion.mpr
    exact ⟨j, hJtrace ▸ mem_image_of_mem M.halfPlaneCover hsJ⟩
  obtain ⟨k, hk⟩ := (d.exhaustive s hs).mp hsCut
  let H := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (d.normalizer k))
  have hHrange : range (fun u : ℝ => d.normalizer k • imaginaryAxisParam u) = H.carrier :=
    translated_imaginaryAxisParam_range _
  have hHtrace : M.halfPlaneCover '' H.carrier = range (q (d.label k)).curve := by
    rw [← hHrange]
    exact d.trace k
  have hsH : d.clock s ∈ H.carrier := by
    rw [← hk]
    exact hHrange ▸ d.crossing k
  have hHJ : H = J := complete_multicut_lift_line_eq_of_mem q hq hdisq (d.label k) j
    H J hHtrace.subset hJtrace.subset _ hsH hsJ
  have hFJ : F '' J.carrier = K.carrier := by
    rw [← hJ, image_image]
    simp only [F.apply_symm_apply, image_id']
  have hδk : δ (τ k) ∈ K.carrier := by
    have hmem : δ (τ k) ∈ F '' range (fun u : ℝ => d.normalizer k • imaginaryAxisParam u) := by
      rw [hA k]
      exact hcross k
    rwa [hHrange, hHJ, hFJ] at hmem
  have htk : t = τ k := honce hzB hδk
  have hik : i.castSucc < k := τ.strictMono.lt_iff_lt.mp (by simpa only [htk] using ht.1)
  have hki : k < i.succ := τ.strictMono.lt_iff_lt.mp (by simpa only [htk] using ht.2)
  have hiv : i.val < k.val := hik
  have hkv : k.val < i.val + 1 := hki
  omega

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
