module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter14.ProjectiveArcCover

/-! # The projective parameter of the adapted source frame -/

@[expose] public section
noncomputable section

open Set Function Filter Metric
open scoped Topology UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly

open Hyperbolic Surfaces ArcReturn

def frameRead (E : Plane ≃L[ℝ] Plane) : Plane →ₗ[ℝ] Line :=
  (LinearMap.pi (fun i : Fin 2 => (LinearMap.proj i.castSucc : Plane →ₗ[ℝ] ℝ))).comp E.symm.toLinearMap

private theorem frame_column (E : Plane ≃L[ℝ] Plane) {t : ℝ} {z : ℍ} {k : ℝ} (hk : k ≠ 0)
    (he : E (base (param t)) = k • pointColumn z) :
    E.symm (pointColumn z) = k⁻¹ • base (param t) := by
  have hv := congrArg E.symm he
  rw [E.symm_apply_apply,map_smul] at hv
  rw [hv,inv_smul_smul₀ hk]

theorem frame_read_at (E : Plane ≃L[ℝ] Plane) {t : ℝ} {z : ℍ}
    (h : ∃ k : ℝ, k ≠ 0 ∧ E (base (param t)) = k • pointColumn z) :
    ∃ s : ℝ, s ≠ 0 ∧ frameRead E (pointColumn z) = s • param t := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k⁻¹,inv_ne_zero hk,?_⟩
  funext i
  change E.symm (pointColumn z) i.castSucc = _
  rw [frame_column E hk he]
  fin_cases i <;> rfl

theorem frame_arc_open_patch (E : Plane ≃L[ℝ] Plane) {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    (u : I → ℍ) (L : HalfPlaneLine) (hu : ∀ t, u t ∈ L.carrier)
    (hc : ∀ t : I, ∃ k : ℝ, k ≠ 0 ∧ E (base (param t.1)) = k • pointColumn (u t)) :
    ∃ O : Set ℍ, IsOpen O ∧ (L.carrier ∩ O).Nonempty ∧ L.carrier ∩ O ⊆ range u := by
  let V := fun z : ℍ => E.symm (pointColumn z)
  let q := fun z : ℍ => V z 0 / V z 1
  have atParam (t : I) : V (u t) 1 ≠ 0 ∧ q (u t) = t.1 ∧ V (u t) 2 = 0 := by
    obtain ⟨k,hk,he⟩ := hc t
    have h := frame_column E hk he
    have h₀ : V (u t) 0 = k⁻¹ * t.1 := congrFun h 0
    have h₁ : V (u t) 1 = k⁻¹ := (congrFun h 1).trans (mul_one _)
    have h₂ : V (u t) 2 = 0 := (congrFun h 2).trans (mul_zero _)
    exact ⟨h₁.trans_ne (inv_ne_zero hk),
      by change V (u t) 0 / V (u t) 1 = _; rw [h₀,h₁,mul_div_cancel_left₀ _ (inv_ne_zero hk)], h₂⟩
  obtain ⟨t₀,ht₀⟩ := hn
  obtain ⟨t₁,ht₁,htne⟩ :=
    ((countable_singleton t₀).dense_compl ℝ).inter_open_nonempty I ho ⟨t₀,ht₀⟩
  let s : I := ⟨t₀,ht₀⟩
  let t : I := ⟨t₁,ht₁⟩
  have hut : u t ≠ u s := fun he => htne ((atParam t).2.1.symm.trans ((congrArg q he).trans (atParam s).2.1))
  have hz₂ {z : ℍ} (hz : z ∈ L.carrier) : V z 2 = 0 := by
    obtain ⟨a,b,he⟩ := nativeLine_span_pair L hut (hu t) (hu s) hz
    have h : a * V (u t) 2 + b * V (u s) 2 = V z 2 := by
      simpa only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        using congrArg (fun v : Plane => E.symm v 2) he
    simpa only [(atParam t).2.2,(atParam s).2.2,mul_zero,add_zero] using h.symm
  have hV (i : Fin 3) : Continuous (fun z => V z i) :=
    (continuous_apply i).comp (E.symm.continuous.comp continuous_pointColumn)
  have hloc : ∀ᶠ z in 𝓝 (u s), V z 1 ≠ 0 ∧ q z ∈ I := by
    have hq : q (u s) ∈ I := by simpa only [(atParam s).2.1] using s.property
    exact ((hV 1).continuousAt.eventually_ne (atParam s).1).and
      (((hV 0).continuousAt.div (hV 1).continuousAt (atParam s).1).preimage_mem_nhds
        (ho.mem_nhds hq))
  obtain ⟨O,hO,hop,hmem⟩ := _root_.eventually_nhds_iff.mp hloc
  refine ⟨O,hop,⟨u s,hu s,hmem⟩,?_⟩
  rintro z ⟨hzL,hzO⟩
  obtain ⟨hd,hI⟩ := hO z hzO
  let t' : I := ⟨q z,hI⟩
  have he : V z = V z 1 • base (param t'.val) := by
    funext i
    fin_cases i
    · change V z 0 = V z 1 * (V z 0 / V z 1)
      rw [mul_comm (V z 1),div_mul_cancel₀ _ hd]
    · exact (mul_one _).symm
    · exact (hz₂ hzL).trans (mul_zero _).symm
  obtain ⟨k,_,hk⟩ := hc t'
  have hcol : pointColumn z = (V z 1*k) • pointColumn (u t') := by
    calc
      _ = E (V z) := (E.apply_symm_apply _).symm
      _ = E (V z 1 • base (param t'.val)) := congrArg E he
      _ = _ := by rw [map_smul,hk,smul_smul]
  have hlast : V z 1*k = 1 := by
    have h := congrFun hcol (2 : Fin 3)
    change (1 : ℝ) = (V z 1*k)*1 at h
    simpa only [mul_one] using h.symm
  rw [hlast,one_smul] at hcol
  exact ⟨t',pointColumn_injective hcol.symm⟩

theorem adapted_arc_cover_to_isometry {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y) (f : X ≃ Y)
    (hfull : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M)
    (E : Plane ≃L[ℝ] Plane) {I : Set ℝ} (ho : IsOpen I) (hn : I.Nonempty)
    {D : Set ℂ} (hD : D ⊆ ball 0 1) (hfin : ∀ t ∈ I, E (base (param t)) ∈ finiteOver D)
    (L M : HalfPlaneLine) (e : NativeLineChart M) (w : I → ℍ)
    (htrace : ∀ t : I, nativePoint (E (base (param t.1))) ∈ L.carrier ∧ w t ∈ M.carrier ∧
      T.model.halfPlaneCover (w t) = f (S.model.halfPlaneCover (nativePoint (E (base (param t.1))))))
    (hcover : CountableProjectiveBranches (Subtype.val : I → ℝ) (e.coord ∘ w)) :
    IsHomeomorph (f : X → Y) ∧ ∃ p : ℍ ≃ᵢ ℍ,
      (∀ z, T.model.halfPlaneCover (p z) = f (S.model.halfPlaneCover z)) ∧
      ∀ x y, T.model.distance (f x) (f y) = S.model.distance x y := by
  let u (t : I) := nativePoint (E (base (param t.1)))
  have hc (t : I) : ∃ k : ℝ, k ≠ 0 ∧ E (base (param t.1)) = k • pointColumn (u t) :=
    ⟨_,(hfin t t.property).1,finite_column hD (hfin t t.property)⟩
  obtain ⟨O,hO,hO₀,hsub⟩ := frame_arc_open_patch E ho hn u L (fun i => (htrace i).1) hc
  exact isometry_of_homogeneous_arc_coordinates S T f hfull (exists_nativeLineChart L).some e
    (frameRead E) u w Subtype.val (fun i => frame_read_at E (hc i)) htrace hO hO₀ hsub hcover

end LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly
