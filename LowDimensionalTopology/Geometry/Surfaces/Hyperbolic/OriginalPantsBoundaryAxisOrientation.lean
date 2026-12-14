module
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.BoundarySideComponents
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
/-! The actual pants-lift component action and the full boundary-axis clock.
A real positive normalizer transports the proved side/component dichotomy to
any actual complete axis. The original-pants consumer obtains its isolated
axis neighborhood from the original geometric boundary, and proves whole
preimage invariance from the given covering square and given pants action.
The full axis's adjacency to the chosen component remains an explicit actual
closure condition, to be supplied by the corresponding intrinsic cuff lift.
No axis-clock or copy-orientation certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem negative_axis_component_orientation_cases
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0)
    (L : HalfPlaneLine) (hline : L.realGLMap g = L)
    (V : Set ℍ) (hVo : IsOpen V) (hVg : (g • ·) '' V = V) (z : V)
    (haxis : L.carrier ⊆ frontier V)
    (hCcl : L.carrier ⊆ closure (connectedComponentIn V z.val))
    (O : Set ℍ) (hOo : IsOpen O) (a : ℍ) (ha : a ∈ L.carrier) (haO : a ∈ O)
    (hfront : O ∩ frontier V = O ∩ L.carrier) :
    ∃ n : GL (Fin 2) ℝ, 0 < n.val.det ∧ range (normalizerGeodesic n) = L.carrier ∧
      ((((g • ·) '' connectedComponentIn V z.val = connectedComponentIn V z.val) ∧
        ∃ c : ℝ, ∀ t, g • normalizerGeodesic n t = normalizerGeodesic n (c - t)) ∨
       (((g • ·) '' connectedComponentIn V z.val ≠ connectedComponentIn V z.val) ∧
        ∃ c : ℝ, ∀ t, g • normalizerGeodesic n t = normalizerGeodesic n (c + t))) := by
  obtain ⟨n, hn, hnorm⟩ := L.exists_normalizer
  let E : ℍ ≃ₜ ℍ := (hGLIsometry n).toHomeomorph
  let G : GL (Fin 2) ℝ := n * g * n⁻¹
  let T := HalfPlaneLine.vertical 0
  let W := E '' V
  let C := connectedComponentIn V z.val
  let z' : W := ⟨E z.val, mem_image_of_mem E z.property⟩
  have hconj (S : Set ℍ) : (G • ·) '' (E '' S) = E '' ((g • ·) '' S) := by
    rw [image_image, image_image]
    congr 1
    funext x
    change (n * g * n⁻¹) • (n • x) = n • (g • x)
    simp only [mul_smul, inv_smul_smul]
  have hGneg : G.val.det < 0 := by
    change Matrix.det (n.val * g.val * n⁻¹.val) < 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn hneg) (gl_pos_inverse n hn)
  have hEL : E '' L.carrier = T.carrier := by
    have he : L.carrier = E ⁻¹' T.carrier := hnorm
    rw [he]
    exact E.image_preimage _
  have hLg : (g • ·) '' L.carrier = L.carrier := by
    rw [← L.realGLMap_carrier g, hline]
  have hTG : T.realGLMap G = T := by
    apply HalfPlaneLine.carrier_injective
    rw [T.realGLMap_carrier G, ← hEL, hconj, hLg]
  have hWg : (G • ·) '' W = W := by
    change (G • ·) '' (E '' V) = E '' V
    rw [hconj, hVg]
  have hEC : E '' C = connectedComponentIn W z'.val := E.image_connectedComponentIn z.property
  have haxisW : T.carrier ⊆ frontier W := by
    rw [← hEL, ← E.image_frontier]
    exact image_mono haxis
  have hclW : T.carrier ⊆ closure (connectedComponentIn W z'.val) := by
    rw [← hEL, ← hEC, ← E.image_closure]
    exact image_mono hCcl
  have hEO : IsOpen (E '' O) := E.isOpenMap _ hOo
  have haT : (E a).re = 0 := by
    have h : E a ∈ T.carrier := hEL ▸ mem_image_of_mem E ha
    exact h
  have hfrontW : (E '' O) ∩ frontier W = (E '' O) ∩ T.carrier := by
    change (E '' O) ∩ frontier (E '' V) = _
    rw [← E.image_frontier, ← image_inter E.injective, hfront, image_inter E.injective, hEL]
  have hpres : ((G • ·) '' connectedComponentIn W z'.val = connectedComponentIn W z'.val) ↔
      ((g • ·) '' C = C) := by
    rw [← hEC, hconj]
    constructor
    · intro h
      exact E.injective.image_injective h
    · exact congrArg (Set.image E)
  refine ⟨n, hn, (range_normalizerGeodesic n).trans hnorm.symm, ?_⟩
  obtain h | h := negative_vertical_axis_component_orientation_cases G hGneg hTG W
    (E.isOpenMap _ hVo) hWg z' haxisW hclW (E '' O) hEO (E a) haT
      (mem_image_of_mem E haO) hfrontW
  · left
    obtain ⟨hC, c, hc⟩ := h
    refine ⟨hpres.mp hC, c, ?_⟩
    intro t
    have he := congrArg (fun x : ℍ => n⁻¹ • x) (hc t)
    change g • (n⁻¹ • imaginaryAxisParam t) = n⁻¹ • imaginaryAxisParam (c - t)
    simpa only [G, mul_smul, inv_smul_smul] using he
  · right
    obtain ⟨hC, c, hc⟩ := h
    refine ⟨fun h => hC (hpres.mpr h), c, ?_⟩
    intro t
    have he := congrArg (fun x : ℍ => n⁻¹ • x) (hc t)
    change g • (n⁻¹ • imaginaryAxisParam t) = n⁻¹ • imaginaryAxisParam (c + t)
    simpa only [G, mul_smul, inv_smul_smul] using he
end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

theorem HyperbolicSurfaceModel.original_pants_axis_component_orientation
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) {P : Set X} (hP : IsHyperbolicPairOfPants M P)
    (z : M.halfPlaneCover ⁻¹' P) (J : X ≃ₜ X) (hJP : J '' P = P)
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0)
    (hcover : ∀ u, M.halfPlaneCover (g • u) = J (M.halfPlaneCover u))
    (L : HalfPlaneLine) (hline : L.realGLMap g = L)
    (hLfront : M.halfPlaneCover '' L.carrier ⊆ frontier P)
    (hCcl : L.carrier ⊆ closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val)) :
    ∃ n : GL (Fin 2) ℝ, 0 < n.val.det ∧ range (normalizerGeodesic n) = L.carrier ∧
      ((((g • ·) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val =
          connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) ∧
        ∃ c : ℝ, ∀ t, g • normalizerGeodesic n t = normalizerGeodesic n (c - t)) ∨
       (((g • ·) '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val ≠
          connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) ∧
        ∃ c : ℝ, ∀ t, g • normalizerGeodesic n t = normalizerGeodesic n (c + t))) := by
  let V := M.halfPlaneCover ⁻¹' P
  have hVo : IsOpen V := hP.1.preimage M.halfPlaneCover_covering.continuous
  have hVF : M.halfPlaneCover ⁻¹' frontier P = frontier V :=
    M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P
  have hLF : L.carrier ⊆ frontier V := by
    intro u hu
    exact hVF ▸ (show u ∈ M.halfPlaneCover ⁻¹' frontier P from hLfront ⟨u, hu, rfl⟩)
  obtain ⟨a, _b, ha, _hb, _hne⟩ := L.exists_two_points
  obtain ⟨H, O, hOo, haO, hHO, hOfront⟩ :=
    hP.halfPlane_frontier_isolated_line M P a (hLfront ⟨a, ha, rfl⟩)
  have hLH : L = H := halfPlaneLine_eq_of_open_segment H L O hOo ⟨a, ha, haO⟩ (by
    rintro u ⟨huL, huO⟩
    exact hOfront ▸ (show u ∈ O ∩ M.halfPlaneCover ⁻¹' frontier P from
      ⟨huO, hLfront ⟨u, huL, rfl⟩⟩))
  have hlocal : O ∩ frontier V = O ∩ L.carrier := by
    rw [← hVF, hOfront, hLH, inter_eq_right.mpr hHO]
  let G : ℍ ≃ₜ ℍ := (hGLIsometry g).toHomeomorph
  have hpre : (g • ·) ⁻¹' V = V := by
    ext u
    change M.halfPlaneCover (g • u) ∈ P ↔ M.halfPlaneCover u ∈ P
    rw [hcover]
    have h : J (M.halfPlaneCover u) ∈ J '' P ↔ M.halfPlaneCover u ∈ P :=
      J.injective.mem_set_image
    rwa [hJP] at h
  have himage : (g • ·) '' V = V := by
    have h := G.image_preimage V
    change (g • ·) '' ((g • ·) ⁻¹' V) = V at h
    rwa [hpre] at h
  exact negative_axis_component_orientation_cases g hneg L hline V hVo himage z
    hLF hCcl O hOo a ha haO hlocal

end LowDimensionalTopology.Geometry.Surfaces
