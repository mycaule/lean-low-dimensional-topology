/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamTransport
/-! Construct the entire original mirror FN realization from actual
intrinsic mirror maps and actual cuff-permutation isometries. The two maps
remain distinct: only the mirror map preserves the original projection;
their composition transports the actual selected seam while retaining the
original arbitrary other-cuff choice and every ALL-rectifiable minimum and
regular inward endpoint germ. Construction data keep these same maps for
subsequent marking and half-period comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

private theorem simple_family_of_same_carrier_covering_isometry
    {X : Type} [TopologicalSpace X] {R S : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u)
    {L : Set (Set X)} (hL : IsSimpleGeodesicFamily M L) : IsSimpleGeodesicFamily N L := by
  refine ⟨?_, hL.2⟩
  intro C hC
  obtain ⟨q, hq, htrace⟩ := hL.1 C hC
  obtain ⟨r, hr, _hp, hrt, _hlen⟩ :=
    q.exists_simple_image_of_covering_isometry hq (Homeomorph.refl X) ι hcover
  have hrt' : range r.curve = range q.curve := by simpa using hrt
  exact ⟨r, hr, hrt'.trans htrace⟩

private theorem decomposing_of_same_carrier_covering_isometry
    {X : Type} [TopologicalSpace X] {R S : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (ι : ℍ ≃ᵢ ℍ) (hcover : ∀ u, N.halfPlaneCover (ι u) = M.halfPlaneCover u)
    {L : Set (Set X)} (hL : IsGeodesicDecomposingSystem M L) :
    IsGeodesicDecomposingSystem N L := by
  have hc (u : ℍ) : M.halfPlaneCover (ι.symm u) = N.halfPlaneCover u := by
    simpa only [ι.apply_symm_apply] using (hcover (ι.symm u)).symm
  refine ⟨simple_family_of_same_carrier_covering_isometry M N ι hcover hL.1, ?_⟩
  intro K hK hLK
  exact hL.2 (simple_family_of_same_carrier_covering_isometry N M ι.symm hc hK) hLK

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}

structure OriginalFNMirrorConstruction
    (D : OriginalFNRealization M inc)
    (N : HyperbolicSurfaceModel
      (GeneralQC.originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (target : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (perm : Fin (2 * g - 2) → Equiv.Perm (Fin 3)) where
  realization : OriginalFNRealization N inc
  cuff_eq : realization.cuff = target
  component_eq : ∀ a, (realization.component a).val = (D.component a).val
  intrinsic : ∀ a, (D.pants a).Extension ≃ₜ (realization.pants a).Extension
  intrinsic_isometry : ∀ _a : Fin (2 * g - 2), ℍ ≃ᵢ ℍ
  intrinsic_cover : ∀ a u, (realization.pants a).model.halfPlaneCover (intrinsic_isometry a u) =
    intrinsic a ((D.pants a).model.halfPlaneCover u)
  intrinsic_anti : ∀ a, RiemannAntianalyticMap (D.pants a).riemannSurface.toRiemannAtlas
    (realization.pants a).riemannSurface.toRiemannAtlas (intrinsic a)
  intrinsic_kernel : ∀ a, intrinsic a '' (D.pants a).kernel = (realization.pants a).kernel
  intrinsic_projection : ∀ a x,
    (realization.pants a).projection (intrinsic a x) = (D.pants a).projection x
  intrinsic_cuff : ∀ a i t, ((realization.pants a).cuff i).curve t =
    intrinsic a (((D.pants a).cuff (perm a i)).curve t)
  relabel : ∀ a, (D.pants a).Extension ≃ₜ (D.pants a).Extension
  relabel_matrix : ∀ _a : Fin (2 * g - 2), Matrix.SpecialLinearGroup (Fin 2) ℝ
  relabel_cover : ∀ a u, (D.pants a).model.halfPlaneCover (relabel_matrix a • u) =
    relabel a ((D.pants a).model.halfPlaneCover u)
  relabel_analytic : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
    (D.pants a).riemannSurface.toRiemannAtlas (relabel a)
  relabel_kernel : ∀ a, relabel a '' (D.pants a).kernel = (D.pants a).kernel
  relabel_cuff : ∀ a i, relabel a '' range ((D.pants a).cuff i).curve =
    range ((D.pants a).cuff (perm a i)).curve
  seam_curve : ∀ s t, (realization.seam s).curve t =
    intrinsic (inc.copy s).1 (relabel (inc.copy s).1 ((D.seam s).curve t))

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNRealization.exists_mirror_construction
    (D : OriginalFNRealization M inc)
    (N : HyperbolicSurfaceModel
      (GeneralQC.originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    (target : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hsimple : ∀ j, Function.Injective ((target j).periodic.lift : AddCircle (1 : ℝ) → X))
    (htrace : ∀ j, range (target j).curve = range (D.cuff j).curve)
    (perm : Fin (2 * g - 2) → Equiv.Perm (Fin 3))
    (hlabel : ∀ a i, (inc.copy.symm (a, perm a i)).1 = (inc.copy.symm (a, i)).1) :
    Nonempty (OriginalFNMirrorConstruction D N target perm) := by
  classical
  have hL : range (fun j => range (target j).curve) = range (fun j => range (D.cuff j).curve) :=
    congrArg range (funext htrace)
  let component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (target j).curve))} :=
    D.component.trans
      { toFun := fun C => ⟨C.val, by rw [hL]; exact C.property⟩
        invFun := fun C => ⟨C.val, by rw [← hL]; exact C.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hT (a : Fin (2 * g - 2)) :
      ∃ (T : OriginalFNIntrinsicPants N (component a).val
        (fun i => target (inc.copy.symm (a, i)).1))
        (F : (D.pants a).Extension ≃ₜ T.Extension) (ι : ℍ ≃ᵢ ℍ),
        (∀ u, T.model.halfPlaneCover (ι u) = F ((D.pants a).model.halfPlaneCover u)) ∧
        RiemannAntianalyticMap (D.pants a).riemannSurface.toRiemannAtlas
          T.riemannSurface.toRiemannAtlas F ∧
        F '' (D.pants a).kernel = T.kernel ∧
        F '' closure (D.pants a).kernel = closure T.kernel ∧
        (∀ x, T.projection (F x) = (D.pants a).projection x) ∧
        ∀ i t, (T.cuff i).curve t = F (((D.pants a).cuff (perm a i)).curve t) := by
    apply GeneralQC.OriginalFNIntrinsicPants.exists_actual_mirror_transport R N (D.pants a) _ (perm a)
    intro i
    exact (htrace _).trans (congrArg (fun j => range (D.cuff j).curve) (hlabel a i).symm)
  choose T F ι hcover hanti hK hcl hproj hcuff using hT
  have hH (a : Fin (2 * g - 2)) := (D.pants a).exists_cuff_permutation_isometry
    (fun i => D.simple (inc.copy.symm (a, i)).1) (perm a)
    (fun i => congrArg (fun j => range (D.cuff j).curve) (hlabel a i))
  choose H A hHana hHK hHcl hHcuff hHcover hHdist using hH
  let G (a : Fin (2 * g - 2)) : (D.pants a).Extension ≃ₜ (T a).Extension := (H a).trans (F a)
  let κ (a : Fin (2 * g - 2)) : ℍ ≃ᵢ ℍ := (hSLIsometry (A a)).trans (ι a)
  have hGc (a : Fin (2 * g - 2)) (u : ℍ) :
      (T a).model.halfPlaneCover (κ a u) = G a ((D.pants a).model.halfPlaneCover u) :=
    (hcover a (A a • u)).trans (congrArg (F a) (hHcover a u))
  have hGa (a : Fin (2 * g - 2)) :
      RiemannAntianalyticMap (D.pants a).riemannSurface.toRiemannAtlas
        (T a).riemannSurface.toRiemannAtlas (G a) := (hanti a).comp_analytic (hHana a)
  have hGK (a : Fin (2 * g - 2)) : G a '' (D.pants a).kernel = (T a).kernel := by
    calc
      G a '' (D.pants a).kernel = F a '' (H a '' (D.pants a).kernel) :=
        (image_image (F a) (H a) (D.pants a).kernel).symm
      _ = F a '' (D.pants a).kernel := congrArg (fun C => F a '' C) (hHK a)
      _ = (T a).kernel := hK a
  have hGi (a : Fin (2 * g - 2)) (i : Fin 3) :
      G a '' range ((D.pants a).cuff i).curve = range ((T a).cuff i).curve := by
    calc
      G a '' range ((D.pants a).cuff i).curve =
          F a '' (H a '' range ((D.pants a).cuff i).curve) :=
        (image_image (F a) (H a) _).symm
      _ = F a '' range ((D.pants a).cuff (perm a i)).curve :=
        congrArg (fun C => F a '' C) (hHcuff a i)
      _ = range ((T a).cuff i).curve := by
        rw [show (((T a).cuff i).curve : ℝ → (T a).Extension) =
          (F a) ∘ ((D.pants a).cuff (perm a i)).curve from funext (hcuff a i), range_comp]
  have hq (s : Fin (3 * g - 3) × Fin 2) :
      ∃ q : HyperbolicSurfaceC1CurvePiece (T (inc.copy s).1).model,
        (∀ t, q.curve t = G (inc.copy s).1 ((D.seam s).curve t)) ∧
        IsOriginalGeodesicArc (T (inc.copy s).1).model q.curve ∧
        range q.curve ⊆ closure (T (inc.copy s).1).kernel ∧
        (∀ t ∈ Ioo (0 : I) 1, q.curve t ∈ (T (inc.copy s).1).kernel) ∧
        q.curve 0 ∈ range ((T (inc.copy s).1).cuff (inc.copy s).2).curve ∧
        q.curve 1 ∈ range ((T (inc.copy s).1).cuff (inc.other s)).curve ∧
        HasRegularOrthogonalInwardGerms (T (inc.copy s).1).riemannSurface
          (range q.curve ∩ (T (inc.copy s).1).kernel)
          (range ((T (inc.copy s).1).cuff (inc.copy s).2).curve) (q.curve 0) ∧
        HasRegularOrthogonalInwardGerms (T (inc.copy s).1).riemannSurface
          (range q.curve ∩ (T (inc.copy s).1).kernel)
          (range ((T (inc.copy s).1).cuff (inc.other s)).curve) (q.curve 1) ∧
        ∀ p : RiemannSurfaceRectifiableCurvePiece (T (inc.copy s).1).riemannSurface,
          range p.curve ⊆ closure (T (inc.copy s).1).kernel →
          p.curve 0 ∈ range ((T (inc.copy s).1).cuff (inc.copy s).2).curve →
          p.curve 1 ∈ range ((T (inc.copy s).1).cuff (inc.other s)).curve →
          ENNReal.ofReal q.length ≤ (T (inc.copy s).1).model.rectifiableCurveLength p := by
    let a := (inc.copy s).1
    obtain ⟨q, hp, _hlen, hgeo, hclosed, hint, hstart, hend, hso, heo, hmin⟩ :=
      (D.pants a).model.exists_antianalytic_shortest_orthogonal_seam_image
        (T a).model (G a) (κ a) (hGc a) (hGa a) (D.pants a).kernel
        (range ((D.pants a).cuff (inc.copy s).2).curve)
        (range ((D.pants a).cuff (inc.other s)).curve) (D.seam s)
        (D.seam_geodesic s) (D.seam_closed s) (D.seam_interior s)
        (D.seam_start s) (D.seam_end s) (D.seam_start_orthogonal s)
        (D.seam_end_orthogonal s) (D.seam_minimal s)
    refine ⟨q, hp, hgeo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using hclosed
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using hint
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using hstart
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using hend
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using hso
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using heo
    · simpa only [hGK a, hGi a (inc.copy s).2, hGi a (inc.other s)] using hmin
  choose q hqp hqgeo hqclosed hqint hqstart hqend hqso hqeo hqmin using hq
  obtain ⟨ι₀, hι₀⟩ := GeneralQC.originalMirror_exists_covering_isometry R M N
  have hdec : IsGeodesicDecomposingSystem N (range (fun j => range (target j).curve)) := by
    rw [hL]
    exact decomposing_of_same_carrier_covering_isometry M N ι₀ hι₀ D.decomposing
  have hdist : Function.Injective (fun j => range (target j).curve) := by
    intro i j hij
    apply D.distinct
    change range (D.cuff i).curve = range (D.cuff j).curve
    exact (htrace i).symm.trans (hij.trans (htrace j))
  let E : OriginalFNRealization N inc :=
    { cuff := target
      simple := hsimple
      distinct := hdist
      decomposing := hdec
      component := component
      pants := T
      seam := q
      seam_geodesic := hqgeo
      seam_closed := hqclosed
      seam_interior := hqint
      seam_start := hqstart
      seam_end := hqend
      seam_start_orthogonal := hqso
      seam_end_orthogonal := hqeo
      seam_minimal := hqmin }
  exact ⟨{
    realization := E
    cuff_eq := rfl
    component_eq := fun _ => rfl
    intrinsic := F
    intrinsic_isometry := ι
    intrinsic_cover := hcover
    intrinsic_anti := hanti
    intrinsic_kernel := hK
    intrinsic_projection := hproj
    intrinsic_cuff := hcuff
    relabel := H
    relabel_matrix := A
    relabel_cover := hHcover
    relabel_analytic := hHana
    relabel_kernel := hHK
    relabel_cuff := hHcuff
    seam_curve := hqp }⟩

end LowDimensionalTopology.Geometry.Teichmuller
