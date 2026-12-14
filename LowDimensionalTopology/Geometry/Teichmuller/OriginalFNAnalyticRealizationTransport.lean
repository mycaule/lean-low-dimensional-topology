/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicAnalyticTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDecompositionTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphCurveGerms

/-! Transport a complete original FN realization through a genuine whole
analytic target change. All component labels, intrinsic cuff copies and
actual seam clocks are retained. Minimality ranges over every actual
rectifiable target competitor, with both regular inward endpoint germs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

private theorem analytic_shortest_orthogonal_seam_image
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (e : X ≃ₜ Y) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ u, N.halfPlaneCover (A • u) = e (M.halfPlaneCover u))
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    (C L K : Set X) (q : HyperbolicSurfaceC1CurvePiece M)
    (hgeo : IsOriginalGeodesicArc M q.curve)
    (hclosed : range q.curve ⊆ closure C)
    (hinterior : ∀ t ∈ Ioo (0 : I) 1, q.curve t ∈ C)
    (hstart : q.curve 0 ∈ L) (hend : q.curve 1 ∈ K)
    (hstartorth : HasRegularOrthogonalInwardGerms R (range q.curve ∩ C) L (q.curve 0))
    (hendorth : HasRegularOrthogonalInwardGerms R (range q.curve ∩ C) K (q.curve 1))
    (hmin : ∀ p : RiemannSurfaceRectifiableCurvePiece R,
      range p.curve ⊆ closure C → p.curve 0 ∈ L → p.curve 1 ∈ K →
        ENNReal.ofReal q.length ≤ M.rectifiableCurveLength p) :
    ∃ r : HyperbolicSurfaceC1CurvePiece N,
      (∀ t : I, r.curve t = e (q.curve t)) ∧
      IsOriginalGeodesicArc N r.curve ∧
      range r.curve ⊆ closure (e '' C) ∧
      (∀ t ∈ Ioo (0 : I) 1, r.curve t ∈ e '' C) ∧
      r.curve 0 ∈ e '' L ∧ r.curve 1 ∈ e '' K ∧
      HasRegularOrthogonalInwardGerms S (range r.curve ∩ e '' C) (e '' L) (r.curve 0) ∧
      HasRegularOrthogonalInwardGerms S (range r.curve ∩ e '' C) (e '' K) (r.curve 1) ∧
      ∀ p : RiemannSurfaceRectifiableCurvePiece S,
        range p.curve ⊆ closure (e '' C) → p.curve 0 ∈ e '' L → p.curve 1 ∈ e '' K →
          ENNReal.ofReal r.length ≤ N.rectifiableCurveLength p := by
  obtain ⟨r, hr, _hlen, hrmin⟩ :=
    M.exists_c1_shortest_image_of_covering_isometry N e (hSLIsometry A) hcover C L K q hmin
  have hcurve : (r.curve : I → Y) = e ∘ q.curve := funext hr
  have hrange : range r.curve = e '' range q.curve := by rw [hcurve, range_comp]
  have hinner : e '' (range q.curve ∩ C) = range r.curve ∩ e '' C := by
    rw [Set.image_inter e.injective, hrange]
  refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrmin⟩
  · rw [hcurve]
    exact hgeo.map_covering_isometry e (hSLIsometry A) hcover
  · rw [hrange, ← e.image_closure]
    exact image_mono hclosed
  · intro t ht
    rw [hr]
    exact mem_image_of_mem e (hinterior t ht)
  · rw [hr]
    exact mem_image_of_mem e hstart
  · rw [hr]
    exact mem_image_of_mem e hend
  · have h := hstartorth.map_analyticHomeomorph e he
    rwa [hinner, ← hr 0] at h
  · have h := hendorth.map_analyticHomeomorph e he
    rwa [hinner, ← hr 1] at h

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- Complete actual construction data for an analytic target change.
Every map here is subsequently used with its same original covering and
projection square; no separate seam or intrinsic copy certificate is needed. -/
structure OriginalFNAnalyticConstruction
    (D : OriginalFNRealization M inc) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (e : X ≃ₜ Y) where
  realization : OriginalFNRealization N inc
  matrix : Matrix.SpecialLinearGroup (Fin 2) ℝ
  cover : ∀ u, N.halfPlaneCover (matrix • u) = e (M.halfPlaneCover u)
  cuff_curve : ∀ j t, (realization.cuff j).curve t = e ((D.cuff j).curve t)
  cuff_length : ∀ j, (realization.cuff j).length = (D.cuff j).length
  component_image : ∀ a, (realization.component a).val = e '' (D.component a).val
  intrinsic : ∀ a, (D.pants a).Extension ≃ₜ (realization.pants a).Extension
  intrinsic_matrix : ∀ _a : Fin (2 * g - 2), Matrix.SpecialLinearGroup (Fin 2) ℝ
  intrinsic_cover : ∀ a u, (realization.pants a).model.halfPlaneCover (intrinsic_matrix a • u) =
    intrinsic a ((D.pants a).model.halfPlaneCover u)
  intrinsic_analytic : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
    (realization.pants a).riemannSurface.toRiemannAtlas (intrinsic a)
  intrinsic_kernel : ∀ a, intrinsic a '' (D.pants a).kernel = (realization.pants a).kernel
  intrinsic_closure : ∀ a, intrinsic a '' closure (D.pants a).kernel = closure (realization.pants a).kernel
  intrinsic_projection : ∀ a x,
    (realization.pants a).projection (intrinsic a x) = e ((D.pants a).projection x)
  intrinsic_cuff : ∀ a i t, ((realization.pants a).cuff i).curve t =
    intrinsic a (((D.pants a).cuff i).curve t)
  seam_curve : ∀ s t, (realization.seam s).curve t =
    intrinsic (inc.copy s).1 ((D.seam s).curve t)

set_option backward.isDefEq.respectTransparency false in
/-- Every complete original FN realization has a complete actual image
through a whole analytic target homeomorphism in the target's specified
hyperbolic model. All lifts, components and seam records are produced. -/
theorem OriginalFNRealization.exists_analytic_construction
    (D : OriginalFNRealization M inc) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e) :
    Nonempty (OriginalFNAnalyticConstruction D N e) := by
  classical
  obtain ⟨A, hA⟩ := M.exists_analyticHomeomorph_realSL N e he
  have hb (j : Fin (3 * g - 3)) :=
    (D.cuff j).exists_simple_image_of_covering_isometry (D.simple j) e (hSLIsometry A) hA
  choose b hbs hbp hbt hbl using hb
  let L := range (fun j => range (D.cuff j).curve)
  have hL : range (fun j => range (b j).curve) = (fun V : Set X => e '' V) '' L := by
    calc
      range (fun j => range (b j).curve) = range (fun j => e '' range (D.cuff j).curve) :=
        congrArg range (funext hbt)
      _ = (fun V : Set X => e '' V) '' L :=
        range_comp (fun V : Set X => e '' V) (fun j => range (D.cuff j).curve)
  let ci := D.component.trans (geodesicComplementComponents.imageEquiv e L)
  let component : Fin (2 * g - 2) ≃
      {C : Set Y // C ∈ geodesicComplementComponents (range (fun j => range (b j).curve))} :=
    ci.trans
      { toFun := fun C => ⟨C.val, by rw [hL]; exact C.property⟩
        invFun := fun C => ⟨C.val, by rw [← hL]; exact C.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hT (a : Fin (2 * g - 2)) :
      ∃ (T : OriginalFNIntrinsicPants N (component a).val
        (fun i => b (inc.copy.symm (a, i)).1))
        (F : (D.pants a).Extension ≃ₜ T.Extension) (B : Matrix.SpecialLinearGroup (Fin 2) ℝ),
        (∀ u, T.model.halfPlaneCover (B • u) = F ((D.pants a).model.halfPlaneCover u)) ∧
        RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
          T.riemannSurface.toRiemannAtlas F ∧
        F '' (D.pants a).kernel = T.kernel ∧ F '' closure (D.pants a).kernel = closure T.kernel ∧
        (∀ x, T.projection (F x) = e ((D.pants a).projection x)) ∧
        ∀ i t, (T.cuff i).curve t = F (((D.pants a).cuff i).curve t) := by
    exact (D.pants a).exists_actual_analytic_target_transport e he _ (fun i => hbt _)
  choose T F B hcover hFa hK hcl hproj hcuff using hT
  have hFi (a : Fin (2 * g - 2)) (i : Fin 3) :
      F a '' range ((D.pants a).cuff i).curve = range ((T a).cuff i).curve := by
    rw [show (((T a).cuff i).curve : ℝ → (T a).Extension) =
      (F a) ∘ ((D.pants a).cuff i).curve from funext (hcuff a i), range_comp]
  have hq (s : Fin (3 * g - 3) × Fin 2) :
      ∃ q : HyperbolicSurfaceC1CurvePiece (T (inc.copy s).1).model,
        (∀ t, q.curve t = F (inc.copy s).1 ((D.seam s).curve t)) ∧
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
    obtain ⟨q, hp, hgeo, hclosed, hint, hstart, hend, hso, heo, hmin⟩ :=
      analytic_shortest_orthogonal_seam_image (D.pants a).model (T a).model (F a) (B a)
        (hcover a) (hFa a) (D.pants a).kernel
        (range ((D.pants a).cuff (inc.copy s).2).curve)
        (range ((D.pants a).cuff (inc.other s)).curve) (D.seam s)
        (D.seam_geodesic s) (D.seam_closed s) (D.seam_interior s)
        (D.seam_start s) (D.seam_end s) (D.seam_start_orthogonal s)
        (D.seam_end_orthogonal s) (D.seam_minimal s)
    refine ⟨q, hp, hgeo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hK a] using hclosed
    · simpa only [hK a] using hint
    · simpa only [hFi a (inc.copy s).2] using hstart
    · simpa only [hFi a (inc.other s)] using hend
    · simpa only [hK a, hFi a (inc.copy s).2] using hso
    · simpa only [hK a, hFi a (inc.other s)] using heo
    · simpa only [hK a, hFi a (inc.copy s).2, hFi a (inc.other s)] using hmin
  choose q hqp hqgeo hqclosed hqint hqstart hqend hqso hqeo hqmin using hq
  have hdec : IsGeodesicDecomposingSystem N (range (fun j => range (b j).curve)) := by
    rw [hL]
    exact D.decomposing.map_covering_isometry e (hSLIsometry A) hA
  have hdist : Function.Injective (fun j => range (b j).curve) := by
    intro i j hij
    apply D.distinct
    apply e.injective.image_injective
    exact (hbt i).symm.trans (hij.trans (hbt j))
  let E : OriginalFNRealization N inc :=
    { cuff := b
      simple := hbs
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
    matrix := A
    cover := hA
    cuff_curve := hbp
    cuff_length := hbl
    component_image := fun _ => rfl
    intrinsic := F
    intrinsic_matrix := B
    intrinsic_cover := hcover
    intrinsic_analytic := hFa
    intrinsic_kernel := hK
    intrinsic_closure := hcl
    intrinsic_projection := hproj
    intrinsic_cuff := hcuff
    seam_curve := hqp }⟩

end LowDimensionalTopology.Geometry.Teichmuller
