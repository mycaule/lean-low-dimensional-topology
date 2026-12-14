/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorCuffs
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNativeReflectionRepresentative
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPhaseFreeHomotopy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorSeamHalfPeriod
/-! Construct the original marking-compatible transport for the actual
mirror realization. The same reference reflection, old marked closure map
and target mirror map compose on the entire intrinsic closure, including
all boundary points. The actual phase law determines the correct full cuff
free-class direction. The seam relabeling isometry never enters the
ambient projection square. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius GeneralQC

theorem originalFreeHomotopy_reverse
    {X : Type} [TopologicalSpace X] {a b : LiZhongQC.Loop X}
    (h : LiZhongQC.FreelyHomotopic a b) :
    LiZhongQC.FreelyHomotopic ⟨a.1, a.2.symm⟩ ⟨b.1, b.2.symm⟩ := by
  obtain ⟨H, h0, h1, hc⟩ := h
  refine ⟨⟨fun x => H (x.1, unitInterval.symm x.2),
    H.continuous.comp (continuous_fst.prodMk
      (unitInterval.continuous_symm.comp continuous_snd))⟩,
      (fun t => h0 (unitInterval.symm t)), (fun t => h1 (unitInterval.symm t)), ?_⟩
  intro s
  change H (s, unitInterval.symm 0) = H (s, unitInterval.symm 1)
  rw [unitInterval.symm_zero, unitInterval.symm_one]
  exact (hc s).symm

theorem homeomorph_restricted_set_image
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (C : Set X) (D : Set Y) (hC : e '' C = D)
    (A : Set X) (B : Set Y) (hA : e '' A = B) :
    ((e.image C).trans (Homeomorph.setCongr hC)) '' {x : C | x.val ∈ A} =
      {y : D | y.val ∈ B} := by
  let f := (e.image C).trans (Homeomorph.setCongr hC)
  change f '' {x : C | x.val ∈ A} = {y : D | y.val ∈ B}
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change e x.val ∈ B
    rw [← hA]
    exact mem_image_of_mem e hx
  · intro hy
    let x := f.symm y
    refine ⟨x, ?_, f.apply_symm_apply y⟩
    have hxy : e x.val = y.val := congrArg Subtype.val (f.apply_symm_apply y)
    rw [← hA] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    change x.val ∈ A
    exact (e.injective (hxy.trans hzy.symm)).symm ▸ hz

set_option backward.isDefEq.respectTransparency false in
def OriginalFNMirrorConstruction.markedTransport
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (m : MarkedRiemannSurface.{0,0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (D : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D)
    (J : X ≃ₜ X)
    (hJcuffs : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve)
    (hJpants : ∀ a, J '' (D₀.component a).val = (D₀.component a).val)
    (sideAction : Equiv.Perm (Fin (3 * g - 3) × Fin 2))
    (perm : Fin (2 * g - 2) → Equiv.Perm (Fin 3))
    (reflected : ∀ a, (D₀.pants a).Extension ≃ₜ (D₀.pants a).Extension)
    (hrefproj : ∀ a x, (D₀.pants a).projection (reflected a x) = J ((D₀.pants a).projection x))
    (hrefcl : ∀ a, reflected a '' closure (D₀.pants a).kernel = closure (D₀.pants a).kernel)
    (hrefcuff : ∀ a i, reflected a '' range ((D₀.pants a).cuff i).curve =
      range ((D₀.pants a).cuff (perm a i)).curve)
    (hphase : ∀ j (c₀ c₁ : range (D₀.cuff j).curve),
      originalCuffTwistPhase (D₀.cuff j) (D₀.simple j)
        (originalCuffReflectionFoot (D₀.cuff j) J (hJcuffs j) c₀)
        (originalCuffReflectionFoot (D₀.cuff j) J (hJcuffs j) c₁) =
      if sideAction (j, 0) = (j, 0)
      then (originalCuffTwistPhase (D₀.cuff j) (D₀.simple j) c₀ c₁)⁻¹
      else originalCuffTwistPhase (D₀.cuff j) (D₀.simple j) c₀ c₁)
    (F : SmoothSurfaceEquiv R.toRiemannSurface
      (originalMirrorNative m.surface.toSourceClosedRS).toRiemannSurface)
    (hF : PreservesComplexOrientation R.toRiemannAtlas
      (originalMirrorNative m.surface.toSourceClosedRS).toRiemannAtlas F.toHomeomorph)
    (hmark : ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
      (m.markingMap.comp (ContinuousMap.ofClass J)))
    {P : HyperbolicSurfaceModel (originalNativeReflectedMarked R m F hF).surface.toRiemannSurface}
    {target : Fin (3 * g - 3) → OriginalClosedGeodesic P}
    (C : OriginalFNMirrorConstruction D P target perm)
    (hclock : ∀ j s, (target j).curve s =
      if sideAction (j, 0) = (j, 0) then (D.cuff j).curve (-s) else (D.cuff j).curve s) :
    OriginalFNMarkedTransport D₀ (originalNativeReflectedMarked R m F hF) C.realization := by
  let E := C.realization
  let Rcl (a : Fin (2 * g - 2)) : closure (D₀.pants a).kernel ≃ₜ closure (D₀.pants a).kernel :=
    ((reflected a).image _).trans (Homeomorph.setCongr (hrefcl a))
  have hcl (a : Fin (2 * g - 2)) :
      C.intrinsic a '' closure (D.pants a).kernel = closure (E.pants a).kernel :=
    ((C.intrinsic a).image_closure _).trans (congrArg closure (C.intrinsic_kernel a))
  let Mcl (a : Fin (2 * g - 2)) : closure (D.pants a).kernel ≃ₜ closure (E.pants a).kernel :=
    ((C.intrinsic a).image _).trans (Homeomorph.setCongr (hcl a))
  let clMap (a : Fin (2 * g - 2)) := (Rcl a).trans ((t.closureMap a).trans (Mcl a))
  refine
    { map := J.trans t.map
      marking_homotopy := ?_
      cuff_orientation := ?_
      component_image := ?_
      closureMap := clMap
      closure_projection := ?_
      closure_cuff := ?_ }
  · exact (t.marking_homotopy.comp (ContinuousMap.Homotopic.refl
      (ContinuousMap.ofClass J))).trans hmark.symm
  · intro j
    have hc (s : ℝ) : (E.cuff j).curve s =
        if sideAction (j, 0) = (j, 0) then (D.cuff j).curve (-s) else (D.cuff j).curve s := by
      rw [C.cuff_eq]
      exact hclock j s
    have hnew := LiZhongQC.s30b_fh_of_homotopic hmark (D₀.cuff j).toLoop
    by_cases hj : sideAction (j, 0) = (j, 0)
    · have hJ := (D₀.cuff j).mappedLoop_free_of_phase_inverting (D₀.simple j) J (hJcuffs j)
        (by intro c₀ c₁; simpa only [hj, ite_true] using hphase j c₀ c₁)
      have hmap := LiZhongQC.s30b_fh_map m.markingMap.continuous hJ
      have hrev := originalFreeHomotopy_reverse (t.cuff_orientation j)
      have hraw : LiZhongQC.FreelyHomotopic ⟨(D.cuff j).toLoop.1, (D.cuff j).toLoop.2.symm⟩
          (E.cuff j).toLoop := by
        apply LiZhongQC.s30b_fh_of_eq
        intro u
        change (D.cuff j).curve (1 - u) = (E.cuff j).curve (u : ℝ)
        rw [hc]
        simp only [hj, ite_true]
        convert (D.cuff j).periodic (-(u : ℝ)) using 1; congr 1; ring
      exact LiZhongQC.s30b_fh_trans hnew (LiZhongQC.s30b_fh_trans hmap
        (LiZhongQC.s30b_fh_trans (by simpa only [Path.map_symm] using hrev) hraw))
    · have hJ := (D₀.cuff j).mappedLoop_free_of_phase_preserving (D₀.simple j) J (hJcuffs j)
        (by intro c₀ c₁; simpa only [hj, ite_false] using hphase j c₀ c₁)
      have hmap := LiZhongQC.s30b_fh_map m.markingMap.continuous hJ
      have hraw : LiZhongQC.FreelyHomotopic (D.cuff j).toLoop (E.cuff j).toLoop := by
        apply LiZhongQC.s30b_fh_of_eq
        intro u
        change (D.cuff j).curve (u : ℝ) = (E.cuff j).curve (u : ℝ)
        simpa only [hj, ite_false] using (hc u).symm
      exact LiZhongQC.s30b_fh_trans hnew
        (LiZhongQC.s30b_fh_trans hmap (LiZhongQC.s30b_fh_trans (t.cuff_orientation j) hraw))
  · intro a
    calc
      (J.trans t.map) '' (D₀.component a).val = t.map '' (J '' (D₀.component a).val) :=
        (image_image t.map J _).symm
      _ = t.map '' (D₀.component a).val := congrArg (fun V => t.map '' V) (hJpants a)
      _ = (D.component a).val := t.component_image a
      _ = (E.component a).val := (C.component_eq a).symm
  · intro a x
    change (E.pants a).projection (C.intrinsic a ((t.closureMap a (Rcl a x)).val)) =
      t.map (J ((D₀.pants a).projection x.val))
    exact (C.intrinsic_projection a _).trans ((t.closure_projection a (Rcl a x)).trans
      (congrArg t.map (hrefproj a x.val)))
  · intro a i
    have hRef : Rcl a '' {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve} =
        {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff (perm a i)).curve} :=
      homeomorph_restricted_set_image (reflected a) _ _ (hrefcl a) _ _ (hrefcuff a i)
    have hIm : C.intrinsic a '' range ((D.pants a).cuff (perm a i)).curve =
        range ((E.pants a).cuff i).curve := by
      calc
        _ = range ((C.intrinsic a) ∘ ((D.pants a).cuff (perm a i)).curve) := (range_comp _ _).symm
        _ = range ((E.pants a).cuff i).curve :=
          (congrArg range (funext (C.intrinsic_cuff a i))).symm
    have hMir : Mcl a '' {x : closure (D.pants a).kernel | x.val ∈ range ((D.pants a).cuff (perm a i)).curve} =
        {x : closure (E.pants a).kernel | x.val ∈ range ((E.pants a).cuff i).curve} :=
      homeomorph_restricted_set_image (C.intrinsic a) _ _ (hcl a) _ _ hIm
    calc
      clMap a '' {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve} =
          ((t.closureMap a).trans (Mcl a)) ''
            (Rcl a '' {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve}) :=
        (image_image ((t.closureMap a).trans (Mcl a)) (Rcl a) _).symm
      _ = Mcl a '' (t.closureMap a ''
            (Rcl a '' {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff i).curve})) :=
        (image_image (Mcl a) (t.closureMap a) _).symm
      _ = Mcl a '' (t.closureMap a ''
            {x : closure (D₀.pants a).kernel | x.val ∈ range ((D₀.pants a).cuff (perm a i)).curve}) :=
        congrArg (fun V => Mcl a '' (t.closureMap a '' V)) hRef
      _ = Mcl a '' {x : closure (D.pants a).kernel | x.val ∈ range ((D.pants a).cuff (perm a i)).curve} :=
        congrArg (fun V => Mcl a '' V) (t.closure_cuff a (perm a i))
      _ = {x : closure (E.pants a).kernel | x.val ∈ range ((E.pants a).cuff i).curve} := hMir

end LowDimensionalTopology.Geometry.Teichmuller
