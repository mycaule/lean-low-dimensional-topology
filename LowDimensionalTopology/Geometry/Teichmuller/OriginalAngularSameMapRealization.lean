/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTargetIntrinsicPants
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMaximalCutAssembly
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNoInteriorGeodesic

/-! Assemble the full original FN realization on the SAME actual marked
raw target and SAME cuff-matching homeomorphism. The original intrinsic
transport supplies the models and labelled cuffs; original all-competitor
shortest seams fill the actual realization. No new straightening map or
reference pants is selected. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- Matching actual cuff traces produces the complete original target
realization and marked transport with the literal given map m. The whole
F0 maps, actual intrinsic models, original labels and all shortest seams
are retained; any already chosen source correction H remains unchanged. -/
theorem OriginalFNRealization.exists_same_map_marked_realization
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (n : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
    (m : X ≃ₜ n.carrier)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → n.carrier))
    (himage : ∀ j, m '' range (D.cuff j).curve = range (q j).curve)
    (hmark : ContinuousMap.Homotopic (ContinuousMap.ofClass m) n.markingMap)
    (hfree : ∀ j, LiZhongQC.FreelyHomotopic
      ⟨n.markingMap (D.cuff j).toLoop.1, (D.cuff j).toLoop.2.map n.markingMap.continuous⟩
      (q j).toLoop) :
    ∃ (E : OriginalFNRealization N inc) (u : OriginalFNMarkedTransport D n E)
      (F0 : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension),
      E.cuff = q ∧ u.map = m ∧
      (∀ a, (E.component a).val = m '' (D.component a).val) ∧
      (∀ a, F0 a '' (D.pants a).kernel = (E.pants a).kernel) ∧
      (∀ a, F0 a '' closure (D.pants a).kernel = closure (E.pants a).kernel) ∧
      (∀ a x, (E.pants a).projection (F0 a x) = m ((D.pants a).projection x)) ∧
      (∀ a i, F0 a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) ∧
      ∀ a x, (u.closureMap a x).val = F0 a x.val := by
  classical
  let component := D.componentEquivOfCuffImages n q m himage
  have hfamily := OriginalFNRealization.actual_target_cuff_family D m q hsimple himage
  have hdistinct : Function.Injective (fun j => range (q j).curve) := by
    intro i j hij
    apply D.distinct
    apply Set.image_injective.mpr m.injective
    rw [himage i, himage j]
    exact hij
  have hpants (C : Set n.carrier)
      (hC : C ∈ geodesicComplementComponents (range (fun j => range (q j).curve))) :
      IsHyperbolicPairOfPants N C := by
    obtain ⟨a, ha⟩ := component.surjective ⟨C, hC⟩
    have he : (component a).val = C := congrArg Subtype.val ha
    have hh := OriginalFNRealization.actual_target_component_isPants D m q hsimple himage a
    exact he ▸ hh
  have hdecomposing : IsGeodesicDecomposingSystem N (range (fun j => range (q j).curve)) := by
    apply hfamily.isGeodesicDecomposingSystem_of_no_simple_interior
    intro C hC r hr
    exact IsHyperbolicPairOfPants.not_simple_closed_geodesic_subset N C (hpants C hC) r hr
  obtain ⟨T, F0, hK, hcl, hproj, hlabel⟩ :=
    OriginalFNRealization.exists_actual_target_intrinsic_pants D m q hsimple himage
  let E := Teichmuller.OriginalFNRealization.ofIntrinsicPants inc q hsimple hdistinct hdecomposing component T
  let K (a : Fin (2 * g - 2)) : closure (D.pants a).kernel ≃ₜ closure (T a).kernel :=
    ((F0 a).image _).trans (Homeomorph.setCongr (hcl a))
  let u : OriginalFNMarkedTransport D n E :=
    { map := m
      marking_homotopy := hmark
      cuff_orientation := hfree
      component_image := fun _ => rfl
      closureMap := K
      closure_projection := fun a x => hproj a x.val
      closure_cuff := fun a i =>
        homeomorph_restricted_set_image (F0 a) _ _ (hcl a) _ _ (hlabel a i) }
  exact ⟨E, u, F0, rfl, rfl, fun _ => rfl, hK, hcl, hproj, hlabel, fun _ _ => rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
