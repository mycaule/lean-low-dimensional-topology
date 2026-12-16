/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicHomeomorphicTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorMarkedTransport

/-! Complete original marked FN realizations at every actual target.
The actual marking-compatible cuff straightening produces the whole global
cuff system and all complement components. Original pants topology and
ordinary universal-cover lifting produce their actual intrinsic copies and
closed-kernel correspondences. Actual globally shortest orthogonal seams
then fill the complete original realization record. No target realization,
intrinsic-copy certificate or seam condition is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g}

set_option backward.isDefEq.respectTransparency false in
/-- Every fixed original reference realization and actual marked target
admit a complete actual original FN realization with its full original
marked transport. All global and intrinsic cuffs, every complement
component, every shortest seam, its two regular inward orthogonal germs
and the actual closed-kernel maps are produced. -/
theorem OriginalFNRealization.exists_marked_realization
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) :
    Nonempty (Σ D : OriginalFNRealization N inc, OriginalFNMarkedTransport D₀ m D) := by
  classical
  obtain ⟨q, f, hsimple, hdistinct, hdecomposing, hmark, himage, hfree⟩ :=
    D₀.exists_marked_cuff_straightening hg hgenus m N
  let component := D₀.componentEquivOfCuffImages m q f himage
  have hT (a : Fin (2 * g - 2)) :
      ∃ (T : OriginalFNIntrinsicPants N (component a).val
        (fun i => q (inc.copy.symm (a, i)).1))
        (F : (D₀.pants a).Extension ≃ₜ T.Extension),
        F '' (D₀.pants a).kernel = T.kernel ∧
        F '' closure (D₀.pants a).kernel = closure T.kernel ∧
        (∀ x, T.projection (F x) = f ((D₀.pants a).projection x)) ∧
        ∀ i, F '' range ((D₀.pants a).cuff i).curve = range (T.cuff i).curve := by
    exact (D₀.pants a).exists_actual_homeomorphic_target_transport f
      (D₀.pants_image_isHyperbolicPairOfPants m q f hsimple hdecomposing.1 himage a)
      (fun i => q (inc.copy.symm (a, i)).1) (fun i => (himage _).symm)
  choose T F hK hcl hproj hcuff using hT
  let D := ofIntrinsicPants inc q hsimple hdistinct hdecomposing component T
  let K (a : Fin (2 * g - 2)) : closure (D₀.pants a).kernel ≃ₜ closure (T a).kernel :=
    ((F a).image _).trans (Homeomorph.setCongr (hcl a))
  let t : OriginalFNMarkedTransport D₀ m D :=
    { map := f
      marking_homotopy := hmark
      cuff_orientation := hfree
      component_image := fun _ => rfl
      closureMap := K
      closure_projection := fun a x => hproj a x.val
      closure_cuff := fun a i =>
        homeomorph_restricted_set_image (F a) _ _ (hcl a) _ _ (hcuff a i) }
  exact ⟨⟨D, t⟩⟩

/-- The geometric-family existence clause of the original phase contract
is realized on the entire marked target family in the specified canonical
models. Phase independence and real analyticity remain separate claims. -/
def originalFNGeometricFamily
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) :
    OriginalFNGeometricFamily hA D₀ :=
  fun m => Classical.choice
    (D₀.exists_marked_realization hg hgenus m (chosenCanonicalModel hA m).model)

/-- Existence of the actual whole geometric family follows from the
original reference realization and original canonical-model premises. -/
theorem OriginalFNRealization.nonempty_geometricFamily
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) :
    Nonempty (OriginalFNGeometricFamily hA D₀) :=
  ⟨originalFNGeometricFamily D₀ hg hgenus hA⟩

end LowDimensionalTopology.Geometry.Teichmuller
