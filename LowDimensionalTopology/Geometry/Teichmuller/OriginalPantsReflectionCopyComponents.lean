module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsPhysicalLift
/-!
# Actual reflected cuff copies and the selected physical component

The genuine intrinsic frontier census makes intersecting cuff ranges identical.
If an original ambient deck preserving the actual selected component aligns a
reflected whole axis, it acts trivially on the same intrinsic quotient. Hence
the actual induced cuff permutation fixes that copy. Its contrapositive is the
geometric copy information needed with the component/clock dichotomy; no copy
order or phase premise is substituted for that information.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.cuff_index_eq_of_common_point
    (D : OriginalFNIntrinsicPants M C globalCuff) {i j : Fin 3} {x : D.Extension}
    (hi : x ∈ range (D.cuff i).curve) (hj : x ∈ range (D.cuff j).curve) : i = j := by
  have hci : range (D.cuff i).curve ∈ range (fun k => range (D.cuff k).curve) := mem_range_self i
  have hcj : range (D.cuff j).curve ∈ range (fun k => range (D.cuff k).curve) := mem_range_self j
  rw [D.frontier_census] at hci hcj
  obtain ⟨a, _ha, ha⟩ := hci
  obtain ⟨b, _hb, hb⟩ := hcj
  apply D.distinct
  change range (D.cuff i).curve = range (D.cuff j).curve
  rw [← ha, ← hb]
  have hia : x ∈ connectedComponentIn (frontier D.kernel) a := ha.symm ▸ hi
  have hjb : x ∈ connectedComponentIn (frontier D.kernel) b := hb.symm ▸ hj
  exact (connectedComponentIn_eq hia).trans (connectedComponentIn_eq hjb).symm

theorem OriginalFNIntrinsicPants.copy_fixed_of_component_preserving_axis_deck
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ u : ℍ, (pantsNielsenExtensionModel M C D.seed).halfPlaneCover (S • u) =
      D.model.halfPlaneCover u)
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : ∀ u, M.halfPlaneCover (B • u) = M.halfPlaneCover u)
    (hBC : (B • · : ℍ → ℍ) '' connectedComponentIn (M.halfPlaneCover ⁻¹' C)
      ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val) =
        connectedComponentIn (M.halfPlaneCover ⁻¹' C)
          ((cayleyHomeomorph.trans discFiniteHomeomorph.symm).symm D.seed.val))
    (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3))
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve)
    (g : GL (Fin 2) ℝ)
    (hcover : ∀ u, D.model.halfPlaneCover (g • u) = F (D.model.halfPlaneCover u))
    (i : Fin 3) (L : HalfPlaneLine)
    (haxis : range (D.cuff i).curve = D.model.halfPlaneCover '' L.carrier)
    (hL : L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (S⁻¹ * B * S) * g) = L) :
    perm i = i := by
  obtain ⟨γ, _hγiso, hγrange⟩ := L.exists_isometric_param
  have hu : γ 0 ∈ L.carrier := hγrange ▸ mem_range_self 0
  let k : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (S⁻¹ * B * S) * g
  have hku : k • γ 0 ∈ L.carrier := by
    rw [← hL, L.realGLMap_carrier]
    exact ⟨γ 0, hu, rfl⟩
  have hdeck := D.canonical_component_preserving_deck S hS B hB hBC
  have hpoint : D.model.halfPlaneCover (k • γ 0) = F (D.model.halfPlaneCover (γ 0)) := by
    change D.model.halfPlaneCover ((Matrix.SpecialLinearGroup.mapGL ℝ (S⁻¹ * B * S) * g) • γ 0) = _
    rw [mul_smul]
    change D.model.halfPlaneCover ((S⁻¹ * B * S) • (g • γ 0)) = _
    rw [hdeck, hcover]
  have hxi : D.model.halfPlaneCover (γ 0) ∈ range (D.cuff i).curve := haxis.symm ▸ ⟨γ 0, hu, rfl⟩
  have hyi : F (D.model.halfPlaneCover (γ 0)) ∈ range (D.cuff i).curve :=
    hpoint ▸ (haxis.symm ▸ ⟨k • γ 0, hku, rfl⟩)
  have hyp : F (D.model.halfPlaneCover (γ 0)) ∈ range (D.cuff (perm i)).curve :=
    hcopies i ▸ mem_image_of_mem F hxi
  exact D.cuff_index_eq_of_common_point hyp hyi
end LowDimensionalTopology.Geometry.Teichmuller
