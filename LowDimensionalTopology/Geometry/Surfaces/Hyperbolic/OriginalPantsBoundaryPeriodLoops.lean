/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsFreeGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryCore
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryStabilizers

/-!
# Actual interior loops of an original full cuff period

The genuine canonical-strip period connector stays in the exact original
chosen lift because its entire path avoids that lift's original frontier.
The same original full cuff matrix then supplies a genuine parallel loop in
the open original pants. Its actual lifted connector has endpoints `a` and
`k • a`, so monodromy of the same restricted original cover equals precisely
`op k`, where `k` is the original Cayley conjugate of that same full period.

The final producer constructs the strip and its isolation from the supplied
original simple cuff and its complete actual frontier component. It does not
accept side-preservation or monodromy certificates. Arbitrarily small cuff
neighbourhoods and identification with the planar end subgroups remain separate.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- The original full-period connector remains in the exact chosen component,
not merely in the same isolated strip. -/
theorem IsHyperbolicPairOfPants.canonicalStrip_period_path
    (hP : IsHyperbolicPairOfPants M P)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hstrip : hCanonicalRegion A ∩ M.halfPlaneCover ⁻¹' frontier P =
      (hHyperbolicAxis A hA ht).carrier)
    (z : M.halfPlaneCover ⁻¹' P) (u : ℍ)
    (huN : u ∈ hCanonicalRegion A)
    (huC : u ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) :
    ∃ γ : Path u (A • u),
      ∀ t, γ t ∈ hCanonicalRegion A ∩ connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val := by
  let V := M.halfPlaneCover ⁻¹' P
  have hV : IsOpen V := hP.1.preimage M.halfPlaneCover_covering.continuous
  have hfront : M.halfPlaneCover ⁻¹' frontier P = frontier V :=
    M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P
  have huV : u ∈ V := connectedComponentIn_subset V z.val huC
  have huF : u ∉ frontier V := by
    rw [hV.frontier_eq]
    exact fun h => h.2 huV
  have huL : u ∉ (hHyperbolicAxis A hA ht).carrier := by
    intro he
    exact huF (hfront ▸ ((Set.ext_iff.mp hstrip u).mpr he).2)
  obtain ⟨γ, hγ⟩ := hHyperbolic_canonicalStrip_joined_period A hA ht u huN huL
  have havoid : range γ ⊆ (frontier V)ᶜ := by
    rintro _ ⟨t, rfl⟩ htF
    apply (hγ t).2
    rw [← hstrip]
    exact ⟨(hγ t).1, hfront.symm ▸ htF⟩
  have hstay : range γ ⊆ connectedComponentIn (frontier V)ᶜ u :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ havoid
  refine ⟨γ, fun t => ⟨(hγ t).1, ?_⟩⟩
  have hh := hstay (mem_range_self t)
  rw [← connectedComponentIn_open_eq_compl_frontier hV huV,
    ← connectedComponentIn_eq huC] at hh
  exact hh

/-- The same original boundary full traversal gives actual loops on every
adjacent chosen-lift side. Their monodromy is that precise original period in
the exact original stabilizer, witnessed by its genuine connector lift. -/
theorem IsHyperbolicPairOfPants.exists_boundary_period_monodromy_loops
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (_hA : realSLMobius A ≠ 1) (_ht : 4 < (Matrix.trace A.val) ^ 2),
      LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∧
      ∀ z : M.discCover ⁻¹' P,
      ∀ v : ℍ,
        v ∈ hCanonicalRegion A ∩ connectedComponentIn (M.halfPlaneCover ⁻¹' P)
          (discToHalfPlane (discFiniteHomeomorph z.val)) →
        ∃ a : pantsNielsenLiftCarrier M P z,
        ∃ k : pantsNielsenStabilizer M P z,
          a.val = (discFiniteHomeomorph.symm (halfPlaneToDisc v)).val ∧
          k.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∧
          ∃ β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a),
            range (fun t => (β t).val) ⊆ M.halfPlaneCover ''
              (hCanonicalRegion A ∩ connectedComponentIn (M.halfPlaneCover ⁻¹' P)
                (discToHalfPlane (discFiniteHomeomorph z.val))) ∧
            pantsOriginalLiftFundamentalGroupEquiv M P z hP a
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k := by
  obtain ⟨A, hA, ht, hdeck, hcov, _haxis, _hopen, _hsub, hstrip⟩ :=
    hP.exists_boundary_canonical_strip q hq hx htrace
  refine ⟨A, hA, ht, hcov, ?_⟩
  intro z v hv
  let E := pantsBoundaryCoordinate
  let y : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have hvC : v ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val := hv.2
  have hC := isolated_boundary_period_component hP.1 A hA ht hdeck hstrip y ⟨v, hv.1, hvC⟩
  have hK := cayley_deck_mem_pantsStabilizer_of_component_image M P z A hdeck hC
  let k : pantsNielsenStabilizer M P z := ⟨_, hK⟩
  let : MulAction (pantsNielsenStabilizer M P z) (pantsNielsenLiftCarrier M P z) :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  have hdisc (w : ℍ) (hw : w ∈ connectedComponentIn (M.halfPlaneCover ⁻¹' P) y.val) :
      E w ∈ connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    rw [← pantsHalfPlane_component_cayley_image M P z]
    exact ⟨w, hw, rfl⟩
  let a : pantsNielsenLiftCarrier M P z := ⟨(E v).val, E v, hdisc v hvC, rfl⟩
  obtain ⟨γ, hγ⟩ := hP.canonicalStrip_period_path M P A hA ht hstrip y v hv.1 hvC
  let Γ : Path a (k • a) :=
    { toFun t := ⟨(E (γ t)).val, E (γ t), hdisc (γ t) (hγ t).2, rfl⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by change (E (γ 0)).val = (E v).val; rw [γ.source])
      target' := Subtype.ext (by
        change (E (γ 1)).val = (cayleyMobius * realSLMobius A * cayleyMobius⁻¹).val (E v).val
        rw [γ.target]
        exact (pantsBoundaryCoordinate_smul A v).symm) }
  have hp := pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP
  let β : Path (pantsOriginalLiftProjection M P z hP a) (pantsOriginalLiftProjection M P z hP a) :=
    (Γ.map hp.continuous).cast rfl (hp.map_smul (e := a) k).symm
  refine ⟨a, k, rfl, rfl, β, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨γ t, hγ t, rfl⟩
  · let := hP.liftCarrier_simplyConnected M P z
    change hp.fundamentalGroupToMulOpposite ⟨a, rfl⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k
    exact hp.fundamentalGroupToMulOpposite_apply_mk_eq
      (Γ := Γ.toContinuousMap) rfl Γ.source Γ.target

end LowDimensionalTopology.Geometry.Surfaces
