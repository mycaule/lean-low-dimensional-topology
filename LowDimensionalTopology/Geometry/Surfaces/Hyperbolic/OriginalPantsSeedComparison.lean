/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Cusp.GeneralParabolicCusps
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-! Changing the seed of a fixed actual path-connected region produces
an original deck transformation between its complete chosen lifts and exact
stabilizers. The resulting whole quotient comparison is analytic, preserves
every original ambient projection point and both entire kernels, and is an
actual covering isometry. No cuff-copy labels are asserted here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)
local notation "D" => unitDiscMobiusInvariantDomain M.group M.invariant

set_option backward.isDefEq.respectTransparency false in
/-- Two choices of a lift seed over the same actual path-connected region
are related by an actual original deck element. It identifies the complete
chosen lift and its exact whole-group stabilizer by genuine conjugation. -/
theorem pantsNielsenSeedChange_exists_deck
    (hP : IsPathConnected P) (z w : M.discCover ⁻¹' P) :
    ∃ g : M.group,
      (Homeomorph.smul g : (D).carrier ≃ₜ (D).carrier) ''
          connectedComponentIn (M.discCover ⁻¹' P) z.val =
        connectedComponentIn (M.discCover ⁻¹' P) w.val ∧
      g.val.val '' pantsNielsenLiftCarrier M P z = pantsNielsenLiftCarrier M P w ∧
      Actions.subgroupConjugate g.val (pantsNielsenStabilizer M P z) =
        pantsNielsenStabilizer M P w := by
  classical
  let U : Set (D).carrier := M.discCover ⁻¹' P
  have hproj (a : M.group) (v : (D).carrier) : M.discCover (a • v) = M.discCover v := by
    change M.homeomorph.symm (mobiusDomainProjection D (a • v)) = _
    rw [mobiusDomainProjection_smul]
    rfl
  have hw : M.discCover w.val ∈ M.discCover ''
      connectedComponentIn (U) z.val := by
    rw [discCover_component_image M P hP z]
    exact w.property
  obtain ⟨v, hv, hvw⟩ := hw
  have hq : mobiusDomainProjection D v = mobiusDomainProjection D w.val :=
    M.homeomorph.symm.injective hvw
  obtain ⟨g, hgv⟩ := Quotient.exact hq.symm
  let e : (D).carrier ≃ₜ (D).carrier := Homeomorph.smul g
  have heU : e '' (U) = U := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change M.discCover (g • v) ∈ P
      rwa [hproj]
    · intro hu
      refine ⟨g⁻¹ • u, ?_, by simp [e]⟩
      change M.discCover (g⁻¹ • u) ∈ P
      rwa [hproj]
  have heC : e '' connectedComponentIn U z.val = connectedComponentIn U w.val := by
    have hh : e '' connectedComponentIn U z.val = connectedComponentIn U (e z.val) := by
      rw [e.image_connectedComponentIn z.property, heU]
    have hm : w.val ∈ connectedComponentIn U (e z.val) := hh ▸ ⟨v, hv, hgv⟩
    exact hh.trans (connectedComponentIn_eq hm)
  have heS : g.val.val '' pantsNielsenLiftCarrier M P z = pantsNielsenLiftCarrier M P w := by
    change g.val.val '' (Subtype.val '' connectedComponentIn (U) z.val) = _
    have hm : g.val.val '' (Subtype.val '' connectedComponentIn (U) z.val) =
        Subtype.val '' (e '' connectedComponentIn (U) z.val) := by
      rw [image_image, image_image]
      rfl
    rw [hm, heC]
    rfl
  have heG : Actions.subgroupConjugate g.val M.group = M.group := by
    ext f
    rw [Actions.mem_subgroupConjugate_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact M.group.mul_mem (M.group.mul_mem g.property ha) (M.group.inv_mem g.property)
    · intro hf
      refine ⟨g.val⁻¹ * f * g.val,
        M.group.mul_mem (M.group.mul_mem (M.group.inv_mem g.property) hf) g.property, ?_⟩
      group
  let S : MobiusStableSubset D :=
    ⟨pantsNielsenLiftCarrier M P z, pantsNielsenLiftCarrier_subset M P z,
      pantsNielsenLiftCarrier_stable M P z⟩
  have hK := S.conjugate_stabilizer g.val
  change mobiusSetStabilizer (Actions.subgroupConjugate g.val M.group)
      (g.val.val '' pantsNielsenLiftCarrier M P z) =
    Actions.subgroupConjugate g.val (pantsNielsenStabilizer M P z) at hK
  rw [heG, heS] at hK
  exact ⟨g, heC, heS, hK.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Changing the actual seed of the same original component gives a whole
analytic isometry of its actual independent extensions, commuting with the
original ambient projection at every point and preserving the whole open
and closed kernels. All deck, group and metric data are proved internally. -/
theorem pantsNielsenSeedChange_exists_analytic_isometry
    (hP : IsPathConnected P) (z w : M.discCover ⁻¹' P) :
    ∃ F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension M P w,
      RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
        (pantsNielsenExtensionRiemannSurface M P w).toRiemannAtlas F ∧
      (∀ x, pantsNielsenExtensionProjection M P w (F x) = pantsNielsenExtensionProjection M P z x) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel M P w ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel M P w) ∧
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ u, (pantsNielsenExtensionModel M P w).halfPlaneCover (A • u) =
          F ((pantsNielsenExtensionModel M P z).halfPlaneCover u)) ∧
        ∀ x y, (pantsNielsenExtensionModel M P w).distance (F x) (F y) =
          (pantsNielsenExtensionModel M P z).distance x y := by
  classical
  obtain ⟨g, hgC, _hgS, hgK⟩ := pantsNielsenSeedChange_exists_deck M P hP z w
  let Kz := pantsNielsenStabilizer M P z
  let Kw := pantsNielsenStabilizer M P w
  let Nz := pantsNielsenExtensionModel M P z
  let Nw := pantsNielsenExtensionModel M P w
  let : MulAction Kz (D).carrier := mobiusDomainAction (pantsNielsenExtensionDomain M P z)
  let : MulAction Kw (D).carrier := mobiusDomainAction (pantsNielsenExtensionDomain M P w)
  let e : (D).carrier ≃ₜ (D).carrier := Homeomorph.smul g
  let φ : Kz ≃* Kw := (Actions.subgroupConjugateEquivalence g.val Kz).trans (MulEquiv.subgroupCongr hgK)
  have hφ (k : Kz) : (φ k).val = g.val * k.val * g.val⁻¹ := rfl
  have hequiv (k : Kz) (u : (D).carrier) : e (k • u) = φ k • e u := by
    apply Subtype.ext
    change g.val • (k.val • u.val) = (φ k).val • (g.val • u.val)
    rw [hφ]
    simp only [mul_smul, inv_smul_smul]
  let F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension M P w := by
    apply Homeomorph.Quotient.congr e
    intro a b
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨φ k, (hequiv k b).symm.trans (congrArg e hk)⟩
    · rintro ⟨k, hk⟩
      refine ⟨φ.symm k, ?_⟩
      apply e.injective
      exact (hequiv (φ.symm k) b).trans
        ((congrArg (fun h => h • e b) (φ.apply_symm_apply k)).trans hk)
  have hFcover (u : (D).carrier) : F (Nz.discCover u) = Nw.discCover (e u) := rfl
  have hdeck (u : (D).carrier) : M.discCover (e u) = M.discCover u := by
    change M.homeomorph.symm (mobiusDomainProjection D (g • u)) = _
    rw [mobiusDomainProjection_smul]
    rfl
  have hea : RiemannAnalyticMap discRiemannSurface.toRiemannAtlas discRiemannSurface.toRiemannAtlas e := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph M.discCover_analytic
      M.discCover_covering.isLocalHomeomorph e.continuous
    have hh : M.discCover ∘ e = M.discCover := funext hdeck
    rw [hh]
    exact M.discCover_analytic
  have hFa : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
      (pantsNielsenExtensionRiemannSurface M P w).toRiemannAtlas F := by
    apply RiemannAnalyticMap.of_comp_surjective_localHomeomorph Nz.discCover_analytic
      Nz.discCover_covering.isLocalHomeomorph Nz.discCover_surjective F.continuous
    have hh : Nw.discCover ∘ e = F ∘ Nz.discCover := funext (fun u => (hFcover u).symm)
    rw [← hh]
    exact Nw.discCover_analytic.comp hea
  have hprojection (x : PantsNielsenExtension M P z) :
      pantsNielsenExtensionProjection M P w (F x) = pantsNielsenExtensionProjection M P z x := by
    obtain ⟨u, rfl⟩ := Nz.discCover_surjective x
    rw [hFcover, pantsNielsenExtensionProjection_discCover, pantsNielsenExtensionProjection_discCover]
    exact hdeck u
  have hkernel : F '' pantsNielsenKernel M P z = pantsNielsenKernel M P w := by
    rw [← pantsNielsenExtensionModel_component_image M P z,
      ← pantsNielsenExtensionModel_component_image M P w]
    calc
      F '' (Nz.discCover '' connectedComponentIn (M.discCover ⁻¹' P) z.val) =
          Nw.discCover '' (e '' connectedComponentIn (M.discCover ⁻¹' P) z.val) := by
        rw [image_image, image_image]
        exact congrArg (fun f => f '' connectedComponentIn (M.discCover ⁻¹' P) z.val) (funext hFcover)
      _ = Nw.discCover '' connectedComponentIn (M.discCover ⁻¹' P) w.val := congrArg _ hgC
  obtain ⟨A, hA⟩ := Nz.exists_analyticHomeomorph_realSL Nw F hFa
  refine ⟨F, hFa, hprojection, hkernel, ?_, A, hA, Nz.analyticHomeomorph_distance Nw F hFa⟩
  rw [F.image_closure, hkernel]

end LowDimensionalTopology.Geometry.Surfaces
