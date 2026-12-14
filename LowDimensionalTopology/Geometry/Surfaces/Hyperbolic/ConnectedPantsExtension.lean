module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
public import LowDimensionalTopology.Geometry.Fuchsian.PantsCoreCarrier
public import LowDimensionalTopology.Geometry.Fuchsian.PantsQuotientModel
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.FiniteNielsenCoreGeometry

/-! When the actual full inverse image of an original pants is connected,
its exact lift stabilizer is the whole original group. The natural projection
of its own whole-disk extension is then an actual analytic homeomorphism. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- Connectedness is imposed on the full actual preimage, so every original
deck transformation preserves the same selected component. -/
theorem pantsNielsenStabilizer_eq_of_preconnected_preimage
    (hC : IsPreconnected (M.discCover ⁻¹' P)) :
    pantsNielsenStabilizer M P z = M.group := by
  apply le_antisymm (mobiusSetStabilizer_le M.group _)
  intro g hg
  refine ⟨hg, ?_⟩
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let a : M.group := ⟨g, hg⟩
  let e : D.carrier ≃ₜ D.carrier := Homeomorph.smul a
  have hp (b : M.group) (u : D.carrier) : M.discCover (b • u) = M.discCover u := by
    change M.homeomorph.symm (mobiusDomainProjection D (b • u)) = _
    rw [mobiusDomainProjection_smul]
    rfl
  have he : e '' (M.discCover ⁻¹' P) = M.discCover ⁻¹' P := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change M.discCover (a • v) ∈ P
      rwa [hp]
    · intro hu
      refine ⟨a⁻¹ • u, ?_, by simp [e]⟩
      change M.discCover (a⁻¹ • u) ∈ P
      rwa [hp]
  have hc := hC.connectedComponentIn z.property
  unfold pantsNielsenLiftCarrier
  rw [hc]
  calc
    g.val '' (Subtype.val '' (M.discCover ⁻¹' P)) =
        Subtype.val '' (e '' (M.discCover ⁻¹' P)) := by rw [image_image, image_image]; rfl
    _ = Subtype.val '' (M.discCover ⁻¹' P) := by rw [he]; rfl

/-- No extra quotient identifications remain when the chosen component is
the full original inverse image. -/
theorem pantsNielsenExtensionProjection_injective_of_preconnected_preimage
    (hC : IsPreconnected (M.discCover ⁻¹' P)) :
    Function.Injective (pantsNielsenExtensionProjection M P z) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := (pantsNielsenExtensionModel M P z).discCover_surjective x
  obtain ⟨v, rfl⟩ := (pantsNielsenExtensionModel M P z).discCover_surjective y
  change M.discCover u = M.discCover v at hxy
  have hq : mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) u =
      mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) v :=
    M.homeomorph.symm.injective hxy
  obtain ⟨g, hg⟩ := Quotient.exact hq
  have hmem : g.val ∈ pantsNielsenStabilizer M P z := by
    rw [pantsNielsenStabilizer_eq_of_preconnected_preimage M P z hC]
    exact g.property
  exact Quotient.sound ⟨⟨g.val, hmem⟩, hg⟩

/-- The literal natural projection is the whole-surface homeomorphism;
this construction retains the target's original topology and atlas. -/
def pantsNielsenExtensionHomeomorph
    (hC : IsPreconnected (M.discCover ⁻¹' P)) : PantsNielsenExtension M P z ≃ₜ X :=
  (Equiv.ofBijective (pantsNielsenExtensionProjection M P z)
    ⟨pantsNielsenExtensionProjection_injective_of_preconnected_preimage M P z hC,
      pantsNielsenExtensionProjection_surjective M P z⟩).toHomeomorphOfContinuousOpen
    (pantsNielsenExtensionProjection M P z).continuous
    (pantsNielsenExtensionProjection_isLocalHomeomorph M P z).isOpenMap

@[simp]
theorem pantsNielsenExtensionHomeomorph_apply
    (hC : IsPreconnected (M.discCover ⁻¹' P)) (x : PantsNielsenExtension M P z) :
    pantsNielsenExtensionHomeomorph M P z hC x = pantsNielsenExtensionProjection M P z x := rfl

theorem pantsNielsenExtensionHomeomorph_analytic
    (hC : IsPreconnected (M.discCover ⁻¹' P)) :
    RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas
      R.toRiemannAtlas (pantsNielsenExtensionHomeomorph M P z hC) :=
  pantsNielsenExtensionProjection_analytic M P z

theorem pantsNielsenExtensionHomeomorph_kernel_image
    (hC : IsPreconnected (M.discCover ⁻¹' P)) (hP : IsHyperbolicPairOfPants M P) :
    pantsNielsenExtensionHomeomorph M P z hC '' pantsNielsenKernel M P z = P :=
  pantsNielsenExtensionProjection_kernel_image M P z hP

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Fuchsian
open Surfaces

/-- The original whole quotient of a Nielsen core has connected full
preimage. No abstract identification of its fundamental group is needed. -/
theorem threeBoundaryQuotientModel_preimage_openCore_isConnected
    {H : Subgroup Mobius.complexMobiusGroup} (G : UnitDiscFuchsianGroup H)
    (hNE : DiscreteGroups.IsNonElementary H)
    (hno : ∀ f ∈ H, f ≠ 1 → ¬ Mobius.MobiusElliptic f) :
    IsConnected ((threeBoundaryQuotientModel G hno).discCover ⁻¹' threeBoundaryOpenCore G hNE) := by
  change IsConnected (mobiusDomainProjection G.domain ⁻¹' threeBoundaryOpenCore G hNE)
  rw [preimage_threeBoundaryOpenCore]
  exact fuchsianNielsenCore_isConnected G hNE

end LowDimensionalTopology.Geometry.Fuchsian
