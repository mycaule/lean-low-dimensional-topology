module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftNormalization
/-!
# Descend the actual pants-preserving reflection to its own extension

Covering uniqueness identifies genuine original deck elements. Their action
on the same chosen component places them in its exact stabilizer, giving both
directions of the actual quotient-fiber equivalence. Thus the normalized lift
descends to the original whole-disc quotient and preserves its actual kernel
and closure. When the base map is an involution, the quotient map is genuinely
an involution; the disc lift itself need not have order two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R)
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)
private theorem discCover_deck (a : M.group) (u : extendedUnitDisc) :
    M.discCover (a • u) = M.discCover u := by
  change M.homeomorph.symm
    (mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) (a • u)) = _
  apply congrArg M.homeomorph.symm
  exact Quotient.sound ⟨a, rfl⟩

/-- Two actual whole-disc lifts with equal projections differ by an element of the original group. -/
theorem HyperbolicSurfaceModel.exists_discDeck_between_lifts
    (f g : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hfg : ∀ u, M.discCover (f u) = M.discCover (g u))
    (u₀ : extendedUnitDisc) :
    ∃ b : M.group, ∀ u, f u = b • g u := by
  let : ConnectedSpace extendedUnitDisc := discRiemannSurface.connectedSpace
  have hquot :
      mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) (f u₀) =
        mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) (g u₀) :=
    M.homeomorph.symm.injective (hfg u₀)
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact hquot))
  have heq : (f : extendedUnitDisc → extendedUnitDisc) = (Homeomorph.smul b) ∘ g :=
    M.discCover_covering.eq_of_comp_eq f.continuous
      ((Homeomorph.smul b).continuous.comp g.continuous)
      (by ext u; simp only [Function.comp_apply, Homeomorph.smul_apply];
          rw [discCover_deck]; exact hfg u) u₀ hb.symm
  exact ⟨b, congrFun heq⟩

/-- Conjugating an original deck transformation by an actual lift gives another genuine deck action. -/
theorem HyperbolicSurfaceModel.exists_discDeck_intertwiner
    (J : X ≃ₜ X) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (u₀ : extendedUnitDisc) (a : M.group) :
    ∃ b : M.group, ∀ u, f (a • u) = b • f u := by
  exact M.exists_discDeck_between_lifts ((Homeomorph.smul a).trans f) f (fun u => by
    change M.discCover (f (a • u)) = M.discCover (f u)
    rw [hf, hf, discCover_deck]) u₀

variable (P : Set X) (z : M.discCover ⁻¹' P)
local notation "C" => connectedComponentIn (M.discCover ⁻¹' P) z.val
local notation "S" => pantsNielsenLiftCarrier M P z
local notation "K" => pantsNielsenStabilizer M P z
local instance : MulAction K extendedUnitDisc := mobiusDomainAction (pantsNielsenExtensionDomain M P z)
local instance : ContinuousConstSMul K extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (pantsNielsenExtensionDomain M P z)

private theorem mem_pantsLift_iff (u : extendedUnitDisc) : u.val ∈ S ↔ u ∈ C := by
  constructor
  · rintro ⟨v, hv, hvu⟩
    exact (Subtype.ext hvu : v = u) ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- The actual component-preserving lift intertwines the exact original stabilizer with itself. -/
theorem HyperbolicSurfaceModel.exists_pantsStabilizer_intertwiner
    (J : X ≃ₜ X) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hfC : f '' C = C) (a : K) :
    ∃ b : K, ∀ u, f (a • u) = b • f u := by
  let a₀ : M.group := ⟨a.val, a.property.1⟩
  obtain ⟨b, hb⟩ := M.exists_discDeck_intertwiner J f hf z.val a₀
  have hz : z.val ∈ C := mem_connectedComponentIn z.property
  have hfmem {u : extendedUnitDisc} (hu : u ∈ C) : f u ∈ C := by
    rw [← hfC]
    exact mem_image_of_mem f hu
  have haS : a.val.val '' S = S := a.property.2
  have haz : a₀ • z.val ∈ C := by
    apply (mem_pantsLift_iff M P z _).mp
    rw [← haS]
    exact ⟨z.val.val, (mem_pantsLift_iff M P z _).mpr hz, rfl⟩
  have hbK : b.val ∈ mobiusSetStabilizer M.group S :=
    mobiusStableSet_mem_stabilizer_of_intersection (pantsNielsenLiftCarrier_stable M P z)
      b.val b.property ⟨(f (a₀ • z.val)).val,
        ⟨(f z.val).val, (mem_pantsLift_iff M P z _).mpr (hfmem hz),
          congrArg Subtype.val (hb z.val).symm⟩,
        (mem_pantsLift_iff M P z _).mpr (hfmem haz)⟩
  refine ⟨⟨b.val, hbK⟩, ?_⟩
  intro u
  exact hb u

private theorem pants_projection_fiber_map
    (J : X ≃ₜ X) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hfC : f '' C = C) {u v : extendedUnitDisc}
    (h : mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) v) :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f u) =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f v) := by
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact h))
  obtain ⟨b, hb⟩ := M.exists_pantsStabilizer_intertwiner P z J f hf hfC a
  apply Quotient.sound
  exact ⟨b, (hb v).symm.trans (congrArg f ha)⟩

/-- The actual normalized lift preserves both directions of the original stabilizer-quotient fibers. -/
theorem HyperbolicSurfaceModel.pants_projection_fiber_iff
    (J : X ≃ₜ X) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hfC : f '' C = C) (u v : extendedUnitDisc) :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z) v ↔
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f v) := by
  have hfinv (w : extendedUnitDisc) : M.discCover (f.symm w) = J.symm (M.discCover w) := by
    apply J.injective
    rw [J.apply_symm_apply, ← hf, f.apply_symm_apply]
  have hfinvC : f.symm '' C = C := by
    calc f.symm '' C = f.symm '' (f '' C) := congrArg (fun T => f.symm '' T) hfC.symm
         _ = C := by
           ext w
           constructor
           · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
             simpa only [f.symm_apply_apply] using hu
           · intro hw
             exact ⟨f w, ⟨w, hw, rfl⟩, f.symm_apply_apply w⟩
  constructor
  · exact pants_projection_fiber_map M P z J f hf hfC
  · intro h
    have h' := pants_projection_fiber_map M P z J.symm f.symm hfinv hfinvC h
    simpa only [f.symm_apply_apply] using h'

private theorem pants_projection_component_image :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) '' C =
      pantsNielsenKernel M P z := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u.val, ⟨u, hu, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- The given actual lift descends to the same entire original extension, preserving kernel and closure. -/
theorem HyperbolicSurfaceModel.exists_pantsNielsenExtension_homeomorph
    (J : X ≃ₜ X) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hfC : f '' C = C) :
    ∃ F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension M P z,
      (∀ u : extendedUnitDisc, F (mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f u)) ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel M P z ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel M P z) := by
  let q : extendedUnitDisc → PantsNielsenExtension M P z :=
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z)
  let F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension M P z :=
    Homeomorph.Quotient.congr f (fun u v => by
      constructor
      · intro h
        exact Quotient.exact ((M.pants_projection_fiber_iff P z J f hf hfC u v).mp
          (Quotient.sound h))
      · intro h
        exact Quotient.exact ((M.pants_projection_fiber_iff P z J f hf hfC u v).mpr
          (Quotient.sound h)))
  have hF (u : extendedUnitDisc) : F (q u) = q (f u) := rfl
  have hqC : q '' C = pantsNielsenKernel M P z := pants_projection_component_image M P z
  have hkernel : F '' pantsNielsenKernel M P z = pantsNielsenKernel M P z := by
    have heq : (F : PantsNielsenExtension M P z → PantsNielsenExtension M P z) ∘ q = q ∘ f :=
      funext hF
    calc
      F '' pantsNielsenKernel M P z = F '' (q '' C) := congrArg (fun T => F '' T) hqC.symm
      _ = ((F : PantsNielsenExtension M P z → PantsNielsenExtension M P z) ∘ q) '' C :=
        image_image F q C
      _ = (q ∘ f) '' C := congrArg (fun h => h '' C) heq
      _ = q '' (f '' C) := (image_image q f C).symm
      _ = q '' C := congrArg (fun T => q '' T) hfC
      _ = pantsNielsenKernel M P z := hqC
  refine ⟨F, hF, hkernel, ?_⟩
  rw [F.image_closure, hkernel]

/-- Different lifts of the same base map preserving the same chosen component induce the same quotient map. -/
theorem HyperbolicSurfaceModel.pants_component_lift_quotient_eq
    (f g : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hfg : ∀ u, M.discCover (f u) = M.discCover (g u))
    (hfC : f '' C = C) (hgC : g '' C = C) (u : extendedUnitDisc) :
    mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f u) =
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (g u) := by
  obtain ⟨b, hb⟩ := M.exists_discDeck_between_lifts f g hfg z.val
  have hz : z.val ∈ C := mem_connectedComponentIn z.property
  have hfz : f z.val ∈ C := hfC ▸ mem_image_of_mem f hz
  have hgz : g z.val ∈ C := hgC ▸ mem_image_of_mem g hz
  have hbK : b.val ∈ mobiusSetStabilizer M.group S :=
    mobiusStableSet_mem_stabilizer_of_intersection (pantsNielsenLiftCarrier_stable M P z)
      b.val b.property ⟨(f z.val).val,
        ⟨(g z.val).val, (mem_pantsLift_iff M P z _).mpr hgz,
          congrArg Subtype.val (hb z.val).symm⟩,
        (mem_pantsLift_iff M P z _).mpr hfz⟩
  apply Quotient.sound
  exact ⟨(⟨b.val, hbK⟩ : K), (hb u).symm⟩

/-- The given original pants-preserving anticonformal involution induces an actual involution on its own extension. -/
theorem HyperbolicSurfaceModel.exists_originalPants_reflection_homeomorph
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (P : Set X)
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P)
    (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJP : J '' P = P) :
    ∃ (F : PantsNielsenExtension M P z ≃ₜ PantsNielsenExtension M P z)
      (f : extendedUnitDisc ≃ₜ extendedUnitDisc),
      (∀ u, M.discCover (f u) = J (M.discCover u)) ∧
      (∀ u : extendedUnitDisc, F (mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f u)) ∧
      Function.Involutive F ∧
      F '' pantsNielsenKernel M P z = pantsNielsenKernel M P z ∧
      F '' closure (pantsNielsenKernel M P z) = closure (pantsNielsenKernel M P z) := by
  obtain ⟨f, hf, hfC⟩ := M.exists_originalPants_preserving_discLift R P hP z J hJ hJP
  obtain ⟨F, hF, hK, hcl⟩ := M.exists_pantsNielsenExtension_homeomorph P z J f hf hfC
  have hffC : (f.trans f) '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := by
    calc
      (f.trans f) '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
          f '' (f '' connectedComponentIn (M.discCover ⁻¹' P) z.val) :=
        (image_image f f _).symm
      _ = f '' connectedComponentIn (M.discCover ⁻¹' P) z.val :=
        congrArg (fun T => f '' T) hfC
      _ = connectedComponentIn (M.discCover ⁻¹' P) z.val := hfC
  have hidC : (Homeomorph.refl extendedUnitDisc) ''
      connectedComponentIn (M.discCover ⁻¹' P) z.val =
        connectedComponentIn (M.discCover ⁻¹' P) z.val := image_id _
  have htwo (u : extendedUnitDisc) :
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) (f (f u)) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u :=
    M.pants_component_lift_quotient_eq P z (f.trans f) (Homeomorph.refl extendedUnitDisc)
      (fun v => by change M.discCover (f (f v)) = M.discCover v; rw [hf, hf, hJ.1])
      hffC hidC u
  refine ⟨F, f, hf, hF, ?_, hK, hcl⟩
  intro x
  have hsurj : Function.Surjective (fun u : extendedUnitDisc =>
      mobiusDomainProjection (pantsNielsenExtensionDomain M P z) u) :=
    mobiusDomainProjection_surjective (pantsNielsenExtensionDomain M P z)
  obtain ⟨u, rfl⟩ := hsurj x
  exact (congrArg F (hF u)).trans ((hF (f u)).trans (htwo u))

end LowDimensionalTopology.Geometry.Surfaces
