module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftDescent
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-!
# The given reflection acts on the actual intrinsic pants copies

The normalized lift descends to the same extension chosen by the original FN
record. Its actual projection commutes with the given surface reflection.
The real frontier census then produces the permutation of its three intrinsic
cuffs. This permits exchanging two copies of a self-glued global cuff; it does
not assume that each intrinsic copy is separately fixed. Actual seam transport
and the full marked reflection phase remain subsequent geometric steps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

/-- The actual intrinsic FN kernel is itself a hyperbolic pair of pants
in its own original model, by its compactness and full three-cuff census. -/
theorem OriginalFNIntrinsicPants.kernel_isHyperbolicPairOfPants
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    IsHyperbolicPairOfPants D.model D.kernel := by
  refine ⟨isOpen_pantsNielsenKernel M C D.seed D.pants, D.compact_kernel, ?_, ?_⟩
  · obtain ⟨e⟩ := D.pants.2.2.1
    exact ⟨(pantsNielsenKernelHomeomorph M C D.seed D.pants).symm.trans e⟩
  · intro x hx
    have hmem : connectedComponentIn (frontier D.kernel) x ∈
        range (fun i => range (D.cuff i).curve) := by
      rw [D.frontier_census]
      exact ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    exact ⟨D.cuff i, D.simple i, hi⟩

/-- A homeomorphism preserving the actual kernel permutes its three real
intrinsic boundary components, by the original frontier census. -/
theorem OriginalFNIntrinsicPants.exists_boundary_permutation
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (F : D.Extension ≃ₜ D.Extension) (hF : F '' D.kernel = D.kernel) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i,
      F '' range (D.cuff i).curve = range (D.cuff (σ i)).curve := by
  have hfront : F '' frontier D.kernel = frontier D.kernel := by
    rw [F.image_frontier, hF]
  have hchoices (i : Fin 3) : ∃ j : Fin 3,
      F '' range (D.cuff i).curve = range (D.cuff j).curve := by
    have hi : range (D.cuff i).curve ∈ range (fun k => range (D.cuff k).curve) := mem_range_self i
    rw [D.frontier_census] at hi
    obtain ⟨x, hx, hxi⟩ := hi
    have hFx : F x ∈ frontier D.kernel := hfront ▸ mem_image_of_mem F hx
    have hc : F '' range (D.cuff i).curve =
        connectedComponentIn (frontier D.kernel) (F x) := by
      rw [← hxi, F.image_connectedComponentIn hx, hfront]
    have hm : connectedComponentIn (frontier D.kernel) (F x) ∈
        range (fun k => range (D.cuff k).curve) := by
      rw [D.frontier_census]
      exact ⟨F x, hFx, rfl⟩
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, hc.trans hj.symm⟩
  choose σ hσ using hchoices
  have hinj : Function.Injective σ := by
    intro i j hij
    apply D.distinct
    apply (Set.image_injective.mpr F.injective)
    rw [hσ i, hσ j, hij]
  exact ⟨Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩, hσ⟩

/-- The actual disc covering square descends to every point of the original
intrinsic extension's literal projection. -/
theorem OriginalFNIntrinsicPants.projection_square_of_discLift
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (F : D.Extension ≃ₜ D.Extension) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, M.discCover (f u) = J (M.discCover u))
    (hF : ∀ u : extendedUnitDisc,
      F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) =
        mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (f u)) :
    ∀ x, D.projection (F x) = J (D.projection x) := by
  intro x
  have hsurj : Function.Surjective (fun u : extendedUnitDisc =>
      mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u) :=
    mobiusDomainProjection_surjective (pantsNielsenExtensionDomain M C D.seed)
  obtain ⟨u, rfl⟩ := hsurj x
  calc
    D.projection (F (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u)) =
        D.projection (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) (f u)) :=
      congrArg D.projection (hF u)
    _ = M.discCover (f u) := D.projection_eq (f u)
    _ = J (M.discCover u) := hf u
    _ = J (D.projection (mobiusDomainProjection (pantsNielsenExtensionDomain M C D.seed) u)) :=
      congrArg J (D.projection_eq u).symm

/-- The same given pants-preserving anticonformal involution acts on the
whole chosen intrinsic extension, its closed kernel and actual cuff copies.
All projection equations concern the original FN record's literal projection. -/
theorem OriginalFNIntrinsicPants.exists_induced_reflection
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (σ : Equiv.Perm (Fin 3)),
      (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      ∀ i, F '' range (D.cuff i).curve = range (D.cuff (σ i)).curve := by
  obtain ⟨F, f, hf, hF, hinv, hK, hcl⟩ :=
    M.exists_originalPants_reflection_homeomorph R C D.pants D.seed J hJ hJC
  obtain ⟨σ, hσ⟩ := D.exists_boundary_permutation F hK
  refine ⟨F, σ, ?_, hinv, hK, hcl, hσ⟩
  exact D.projection_square_of_discLift J F f hf hF

/-- The original intrinsic cuff projection has exactly the prescribed whole
global cuff image, using its actual cuff homeomorphism. -/
theorem OriginalFNIntrinsicPants.projection_image_cuff
    (D : OriginalFNIntrinsicPants M C globalCuff) (i : Fin 3) :
    D.projection '' range (D.cuff i).curve = range (globalCuff i).curve := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := (D.cuffMap i ⟨y, hy⟩).property
    rwa [D.cuffMap_val] at h
  · intro hx
    obtain ⟨y, hy⟩ := (D.cuffMap i).surjective ⟨x, hx⟩
    exact ⟨y.val, y.property, (D.cuffMap_val i y).symm.trans (congrArg Subtype.val hy)⟩

/-- The actual intrinsic-copy permutation induces precisely the given global
reflection on the corresponding whole cuff images. -/
theorem OriginalFNIntrinsicPants.reflection_boundary_labels
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (F : D.Extension ≃ₜ D.Extension) (σ : Equiv.Perm (Fin 3))
    (hproj : ∀ x, D.projection (F x) = J (D.projection x))
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (σ i)).curve)
    (i : Fin 3) : J '' range (globalCuff i).curve = range (globalCuff (σ i)).curve := by
  calc
    J '' range (globalCuff i).curve = J '' (D.projection '' range (D.cuff i).curve) :=
      congrArg (fun T => J '' T) (D.projection_image_cuff i).symm
    _ = ((J : X → X) ∘ D.projection) '' range (D.cuff i).curve := image_image _ _ _
    _ = (D.projection ∘ F) '' range (D.cuff i).curve :=
      congrArg (fun h => h '' range (D.cuff i).curve) (funext hproj).symm
    _ = D.projection '' (F '' range (D.cuff i).curve) :=
      (image_image (D.projection : D.Extension → X) (F : D.Extension → D.Extension) _).symm
    _ = D.projection '' range (D.cuff (σ i)).curve := congrArg (fun T => D.projection '' T) (hcopies i)
    _ = range (globalCuff (σ i)).curve := D.projection_image_cuff (σ i)

/-- In an actual FN realization, the given pants/cuff-preserving reflection
acts on each chosen intrinsic extension and permutes only copies with the
same prescribed global cuff image. Self-glued copies may be exchanged. -/
theorem OriginalFNRealization.exists_component_reflection
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJpants : ∀ a, J '' (D.component a).val = (D.component a).val)
    (hJcuffs : ∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve)
    (a : Fin (2 * g - 2)) :
    ∃ (F : (D.pants a).Extension ≃ₜ (D.pants a).Extension) (σ : Equiv.Perm (Fin 3)),
      (∀ x, (D.pants a).projection (F x) = J ((D.pants a).projection x)) ∧
      Function.Involutive F ∧ F '' (D.pants a).kernel = (D.pants a).kernel ∧
      F '' closure (D.pants a).kernel = closure (D.pants a).kernel ∧
      (∀ i, F '' range ((D.pants a).cuff i).curve = range ((D.pants a).cuff (σ i)).curve) ∧
      ∀ i, range (D.cuff (inc.copy.symm (a, σ i)).1).curve =
        range (D.cuff (inc.copy.symm (a, i)).1).curve := by
  obtain ⟨F, σ, hproj, hinv, hK, hcl, hcopies⟩ :=
    (D.pants a).exists_induced_reflection J hJ (hJpants a)
  refine ⟨F, σ, hproj, hinv, hK, hcl, hcopies, ?_⟩
  intro i
  exact ((D.pants a).reflection_boundary_labels J F σ hproj hcopies i).symm.trans
    (hJcuffs (inc.copy.symm (a, i)).1)

end LowDimensionalTopology.Geometry.Teichmuller
