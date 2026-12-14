module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingUniversalCover

/-!
# Actual holonomy of the original Nielsen double development

Right translation of genuine frames commutes with the actual left transition
cocycle. Covering uniqueness identifies deck translates of the constructed frame
lift, giving a genuine analytic-isometry holonomy representation. No global
injectivity or surjectivity of development is presupposed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

/-- Right multiplication of an actual flat frame commutes with every left transition. -/
def OriginalBorderedHyperbolicInput.developingFrameRightMul (k : NielsenDevelopingFrame)
    (z : input.DevelopingSpace) : input.DevelopingSpace :=
  ⟨z.proj, (show NielsenDevelopingFrame from z.snd) * k⟩

theorem OriginalBorderedHyperbolicInput.developingFrameRightMul_localTriv
    (i : input.DoubleChartIndex) (k : NielsenDevelopingFrame) (z : input.DevelopingSpace) :
    (input.developingFrameBundleCore.localTriv i (input.developingFrameRightMul k z)).2 =
      (input.developingFrameBundleCore.localTriv i z).2 * k := by
  change input.developingFrameChange (input.developingFrameBundleCore.indexAt z.proj) i z.proj *
    ((show NielsenDevelopingFrame from z.snd) * k) =
      (input.developingFrameChange (input.developingFrameBundleCore.indexAt z.proj) i z.proj *
        (show NielsenDevelopingFrame from z.snd)) * k
  exact (mul_assoc _ _ _).symm

theorem OriginalBorderedHyperbolicInput.developingFrameRightMul_continuous
    (k : NielsenDevelopingFrame) : Continuous (input.developingFrameRightMul k) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := input.developingFrameBundleCore.indexAt z.proj
  let t := input.developingFrameBundleCore.localTriv i
  have hz : z.proj ∈ t.baseSet := input.developingFrameBundleCore.mem_baseSet_at z.proj
  apply t.continuousAt_of_comp_left
  · exact input.developingProjection_isCoveringMap.continuous.continuousAt
  · exact hz
  have hmul : Continuous (fun p : (BoundaryDouble S (U : Set S)ᶜ) × NielsenDevelopingFrame =>
      (p.1, p.2 * k)) :=
    continuous_fst.prodMk ((continuous_of_discreteTopology
      (f := fun v : NielsenDevelopingFrame => v * k)).comp continuous_snd)
  have heq : t ∘ input.developingFrameRightMul k =
      (fun p : (BoundaryDouble S (U : Set S)ᶜ) × NielsenDevelopingFrame => (p.1, p.2 * k)) ∘ t := by
    funext w
    apply Prod.ext rfl
    exact input.developingFrameRightMul_localTriv i k w
  rw [heq]
  exact hmul.continuousAt.comp (t.toOpenPartialHomeomorph.continuousAt hz)

theorem OriginalBorderedHyperbolicInput.developingFrameRightMul_transitive
    (z w : input.DevelopingSpace) (h : input.developingProjection z = input.developingProjection w) :
    ∃ k : NielsenDevelopingFrame, input.developingFrameRightMul k z = w := by
  rcases z with ⟨x, v⟩
  rcases w with ⟨y, w⟩
  change x = y at h
  subst y
  refine ⟨(show NielsenDevelopingFrame from v)⁻¹ * (show NielsenDevelopingFrame from w), ?_⟩
  change (⟨x, (show NielsenDevelopingFrame from v) *
    ((show NielsenDevelopingFrame from v)⁻¹ * (show NielsenDevelopingFrame from w))⟩ :
      input.DevelopingSpace) = ⟨x, w⟩
  exact congrArg (fun u : NielsenDevelopingFrame => (⟨x, u⟩ : input.DevelopingSpace))
    (mul_inv_cancel_left (show NielsenDevelopingFrame from v) (show NielsenDevelopingFrame from w))

theorem OriginalBorderedHyperbolicInput.developingEvaluation_rightMul
    (k : NielsenDevelopingFrame) (z : input.DevelopingSpace) :
    input.developingEvaluation (input.developingFrameRightMul k z) =
      (developingFrameHomeomorph k).symm (input.developingEvaluation z) := by
  change (developingFrameHomeomorph ((show NielsenDevelopingFrame from z.snd) * k)).symm _ = _
  rw [map_mul]
  rfl

/-- For every actual universal deck map, the frame lift changes by one fixed
right frame translation on the entire connected universal covering space. -/
theorem OriginalBorderedHyperbolicInput.doubleDevelopingFrameLift_deck
    (δ : @deck input.doubleUniversalCover.space (BoundaryDouble S (U : Set S)ᶜ)
      input.doubleUniversalCover.topology input.doubleUniversalCover.projection) :
    ∃ k : NielsenDevelopingFrame, ∀ z,
      input.doubleDevelopingFrameLift (δ.val z) =
        input.developingFrameRightMul k (input.doubleDevelopingFrameLift z) := by
  let C := input.doubleUniversalCover
  let := C.topology
  let := C.surface.connectedSpace
  let F := input.doubleDevelopingFrameLift
  let a := input.doubleDevelopingAnchor
  have hpF (z : C.space) : input.developingProjection (F z) = C.projection z :=
    congrFun input.doubleDevelopingFrameLift_commutes z
  have hδ (z : C.space) : C.projection (δ.val z) = C.projection z := congrFun δ.property z
  obtain ⟨k, hk⟩ := input.developingFrameRightMul_transitive (F a) (F (δ.val a))
    ((hpF a).trans ((hδ a).symm.trans (hpF (δ.val a)).symm))
  refine ⟨k, ?_⟩
  have heq : (F ∘ δ.val) = (input.developingFrameRightMul k ∘ F) := by
    apply input.developingProjection_isCoveringMap.eq_of_comp_eq
      (F.continuous.comp δ.val.continuous) ((input.developingFrameRightMul_continuous k).comp F.continuous)
    · funext z
      exact (hpF (δ.val z)).trans ((hδ z).trans (hpF z).symm)
    · exact hk.symm
  exact congrFun heq

/-- The resulting genuine analytic isometry acts equivariantly on the actual development.
No injectivity or surjectivity of the development is used. -/
theorem OriginalBorderedHyperbolicInput.doubleDevelopingMap_deck_exists
    (δ : @deck input.doubleUniversalCover.space (BoundaryDouble S (U : Set S)ᶜ)
      input.doubleUniversalCover.topology input.doubleUniversalCover.projection) :
    ∃ g : halfPlaneAnalyticIsometryGroup, ∀ z,
      input.doubleDevelopingMap (δ.val z) = g.val (input.doubleDevelopingMap z) := by
  obtain ⟨k, hk⟩ := input.doubleDevelopingFrameLift_deck δ
  refine ⟨(show halfPlaneAnalyticIsometryGroup from k)⁻¹, ?_⟩
  intro z
  change input.developingEvaluation (input.doubleDevelopingFrameLift (δ.val z)) =
    (developingFrameHomeomorph k).symm (input.developingEvaluation (input.doubleDevelopingFrameLift z))
  rw [hk z]
  exact input.developingEvaluation_rightMul k (input.doubleDevelopingFrameLift z)

/-- The actual open image of the development distinguishes global analytic isometries. -/
theorem OriginalBorderedHyperbolicInput.doubleDevelopingMap_isometry_ext
    (g h : halfPlaneAnalyticIsometryGroup)
    (heq : ∀ z, g.val (input.doubleDevelopingMap z) = h.val (input.doubleDevelopingMap z)) : g = h := by
  let := input.doubleUniversalCover.topology
  let := input.doubleUniversalCover.simplyConnected
  have hU : IsOpen (range input.doubleDevelopingMap) :=
    input.doubleDevelopingMap_isLocalHomeomorph.isOpenMap.isOpen_range
  have hne : (range input.doubleDevelopingMap).Nonempty :=
    ⟨input.doubleDevelopingMap input.doubleDevelopingAnchor, input.doubleDevelopingAnchor, rfl⟩
  have hf : (g.val : ℍ → ℍ) = h.val := g.property.2.eq_of_eqOn_open h.property.2 hU hne (by
    rintro _ ⟨z, rfl⟩
    exact heq z)
  exact Subtype.ext (Homeomorph.ext (congrFun hf))

def OriginalBorderedHyperbolicInput.doubleDevelopingHolonomyIsometry
    (δ : @deck input.doubleUniversalCover.space (BoundaryDouble S (U : Set S)ᶜ)
      input.doubleUniversalCover.topology input.doubleUniversalCover.projection) :
    halfPlaneAnalyticIsometryGroup :=
  Classical.choose (input.doubleDevelopingMap_deck_exists δ)

theorem OriginalBorderedHyperbolicInput.doubleDevelopingHolonomyIsometry_apply
    (δ : @deck input.doubleUniversalCover.space (BoundaryDouble S (U : Set S)ᶜ)
      input.doubleUniversalCover.topology input.doubleUniversalCover.projection)
    (z : input.doubleUniversalCover.space) :
    input.doubleDevelopingMap (δ.val z) =
      (input.doubleDevelopingHolonomyIsometry δ).val (input.doubleDevelopingMap z) :=
  Classical.choose_spec (input.doubleDevelopingMap_deck_exists δ) z

/-- Holonomy of the actual universal development. The image consists of genuine
analytic hyperbolic isometries; faithfulness is not asserted before global development. -/
def OriginalBorderedHyperbolicInput.doubleDevelopingHolonomy :
    (@deck input.doubleUniversalCover.space (BoundaryDouble S (U : Set S)ᶜ)
      input.doubleUniversalCover.topology input.doubleUniversalCover.projection) →*
        halfPlaneAnalyticIsometryGroup where
  toFun := input.doubleDevelopingHolonomyIsometry
  map_one' := by
    apply input.doubleDevelopingMap_isometry_ext
    intro z
    exact (input.doubleDevelopingHolonomyIsometry_apply 1 z).symm
  map_mul' δ ε := by
    apply input.doubleDevelopingMap_isometry_ext
    intro z
    calc
      (input.doubleDevelopingHolonomyIsometry (δ * ε)).val (input.doubleDevelopingMap z) =
          input.doubleDevelopingMap (δ.val (ε.val z)) :=
        (input.doubleDevelopingHolonomyIsometry_apply (δ * ε) z).symm
      _ = (input.doubleDevelopingHolonomyIsometry δ).val
          (input.doubleDevelopingMap (ε.val z)) := input.doubleDevelopingHolonomyIsometry_apply δ _
      _ = (input.doubleDevelopingHolonomyIsometry δ).val
          ((input.doubleDevelopingHolonomyIsometry ε).val (input.doubleDevelopingMap z)) :=
        congrArg (input.doubleDevelopingHolonomyIsometry δ).val
          (input.doubleDevelopingHolonomyIsometry_apply ε z)

end LowDimensionalTopology.Geometry.Surfaces
