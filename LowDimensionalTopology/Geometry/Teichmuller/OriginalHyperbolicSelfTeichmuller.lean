module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalTeichmullerStraightLineGeometryProof
public import LowDimensionalTopology.Geometry.Teichmuller.ConditionalInvariantStraightLine
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSelfNormalization

/-! Extract an actual normalized self map at an original hyperbolic minimum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
open Surfaces LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

local notation "QCPointR" => @TeichSpace X _ R.toRiemannAtlas.toChartedSpace
local notation "AutR" =>
  @SourceQCModular.Aut X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold
local notation "ModularR" =>
  @SourceQCModular.ModularGroup X _ R.toRiemannAtlas.toChartedSpace R.toRiemannAtlas.isManifold

/-- A positive minimum has exact double displacement in the original marked metric. -/
theorem minimizingPoint_displacement_square
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (γ : ModularR) (p : QCPointR) (hp : IsMinimizingPoint R γ p)
    (hpos : 0 < displacement R γ p) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    QCBookMetric.bookDistance p (γ ^ 2 • p) =
      2 * QCBookMetric.bookDistance p (γ • p) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
  obtain ⟨ℓ, hℓ, hpℓ, hinvariant⟩ :=
    exists_invariantLine_of_minimizingPoint_of_pos R hg hgenus
      (originalTeichmullerStraightLineGeometry_proved R hg hgenus) γ p hp hpos
  rcases invariantLine_reflection_or_orbit_minimum
      R hg hgenus γ p ℓ hℓ hpℓ hinvariant with ⟨c, hc⟩ | ⟨horbit, _⟩
  · have hfix : γ • ℓ (c / 2) = ℓ (c / 2) := by
      rw [hc]
      congr 1
      ring
    have hbound := (isMinimizingPoint_iff R γ p).mp hp (ℓ (c / 2))
    change displacement R γ p ≤ dist (ℓ (c / 2)) (γ • ℓ (c / 2)) at hbound
    rw [hfix, dist_self] at hbound
    exact False.elim ((not_le_of_gt hpos) hbound)
  · have hh := horbit 2
    change QCBookMetric.bookDistance p (γ ^ 2 • p) =
      (2 : ℝ) * QCBookMetric.bookDistance p (γ • p) at hh
    exact hh

/-- The minimum is represented on the same smooth oriented carrier by an
actual positive self-Teichmüller map, including its forced terminal differential. -/
theorem exists_normalized_self_teichmuller_of_isHyperbolic
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (a : AutR)
    (hhyper : letI := R.toRiemannAtlas.toChartedSpace
      letI := R.toRiemannAtlas.isManifold
      IsHyperbolic R (SourceQCModular.mk a)) :
    ∃ σ : PositiveComplexStructure R, ∃ f : X ≃ₜ X,
      ∃ q : HolomorphicQuadraticDifferential σ.surface.toRiemannAtlas, ∃ k : ℝ,
      0 < k ∧
      (letI := σ.surface.toRiemannAtlas.toChartedSpace;
        IsTeichmullerMap f (q : X → ℂ → ℂ)
          ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k) ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass a.val) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
  obtain ⟨hpositive, p, hp⟩ := hhyper
  obtain ⟨σ, rfl⟩ := PositiveComplexStructure.point_surjective hg hgenus p
  let γ : ModularR := SourceQCModular.mk a
  let δ : ModularR := γ⁻¹
  have hpδ : IsMinimizingPoint R δ σ.point := by
    apply (isMinimizingPoint_iff R δ σ.point).mpr
    intro z
    change displacement R γ⁻¹ σ.point ≤ displacement R γ⁻¹ z
    rw [displacement_inv, displacement_inv]
    exact (isMinimizingPoint_iff R γ σ.point).mp hp z
  have hpos : 0 < displacement R δ σ.point := by
    change 0 < displacement R γ⁻¹ σ.point
    rw [displacement_inv, ← hp]
    exact hpositive
  have hdouble := minimizingPoint_displacement_square R hg hgenus δ σ.point hpδ hpos
  let m := σ.marked.toSource
  let n := SourceReferenceChange.marked a.val.symm (s28q_isQCRS_symm a.property) m
  let o := SourceReferenceChange.marked a.val.symm (s28q_isQCRS_symm a.property) n
  have hm : m.marking = Homeomorph.refl X := σ.identity_map
  have hn : n.marking = a.val := by
    ext x
    change m.marking (a.val x) = a.val x
    rw [hm]
    rfl
  have ho : o.marking = a.val.trans a.val := by
    ext x
    change n.marking (a.val x) = a.val (a.val x)
    rw [hn]
    rfl
  have hmclass : (Quot.mk _ m : QCPointR) = σ.point := rfl
  have hnclass : (Quot.mk _ n : QCPointR) = δ • σ.point := rfl
  have hoclass : (Quot.mk _ o : QCPointR) = δ ^ 2 • σ.point := by
    rw [pow_two, mul_smul]
    rfl
  have hmnpos : 0 < QCBookMetric.bookDistance (Quot.mk _ m : QCPointR) (Quot.mk _ n) := hpos
  have hmn : (Quot.mk _ m : QCPointR) ≠ Quot.mk _ n := by
    intro heq
    have hz := congrArg (QCBookMetric.bookDistance (Quot.mk _ m : QCPointR)) heq
    have hself : QCBookMetric.bookDistance (Quot.mk _ m : QCPointR) (Quot.mk _ m) = 0 :=
      (QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)).dist_self _
    rw [hself] at hz
    linarith
  obtain ⟨F⟩ := PositiveMarkedTeichmullerMap.exists_of_ne hg (R.hasSourceGenus hgenus) m n hmn
  have hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass (F.map : X ≃ₜ X))
      (ContinuousMap.ofClass a.val) := by
    have hh := F.compatible
    change ContinuousMap.Homotopic
      (ContinuousMap.ofClass ((m.marking : X ≃ₜ X).trans (F.map : X ≃ₜ X)))
      (ContinuousMap.ofClass (n.marking : X ≃ₜ X)) at hh
    rw [hm, hn] at hh
    exact hh
  let G : PositiveMarkedTeichmullerMap n o :=
    { map := F.map
      initial := F.initial
      terminal := F.terminal
      parameter := F.parameter
      isTeich := F.isTeich
      parameter_pos := F.parameter_pos
      compatible := by
        change ContinuousMap.Homotopic
          (ContinuousMap.ofClass ((n.marking : X ≃ₜ X).trans (F.map : X ≃ₜ X)))
          (ContinuousMap.ofClass (o.marking : X ≃ₜ X))
        rw [hn, ho]
        exact hhom.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass a.val)) }
  have hstep : QCBookMetric.bookDistance (Quot.mk _ n : QCPointR) (Quot.mk _ o) =
      QCBookMetric.bookDistance (Quot.mk _ m : QCPointR) (Quot.mk _ n) := by
    rw [hmclass, hnclass, hoclass, pow_two, mul_smul]
    exact SourceQCModular.bookDistance_smul δ σ.point (δ • σ.point)
  have hlong : QCBookMetric.bookDistance (Quot.mk _ m : QCPointR) (Quot.mk _ o) =
      2 * QCBookMetric.bookDistance (Quot.mk _ m : QCPointR) (Quot.mk _ n) := by
    rw [hmclass, hoclass, hnclass]
    exact hdouble
  have hmo : (Quot.mk _ m : QCPointR) ≠ Quot.mk _ o := by
    intro heq
    have hz := congrArg (QCBookMetric.bookDistance (Quot.mk _ m : QCPointR)) heq
    have hself : QCBookMetric.bookDistance (Quot.mk _ m : QCPointR) (Quot.mk _ m) = 0 :=
      (QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)).dist_self _
    rw [hself, hlong] at hz
    linarith
  obtain ⟨H, hmap, hparameter, _⟩ := F.product_of_triangle hg (R.hasSourceGenus hgenus) G hmo
    (by rw [hstep, hlong]; ring)
  have hsquare : IsTeichmullerMap (F.map.trans F.map) H.initial H.terminal H.parameter := by
    have hh := H.isTeich
    rw [hmap] at hh
    exact hh
  have hterminal := teichmullerSelf_terminal_of_sharp_square F.isTeich hsquare
    F.parameter_pos hparameter
  let q : HolomorphicQuadraticDifferential σ.surface.toRiemannAtlas := ⟨F.initial, F.isTeich.initial⟩
  refine ⟨σ, F.map, q, F.parameter, F.parameter_pos, ?_, hhom⟩
  have hF := F.isTeich
  rw [hterminal] at hF
  exact hF

end LowDimensionalTopology.Geometry.Teichmuller.NativeMinimizers
