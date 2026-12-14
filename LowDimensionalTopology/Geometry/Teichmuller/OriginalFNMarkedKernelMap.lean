/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! The actual full marked transport maps open intrinsic kernels exactly.
The given three-cuff census and closed-cuff images determine the entire
frontier, and openness identifies each open kernel as its complement in
the original closed carrier. No geometric certificate is added. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- The actual intrinsic three-cuff census covers the entire original
kernel frontier, with no additional frontier or closure certificate. -/
theorem OriginalFNIntrinsicPants.frontier_eq_iUnion_cuff
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {C : Set X} {cuff : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C cuff) :
    frontier D.kernel = ⋃ i : Fin 3, range (D.cuff i).curve := by
  ext x
  constructor
  · intro hx
    have hcomp : connectedComponentIn (frontier D.kernel) x ∈ range (fun i => range (D.cuff i).curve) := by
      rw [D.frontier_census]
      exact ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hcomp
    change range (D.cuff i).curve = connectedComponentIn (frontier D.kernel) x at hi
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [hi]
    exact mem_connectedComponentIn hx
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hcomp : range (D.cuff i).curve ∈ range (fun i => range (D.cuff i).curve) := mem_range_self i
    rw [D.frontier_census] at hcomp
    obtain ⟨y, _hy, he⟩ := hcomp
    rw [← he] at hi
    exact connectedComponentIn_subset _ _ hi

/-- The original closed-kernel homeomorphism in a full marked transport
also maps precisely the actual open kernels. The full cuff census and the
specified closed-cuff images determine the frontiers; openness then
identifies each open kernel with that frontier's relative complement. -/
theorem OriginalFNMarkedTransport.closureMap_image_kernel
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D) (a : Fin (2 * g - 2)) :
    (t.closureMap a) '' {x : closure (D₀.pants a).kernel | x.val ∈ (D₀.pants a).kernel} =
      {x : closure (D.pants a).kernel | x.val ∈ (D.pants a).kernel} := by
  have hf (x : closure (D₀.pants a).kernel) :
      ((t.closureMap a) x).val ∈ frontier (D.pants a).kernel ↔
        x.val ∈ frontier (D₀.pants a).kernel := by
    constructor
    · intro hx
      rw [(D.pants a).frontier_eq_iUnion_cuff] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hm : (t.closureMap a) x ∈ (t.closureMap a) ''
          {y : closure (D₀.pants a).kernel | y.val ∈ range ((D₀.pants a).cuff i).curve} := by
        rw [t.closure_cuff a i]
        exact hi
      obtain ⟨y, hy, he⟩ := hm
      have he' : y = x := (t.closureMap a).injective he
      rw [he'] at hy
      rw [(D₀.pants a).frontier_eq_iUnion_cuff]
      exact mem_iUnion.mpr ⟨i, hy⟩
    · intro hx
      rw [(D₀.pants a).frontier_eq_iUnion_cuff] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hm : (t.closureMap a) x ∈ (t.closureMap a) ''
          {y : closure (D₀.pants a).kernel | y.val ∈ range ((D₀.pants a).cuff i).curve} :=
        mem_image_of_mem (t.closureMap a) hi
      rw [t.closure_cuff a i] at hm
      rw [(D.pants a).frontier_eq_iUnion_cuff]
      exact mem_iUnion.mpr ⟨i, hm⟩
  have hopen₀ : IsOpen (D₀.pants a).kernel := isOpen_pantsNielsenKernel _ _ _ (D₀.pants a).pants
  have hopen : IsOpen (D.pants a).kernel := isOpen_pantsNielsenKernel _ _ _ (D.pants a).pants
  have hk₀ (x : closure (D₀.pants a).kernel) :
      x.val ∈ (D₀.pants a).kernel ↔ x.val ∉ frontier (D₀.pants a).kernel := by
    rw [frontier, hopen₀.interior_eq]
    simp only [mem_sdiff, x.property, true_and, not_not]
  have hk (x : closure (D.pants a).kernel) :
      x.val ∈ (D.pants a).kernel ↔ x.val ∉ frontier (D.pants a).kernel := by
    rw [frontier, hopen.interior_eq]
    simp only [mem_sdiff, x.property, true_and, not_not]
  have him (x : closure (D₀.pants a).kernel) :
      ((t.closureMap a) x).val ∈ (D.pants a).kernel ↔ x.val ∈ (D₀.pants a).kernel := by
    rw [hk, hk₀, hf]
  apply subset_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (him x).mpr hx
  · intro y hy
    refine ⟨(t.closureMap a).symm y, ?_, (t.closureMap a).apply_symm_apply y⟩
    apply (him ((t.closureMap a).symm y)).mp
    rwa [(t.closureMap a).apply_symm_apply]

end LowDimensionalTopology.Geometry.Teichmuller
