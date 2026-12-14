/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.StarQuotientRelation

/-! Real SL transport for the original half-plane covers of a tagged
family of hyperbolic surfaces. All lifts of a point are included. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

variable {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    {R : ∀ i, RiemannSurface (X i)} (M : ∀ i, HyperbolicSurfaceModel (R i))
    {Y : Type} (p : (Σ i, X i) → Y)

/-- A native matrix transport between every pair of original lifts, with
the actual full projection equality on a neighborhood of the first lift. -/
def NativeHalfPlaneFiberGerm (x y : Σ i, X i) : Prop :=
  ∀ u : ℍ, (M x.1).halfPlaneCover u = x.2 →
    ∀ v : ℍ, (M y.1).halfPlaneCover v = y.2 →
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, A • u = v ∧
        (fun w : ℍ => p ⟨y.1, (M y.1).halfPlaneCover (A • w)⟩) =ᶠ[𝓝 u]
          (fun w : ℍ => p ⟨x.1, (M x.1).halfPlaneCover w⟩)

/-- Equal native fibers supply their actual deck matrix, including the
whole covering identity rather than only one pointwise equation. -/
theorem NativeHalfPlaneFiberGerm.refl (x : Σ i, X i) :
    NativeHalfPlaneFiberGerm M p x x := by
  intro u hu v hv
  obtain ⟨A, hA⟩ := ((M x.1).halfPlaneCover_eq_iff_exists_deck u v).mp (hu.trans hv.symm)
  refine ⟨A.val, hA, Eventually.of_forall ?_⟩
  intro w
  dsimp only
  rw [((M x.1).mem_halfPlaneDeckGroup A.val).mp A.property w]

/-- The same middle original cover is used to compose matrix germs. -/
theorem NativeHalfPlaneFiberGerm.trans {x y z : Σ i, X i}
    (hxy : NativeHalfPlaneFiberGerm M p x y)
    (hyz : NativeHalfPlaneFiberGerm M p y z) : NativeHalfPlaneFiberGerm M p x z := by
  intro u hu w hw
  obtain ⟨v, hv⟩ := (M y.1).halfPlaneCover_surjective y.2
  obtain ⟨A, hA, hAg⟩ := hxy u hu v hv
  obtain ⟨B, hB, hBg⟩ := hyz v hv w hw
  refine ⟨B * A, by rw [mul_smul, hA, hB], ?_⟩
  have hcont : Tendsto (fun t : ℍ => A • t) (𝓝 u) (𝓝 v) := by
    rw [← hA]
    exact (continuous_const_smul A).continuousAt
  filter_upwards [hAg, hcont.eventually hBg] with t hat hbt
  simpa only [mul_smul] using hbt.trans hat

/-- Actual native face transports propagate to every equal fiber on an
open neighborhood covering the entire literal star quotient. -/
theorem exists_native_halfPlane_star_neighborhood
    (G : StarGlue (Σ i, X i)) (q : (Σ i, X i) → G.M) (hq : G.QuotientConditions q)
    (hedge : ∀ l, ∀ x ∈ G.d l,
      ∀ᶠ z in 𝓝 x, NativeHalfPlaneFiberGerm M q z (G.f l z)) :
    ∃ s : Set (Σ i, X i), IsOpen s ∧ G.K ⊆ s ∧ IsLocalHomeomorphOn q s ∧ q '' s = univ ∧
      ∀ x ∈ s, ∀ y ∈ s, q x = q y → NativeHalfPlaneFiberGerm M q x y := by
  let (i : I) : T2Space (X i) := (R i).t2Space
  exact exists_star_quotient_relation_neighborhood G q hq (NativeHalfPlaneFiberGerm M q)
    (fun {_ _ _} h₁ h₂ => NativeHalfPlaneFiberGerm.trans M q h₁ h₂)
    (fun _ _ => Eventually.of_forall (fun z => NativeHalfPlaneFiberGerm.refl M q z)) hedge

end LowDimensionalTopology.Geometry.Surfaces
