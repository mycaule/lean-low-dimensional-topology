/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFinitePantsQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnalyticCuffGluing

/-! The finite quotient on literal closed geodesic pants cores. Its
boundary pairings are the actual collar maps, and the finite-piece topology
proves compactness and Hausdorff separation. A closed-surface atlas and a
smooth reference marking are separate construction steps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius TauCeti.UpperHalfPlane

section OneCore
variable {Y : Type} [TopologicalSpace Y] {R : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} (U : Set Y) (q : OriginalClosedGeodesic M)
    (htrace : range q.curve ⊆ closure U)

theorem original_cuff_period_mem_trace (t : AddCircle (1 : ℝ)) :
    q.periodic.lift t ∈ range q.curve := by
  induction t using QuotientAddGroup.induction_on with
  | H t => exact ⟨t, rfl⟩

/-- The original single-period cuff parametrization in the literal closed
core. Neither the curve nor its ambient topology is replaced. -/
def originalPantsCuffParameter : C(AddCircle (1 : ℝ), closure U) where
  toFun t := ⟨q.periodic.lift t, htrace (original_cuff_period_mem_trace q t)⟩
  continuous_toFun := by
    have hc : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → Y) :=
      continuous_coinduced_dom.2 q.continuous
    exact hc.subtype_mk _

/-- The core-subspace cuff trace and the actual original geometric trace
are homeomorphic by the same underlying points. -/
def originalPantsCuffTraceHomeomorph : range (originalPantsCuffParameter U q htrace) ≃ₜ
    range q.curve := by
  have hImage : (Subtype.val : closure U → Y) '' range (originalPantsCuffParameter U q htrace) =
      range q.curve := by
    ext x
    constructor
    · rintro ⟨z, ⟨t, rfl⟩, rfl⟩
      exact original_cuff_period_mem_trace q t
    · rintro ⟨t, rfl⟩
      exact ⟨originalPantsCuffParameter U q htrace (t : AddCircle (1 : ℝ)),
        mem_range_self _, rfl⟩
  exact ((IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : closure U → Y)).homeomorphImage
    (range (originalPantsCuffParameter U q htrace))).trans (Homeomorph.setCongr hImage)

theorem originalPantsCuffParameter_injective
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y)) :
    Function.Injective (originalPantsCuffParameter U q htrace) := by
  intro t u htu
  exact hq (congrArg Subtype.val htu)
end OneCore

section Family
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))

include hdis in
theorem originalPantsCuffParameter_disjoint (a : Fin (2 * g - 2)) :
    Pairwise (fun i k : Fin 3 => Disjoint
      (range (originalPantsCuffParameter (U a) (q a i) (htrace a i)))
      (range (originalPantsCuffParameter (U a) (q a k) (htrace a k)))) := by
  intro i k hik
  apply disjoint_left.mpr
  rintro x ⟨t, ht⟩ ⟨u, hu⟩
  have hx : x.val ∈ range (q a i).curve := by
    rw [← ht]
    exact original_cuff_period_mem_trace (q a i) t
  have hy : x.val ∈ range (q a k).curve := by
    rw [← hu]
    exact original_cuff_period_mem_trace (q a k) u
  exact disjoint_left.mp (hdis a hik) hx hy

variable (H : ∀ j : Fin (3 * g - 3),
  range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
    range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)

/-- Restrict the SAME original cuff map to the literal closed core
subspaces, without changing its point values. -/
def originalPantsCoreBoundaryMap (j : Fin (3 * g - 3)) :
    range (originalPantsCuffParameter (U (inc.copy (j, 0)).1)
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (htrace _ _)) ≃ₜ
    range (originalPantsCuffParameter (U (inc.copy (j, 1)).1)
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (htrace _ _)) :=
  (originalPantsCuffTraceHomeomorph _ _ _).trans
    ((H j).trans (originalPantsCuffTraceHomeomorph _ _ _).symm)

/-- The concrete quotient relation on the finite disjoint union of the
actual closed cores and the actual literal cuff maps. -/
def originalGeodesicPantsGluingSetoid : Setoid (Σ a, closure (U a)) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  exact finitePantsGluingSetoid inc (fun a => closure (U a))
    (fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i))
    (fun a i => originalPantsCuffParameter_injective _ _ _ (hsimple a i))
    (originalPantsCuffParameter_disjoint R M U q htrace hdis)
    (originalPantsCoreBoundaryMap inc R M U q htrace H)

/-- Given actual compact cores and their actual simple disjoint cuffs,
the produced finite quotient is compact Hausdorff. Self-gluing is allowed. -/
theorem originalGeodesicPantsGluing_compact_t2
    (hcompact : ∀ a, IsCompact (closure (U a))) :
    CompactSpace (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) ∧
      T2Space (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let (a : Fin (2 * g - 2)) : CompactSpace (closure (U a)) :=
    isCompact_iff_compactSpace.mp (hcompact a)
  exact finitePantsGluing_compact_t2 inc (fun a => closure (U a))
    (fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i))
    (fun a i => originalPantsCuffParameter_injective _ _ _ (hsimple a i))
    (originalPantsCuffParameter_disjoint R M U q htrace hdis)
    (originalPantsCoreBoundaryMap inc R M U q htrace H)

/-- Each actual source cuff point is identified with the exact value of
the supplied original target cuff homeomorphism. -/
theorem originalGeodesicPantsGluing_pairs_boundary
    (j : Fin (3 * g - 3)) (z : range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve) :
    Quotient.mk (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)
      ⟨(inc.copy (j, 0)).1, ⟨z.val, htrace _ _ z.property⟩⟩ =
    Quotient.mk (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)
      ⟨(inc.copy (j, 1)).1, ⟨(H j z).val, htrace _ _ (H j z).property⟩⟩ := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let e₀ := originalPantsCuffTraceHomeomorph (U (inc.copy (j, 0)).1)
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (htrace _ _)
  have hpair := finitePantsGluing_pairs_boundary inc (fun a => closure (U a))
    (fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i))
    (fun a i => originalPantsCuffParameter_injective _ _ _ (hsimple a i))
    (originalPantsCuffParameter_disjoint R M U q htrace hdis)
    (originalPantsCoreBoundaryMap inc R M U q htrace H) j (e₀.symm z)
  let e₁ := originalPantsCuffTraceHomeomorph (U (inc.copy (j, 1)).1)
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (htrace _ _)
  have h₀ : (e₀.symm z).val = (⟨z.val, htrace _ _ z.property⟩ : closure (U (inc.copy (j, 0)).1)) := by
    apply Subtype.ext
    change (e₀ (e₀.symm z)).val = z.val
    exact congrArg (fun w : range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve => w.val)
      (e₀.apply_symm_apply z)
  have h₁ : (originalPantsCoreBoundaryMap inc R M U q htrace H j (e₀.symm z)).val =
      (⟨(H j z).val, htrace _ _ (H j z).property⟩ : closure (U (inc.copy (j, 1)).1)) := by
    apply Subtype.ext
    change (e₁.symm (H j (e₀ (e₀.symm z)))).val.val = (H j z).val
    rw [e₀.apply_symm_apply]
    exact congrArg Subtype.val (e₁.apply_symm_apply (H j z))
  simpa only [originalGeodesicPantsGluingSetoid, h₀, h₁] using hpair
end Family

/-- Actual equal-length cuffs on finite compact original pants cores
produce, for every prescribed real collar shift, an actual compact
Hausdorff pants quotient. The boundary maps and their entire analytic
collar extensions are constructed, not assumed. -/
theorem exists_original_finite_geodesic_pants_quotient
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (hcompact : ∀ a, IsCompact (closure (U a)))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (hlen : ∀ j, (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length)
    (shifts : Fin (3 * g - 3) → ℝ) :
    ∃ H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve,
      (∀ j, let q₀ := q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2
        let q₁ := q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2
        ∃ (B C : PSL(2, ℝ))
          (hB : ∀ u : ℝ, (M (inc.copy (j, 0)).1).halfPlaneCover
            (B⁻¹ • geodesicLine 1 u) ∈ q₀.tubularNeighborhood (collarHalfWidth q₀.length.toReal))
          (G : q₀.tubularNeighborhood (collarHalfWidth q₀.length.toReal) ≃ₜ
            q₁.tubularNeighborhood (collarHalfWidth q₁.length.toReal))
          (hGtrace : G '' {x | x.val ∈ range q₀.curve} = {y | y.val ∈ range q₁.curve}),
          RiemannAnalyticMap q₀.collarAtlas q₁.collarAtlas G ∧
          (∀ u : ℝ, (G ⟨(M (inc.copy (j, 0)).1).halfPlaneCover
            (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
              (M (inc.copy (j, 1)).1).halfPlaneCover
                (C⁻¹ • geodesicLine 1 (shifts j - u))) ∧
          H j = q₀.boundaryHomeomorphOfCollar q₁ G hGtrace) ∧
      CompactSpace (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) ∧
      T2Space (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) := by
  classical
  have hcollar (j : Fin (3 * g - 3)) :=
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).exists_analytic_collar_gluing
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2)
      (hsimple _ _) (hsimple _ _) (hlen j)
  choose B C hB hparameter using hcollar
  have hmap (j : Fin (3 * g - 3)) := hparameter j (shifts j)
  choose G hGanalytic hGtrace hGclock using hmap
  let H (j : Fin (3 * g - 3)) :=
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)
  refine ⟨H, fun j => ⟨B j, C j, hB j, G j, hGtrace j, hGanalytic j, hGclock j, rfl⟩, ?_⟩
  exact originalGeodesicPantsGluing_compact_t2 inc R M U q htrace hsimple hdis H hcompact

end LowDimensionalTopology.Geometry.Teichmuller
