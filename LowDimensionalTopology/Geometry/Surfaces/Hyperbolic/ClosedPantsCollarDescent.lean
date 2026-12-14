/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsGlobalCollar
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.CompactOpen

/-!
# Descending the actual collar contraction through original cuff gluing

Scaling a genuine collar toward depth zero respects the actual gluing
fibres: away from the original cut the projection is injective, and all
remaining identifications have depth zero. Quotient descent therefore
produces a genuine homotopy equivalence between the original cut and its
produced open collar neighborhood.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

section QuotientCollar
variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  (π : C(A, X)) (f : B → A) (c : B × Ico (0 : ℝ) 1 → A)
  (hc : TauCeti.IsCollar f c) (K : Set X)

/-- The actual projection of a whole collar into its image neighborhood. -/
def quotientCollarProjection : C(B × Ico (0 : ℝ) 1, π '' range c) where
  toFun p := ⟨π (c p), ⟨c p, ⟨p, rfl⟩, rfl⟩⟩
  continuous_toFun := (π.continuous.comp hc.isOpenEmbedding.continuous).subtype_mk _

/-- A saturated open collar descends by the unchanged quotient map. -/
theorem quotientCollarProjection_isQuotientMap
    (hπ : IsQuotientMap π) (hV : IsOpen (π '' range c))
    (hsat : π ⁻¹' (π '' range c) = range c) :
    IsQuotientMap (quotientCollarProjection π f c hc) := by
  let e : (B × Ico (0 : ℝ) 1) ≃ₜ π ⁻¹' (π '' range c) :=
    hc.isOpenEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hsat.symm)
  exact (hπ.restrictPreimage_isOpen hV).comp e.isQuotientMap

/-- Actual collar points project into the original cut precisely on the
zero slice. -/
theorem quotientCollarProjection_mem_cut_iff
    (hbd : range f = π ⁻¹' K) (p : B × Ico (0 : ℝ) 1) :
    (quotientCollarProjection π f c hc p).val ∈ K ↔ (p.2 : ℝ) = 0 := by
  change π (c p) ∈ K ↔ _
  rw [← mem_preimage, ← hbd]
  exact hc.apply_mem_range_iff

/-- Every gluing fibre of the collar is either one actual collar point
or entirely contained in the zero slice. -/
theorem quotientCollarProjection_fiber
    (hbd : range f = π ⁻¹' K)
    (hinj : ∀ a b, π a ∉ K → π b = π a → a = b)
    {p q : B × Ico (0 : ℝ) 1}
    (hpq : quotientCollarProjection π f c hc p = quotientCollarProjection π f c hc q) :
    p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
  by_cases hp : π (c p) ∈ K
  · right
    refine ⟨(quotientCollarProjection_mem_cut_iff π f c hc K hbd p).mp hp, ?_⟩
    apply (quotientCollarProjection_mem_cut_iff π f c hc K hbd q).mp
    exact (congrArg Subtype.val hpq) ▸ hp
  · left
    apply hc.isOpenEmbedding.injective
    exact hinj (c p) (c q) hp (congrArg Subtype.val hpq).symm

/-- Multiplication by a unit-interval parameter scales the actual collar
depth while retaining its actual boundary point. -/
def collarDepthScale (t : I) (p : B × Ico (0 : ℝ) 1) : B × Ico (0 : ℝ) 1 :=
  (p.1, ⟨(t : ℝ) * (p.2 : ℝ), mul_nonneg t.property.1 p.2.property.1,
    (mul_le_mul_of_nonneg_right t.property.2 p.2.property.1).trans_lt (by simpa using p.2.property.2)⟩)

/-- Actual depth scaling varies continuously in both variables. -/
theorem continuous_collarDepthScale :
    Continuous (fun p : I × (B × Ico (0 : ℝ) 1) => collarDepthScale p.1 p.2) := by
  exact continuous_snd.fst.prodMk (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd.snd)).subtype_mk _)

omit [TopologicalSpace B] in
/-- Scaling a zero-depth point fixes that actual collar point. -/
theorem collarDepthScale_eq_of_zero (t : I) (p : B × Ico (0 : ℝ) 1)
    (hp : (p.2 : ℝ) = 0) : collarDepthScale t p = p := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (t : ℝ) * (p.2 : ℝ) = p.2
  rw [hp, mul_zero]

/-- Scaling preserves every actual original projection fibre. -/
theorem quotientCollarProjection_scale_factors
    (hbd : range f = π ⁻¹' K)
    (hinj : ∀ a b, π a ∉ K → π b = π a → a = b)
    (t : I) {p q : B × Ico (0 : ℝ) 1}
    (hpq : quotientCollarProjection π f c hc p = quotientCollarProjection π f c hc q) :
    quotientCollarProjection π f c hc (collarDepthScale t p) =
      quotientCollarProjection π f c hc (collarDepthScale t q) := by
  rcases quotientCollarProjection_fiber π f c hc K hbd hinj hpq with h | ⟨hp, hq⟩
  · rw [h]
  · rw [collarDepthScale_eq_of_zero t p hp, collarDepthScale_eq_of_zero t q hq]
    exact hpq

/-- A quotient which identifies only original collar zero-slice points
produces a genuine homotopy equivalence from the original cut to its
actual open neighborhood. -/
def quotientCollarHomotopyEquiv
    (hπ : IsQuotientMap π) (hV : IsOpen (π '' range c))
    (hsat : π ⁻¹' (π '' range c) = range c)
    (hbd : range f = π ⁻¹' K)
    (hinj : ∀ a b, π a ∉ K → π b = π a → a = b) :
    K ≃ₕ ↥(π '' range c) := by
  let F := quotientCollarProjection π f c hc
  have hF : IsQuotientMap F := quotientCollarProjection_isQuotientMap π f c hc hπ hV hsat
  have hK : K ⊆ π '' range c := by
    intro x hx
    obtain ⟨a, rfl⟩ := hπ.surjective x
    exact mem_image_of_mem π (hc.range_subset_range (by rw [hbd]; exact hx))
  let j : C(K, π '' range c) := ContinuousMap.inclusion hK
  have hgK (p : B × Ico (0 : ℝ) 1) : π (f p.1) ∈ K := by
    have : f p.1 ∈ range f := mem_range_self p.1
    rw [hbd] at this
    exact this
  let g : C(B × Ico (0 : ℝ) 1, K) :=
    ⟨fun p => ⟨π (f p.1), hgK p⟩,
      (π.continuous.comp (hc.continuous.comp continuous_fst)).subtype_mk hgK⟩
  have hfactor : Function.FactorsThrough g F := by
    intro p q hpq
    rcases quotientCollarProjection_fiber π f c hc K hbd hinj hpq with h | ⟨hp, hq⟩
    · rw [h]
    · apply Subtype.ext
      have hp' : p.2 = ⟨0, by norm_num⟩ := Subtype.ext hp
      have hq' : q.2 = ⟨0, by norm_num⟩ := Subtype.ext hq
      have hval := congrArg Subtype.val hpq
      change π (c p) = π (c q) at hval
      have hpz : c p = f p.1 := by
        have he : p = (p.1, ⟨0, by norm_num⟩) := Prod.ext rfl hp'
        rw [he]
        exact hc.apply_zero p.1
      have hqz : c q = f q.1 := by
        have he : q = (q.1, ⟨0, by norm_num⟩) := Prod.ext rfl hq'
        rw [he]
        exact hc.apply_zero q.1
      change π (f p.1) = π (f q.1)
      exact (congrArg π hpz).symm.trans (hval.trans (congrArg π hqz))
  let r := hF.lift g hfactor
  have hr (p : B × Ico (0 : ℝ) 1) : r (F p) = g p :=
    congrArg (fun k : C(B × Ico (0 : ℝ) 1, K) => k p) (hF.lift_comp g hfactor)
  let pick := Function.surjInv hF.surjective
  have hpick : Function.RightInverse pick F := Function.rightInverse_surjInv hF.surjective
  let H : I × ↥(π '' range c) → ↥(π '' range c) :=
    fun z => F (collarDepthScale z.1 (pick z.2))
  have hH (t : I) (p : B × Ico (0 : ℝ) 1) :
      H (t, F p) = F (collarDepthScale t p) :=
    quotientCollarProjection_scale_factors π f c hc K hbd hinj t (hpick (F p))
  have hHcont : Continuous H := by
    apply hF.continuous_lift_prod_right
    have heq : (fun p : I × (B × Ico (0 : ℝ) 1) => H (p.1, F p.2)) =
        (fun p => F (collarDepthScale p.1 p.2)) := funext fun p => hH p.1 p.2
    rw [heq]
    exact F.continuous.comp continuous_collarDepthScale
  have hzero (p : B × Ico (0 : ℝ) 1) : F (collarDepthScale (0 : I) p) = j (g p) := by
    apply Subtype.ext
    change π (c (p.1, _)) = π (f p.1)
    have he : collarDepthScale (0 : I) p = (p.1, ⟨0, by norm_num⟩) := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      simp [collarDepthScale]
    change π (c (collarDepthScale (0 : I) p)) = π (f p.1)
    rw [he, hc.apply_zero]
  have hone (p : B × Ico (0 : ℝ) 1) : collarDepthScale (1 : I) p = p := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    simp [collarDepthScale]
  refine ⟨j, r, ?_, ?_⟩
  · have heq : r.comp j = ContinuousMap.id K := by
      apply ContinuousMap.ext
      intro x
      obtain ⟨p, hp⟩ := hF.surjective (j x)
      have hpzero : (p.2 : ℝ) = 0 :=
        (quotientCollarProjection_mem_cut_iff π f c hc K hbd p).mp
          (by rw [show (F p).val = x.val from congrArg Subtype.val hp]; exact x.property)
      have hgj : j (g p) = j x := by
        rw [← hzero p, collarDepthScale_eq_of_zero (0 : I) p hpzero, hp]
      have hgx : g p = x := by
        apply Subtype.ext
        exact congrArg (fun y : ↥(π '' range c) => y.val) hgj
      change r (j x) = x
      rw [← hp, hr, hgx]
    rw [heq]
  · refine ⟨⟨⟨H, hHcont⟩, ?_, ?_⟩⟩
    · intro v
      obtain ⟨p, rfl⟩ := hF.surjective v
      change H (0, F p) = j (r (F p))
      rw [hH, hzero, hr]
    · intro v
      obtain ⟨p, rfl⟩ := hF.surjective v
      change H (1, F p) = F p
      rw [hH, hone]

end QuotientCollar

open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))
  (seed : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, M.discCover ⁻¹' P.val)
  (W : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, HubbardCutCompletion M P.val (seed P))
  (hL : L.Finite) (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (hcompact : ∀ P : {P : Set X // P ∈ geodesicComplementComponents L}, IsCompact (closure P.val))

/-- The original finite geodesic cut is homotopy equivalent to its
produced actual open collar neighborhood, through its literal inclusion. -/
def geodesicCutCollarNeighborhoodHomotopyEquiv :
    ↥(⋃₀ L) ≃ₕ geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact :=
  quotientCollarHomotopyEquiv (geodesicCompletedCutProjection M L seed W)
    (geodesicCompletedBoundaryInclusion M L seed)
    (geodesicCompletedBoundaryCollar M L seed hL hdis hgeo hcompact)
    (geodesicCompletedBoundaryCollar_isCollar M L seed hL hdis hgeo hcompact) (⋃₀ L)
    (geodesicCompletedCutProjection_isQuotientMap M L seed W hL hdis hgeo hcompact)
    (isOpen_geodesicCutCollarNeighborhood M L seed W hL hdis hgeo hcompact)
    (geodesicCompletedBoundaryCollar_saturated M L seed W hL hdis hgeo hcompact)
    (geodesicCompletedBoundaryInclusion_range M L seed W hL hdis hgeo)
    (geodesicCompletedCutProjection_inj_off_cut M L seed W hL hdis hgeo)

/-- The homotopy equivalence retains each original geometric cut point. -/
theorem geodesicCutCollarNeighborhoodHomotopyEquiv_coe (x : ↥(⋃₀ L)) :
    (geodesicCutCollarNeighborhoodHomotopyEquiv M L seed W hL hdis hgeo hcompact x).val = x.val := rfl

end LowDimensionalTopology.Geometry.Surfaces
