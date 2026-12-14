/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FillingLiftQuantitativeDiameter
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FillingLengthFromLiftBound

/-! A uniform explicit length comparison using fixed filling classes, for every closed marked target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
variable (M : HyperbolicSurfaceModel R.toRiemannSurface)
local notation "G₀" => OriginalClosedGeodesic M

theorem filling_length_le (F : Finset (A₀)) (hfill : ∀ a, ∃ b ∈ F, 0 < ι a b)
    (ℓ : (A₀) → ℝ)
    (hlen : ∀ q : G₀, Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : C₀, range c.val = range q.curve → ℓ c.freeClass = q.length.toReal)
    (a : A₀) :
    ℓ a ≤ 2 * ((∑ b ∈ F, (ι a b : ℝ)) + 1) * (∑ b ∈ F, ℓ b) := by
  classical
  let := R.t2Space
  let := R.compactSpace
  choose q c hq hc he using choose_simple_representative R hg hR M
  have hl (b : A₀) : ℓ b = (q b).length.toReal := by
    simpa only [he] using hlen (q b) (hq b) (c b) (hc b)
  have hpos (b : A₀) : 0 ≤ ℓ b := (hl b).symm ▸ ENNReal.toReal_nonneg
  have hsum : 0 ≤ ∑ b ∈ F, ℓ b := Finset.sum_nonneg fun b _ => hpos b
  by_cases ha : a ∈ F
  · have hi : 0 ≤ ∑ b ∈ F, (ι a b : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact (Finset.single_le_sum (fun b _ => hpos b) ha).trans
      (le_mul_of_one_le_left hsum (by linarith))
  let L := F.image (fun b => range (q b).curve)
  have hgeo : ∀ C ∈ L, ∃ r : G₀,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = C := by
    intro C hC
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨q b, hq b, rfl⟩
  have hno (e : C₀) : ¬ range e.val ⊆ (⋃₀ (L : Set (Set X)))ᶜ := by
    intro hs
    obtain ⟨b, hb, h⟩ := hfill e.freeClass
    have hd : range e.val ∩ range (c b).val = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hs hx.1 (mem_sUnion.mpr ⟨_, Finset.mem_image_of_mem _ hb, hc b ▸ hx.2⟩)
    have hu := geometricIntersectionNumber_le R hg hR hGeom _ _ e (c b) rfl (he b)
      (hd.symm ▸ finite_empty)
    rw [hd, ncard_empty] at hu
    exact h.not_ge hu
  have hb := M.uniform_lift_bound_by_total_length R F q L rfl hgeo hno
  have hL : ⋃₀ (L : Set (Set X)) = ⋃ b ∈ F, range (q b).curve := by
    ext x
    simp [L]
  simp_rw [hL, ← hl] at hb
  have hneq (b : A₀) (h : b ∈ F) : range (q a).curve ≠ range (q b).curve := by
    intro hd
    have heq := (c a).freeClass_eq_of_range_eq (c b) ((hc a).trans (hd.trans (hc b).symm))
    rw [he, he] at heq
    exact ha (heq.symm ▸ h)
  let T := ⋃ b ∈ F, range (q b).curve
  have hf : (range (q a).curve ∩ T).Finite := by
    unfold T
    simp only [inter_iUnion]
    exact F.finite_toSet.biUnion fun b h => (q a).finite_inter_of_trace_ne (q b) (hneq b h)
  have heq (b : A₀) (h : b ∈ F) :
      (range (q a).curve ∩ range (q b).curve).ncard = ι a b := by
    simpa only [he] using (q a).intersection_ncard_eq_geometricIntersectionNumber R hg hR hGeom
      (q b) (hq a) (hq b) (hneq b h) (c a) (c b) (hc a) (hc b)
  have hcard : (range (q a).curve ∩ T).ncard ≤ ∑ b ∈ F, ι a b :=
    (ncard_inter_finset_union_le_sum _ F (fun b => range (q b).curve)).trans
      (Finset.sum_le_sum fun b h => (heq b h).le)
  rw [hl a]
  apply ((q a).length_le_of_uniform_lift_complement_bound (hq a) T hf _
    (mul_nonneg (by norm_num) hsum) hb).trans
  rw [mul_right_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ hsum
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_sum] at hc'
  gcongr

end LowDimensionalTopology.Geometry.Surfaces
