/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The `orientableWord_entry` proof is adapted from The PaperLib contributors,
PaperLib/Topology/SurfaceMappingClass/PolygonQuotientModel.lean at
google-deepmind/formal-papers commit e40841e338ca701766205118b02a9f4339ceef94
(Apache 2.0). The remaining bridge compares the project's original disk
identifications with that source's actual polygon-word identifications.
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
public import
  LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceBridge
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleBoundary

/-!
# The original closed handle model and PaperLib's Baer surface

The genus witness in this project already contains an actual homeomorphism
to the circular commutator polygon. We compare its generating boundary
relations with the polygon-word quotient used by PaperLib. This constructs
the homeomorphism to the particular `TauCeti.UpperHalfPlane.HyperbolicSurface`
on which the equivariant Baer theorem is proved, without a classification
assumption or any change to the original topology.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Metric Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

namespace PaperLibBaer

open Homeomorph.MappingClassGroup

private theorem orientableWord_entry (g : ℕ) (k : Fin (4 * g)) :
    (orientableWord g)[k.val]'(by rw [orientableWord_length]; exact k.2) =
      if k.val % 4 = 0 then (2 * (k.val / 4), true)
      else if k.val % 4 = 1 then (2 * (k.val / 4) + 1, true)
      else if k.val % 4 = 2 then (2 * (k.val / 4), false)
      else (2 * (k.val / 4) + 1, false) := by
  have hlen : ∀ m : ℕ, ((List.range m).flatMap fun i ↦
      [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]).length = 4 * m := by
    intro m
    simp [List.length_flatMap, List.map_const', mul_comm]
  have hget {l₁ l₂ : List (ℕ × Bool)} (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length) :
      l₁[i]'hi = l₂[i]'(h ▸ hi) := by
    subst h
    rfl
  have haux : ∀ (m : ℕ) (j : Fin (4 * m)),
      ((List.range m).flatMap fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)])[j.val]'(by
          rw [hlen m]; exact j.2) =
        if j.val % 4 = 0 then (2 * (j.val / 4), true)
        else if j.val % 4 = 1 then (2 * (j.val / 4) + 1, true)
        else if j.val % 4 = 2 then (2 * (j.val / 4), false)
        else (2 * (j.val / 4) + 1, false) := by
    intro m
    induction m with
    | zero => intro j; exact Fin.elim0 j
    | succ m ih =>
      intro j
      have hflat : ((List.range (m + 1)).flatMap fun i ↦
          [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) =
          ((List.range m).flatMap fun i ↦
            [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) ++
          [(2 * m, true), (2 * m + 1, true), (2 * m, false), (2 * m + 1, false)] := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine (hget hflat j.val (by rw [hlen (m + 1)]; exact j.2)).trans ?_
      by_cases hlt : j.val < 4 * m
      · rw [List.getElem_append_left (by rw [hlen m]; exact hlt)]
        exact ih ⟨j.val, hlt⟩
      · rw [List.getElem_append_right (by rw [hlen m]; omega)]
        simp only [hlen m]
        have hq : j.val / 4 = m := by omega
        have hmod : j.val - 4 * m = 0 ∨ j.val - 4 * m = 1 ∨
            j.val - 4 * m = 2 ∨ j.val - 4 * m = 3 := by omega
        rcases hmod with h | h | h | h <;>
          simp [h, hq, show j.val % 4 = j.val - 4 * m by omega]
  exact (hget (orientableWord_def g) k.val
    (by rw [orientableWord_length]; exact k.2)).trans (haux g k)

private theorem polygonArc_eq_original (g : ℕ)
    (k : Fin (orientableWord g).length) (t : I) :
    polygonArc (orientableWord g).length k t =
      handleBoundaryPoint (((k.val : ℝ) + t.val) / (4 * (g : ℝ))) := by
  rw [polygonArc_eq_circlePt]
  apply Subtype.ext
  rw [polygonCirclePt_val]
  simp only [orientableWord_length, Nat.cast_mul, Nat.cast_ofNat]
  rfl

private theorem original_a_to_word {g : ℕ} (t : I) (i : Fin g) :
    polygonRel (orientableWord g)
      (handleBoundaryPoint ((4 * (i.val : ℝ) + t.val) / (4 * (g : ℝ))))
      (handleBoundaryPoint ((4 * (i.val : ℝ) + 3 - t.val) / (4 * (g : ℝ)))) := by
  rw [polygonRel_def]
  let k : Fin (orientableWord g).length := ⟨4 * i.val, by
    rw [orientableWord_length]; omega⟩
  let l : Fin (orientableWord g).length := ⟨4 * i.val + 2, by
    rw [orientableWord_length]; omega⟩
  have hk := orientableWord_entry g ⟨4 * i.val, by omega⟩
  have hl := orientableWord_entry g ⟨4 * i.val + 2, by omega⟩
  have hk' : (orientableWord g)[k.val] = (2 * i.val, true) := by
    simpa [k] using hk
  have hl' : (orientableWord g)[l.val] = (2 * i.val, false) := by
    simpa [l, show (4 * i.val + 2) / 4 = i.val by omega] using hl
  refine ⟨k, l, t, by intro h; have := congrArg Fin.val h; dsimp [k, l] at this; omega,
    by rw [hk', hl'], ?_, ?_⟩
  · rw [polygonArc_eq_original]
    simp [k]
  · rw [hk', hl']
    simp only [Bool.true_eq_false, ↓reduceIte, polygonArc_eq_original, flipUnit_val]
    congr 1
    dsimp [l]
    push_cast
    ring

private theorem original_b_to_word {g : ℕ} (t : I) (i : Fin g) :
    polygonRel (orientableWord g)
      (handleBoundaryPoint ((4 * (i.val : ℝ) + 1 + t.val) / (4 * (g : ℝ))))
      (handleBoundaryPoint ((4 * (i.val : ℝ) + 4 - t.val) / (4 * (g : ℝ)))) := by
  rw [polygonRel_def]
  let k : Fin (orientableWord g).length := ⟨4 * i.val + 1, by
    rw [orientableWord_length]; omega⟩
  let l : Fin (orientableWord g).length := ⟨4 * i.val + 3, by
    rw [orientableWord_length]; omega⟩
  have hk := orientableWord_entry g ⟨4 * i.val + 1, by omega⟩
  have hl := orientableWord_entry g ⟨4 * i.val + 3, by omega⟩
  have hk' : (orientableWord g)[k.val] = (2 * i.val + 1, true) := by
    simpa [k, show (4 * i.val + 1) / 4 = i.val by omega] using hk
  have hl' : (orientableWord g)[l.val] = (2 * i.val + 1, false) := by
    simpa [l, show (4 * i.val + 3) / 4 = i.val by omega] using hl
  refine ⟨k, l, t, by intro h; have := congrArg Fin.val h; dsimp [k, l] at this; omega,
    by rw [hk', hl'], ?_, ?_⟩
  · rw [polygonArc_eq_original]
    simp [k]
  · rw [hk', hl']
    simp only [Bool.true_eq_false, ↓reduceIte, polygonArc_eq_original, flipUnit_val]
    congr 1
    dsimp [l]
    push_cast
    ring

private theorem word_to_original {g : ℕ}
    {x y : closedBall (0 : ℂ) 1} (h : polygonRel (orientableWord g) x y) :
    Relation.EqvGen (CanonicalHandleIdent g) x y := by
  rw [polygonRel_def] at h
  rcases h with ⟨k, l, t, hne, hlab, hx, hy⟩
  have hlen : (orientableWord g).length = 4 * g := orientableWord_length g
  let i : Fin (4 * g) := k.cast hlen
  let j : Fin (4 * g) := l.cast hlen
  have hi := orientableWord_entry g i
  have hj := orientableWord_entry g j
  have hival : i.val = k.val := rfl
  have hjval : j.val = l.val := rfl
  have hkval : (orientableWord g)[k.val] = (orientableWord g)[i.val]'(by
      rw [hlen]; exact i.2) := rfl
  have hlval : (orientableWord g)[l.val] = (orientableWord g)[j.val]'(by
      rw [hlen]; exact j.2) := rfl
  have hkne : i.val ≠ j.val := fun he => hne (Fin.ext he)
  have hmods : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
  have hjmods : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  rw [hkval, hlval, hi, hj] at hlab hy
  rcases hmods with hmod | hmod | hmod | hmod <;>
    rcases hjmods with hjmod | hjmod | hjmod | hjmod <;>
    simp [hmod, hjmod] at hlab hy
  all_goals try omega
  all_goals
    let a : Fin g := ⟨i.val / 4, by have := i.2; omega⟩
    have hquot : i.val / 4 = j.val / 4 := by omega
    have hix : (i.val : ℝ) = 4 * (a.val : ℝ) + ((i.val % 4 : ℕ) : ℝ) := by
      exact_mod_cast (show i.val = 4 * a.val + i.val % 4 by dsimp [a]; omega)
    have hjx : (j.val : ℝ) = 4 * (a.val : ℝ) + ((j.val % 4 : ℕ) : ℝ) := by
      exact_mod_cast (show j.val = 4 * a.val + j.val % 4 by dsimp [a]; omega)
    rw [hy, hx]
    simp only [polygonArc_eq_original, ← hival, ← hjval, hix, hjx, hmod, hjmod,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, flipUnit_val]
    first
    | guard_hyp hmod : i.val % 4 = 0
      convert Relation.EqvGen.rel _ _ (CanonicalHandleIdent.a t a) using 1
      congr 1
      ring
    | guard_hyp hmod : i.val % 4 = 1
      convert Relation.EqvGen.rel _ _ (CanonicalHandleIdent.b t a) using 1
      congr 1
      ring
    | guard_hyp hmod : i.val % 4 = 2
      have hrel := (Relation.EqvGen.rel _ _ (CanonicalHandleIdent.a (flipUnit t) a)).symm
      simp only [flipUnit_val] at hrel
      convert hrel using 1
      congr 1
      ring
    | guard_hyp hmod : i.val % 4 = 3
      have hrel := (Relation.EqvGen.rel _ _ (CanonicalHandleIdent.b (flipUnit t) a)).symm
      simp only [flipUnit_val] at hrel
      convert hrel using 1
      congr 1
      ring

private theorem original_word_eqv_iff (g : ℕ) (x y : closedBall (0 : ℂ) 1) :
    Relation.EqvGen (CanonicalHandleIdent g) x y ↔
      Relation.EqvGen (polygonRel (orientableWord g)) x y := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      cases hab with
      | a t i => exact Relation.EqvGen.rel _ _ (original_a_to_word t i)
      | b t i => exact Relation.EqvGen.rel _ _ (original_b_to_word t i)
    | refl a => exact Relation.EqvGen.refl a
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  · intro h
    induction h with
    | rel a b hab => exact word_to_original hab
    | refl a => exact Relation.EqvGen.refl a
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The two literal commutator disk quotients have the same point fibers. -/
def originalPolygonHomeomorphWord (g : ℕ) :
    HandlePresentation.PolygonQuotient g ≃ₜ PolygonQuotient (orientableWord g) :=
  homeomorphOfQuotientMaps
    (q₁ := HandlePresentation.projection g)
    (q₂ := polygonQuotientMk (orientableWord g))
    isQuotientMap_quot_mk (isQuotientMap_polygonQuotientMk _) fun x y ↦ by
      rw [polygonQuotientMk_eq_iff]
      exact (⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩ :
        Quot.mk (CanonicalHandleIdent g) x = Quot.mk (CanonicalHandleIdent g) y ↔
          Relation.EqvGen (CanonicalHandleIdent g) x y).trans (original_word_eqv_iff g x y)

/-- The original positive-genus polygon is homeomorphic to the exact standard
surface used by PaperLib's equivariant Baer theorem. -/
def originalPolygonHomeomorphHyperbolicSurface {g : ℕ} (hg : 2 ≤ g) :
    HandlePresentation.PolygonQuotient g ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg := by
  letI : NeZero g := ⟨by omega⟩
  exact (originalPolygonHomeomorphWord g).trans
    (TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg)

end PaperLibBaer

/-- A genuine genus witness supplies the original closed surface's
homeomorphism to the particular PaperLib model, without a new premise. -/
def originalHomeomorphPaperLibHyperbolicSurface
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    X ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg := by
  let e : X ≃ₜ CanonicalHandleSurface g := Classical.choice hgenus
  cases g with
  | zero => omega
  | succ g =>
    exact e.trans (PaperLibBaer.originalPolygonHomeomorphHyperbolicSurface hg)

/-- The same original genus witness also supplies a homeomorphism to the
distinct regular-polygon surface used by PaperLib's geodesic straightening
theorems. The explicit bridge between its two models is retained. -/
def originalHomeomorphPaperLibGeodesicSurface
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    X ≃ₜ TopologicalSpace.HyperbolicSurface g hg :=
  (originalHomeomorphPaperLibHyperbolicSurface R hg hgenus).trans
    (TopologicalSpace.hyperbolicSurfaceEquivRealization g hg).symm

end LowDimensionalTopology.Geometry.Teichmuller
