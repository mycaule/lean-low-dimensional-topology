/- Adapted from https://github.com/TauCetiProject/TauCeti
Commit: d91980bdc255e6e50506be147ad9bcb88eb9fcc0
Original file: TauCeti/AlgebraicTopology/FundamentalGroup/Homeomorph.lean
Local adaptation: project-local import paths and compatibility names for the
earlier `TauCeti.FundamentalGroup` namespace; see External/PaperLib/NOTICE.md. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Category.Grp.Basic
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.FundamentalGroup.Basic
-- Match the pinned upstream TauCeti package elaboration setting.
set_option autoImplicit true


/-!
# The fundamental group is a homeomorphism invariant

Mathlib records the homomorphism `FundamentalGroup.map` induced by a continuous map and the
variant `FundamentalGroup.mapOfEq` that adjusts the target basepoint along an equality, but it
stops short of packaging a homeomorphism as an *isomorphism* of fundamental groups. This file
supplies that: a homeomorphism `e : X ≃ₜ Y` induces a group isomorphism
`π₁(X, x) ≃* π₁(Y, e x)`, and more generally `π₁(X, x) ≃* π₁(Y, y)` whenever `e x = y`.

The forward map is the basepoint-adjusted induced map `FundamentalGroup.mapOfEq` of `e` and the
inverse is that of `e.symm`. `TauCeti.AlgebraicTopology.FundamentalGroup.Basic` records the
composition and identity transport laws for `mapOfEq`, which also serve as the general transport
facts for basepoint-adjusted induced maps.

For a subspace `S` of a subspace `C` of `X`, the canonical homeomorphism between the preimage of
`S` in `C` and `S` itself commutes, on fundamental groups, with the inclusions of nested subspaces
and with the inclusion into `C`. These two naturality squares let a fundamental-group diagram of
subspaces of `C` be transported to the corresponding subspaces of `X`.

Transporting a fundamental-group computation across a homeomorphism computes the fundamental
group of a space identified with an already-known one: for example the fundamental group of the
unit circle `Circle ⊆ ℂ` is read off from the additive-circle computation through Mathlib's
`AddCircle.homeomorphCircle`, and that of the real projective line from the circle.

## Main declarations

* `FundamentalGroup.homeomorphMulEquivOfEq`: `π₁(X, x) ≃* π₁(Y, y)` from `e : X ≃ₜ Y`
  with `e x = y`.
* `FundamentalGroup.homeomorphMulEquiv`: `π₁(X, x) ≃* π₁(Y, e x)`.
* `TauCeti.FundamentalGroup.subspace_inclusion_square`: naturality for nested inclusions.
* `TauCeti.FundamentalGroup.subspace_subtypeVal_square`: naturality for subtype inclusion.
-/

public section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- A homeomorphism `e : X ≃ₜ Y` carrying `x` to `y` induces an isomorphism of fundamental groups
`π₁(X, x) ≃* π₁(Y, y)`. The forward map is `FundamentalGroup.mapOfEq` of `e`; the inverse is
`FundamentalGroup.mapOfEq` of `e.symm`. -/
noncomputable def homeomorphMulEquivOfEq (e : X ≃ₜ Y) (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y where
  __ := mapOfEq (e : C(X, Y)) h
  invFun := mapOfEq (e.symm : C(Y, X)) (e.symm_apply_eq.mpr h.symm)
  left_inv := mapOfEq_mapOfEq_of_comp_eq_id _ _ h _ e.symm_comp_toContinuousMap
  right_inv := mapOfEq_mapOfEq_of_comp_eq_id _ _ _ h e.toContinuousMap_comp_symm

@[simp]
theorem homeomorphMulEquivOfEq_apply (e : X ≃ₜ Y) (h : e x = y) (p : FundamentalGroup X x) :
    homeomorphMulEquivOfEq e h p = mapOfEq (e : C(X, Y)) h p :=
  (rfl)

@[simp]
theorem homeomorphMulEquivOfEq_symm_apply (e : X ≃ₜ Y) (h : e x = y)
    (q : FundamentalGroup Y y) : (homeomorphMulEquivOfEq e h).symm q =
      mapOfEq (e.symm : C(Y, X)) (e.symm_apply_eq.mpr h.symm) q :=
  (rfl)

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism of fundamental groups
`π₁(X, x) ≃* π₁(Y, e x)`. -/
noncomputable def homeomorphMulEquiv (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  homeomorphMulEquivOfEq e rfl

@[simp]
theorem homeomorphMulEquiv_apply (e : X ≃ₜ Y) (x : X) (p : FundamentalGroup X x) :
    homeomorphMulEquiv e x p = mapOfEq (e : C(X, Y)) rfl p :=
  (rfl)

@[simp]
theorem homeomorphMulEquiv_symm_apply (e : X ≃ₜ Y) (x : X) (q : FundamentalGroup Y (e x)) :
    (homeomorphMulEquiv e x).symm q =
      mapOfEq (e.symm : C(Y, X)) (e.symm_apply_apply x) q :=
  (rfl)

end FundamentalGroup

namespace TauCeti

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

section Subspace

open CategoryTheory Set

/-- Inclusions between nested subspaces commute on fundamental groups after the canonical
homeomorphisms that forget the containing subspace. -/
theorem subspace_inclusion_square {C S T : Set X}
    (hTC : T ⊆ C) (hST : S ⊆ T) (x : X) (hxS : x ∈ S) :
    let S' : Set C := Subtype.val ⁻¹' S
    let T' : Set C := Subtype.val ⁻¹' T
    let eS : S' ≃ₜ S := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun s hs => ⟨⟨s, hTC (hST hs)⟩, rfl⟩)
    let eT : T' ≃ₜ T := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun t ht => ⟨⟨t, hTC ht⟩, rfl⟩)
    let x' : C := ⟨x, hTC (hST hxS)⟩
    GrpCat.ofHom (FundamentalGroup.map
        (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T')) ⟨x', hxS⟩) ≫
        (FundamentalGroup.homeomorphMulEquivOfEq eT rfl).toGrpIso.hom =
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl).toGrpIso.hom ≫
        GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.inclusion hST) ⟨x, hxS⟩) := by
  intro S' T' eS eT x'
  apply GrpCat.ext
  intro p
  -- Pin the group carriers before unfolding the categorical wrappers: composition simp
  -- cannot infer them through the homeomorphism-induced isomorphisms at nested subtypes.
  change FundamentalGroup.homeomorphMulEquivOfEq eT rfl
      (FundamentalGroup.map (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T'))
        (⟨x', hxS⟩ : S') p) =
    FundamentalGroup.map (ContinuousMap.inclusion hST) ⟨x, hxS⟩
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl p)
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply,
    FundamentalGroup.homeomorphMulEquivOfEq_apply,
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T')),
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.inclusion hST)]
  exact (FundamentalGroup.mapOfEq_comp (eT : C(T', T))
    (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T')) rfl rfl p).trans
    ((FundamentalGroup.mapOfEq_congr
      (f₂ := (ContinuousMap.inclusion hST).comp (eS : C(S', S)))
      (by ext z; rfl) _ _ p).trans
      (FundamentalGroup.mapOfEq_comp (ContinuousMap.inclusion hST)
        (eS : C(S', S)) rfl rfl p).symm)

/-- Inclusion of a nested subspace into its ambient subspace factors through the canonical
homeomorphism that forgets one subtype layer. -/
theorem subspace_subtypeVal_square {C S : Set X}
    (hSC : S ⊆ C) (x : X) (hxS : x ∈ S) :
    let S' : Set C := Subtype.val ⁻¹' S
    let eS : S' ≃ₜ S := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun s hs => ⟨⟨s, hSC hs⟩, rfl⟩)
    let x' : C := ⟨x, hSC hxS⟩
    GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.subtypeVal S') ⟨x', hxS⟩) =
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl).toGrpIso.hom ≫
        GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.inclusion hSC) ⟨x, hxS⟩) := by
  intro S' eS x'
  apply GrpCat.ext
  intro p
  -- As in the overlap square, expose the induced maps after fixing their group carriers.
  change FundamentalGroup.map (ContinuousMap.subtypeVal S') ⟨x', hxS⟩ p =
    FundamentalGroup.map (ContinuousMap.inclusion hSC) ⟨x, hxS⟩
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl p)
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply,
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.inclusion hSC),
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.subtypeVal S')]
  -- The canonical homeomorphism forgets the outer subtype, so composing it with
  -- inclusion is definitionally the subtype-value map.
  exact (FundamentalGroup.mapOfEq_comp (ContinuousMap.inclusion hSC)
    (eS : C(S', S)) rfl rfl p).symm

end Subspace

/-! ### Compatibility with the project's earlier TauCeti namespace

The pinned upstream moved these declarations into the root `FundamentalGroup`
namespace. Keep the existing project consumers on their original full names,
with exactly the same statements and the same induced maps.
-/

section Compatibility

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X} {y : Y} {z : Z}

/-- Compatibility name for composition of basepoint-adjusted induced maps. -/
theorem mapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) (hf : f x = y) (hg : g y = z)
    (p : _root_.FundamentalGroup X x) :
    _root_.FundamentalGroup.mapOfEq g hg (_root_.FundamentalGroup.mapOfEq f hf p) =
      _root_.FundamentalGroup.mapOfEq (g.comp f)
        (show (g.comp f) x = z by rw [ContinuousMap.comp_apply, hf, hg]) p :=
  _root_.FundamentalGroup.mapOfEq_comp g f hf hg p

/-- Compatibility name for the induced identity map. -/
@[simp]
theorem mapOfEq_id (h : (ContinuousMap.id X) x = x) (p : _root_.FundamentalGroup X x) :
    _root_.FundamentalGroup.mapOfEq (ContinuousMap.id X) h p = p :=
  _root_.FundamentalGroup.mapOfEq_id h p

/-- Compatibility name for reflexive basepoint transport. -/
@[simp]
theorem mapOfEq_rfl (f : C(X, Y)) :
    _root_.FundamentalGroup.mapOfEq f (rfl : f x = f x) = _root_.FundamentalGroup.map f x :=
  _root_.FundamentalGroup.mapOfEq_rfl f

/-- Compatibility name for independence of the basepoint equality proof. -/
theorem mapOfEq_congr {f₁ f₂ : C(X, Y)} (hfe : f₁ = f₂) (h₁ : f₁ x = y) (h₂ : f₂ x = y)
    (p : _root_.FundamentalGroup X x) :
    _root_.FundamentalGroup.mapOfEq f₁ h₁ p = _root_.FundamentalGroup.mapOfEq f₂ h₂ p :=
  _root_.FundamentalGroup.mapOfEq_congr hfe h₁ h₂ p

/-- Compatibility name for the induced maps of a retraction. -/
theorem mapOfEq_mapOfEq_of_comp_eq_id (g : C(Y, X)) (f : C(X, Y)) (hf : f x = y) (hg : g y = x)
    (hgf : g.comp f = ContinuousMap.id X) (p : _root_.FundamentalGroup X x) :
    _root_.FundamentalGroup.mapOfEq g hg (_root_.FundamentalGroup.mapOfEq f hf p) = p :=
  _root_.FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id g f hf hg hgf p

/-- The earlier namespace for the same homeomorphism-induced group equivalence. -/
noncomputable abbrev homeomorphMulEquivOfEq (e : X ≃ₜ Y) (h : e x = y) :
    _root_.FundamentalGroup X x ≃* _root_.FundamentalGroup Y y :=
  _root_.FundamentalGroup.homeomorphMulEquivOfEq e h

@[simp]
theorem homeomorphMulEquivOfEq_apply (e : X ≃ₜ Y) (h : e x = y) (p : _root_.FundamentalGroup X x) :
    homeomorphMulEquivOfEq e h p = _root_.FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ h p :=
  _root_.FundamentalGroup.homeomorphMulEquivOfEq_apply e h p

@[simp]
theorem homeomorphMulEquivOfEq_symm_apply (e : X ≃ₜ Y) (h : e x = y)
    (q : _root_.FundamentalGroup Y y) : (homeomorphMulEquivOfEq e h).symm q =
      _root_.FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩
        (show e.symm y = x by rw [← h, e.symm_apply_apply]) q :=
  _root_.FundamentalGroup.homeomorphMulEquivOfEq_symm_apply e h q

/-- The earlier namespace for the same equivalence at the image basepoint. -/
noncomputable abbrev homeomorphMulEquiv (e : X ≃ₜ Y) (x : X) :
    _root_.FundamentalGroup X x ≃* _root_.FundamentalGroup Y (e x) :=
  _root_.FundamentalGroup.homeomorphMulEquiv e x

@[simp]
theorem homeomorphMulEquiv_apply (e : X ≃ₜ Y) (x : X) (p : _root_.FundamentalGroup X x) :
    homeomorphMulEquiv e x p =
      _root_.FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ rfl p :=
  _root_.FundamentalGroup.homeomorphMulEquiv_apply e x p

@[simp]
theorem homeomorphMulEquiv_symm_apply (e : X ≃ₜ Y) (x : X) (q : _root_.FundamentalGroup Y (e x)) :
    (homeomorphMulEquiv e x).symm q =
      _root_.FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x) q :=
  _root_.FundamentalGroup.homeomorphMulEquiv_symm_apply e x q

end Compatibility

end FundamentalGroup

end TauCeti
