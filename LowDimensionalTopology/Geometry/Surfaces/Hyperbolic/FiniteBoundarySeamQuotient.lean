/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.OpenAIMath.BlockQuotientTopology
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFinitePantsQuotient

/-! Actual two-sector tilings construct local quotient maps for the literal
finite boundary-pairing quotient. The star-cover and the identification of
its transitive relation with the original two-point relation are proved,
rather than supplied as quotient-chart hypotheses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
namespace LowDimensionalTopology.Geometry.Teichmuller
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

section
variable {I B Z : Type} [Finite I] [TopologicalSpace B] [CompactSpace B]
    [TopologicalSpace Z] [T2Space Z]
    (K : Set Z) (hK : IsClosed K)
    (f : I → C(B, K)) (hf : Function.Injective (fun p : I × B => f p.1 p.2))
    (σ : I → I) (hσ : Function.Involutive σ)
    (F : I → Z → Z)
    (hF : ∀ i t, F i (f i t).val = (f (σ i) t).val)

/-- The actual finite face gluing, on the original closed ambient set. -/
def finiteBoundarySeamGlue : StarGlue Z where
  K := K
  closedK := hK
  Label := I
  d i := range (fun t : B => (f i t).val)
  sub i := by rintro _ ⟨t, rfl⟩; exact (f i t).property
  closed i := (isCompact_range (continuous_subtype_val.comp (f i).continuous)).isClosed
  f := F
  reverse := by
    rintro i x ⟨t, rfl⟩
    refine ⟨σ i, ⟨t, (hF i t).symm⟩, ?_⟩
    rw [hF, hF, hσ]

variable {K hK f hf σ hσ F hF}

include hf in
private theorem finiteBoundarySeamGlue_face_unique (i : I) (t : B) (j : I) :
    (f i t).val ∈ (finiteBoundarySeamGlue K hK f σ hσ F hF).d j ↔ j = i := by
  constructor
  · rintro ⟨u, hu⟩
    have he : (j, u) = (i, t) := hf (Subtype.ext hu)
    exact congrArg Prod.fst he
  · rintro rfl
    exact mem_range_self t

/-- The star transitive relation is exactly the specified original
pairing; the construction adds no new identifications. -/
theorem finiteBoundarySeamGlue_rel_iff (x y : K) :
    (finiteBoundarySeamGlue K hK f σ hσ F hF).Rel x.val y.val ↔
      (finiteBoundaryPairingSetoid f hf σ hσ).r x y := by
  let G := finiteBoundarySeamGlue K hK f σ hσ F hF
  constructor
  · intro h
    have step : ∀ {a b : Z}, G.Edge a b → ∀ ha : a ∈ K, ∀ hb : b ∈ K,
        (finiteBoundaryPairingSetoid f hf σ hσ).r ⟨a, ha⟩ ⟨b, hb⟩ := by
      rintro a b ⟨i, ⟨t, rfl⟩, rfl⟩ ha hb
      exact Or.inr ⟨i, t, rfl, Subtype.ext (hF i t)⟩
    have lift : ∀ {a b : Z}, G.Rel a b → ∀ ha : a ∈ K, ∀ hb : b ∈ K,
        (finiteBoundaryPairingSetoid f hf σ hσ).r ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact Or.inl rfl
      | @tail b c hab hbc ih =>
        intro ha hc
        have hb : b ∈ K := by
          rcases hbc with ⟨i, hi, _⟩
          exact G.sub i hi
        exact (finiteBoundaryPairingSetoid f hf σ hσ).trans (ih ha hb) (step hbc hb hc)
    exact lift h x.property y.property
  · rintro (he | ⟨i, t, rfl, rfl⟩)
    · exact he ▸ Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨i, mem_range_self t, hF i t⟩

/-- The quotient used by the star proof is homeomorphic, by identical
representatives, to the literal finite boundary-pairing quotient. -/
def finiteBoundarySeamGlue_quotientHomeomorph :
    (finiteBoundarySeamGlue K hK f σ hσ F hF).M ≃ₜ
      Quotient (finiteBoundaryPairingSetoid f hf σ hσ) :=
  Homeomorph.Quotient.congrRight (finiteBoundarySeamGlue_rel_iff (hK := hK) (hF := hF))

include hf in
/-- Interior singletons and actual paired two-sector neighborhoods give
the star cover required by the quotient theorem. -/
theorem finiteBoundarySeamGlue_full
    (hσne : ∀ i, σ i ≠ i)
    (hcensus : ∀ x ∈ K, x ∈ interior K ∨ ∃ i t, x = (f i t).val)
    (hfront : ∀ i t, (f i t).val ∉ interior K)
    (hlh : ∀ i t, LocalHomeomorphismAt (F i) (f i t).val)
    (hleft : ∀ i t, ∀ᶠ z in 𝓝 (f i t).val, F (σ i) (F i z) = z)
    (htile : ∀ i t, ∀ᶠ z in 𝓝 (f i t).val,
      (z ∈ K ∨ F i z ∈ K) ∧
        (z ∈ K → F i z ∈ K → z ∈ range (fun u : B => (f i u).val))) :
    (finiteBoundarySeamGlue K hK f σ hσ F hF).Full := by
  let G := finiteBoundarySeamGlue K hK f σ hσ F hF
  intro x hx
  rcases hcensus x hx with hi | ⟨i, t, rfl⟩
  · apply StarGlue.Centers.hasStar (StarGlue.Centers.singleton (G := G) hi ?_) rfl
    rintro i ⟨t, rfl⟩
    exact hfront i t hi
  · have hy : ∀ j, F i (f i t).val ∈ G.d j ↔ j = σ i := by
      rw [hF]
      exact finiteBoundarySeamGlue_face_unique (hf := hf) (hF := hF) (σ i) t
    exact (StarGlue.Centers.pair (G := G) (hσne i).symm
      (finiteBoundarySeamGlue_face_unique (hf := hf) (hF := hF) i t) hy
      (hlh i t) (hleft i t) (htile i t)).hasStar (Or.inl rfl)

include hK hF in
/-- Actual finite two-sector gluing supplies an ambient extension of the
literal quotient map which is a local homeomorphism at every core point.
The same original identification maps are genuine local deck changes. -/
theorem exists_finiteBoundaryPairing_localHomeomorph [MetrizableSpace Z]
    (hne : K.Nonempty) (hσne : ∀ i, σ i ≠ i)
    (hcensus : ∀ x ∈ K, x ∈ interior K ∨ ∃ i t, x = (f i t).val)
    (hfront : ∀ i t, (f i t).val ∉ interior K)
    (hlh : ∀ i t, LocalHomeomorphismAt (F i) (f i t).val)
    (hleft : ∀ i t, ∀ᶠ z in 𝓝 (f i t).val, F (σ i) (F i z) = z)
    (htile : ∀ i t, ∀ᶠ z in 𝓝 (f i t).val,
      (z ∈ K ∨ F i z ∈ K) ∧
        (z ∈ K → F i z ∈ K → z ∈ range (fun u : B => (f i u).val))) :
    ∃ q : Z → Quotient (finiteBoundaryPairingSetoid f hf σ hσ),
      (∀ y : K, q y.val = Quotient.mk _ y) ∧
      (∀ x ∈ K, LocalHomeomorphismAt q x) ∧
      ∀ i t, q ∘ F i =ᶠ[𝓝 (f i t).val] q := by
  let G := finiteBoundarySeamGlue K hK f σ hσ F hF
  have hfull : G.Full := finiteBoundarySeamGlue_full (hf := hf) (hF := hF)
    hσne hcensus hfront hlh hleft htile
  obtain ⟨p, hp⟩ := hfull.exists_good hne
  let E := finiteBoundarySeamGlue_quotientHomeomorph (hK := hK) (hf := hf) (hσ := hσ) (hF := hF)
  refine ⟨E ∘ p, ?_, ?_, ?_⟩
  · intro y
    rw [Function.comp_apply, hp.eq_proj y.property]
    rfl
  · intro x hx
    exact LocalHomeomorphismAt.comp (LocalHomeomorphismAt.of_homeomorph E) (hp.lh hx)
  · intro i t
    exact (hp.step (l := i) (mem_range_self t)).fun_comp E

end
end LowDimensionalTopology.Geometry.Teichmuller
