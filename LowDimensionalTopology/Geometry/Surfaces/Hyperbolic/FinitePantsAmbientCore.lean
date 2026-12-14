/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteBoundarySeamQuotient

/-! Literal closed-core sigma types and their same-point ambient subtype.
The topologies and the original finite boundary quotient are preserved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

section
variable {A : Type} {Y : A → Type} [∀ a, TopologicalSpace (Y a)]
    (K : ∀ a, Set (Y a))

/-- The original tagged cores viewed as a subset of the tagged ambient
surfaces, without identifying or relabeling any point. -/
def sigmaCoreAmbientHomeomorph :
    (Σ a, K a) ≃ₜ {z : Σ a, Y a | z.2 ∈ K z.1} := by
  let f : (Σ a, K a) → Σ a, Y a := Sigma.map id (fun _ => Subtype.val)
  have hf : IsEmbedding f :=
    (Topology.isEmbedding_sigmaMap Function.injective_id).mpr
      (fun _ => IsEmbedding.subtypeVal)
  have hr : range f = {z : Σ a, Y a | z.2 ∈ K z.1} := by
    ext z
    constructor
    · rintro ⟨⟨a, x⟩, rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.1, ⟨z.2, hz⟩⟩, rfl⟩
  exact hf.toHomeomorph.trans (Homeomorph.setCongr hr)

@[simp] theorem sigmaCoreAmbientHomeomorph_apply (x : Σ a, K a) :
    (sigmaCoreAmbientHomeomorph K x).val = ⟨x.1, x.2.val⟩ := rfl

@[simp] theorem sigmaCoreAmbientHomeomorph_symm_apply
    (x : {z : Σ a, Y a | z.2 ∈ K z.1}) :
    (sigmaCoreAmbientHomeomorph K).symm x = ⟨x.val.1, ⟨x.val.2, x.property⟩⟩ := by
  apply (sigmaCoreAmbientHomeomorph K).injective
  exact Subtype.ext (by simp)

/-- The ambient union of the actual closed cores is closed. -/
theorem sigmaCoreAmbient_isClosed (hK : ∀ a, IsClosed (K a)) :
    IsClosed {z : Σ a, Y a | z.2 ∈ K z.1} := by
  rw [isClosed_sigma_iff]
  exact hK
end

section Transport
variable {I B X Z : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Z]
    (E : X ≃ₜ Z) (f : I → C(B, X))
    (hf : Function.Injective (fun p : I × B => f p.1 p.2))
    (σ : I → I) (hσ : Function.Involutive σ)

/-- Transport the original cuff parameters through the specified actual
homeomorphism, keeping the label and the full circle parameter. -/
def finiteBoundaryTransportParameter (i : I) : C(B, Z) where
  toFun t := E (f i t)
  continuous_toFun := E.continuous.comp (f i).continuous

include hf in
theorem finiteBoundaryTransportParameter_injective :
    Function.Injective (fun p : I × B => finiteBoundaryTransportParameter E f p.1 p.2) :=
  E.injective.comp hf

/-- The quotient transport uses precisely the original pairing and the
same representative points, through the given homeomorphism. -/
def finiteBoundaryTransportQuotientHomeomorph :
    Quotient (finiteBoundaryPairingSetoid f hf σ hσ) ≃ₜ
      Quotient (finiteBoundaryPairingSetoid (finiteBoundaryTransportParameter E f)
        (finiteBoundaryTransportParameter_injective E f hf) σ hσ) :=
  Homeomorph.Quotient.congr E (by
    intro x y
    constructor
    · rintro (he | ⟨i, t, hx, hy⟩)
      · exact Or.inl (congrArg E he)
      · exact Or.inr ⟨i, t, congrArg E hx, congrArg E hy⟩
    · rintro (he | ⟨i, t, hx, hy⟩)
      · exact Or.inl (E.injective he)
      · exact Or.inr ⟨i, t, E.injective hx, E.injective hy⟩)

@[simp] theorem finiteBoundaryTransportQuotientHomeomorph_apply (x : X) :
    finiteBoundaryTransportQuotientHomeomorph E f hf σ hσ (Quotient.mk _ x) =
      Quotient.mk _ (E x) := rfl
end Transport

section AmbientChange
variable {A : Type} {Y : A → Type} [∀ a, TopologicalSpace (Y a)]
    (a b : A) [Nonempty (Y a)] [Nonempty (Y b)]
    (e : OpenPartialHomeomorph (Y a) (Y b))

/-- An actual partial change of two original pants, with both original
copy labels retained, including when the two labels coincide. -/
def sigmaAmbientPartialChange : OpenPartialHomeomorph (Σ a, Y a) (Σ a, Y a) :=
  (IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph (Sigma.mk a)).symm.trans
    (e.trans (IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph (Sigma.mk b)))

@[simp] theorem sigmaAmbientPartialChange_apply (x : Y a) :
    sigmaAmbientPartialChange a b e ⟨a, x⟩ = ⟨b, e x⟩ := by
  change Sigma.mk b (e ((IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph
    (Sigma.mk a)).symm (Sigma.mk a x))) = _
  rw [IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph_left_inv (Sigma.mk a)]

@[simp] theorem sigmaAmbientPartialChange_source :
    (sigmaAmbientPartialChange a b e).source = Sigma.mk a '' e.source := by
  ext z
  simp only [sigmaAmbientPartialChange, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ,
    mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hz, hze⟩
    have hr : z ∈ range (Sigma.mk a : Y a → Σ a, Y a) := hz
    obtain ⟨x, rfl⟩ := hr
    refine ⟨x, ?_, rfl⟩
    simpa only [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hze
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_range_self x, ?_⟩
    simpa only [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hx

@[simp] theorem sigmaAmbientPartialChange_symm_apply (x : Y b) :
    (sigmaAmbientPartialChange a b e).symm ⟨b, x⟩ = ⟨a, e.symm x⟩ := by
  change Sigma.mk a (e.symm ((IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph
    (Sigma.mk b)).symm (Sigma.mk b x))) = _
  rw [IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph_left_inv (Sigma.mk b)]

@[simp] theorem sigmaAmbientPartialChange_target :
    (sigmaAmbientPartialChange a b e).target = Sigma.mk b '' e.target := by
  ext z
  simp only [sigmaAmbientPartialChange, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ,
    mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hz, hze⟩
    obtain ⟨x, rfl⟩ := hz
    refine ⟨x, ?_, rfl⟩
    simpa only [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hze
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_range_self x, ?_⟩
    simpa only [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hx

end AmbientChange

end LowDimensionalTopology.Geometry.Teichmuller
