/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SigmaAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FinitePantsAmbientCore

/-! Actual analytic partial changes between original ambient pants lift
to their literal tagged changes in the disjoint-union atlas. The complete
actual source and target domains, including self-gluing, are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {I : Type} {Y : I → Type} [∀ a, TopologicalSpace (Y a)] [∀ a, Nonempty (Y a)]

/-- The actual open sheet identifies the full original source subspace
with its literal tagged image. -/
def sigmaTaggedOpenHomeomorph (a : I) (U : Set (Y a)) (S : Set (Σ a, Y a))
    (hS : S = Sigma.mk a '' U) : U ≃ₜ S := by
  let f : U → Σ a, Y a := fun x => ⟨a, x.val⟩
  have hf : IsEmbedding f := IsEmbedding.sigmaMk.comp IsEmbedding.subtypeVal
  have hr : range f = S := by
    rw [hS]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  exact hf.toHomeomorph.trans (Homeomorph.setCongr hr)

omit [∀ a, Nonempty (Y a)] in
@[simp] theorem sigmaTaggedOpenHomeomorph_val (a : I) (U : Set (Y a))
    (S : Set (Σ a, Y a)) (hS : S = Sigma.mk a '' U) (x : U) :
    (sigmaTaggedOpenHomeomorph a U S hS x).val = Sigma.mk a x.val := rfl

omit [∀ a, Nonempty (Y a)] in
theorem sigmaTaggedOpenHomeomorph_symm_val (a : I) (U : Set (Y a))
    (S : Set (Σ a, Y a)) (hS : S = Sigma.mk a '' U) (x : S) :
    Sigma.mk a ((sigmaTaggedOpenHomeomorph a U S hS).symm x).val = x.val :=
  congrArg Subtype.val ((sigmaTaggedOpenHomeomorph a U S hS).apply_symm_apply x)

/-- Analyticity on one actual open source transports to the complete
literal tagged source in the unchanged disjoint-union atlas. -/
theorem riemannAnalytic_sigma_restriction_of_tagged_source
    (A : ∀ a, RiemannAtlas (Y a)) (a b : I)
    (U : Set (Y a)) (hU : IsOpen U) (S : Set (Σ a, Y a)) (hS : IsOpen S)
    (htag : S = Sigma.mk a '' U) (f : Y a → Y b) (F : (Σ a, Y a) → Σ a, Y a)
    (hF : ∀ x ∈ U, F ⟨a, x⟩ = ⟨b, f x⟩)
    (hf : RiemannAnalyticMap
      ((A a).liftLocalHomeomorph (Subtype.val : U → Y a) hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (A b) (fun x : U => f x.val)) :
    RiemannAnalyticMap
      ((RiemannAtlas.sigma A).liftLocalHomeomorph (Subtype.val : S → Σ a, Y a)
        hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (RiemannAtlas.sigma A) (fun z : S => F z.val) := by
  let T := sigmaTaggedOpenHomeomorph a U S htag
  let p : U → Σ a, Y a := fun x => ⟨a, x.val⟩
  have hp : RiemannAnalyticMap
      ((A a).liftLocalHomeomorph (Subtype.val : U → Y a) hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (RiemannAtlas.sigma A) p :=
    (RiemannAtlas.sigma_mk_analytic A a).comp
      ((A a).liftLocalHomeomorph_projection_analytic _ _)
  have hpl : IsLocalHomeomorph p :=
    (IsOpenEmbedding.sigmaMk.comp hU.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have heq : p ∘ T.symm = (Subtype.val : S → Σ a, Y a) := by
    funext z
    exact sigmaTaggedOpenHomeomorph_symm_val a U S htag z
  have hTa : RiemannAnalyticMap
      ((RiemannAtlas.sigma A).liftLocalHomeomorph (Subtype.val : S → Σ a, Y a)
        hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      ((A a).liftLocalHomeomorph (Subtype.val : U → Y a) hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      T.symm := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph hp hpl T.symm.continuous
    rw [heq]
    exact (RiemannAtlas.sigma A).liftLocalHomeomorph_projection_analytic _ _
  have hmap : (fun z : S => F z.val) = (fun z : S => Sigma.mk b (f (T.symm z).val)) := by
    funext z
    rw [← sigmaTaggedOpenHomeomorph_symm_val a U S htag z]
    exact hF (T.symm z).val (T.symm z).property
  rw [hmap]
  exact (RiemannAtlas.sigma_mk_analytic A b).comp (hf.comp hTa)

/-- The original forward ambient change is analytic on its ENTIRE literal
source in the original disjoint-union atlas. The known geometric source
may be supplied by equality, for example an actual original cuff tube. -/
theorem sigmaAmbientPartialChange_analytic_of_source_eq
    (A : ∀ a, RiemannAtlas (Y a)) (a b : I)
    (e : OpenPartialHomeomorph (Y a) (Y b))
    (U : Set (Y a)) (hU : IsOpen U) (hsource : e.source = U)
    (he : RiemannAnalyticMap
      ((A a).liftLocalHomeomorph (Subtype.val : U → Y a) hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (A b) (fun x : U => e x.val)) :
    RiemannAnalyticMap
      ((RiemannAtlas.sigma A).liftLocalHomeomorph
        (Subtype.val : (sigmaAmbientPartialChange a b e).source → Σ a, Y a)
        (sigmaAmbientPartialChange a b e).open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (RiemannAtlas.sigma A) (fun z : (sigmaAmbientPartialChange a b e).source =>
        sigmaAmbientPartialChange a b e z.val) := by
  apply riemannAnalytic_sigma_restriction_of_tagged_source A a b U hU
    (sigmaAmbientPartialChange a b e).source (sigmaAmbientPartialChange a b e).open_source
    (by rw [sigmaAmbientPartialChange_source, hsource]) e (sigmaAmbientPartialChange a b e)
    (fun x _ => sigmaAmbientPartialChange_apply a b e x) he

/-- The same actual inverse change is analytic on its complete target
source, with the second literal tag retained in self-gluing. -/
theorem sigmaAmbientPartialChange_symm_analytic_of_target_eq
    (A : ∀ a, RiemannAtlas (Y a)) (a b : I)
    (e : OpenPartialHomeomorph (Y a) (Y b))
    (V : Set (Y b)) (hV : IsOpen V) (htarget : e.target = V)
    (he : RiemannAnalyticMap
      ((A b).liftLocalHomeomorph (Subtype.val : V → Y b) hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (A a) (fun y : V => e.symm y.val)) :
    RiemannAnalyticMap
      ((RiemannAtlas.sigma A).liftLocalHomeomorph
        (Subtype.val : (sigmaAmbientPartialChange a b e).symm.source → Σ a, Y a)
        (sigmaAmbientPartialChange a b e).symm.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (RiemannAtlas.sigma A) (fun z : (sigmaAmbientPartialChange a b e).symm.source =>
        (sigmaAmbientPartialChange a b e).symm z.val) := by
  apply riemannAnalytic_sigma_restriction_of_tagged_source A b a V hV
    (sigmaAmbientPartialChange a b e).symm.source (sigmaAmbientPartialChange a b e).symm.open_source
    (by rw [OpenPartialHomeomorph.symm_source, sigmaAmbientPartialChange_target, htarget])
    e.symm (sigmaAmbientPartialChange a b e).symm
    (fun x _ => sigmaAmbientPartialChange_symm_apply a b e x) he

end LowDimensionalTopology.Geometry.Teichmuller
