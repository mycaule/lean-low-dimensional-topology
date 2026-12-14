/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The compact closed-relation quotient theorem is the project-local LeanPool
adaptation by MohammadTaghi Hajiaghayi, Mahdi JafariRaviz and Lean Pool
contributors; its original notices are retained in the imported module.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutQuotient
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Gluing

/-! The finite compact pants quotient identifies the two actual labelled
copies of each cuff, including different cuffs on the same piece. Every
class is an equality or one literal pairing, and its quotient is compact
Hausdorff. No surface or reference-marking existence is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

section BoundaryPairing
variable {I B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    (f : I → C(B, Z)) (hf : Function.Injective (fun p : I × B => f p.1 p.2))
    (σ : I → I) (hσ : Function.Involutive σ)

/-- The explicit paired-boundary relation. Distinct cuffs are disjoint,
so taking transitive closure adds no further point identifications. -/
def finiteBoundaryPairingSetoid : Setoid Z where
  r x y := x = y ∨ ∃ i t, x = f i t ∧ y = f (σ i) t
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨i, t, hx, hy⟩)
      · exact Or.inl h.symm
      · refine Or.inr ⟨σ i, t, hy, ?_⟩
        rw [hσ i]
        exact hx
    · rintro x y z (hxy | ⟨i, t, hx, hy⟩) (hyz | ⟨j, u, hy', hz⟩)
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr ⟨j, u, hxy.trans hy', hz⟩
      · exact Or.inr ⟨i, t, hx, hyz.symm.trans hy⟩
      · have he : (σ i, t) = (j, u) := hf (hy.symm.trans hy')
        have hj : j = σ i := (congrArg Prod.fst he).symm
        have hu : u = t := (congrArg Prod.snd he).symm
        rw [hj, hu, hσ i] at hz
        exact Or.inl (hx.trans hz.symm)

/-- Equality in the actual quotient is exactly equality or one specified
pairing. There are no hidden longer gluing chains, even in self-gluing. -/
theorem finiteBoundaryPairing_quotient_eq_iff (x y : Z) :
    Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) x =
      Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) y ↔
      x = y ∨ ∃ i t, x = f i t ∧ y = f (σ i) t :=
  Quotient.eq

/-- A cuff point has precisely the two prescribed representatives, with
the possible equality of those representatives still recorded literally. -/
theorem finiteBoundaryPairing_fiber (i : I) (t : B) :
    {y : Z | Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) (f i t) =
      Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) y} =
        {f i t, f (σ i) t} := by
  ext y
  rw [mem_ofPred_eq, finiteBoundaryPairing_quotient_eq_iff]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | ⟨j, u, hju, hy⟩)
    · exact Or.inl h.symm
    · have he : (i, t) = (j, u) := hf hju
      have hj : j = i := (congrArg Prod.fst he).symm
      have hu : u = t := (congrArg Prod.snd he).symm
      exact Or.inr (by simpa only [hj, hu] using hy)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, t, rfl, rfl⟩

/-- Every point away from the actual cuff embeddings remains injective
under the quotient map. -/
theorem finiteBoundaryPairing_injective_off_boundary
    {x y : Z} (hx : x ∉ range (fun p : I × B => f p.1 p.2))
    (hxy : Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) x =
      Quotient.mk (finiteBoundaryPairingSetoid f hf σ hσ) y) : x = y := by
  rcases (finiteBoundaryPairing_quotient_eq_iff f hf σ hσ x y).mp hxy with h | ⟨i, t, hx', _hy⟩
  · exact h
  · exact False.elim (hx ⟨(i, t), hx'.symm⟩)

/-- Finitely many actual compact boundary graphs give a closed relation. -/
theorem finiteBoundaryPairing_isClosed [Finite I] [CompactSpace B] [T2Space Z] :
    IsClosed {p : Z × Z | (finiteBoundaryPairingSetoid f hf σ hσ).r p.1 p.2} := by
  have heq : {p : Z × Z | (finiteBoundaryPairingSetoid f hf σ hσ).r p.1 p.2} =
      {p : Z × Z | p.1 = p.2} ∪ ⋃ i : I, range (fun t : B => (f i t, f (σ i) t)) := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_range]
    constructor
    · rintro (h | ⟨i, t, h₁, h₂⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, t, Prod.ext h₁.symm h₂.symm⟩
    · rintro (h | ⟨i, t, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, t, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  rw [heq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((f i).continuous.prodMk (f (σ i)).continuous)).isClosed)

/-- The actual finite boundary quotient of compact Hausdorff pieces is
compact Hausdorff, with no quotient-separation certificate as input. -/
theorem finiteBoundaryPairing_compact_t2 [Finite I] [CompactSpace B]
    [CompactSpace Z] [T2Space Z] :
    CompactSpace (Quotient (finiteBoundaryPairingSetoid f hf σ hσ)) ∧
      T2Space (Quotient (finiteBoundaryPairingSetoid f hf σ hσ)) := by
  exact ⟨inferInstance, GraphMinor.Surface.t2Space_quotient_of_isClosed _
    (finiteBoundaryPairing_isClosed f hf σ hσ)⟩
end BoundaryPairing

section FinitePants
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (Core : Fin (2 * g - 2) → Type*)
    [∀ a, TopologicalSpace (Core a)] [∀ a, CompactSpace (Core a)] [∀ a, T2Space (Core a)]
    (β : ∀ a, Fin 3 → C(B, Core a))
    (hβ : ∀ a i, Function.Injective (β a i))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (β a i)) (range (β a k))))

omit [CompactSpace B] [∀ a, CompactSpace (Core a)] [∀ a, T2Space (Core a)] in
include hβ hdis in
/-- Actual cuff parameters on the disjoint union retain the piece and
local cuff index, including distinct cuffs on one and the same piece. -/
theorem finitePants_cuff_parameters_injective :
    Function.Injective (fun p : Σ _a : Fin (2 * g - 2), Fin 3 × B =>
      (⟨p.1, β p.1 p.2.1 p.2.2⟩ : Σ a, Core a)) := by
  rintro ⟨a, i, t⟩ ⟨b, k, u⟩ he
  have hab : a = b := congrArg Sigma.fst he
  cases hab
  have hv : β a i t = β a k u := eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
  have hik : i = k := by
    by_contra hn
    exact disjoint_left.mp (hdis a hn) (mem_range_self t)
      (show β a i t ∈ range (β a k) from ⟨u, hv.symm⟩)
  cases hik
  have htu : t = u := hβ a i hv
  cases htu
  rfl

/-- The exact original cuff parameter homeomorphism, onto its whole trace. -/
def finitePants_cuffParameterHomeomorph (a : Fin (2 * g - 2)) (i : Fin 3) :
    B ≃ₜ range (β a i) :=
  ((β a i).continuous.isClosedEmbedding (hβ a i)).isEmbedding.toHomeomorph

variable (H : ∀ j : Fin (3 * g - 3),
  range (β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
    range (β (inc.copy (j, 1)).1 (inc.copy (j, 1)).2))

/-- The actual boundary homeomorphism in cuff parameters. This is a
coordinate expression of the supplied geometric map, with no reselection. -/
def finitePants_pairParameter (j : Fin (3 * g - 3)) : B ≃ₜ B :=
  (finitePants_cuffParameterHomeomorph Core β hβ (inc.copy (j, 0)).1
    (inc.copy (j, 0)).2).trans
    ((H j).trans (finitePants_cuffParameterHomeomorph Core β hβ (inc.copy (j, 1)).1
      (inc.copy (j, 1)).2).symm)

/-- Literal cuff embeddings for the two sides use the SAME source
parameter. The second side is precisely the supplied boundary map. -/
def finitePants_pairEmbedding (s : Fin (3 * g - 3) × Fin 2) : C(B, Σ a, Core a) where
  toFun t := ⟨(inc.copy s).1, β (inc.copy s).1 (inc.copy s).2
    ((if s.2 = 0 then Homeomorph.refl B else finitePants_pairParameter inc Core β hβ H s.1) t)⟩
  continuous_toFun := continuous_sigmaMk.comp ((β _ _).continuous.comp
    (if s.2 = 0 then Homeomorph.refl B else finitePants_pairParameter inc Core β hβ H s.1).continuous)

omit [∀ a, CompactSpace (Core a)] in
include hdis in
theorem finitePants_pairEmbedding_injective :
    Function.Injective (fun p : (Fin (3 * g - 3) × Fin 2) × B =>
      finitePants_pairEmbedding inc Core β hβ H p.1 p.2) := by
  let phase := fun s : Fin (3 * g - 3) × Fin 2 =>
    if s.2 = 0 then Homeomorph.refl B else finitePants_pairParameter inc Core β hβ H s.1
  have htag : Function.Injective (fun p : (Fin (3 * g - 3) × Fin 2) × B =>
      (⟨(inc.copy p.1).1, (inc.copy p.1).2, phase p.1 p.2⟩ : Σ _a : Fin (2 * g - 2), Fin 3 × B)) := by
    rintro ⟨s, t⟩ ⟨r, u⟩ he
    have hs : s = r := inc.copy.injective
      (congrArg (fun p : Σ _a : Fin (2 * g - 2), Fin 3 × B => (p.1, p.2.1)) he)
    cases hs
    have htu : t = u := (phase s).injective
      (congrArg (fun p : Σ _a : Fin (2 * g - 2), Fin 3 × B => p.2.2) he)
    cases htu
    rfl
  exact (finitePants_cuff_parameters_injective Core β hβ hdis).comp htag

def finitePants_otherSide (s : Fin (3 * g - 3) × Fin 2) :
    Fin (3 * g - 3) × Fin 2 := (s.1, Equiv.swap 0 1 s.2)

theorem finitePants_otherSide_involutive :
    Function.Involutive (finitePants_otherSide (g := g)) := by
  rintro ⟨j, c⟩
  simp only [finitePants_otherSide, Equiv.swap_apply_self]

/-- The actual finite pants quotient by the specified cuff maps. The
incidence equivalence retains both local copies in a self-gluing. -/
def finitePantsGluingSetoid : Setoid (Σ a, Core a) :=
  finiteBoundaryPairingSetoid (finitePants_pairEmbedding inc Core β hβ H)
    (finitePants_pairEmbedding_injective inc Core β hβ hdis H)
    finitePants_otherSide finitePants_otherSide_involutive

/-- Finite compact actual pants with paired actual cuffs produce a
compact Hausdorff quotient. Neither separation nor any surface-marking
conclusion is assumed of that quotient. -/
theorem finitePantsGluing_compact_t2 :
    CompactSpace (Quotient (finitePantsGluingSetoid inc Core β hβ hdis H)) ∧
      T2Space (Quotient (finitePantsGluingSetoid inc Core β hβ hdis H)) :=
  finiteBoundaryPairing_compact_t2 (finitePants_pairEmbedding inc Core β hβ H)
    (finitePants_pairEmbedding_injective inc Core β hβ hdis H)
    finitePants_otherSide finitePants_otherSide_involutive

omit [∀ a, CompactSpace (Core a)] in
/-- Equality in the finite pants quotient is an actual equality or ONE
of the supplied literal cuff pairings, without a transitive-chain premise. -/
theorem finitePantsGluing_eq_iff (x y : Σ a, Core a) :
    Quotient.mk (finitePantsGluingSetoid inc Core β hβ hdis H) x =
      Quotient.mk (finitePantsGluingSetoid inc Core β hβ hdis H) y ↔
      x = y ∨ ∃ (j : Fin (3 * g - 3)) (c : Fin 2) (t : B),
        x = finitePants_pairEmbedding inc Core β hβ H (j, c) t ∧
        y = finitePants_pairEmbedding inc Core β hβ H (j, Equiv.swap 0 1 c) t := by
  unfold finitePantsGluingSetoid
  rw [finiteBoundaryPairing_quotient_eq_iff]
  simp only [Prod.exists, finitePants_otherSide]
omit [∀ a, CompactSpace (Core a)] in
/-- The quotient pairs each literal source cuff point with the value of
the specified actual boundary homeomorphism, not a substitute circle map. -/
theorem finitePantsGluing_pairs_boundary
    (j : Fin (3 * g - 3))
    (z : range (β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)) :
    Quotient.mk (finitePantsGluingSetoid inc Core β hβ hdis H)
      ⟨(inc.copy (j, 0)).1, z.val⟩ =
    Quotient.mk (finitePantsGluingSetoid inc Core β hβ hdis H)
      ⟨(inc.copy (j, 1)).1, (H j z).val⟩ := by
  let e₀ := finitePants_cuffParameterHomeomorph Core β hβ
    (inc.copy (j, 0)).1 (inc.copy (j, 0)).2
  let e₁ := finitePants_cuffParameterHomeomorph Core β hβ
    (inc.copy (j, 1)).1 (inc.copy (j, 1)).2
  let t := e₀.symm z
  have h₀ : finitePants_pairEmbedding inc Core β hβ H (j, 0) t =
      ⟨(inc.copy (j, 0)).1, z.val⟩ := by
    change (⟨(inc.copy (j, 0)).1, β _ _ t⟩ : Σ a, Core a) = _
    exact congrArg (Sigma.mk (inc.copy (j, 0)).1)
      (congrArg Subtype.val (e₀.apply_symm_apply z))
  have h₁ : finitePants_pairEmbedding inc Core β hβ H (j, 1) t =
      ⟨(inc.copy (j, 1)).1, (H j z).val⟩ := by
    change (⟨(inc.copy (j, 1)).1, (e₁ (e₁.symm (H j (e₀ t)))).val⟩ : Σ a, Core a) = _
    rw [e₁.apply_symm_apply, show e₀ t = z from e₀.apply_symm_apply z]
  rw [← h₀, ← h₁, finitePantsGluing_eq_iff]
  right
  refine ⟨j, 0, t, rfl, ?_⟩
  simp only [Equiv.swap_apply_left]

omit [∀ a, CompactSpace (Core a)] in
/-- Each actual cuff point has exactly two representatives, even when
its two differently labelled cuff copies belong to the same piece. -/
theorem finitePantsGluing_cuff_fiber_ncard
    (s : Fin (3 * g - 3) × Fin 2) (t : B) :
    {y : Σ a, Core a |
      Quotient.mk (finitePantsGluingSetoid inc Core β hβ hdis H)
        (finitePants_pairEmbedding inc Core β hβ H s t) =
      Quotient.mk (finitePantsGluingSetoid inc Core β hβ hdis H) y}.ncard = 2 := by
  unfold finitePantsGluingSetoid
  rw [finiteBoundaryPairing_fiber]
  apply Set.ncard_pair
  intro he
  have hh : (s, t) = (finitePants_otherSide s, t) :=
    finitePants_pairEmbedding_injective inc Core β hβ hdis H he
  have hs : s.2 = Equiv.swap 0 1 s.2 := congrArg (fun p => p.1.2) hh
  have hc : s.2 = 0 ∨ s.2 = 1 := by omega
  rcases hc with hc | hc
  · rw [hc, Equiv.swap_apply_left] at hs
    exact Fin.zero_ne_one hs
  · rw [hc, Equiv.swap_apply_right] at hs
    exact Fin.zero_ne_one hs.symm

end FinitePants

end LowDimensionalTopology.Geometry.Teichmuller
