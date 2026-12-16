/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Construction
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Spectrum

/-!
# The finite combinatorial part of Weil--Petersson rigidity

The topological realization input concerns one explicitly constructed trivalent
diagram. It does not assume a maximum-loop or genus-recovery conclusion.
Pants decompositions may be indexed by any type, including completion vertices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe p q u₁ v₁ u₂ v₂

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants

/-- A specific gluing of pants is realized by an actual pants decomposition.
This is the only additional surface-gluing input needed for the maximum. -/
def RealizesCanonical {P : Type p} (graphs : P → Graph.{u₁, v₁})
    (g n : ℕ) (hcomplexity : 5 ≤ 3 * g + n) : Prop :=
  ∃ p, Nonempty ((Diagram.maximal g n hcomplexity).toGraph.Iso (graphs p))

/-- The loop count is bounded by the genus and attains that bound.
All graph inequalities and the extremal trivalent diagram are already proved. -/
theorem loopCount_maximum {P : Type p} (graphs : P → Graph.{u₁, v₁})
    {g n : ℕ} (hcomplexity : 5 ≤ 3 * g + n)
    (hconnected : ∀ p, (graphs p).simple.Connected)
    (htype : ∀ p, (graphs p).HasType g n)
    (hrealizes : RealizesCanonical graphs g n hcomplexity) :
    (∀ p, (graphs p).loopCount ≤ g) ∧ ∃ p, (graphs p).loopCount = g := by
  refine ⟨fun p => (graphs p).loopCount_le_genus (hconnected p) (htype p), ?_⟩
  obtain ⟨p, ⟨f⟩⟩ := hrealizes
  refine ⟨p, ?_⟩
  rw [← f.loopCount_eq, Diagram.maximal_loopCount]

/-- The genus lemma in terms of the scalar spectrum: every maximum is the sphere
scalar, and the largest count of values below that maximum is the genus. -/
theorem genus_lemma {P : Type p} (graphs : P → Graph.{u₁, v₁})
    {g n : ℕ} (hcomplexity : 5 ≤ 3 * g + n)
    (hconnected : ∀ p, (graphs p).simple.Connected)
    (htype : ∀ p, (graphs p).HasType g n)
    (hrealizes : RealizesCanonical graphs g n hcomplexity)
    {σtorus σsphere : ℝ} (hmodels : σtorus < σsphere) :
    (∀ p, IsGreatest (Set.range ((graphs p).label σtorus σsphere)) σsphere) ∧
      (∀ p, (graphs p).lowerLabelCount σtorus σsphere ≤ g) ∧
      ∃ p, (graphs p).lowerLabelCount σtorus σsphere = g := by
  obtain ⟨hbound, p, hp⟩ :=
    loopCount_maximum graphs hcomplexity hconnected htype hrealizes
  refine ⟨fun p => (graphs p).label_isGreatest
    (hconnected p) (htype p) hcomplexity hmodels, ?_, p, ?_⟩
  · intro p
    rw [(graphs p).lowerLabelCount_eq_loopCount hmodels]
    exact hbound p
  · rw [(graphs p).lowerLabelCount_eq_loopCount hmodels, hp]

/-- Equal loop counts under a bijection of pants decompositions recover genus. -/
theorem genus_eq_of_loopCountEquiv
    {P : Type p} {Q : Type q} (graphs₁ : P → Graph.{u₁, v₁})
    (graphs₂ : Q → Graph.{u₂, v₂})
    {g₁ n₁ g₂ n₂ : ℕ}
    (hcomplexity₁ : 5 ≤ 3 * g₁ + n₁) (hcomplexity₂ : 5 ≤ 3 * g₂ + n₂)
    (hconnected₁ : ∀ p, (graphs₁ p).simple.Connected)
    (hconnected₂ : ∀ q, (graphs₂ q).simple.Connected)
    (htype₁ : ∀ p, (graphs₁ p).HasType g₁ n₁)
    (htype₂ : ∀ q, (graphs₂ q).HasType g₂ n₂)
    (hrealizes₁ : RealizesCanonical graphs₁ g₁ n₁ hcomplexity₁)
    (hrealizes₂ : RealizesCanonical graphs₂ g₂ n₂ hcomplexity₂)
    (e : P ≃ Q) (hloops : ∀ p, (graphs₁ p).loopCount = (graphs₂ (e p)).loopCount) :
    g₁ = g₂ := by
  obtain ⟨hbound₁, p, hp⟩ :=
    loopCount_maximum graphs₁ hcomplexity₁ hconnected₁ htype₁ hrealizes₁
  obtain ⟨hbound₂, q, hq⟩ :=
    loopCount_maximum graphs₂ hcomplexity₂ hconnected₂ htype₂ hrealizes₂
  apply Nat.le_antisymm
  · calc
      g₁ = (graphs₁ p).loopCount := hp.symm
      _ = (graphs₂ (e p)).loopCount := hloops p
      _ ≤ g₂ := hbound₂ _
  · calc
      g₂ = (graphs₂ q).loopCount := hq.symm
      _ = (graphs₂ (e (e.symm q))).loopCount := by rw [Equiv.apply_symm_apply]
      _ = (graphs₁ (e.symm q)).loopCount := (hloops _).symm
      _ ≤ g₁ := hbound₁ _

/-- A bijection of completion vertices and their elementary strata, with the
model-scalar scaling law, recovers the scale, genus, and puncture count. -/
theorem scale_genus_punctures_eq
    {P : Type p} {Q : Type q} (graphs₁ : P → Graph.{u₁, v₁})
    (graphs₂ : Q → Graph.{u₂, v₂})
    {g₁ n₁ g₂ n₂ : ℕ}
    (hcomplexity₁ : 5 ≤ 3 * g₁ + n₁) (hcomplexity₂ : 5 ≤ 3 * g₂ + n₂)
    (hconnected₁ : ∀ p, (graphs₁ p).simple.Connected)
    (hconnected₂ : ∀ q, (graphs₂ q).simple.Connected)
    (htype₁ : ∀ p, (graphs₁ p).HasType g₁ n₁)
    (htype₂ : ∀ q, (graphs₂ q).HasType g₂ n₂)
    (hrealizes₁ : RealizesCanonical graphs₁ g₁ n₁ hcomplexity₁)
    (hrealizes₂ : RealizesCanonical graphs₂ g₂ n₂ hcomplexity₂)
    {σtorus σsphere c : ℝ} (hmodels : σtorus < σsphere) (hnegative : σsphere < 0)
    (hc : 0 < c) (vertices : P ≃ Q)
    (hedges : ∀ p, ∃ edges : (graphs₁ p).Edge ≃ (graphs₂ (vertices p)).Edge,
      ∀ i, (graphs₂ (vertices p)).label σtorus σsphere (edges i) =
        (graphs₁ p).label σtorus σsphere i / c) :
    c = 1 ∧ g₁ = g₂ ∧ n₁ = n₂ := by
  have hrealizes₁' := hrealizes₁
  obtain ⟨p, _⟩ := hrealizes₁
  obtain ⟨edges, hscale⟩ := hedges p
  have hc_one : c = 1 := Graph.scale_eq_one
    (hconnected₁ p) (hconnected₂ (vertices p)) (htype₁ p) (htype₂ (vertices p))
    hcomplexity₁ hcomplexity₂ hmodels hnegative hc edges hscale
  have hloops (p : P) : (graphs₁ p).loopCount = (graphs₂ (vertices p)).loopCount := by
    obtain ⟨edges, hscale⟩ := hedges p
    apply Graph.loopCount_eq_of_labelEquiv hmodels edges
    intro i
    simpa only [hc_one, div_one] using hscale i
  have hg : g₁ = g₂ := genus_eq_of_loopCountEquiv graphs₁ graphs₂
    hcomplexity₁ hcomplexity₂ hconnected₁ hconnected₂ htype₁ htype₂
    hrealizes₁' hrealizes₂ vertices hloops
  refine ⟨hc_one, hg, ?_⟩
  have hcard := Fintype.card_congr edges
  have hE₁ := (htype₁ p).edges
  have hE₂ := (htype₂ (vertices p)).edges
  omega

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants
