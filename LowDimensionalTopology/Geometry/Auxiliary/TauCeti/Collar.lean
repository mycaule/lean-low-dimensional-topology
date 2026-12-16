/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Collar lemmas used by the original pants construction

These three lemmas are selected from the project's adaptation of
`TauCeti/Geometry/Manifold/Boundary/Collar/Global.lean` at revision
`d5573ad059a8028aea4cb19c15fa53e5197803b2` (Apache-2.0). They supplement the
external Lean 4.36 dependency without redeclaring its collar structure or API.
-/

public section

open Set Topology

namespace TauCeti.IsCollar

variable {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {f : N → M} {c : N × Ico (0 : ℝ) 1 → M} (h : IsCollar f c)

include h

/-- A point of a collar lies on the boundary exactly when its depth is zero. -/
theorem apply_mem_range_iff {p : N × Ico (0 : ℝ) 1} : c p ∈ range f ↔ (p.2 : ℝ) = 0 :=
  (Set.ext_iff.1 h.preimage_range p).trans ⟨fun hp ↦ congrArg Subtype.val hp.2,
    fun hp ↦ ⟨trivial, Subtype.ext hp⟩⟩

/-- For compact boundary parameter space, the part of a collar of depth at most `t < 1` is
compact. -/
theorem isCompact_image_le [CompactSpace N] {t : ℝ} (ht : t < 1) :
    IsCompact (c '' {p | (p.2 : ℝ) ≤ t}) := by
  have hI : IsCompact (((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Icc 0 t) :=
    IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun s hs ↦
      ⟨⟨s, hs.1, hs.2.trans_lt ht⟩, rfl⟩
  have : {p : N × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ t} =
      univ ×ˢ (((↑) : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Icc 0 t) :=
    ext fun p ↦ by simp [p.2.property.1]
  rw [this]
  exact (isCompact_univ.prod hI).image h.isOpenEmbedding.continuous

/-- An open partial homeomorphism defined on the entire collar transports its collar data. -/
theorem openPartialHomeomorph_comp (e : OpenPartialHomeomorph M P) (hc : range c ⊆ e.source) :
    IsCollar (e ∘ f) (e ∘ c) :=
  ⟨e.isOpenEmbedding_comp h.isOpenEmbedding hc, fun x ↦ congrArg e (h.apply_zero x)⟩

end TauCeti.IsCollar
