/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.TauCeti.Collar
public import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction

/-!
# Pushing off a collared compact boundary

This is the complement-homotopy-equivalence extension selected from the project's
adaptation of `TauCeti/Geometry/Manifold/Boundary/Collar/Retraction.lean` at
revision `d5573ad059a8028aea4cb19c15fa53e5197803b2` (Apache-2.0). The original
collar and its range deformation retraction come from the external dependency.
-/

public section

open Set Topology unitInterval

namespace TauCeti.IsCollar

section PushCoord

variable {N : Type*}

/-- The inward push of collar coordinates at time `s`: the depth `t` becomes `max t (s (1/2 - t))`,
which is `t` at time `0` and from depth `1/2` on, and at least `1/4` at time `1`. -/
private noncomputable def pushCoord (s : I) (p : N × Ico (0 : ℝ) 1) : N × Ico (0 : ℝ) 1 :=
  (p.1, ⟨max p.2 (s * (1 / 2 - p.2)), le_max_of_le_left p.2.property.1, max_lt p.2.property.2 (by
    nlinarith [mul_nonneg s.property.1 p.2.property.1, s.property.2])⟩)

private theorem continuous_pushCoord [TopologicalSpace N] :
    Continuous fun q : I × (N × Ico (0 : ℝ) 1) ↦ pushCoord q.1 q.2 := by
  unfold pushCoord
  fun_prop

private theorem coe_pushCoord_snd (s : I) (p : N × Ico (0 : ℝ) 1) :
    ((pushCoord s p).2 : ℝ) = max (p.2 : ℝ) (s * (1 / 2 - (p.2 : ℝ))) :=
  rfl

private theorem pushCoord_zero (p : N × Ico (0 : ℝ) 1) : pushCoord 0 p = p :=
  Prod.ext rfl (Subtype.ext (by simp [coe_pushCoord_snd, p.2.property.1]))

private theorem pushCoord_of_le (s : I) {p : N × Ico (0 : ℝ) 1} (hp : 1 / 2 ≤ (p.2 : ℝ)) :
    pushCoord s p = p :=
  Prod.ext rfl (Subtype.ext (max_eq_left (by
    nlinarith [s.property.1, p.2.property.1])))

private theorem le_pushCoord (s : I) (p : N × Ico (0 : ℝ) 1) :
    (p.2 : ℝ) ≤ (pushCoord s p).2 :=
  le_max_left _ _

/-- At time `1` the push leaves depth `0`. -/
private theorem pos_pushCoord_one (p : N × Ico (0 : ℝ) 1) : 0 < ((pushCoord 1 p).2 : ℝ) := by
  have h₁ := le_max_left (p.2 : ℝ) (1 * (1 / 2 - p.2))
  have h₂ := le_max_right (p.2 : ℝ) (1 * (1 / 2 - p.2))
  rw [coe_pushCoord_snd]
  push_cast at h₁ h₂ ⊢
  linarith

end PushCoord

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M}

/-- The inward push of the whole space at time `s`: the push of collar coordinates on the image of
the collar, extended by the identity. -/
private noncomputable def push (c : N × Ico (0 : ℝ) 1 → M) (q : I × M) : M :=
  Function.extend c (fun p ↦ c (pushCoord q.1 p)) id q.2

omit [TopologicalSpace M] [TopologicalSpace N] in
private theorem push_of_notMem_range (s : I) {x : M} (hx : x ∉ range c) : push c (s, x) = x :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hx ⟨p, hp⟩

variable (hc : IsCollar f c)
include hc

private theorem push_apply (s : I) (p : N × Ico (0 : ℝ) 1) :
    push c (s, c p) = c (pushCoord s p) :=
  hc.isOpenEmbedding.injective.extend_apply _ _ p

private theorem push_zero (x : M) : push c (0, x) = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [hc.push_apply, pushCoord_zero]
  · exact push_of_notMem_range 0 hx

/-- Outside the part `c(N × [0, 1/2])` of the collar, the push is the identity. -/
private theorem push_of_notMem_image (s : I) {x : M}
    (hx : x ∉ c '' {p | (p.2 : ℝ) ≤ 1 / 2}) : push c (s, x) = x := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.push_apply, pushCoord_of_le s (le_of_lt (not_le.1 fun h ↦ hx ⟨p, h, rfl⟩))]
  · exact push_of_notMem_range s hxc

/-- The push is continuous: on the open image of the collar it is the push of collar coordinates,
and on the open complement of `c(N × [0, 1/2])` it is the identity. -/
private theorem continuous_push [CompactSpace N] [T2Space M] : Continuous (push c) := by
  have he : IsOpenEmbedding (Prod.map id c : I × (N × Ico (0 : ℝ) 1) → I × M) :=
    IsOpenEmbedding.id.prodMap hc.isOpenEmbedding
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ ↦ ?_
  by_cases hx : x ∈ c '' {p | (p.2 : ℝ) ≤ 1 / 2}
  · obtain ⟨p, -, rfl⟩ := hx
    have h : push c ∘ Prod.map id c = fun q ↦ c (pushCoord q.1 q.2) :=
      funext fun q ↦ hc.push_apply q.1 q.2
    refine (he.continuousAt_iff (x := (s, p))).1 ?_
    rw [h]
    exact (hc.isOpenEmbedding.continuous.comp continuous_pushCoord).continuousAt
  · have hU : (univ ×ˢ (c '' {p | (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set (I × M)) ∈ 𝓝 (s, x) :=
      prod_mem_nhds Filter.univ_mem
        ((hc.isCompact_image_le (by norm_num)).isClosed.isOpen_compl.mem_nhds hx)
    refine continuousAt_snd.congr (Filter.mem_of_superset hU fun q hq ↦ ?_)
    exact (hc.push_of_notMem_image q.1 hq.2).symm

/-- A point outside the collar is not on the boundary `f(N)`. -/
private theorem notMem_range_of_notMem_range_collar {x : M} (hx : x ∉ range c) : x ∉ range f :=
  fun h ↦ hx (hc.range_subset_range h)

/-- The push never moves a point onto the boundary `f(N)`. -/
private theorem push_notMem_range (s : I) {x : M} (hx : x ∉ range f) :
    push c (s, x) ∉ range f := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.push_apply]
    intro hmem
    have hp : (p.2 : ℝ) = 0 := le_antisymm
      ((le_pushCoord s p).trans ((hc.apply_mem_range_iff).1 hmem).le) p.2.property.1
    refine hx ⟨p.1, ?_⟩
    rw [← hc.apply_zero]
    exact congrArg c (Prod.ext rfl (Subtype.ext hp.symm))
  · rw [push_of_notMem_range s hxc]
    exact hc.notMem_range_of_notMem_range_collar hxc

/-- At time `1` the push moves every point off the boundary `f(N)`. -/
private theorem push_one_notMem_range (x : M) : push c (1, x) ∉ range f := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    rw [hc.push_apply]
    exact fun hmem ↦ (pos_pushCoord_one p).ne' ((hc.apply_mem_range_iff).1 hmem)
  · rw [push_of_notMem_range 1 hxc]
    exact hc.notMem_range_of_notMem_range_collar hxc

variable [CompactSpace N] [T2Space M]

/-- The push at time `1`, a map from the whole space to the complement of the boundary. -/
private noncomputable def pushOff : C(M, ((range f)ᶜ : Set M)) :=
  ⟨fun x ↦ ⟨push c (1, x), hc.push_one_notMem_range x⟩,
    (hc.continuous_push.comp (Continuous.prodMk_right 1)).subtype_mk _⟩

/-- **The complement of a collared compact set is homotopy equivalent to the whole space.** If `c`
is a collar of `f : N → M` with `N` compact and `M` Hausdorff, the inclusion `M \ f(N) → M` is a
homotopy equivalence. Its homotopy inverse pushes every point of the collar inward along its collar
line, by an amount vanishing from depth `1 / 2` on. -/
noncomputable def complHomotopyEquiv : ContinuousMap.HomotopyEquiv ((range f)ᶜ : Set M) M where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := hc.pushOff
  left_inv := ⟨{
    toFun := fun q ↦ ⟨push c (σ q.1, q.2), hc.push_notMem_range _ q.2.property⟩
    continuous_toFun := (hc.continuous_push.comp
      ((continuous_symm.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (by simp [pushOff])
    map_one_left := fun x ↦ Subtype.ext (by simp [hc.push_zero]) }⟩
  right_inv := ⟨{
    toFun := fun q ↦ push c (σ q.1, q.2)
    continuous_toFun := hc.continuous_push.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun x ↦ by simp [pushOff]
    map_one_left := fun x ↦ by simp [hc.push_zero] }⟩

/-- The homotopy equivalence `M \ f(N) ≃ₕ M` of a collar is the inclusion. -/
@[simp]
theorem coe_complHomotopyEquiv : ⇑hc.complHomotopyEquiv = Subtype.val :=
  (rfl)

/-- **An embedding onto the complement of a collared boundary is a homotopy equivalence**, for a
compact boundary parameter space in a Hausdorff space: the interior of a compact manifold with
collared boundary is homotopy equivalent to the manifold. -/
noncomputable def homotopyEquivOfRangeEq {P : Type*} [TopologicalSpace P] {ι : P → M}
    (hι : IsEmbedding ι) (hιf : range ι = (range f)ᶜ) : ContinuousMap.HomotopyEquiv P M :=
  ((hι.toHomeomorph.trans (Homeomorph.setCongr hιf)).toHomotopyEquiv).trans hc.complHomotopyEquiv

/-- The homotopy equivalence of an embedding onto the complement of the boundary is the
embedding. -/
@[simp]
theorem coe_homotopyEquivOfRangeEq {P : Type*} [TopologicalSpace P] {ι : P → M}
    (hι : IsEmbedding ι) (hιf : range ι = (range f)ᶜ) :
    ⇑(hc.homotopyEquivOfRangeEq hι hιf) = ι := by
  rw [homotopyEquivOfRangeEq]
  exact funext fun x ↦ congrFun hc.coe_complHomotopyEquiv _

end TauCeti.IsCollar
