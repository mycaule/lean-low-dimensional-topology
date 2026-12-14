/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceAnalyticBoundaryGerm

/-! Distinct actual reference copies have disjoint inward germs under
any original-projection-compatible ambient change. This retains distinct
local cuff labels in the self-glued case. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)

/-- Equality of actual tagged cuff points determines both local labels. -/
theorem OriginalFNRealization.cuff_labels_eq_of_tagged_point_eq
    (a b : Fin (2 * g - 2)) (i k : Fin 3)
    (x : range ((D.pants a).cuff i).curve) (y : range ((D.pants b).cuff k).curve)
    (he : (Sigma.mk a x.val : Σ c, (D.pants c).Extension) = Sigma.mk b y.val) :
    (a, i) = (b, k) := by
  have hab : a = b := congrArg Sigma.fst he
  cases hab
  have hxy : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hik : i = k := (D.pants a).cuff_index_eq_of_common_point x.property
    (hxy.symm ▸ y.property)
  exact Prod.ext rfl hik

/-- The two prescribed actual copies are distinct even if their pants
indices coincide. -/
theorem OriginalFNRealization.reference_paired_tagged_points_ne
    (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve) :
    (Sigma.mk (inc.copy (j, 0)).1 z.val : Σ a, (D.pants a).Extension) ≠
      Sigma.mk (inc.copy (j, 1)).1 (D.referenceCuffBoundaryMap j z).val := by
  intro he
  have hi := D.cuff_labels_eq_of_tagged_point_eq _ _ _ _ z
    (D.referenceCuffBoundaryMap j z) he
  have hz : (0 : Fin 2) = 1 := congrArg Prod.snd (inc.copy.injective hi)
  exact (by decide : (0 : Fin 2) ≠ 1) hz

/-- Every actual projection-compatible reference germ sends the first
inward side outside the ENTIRE second closed core, locally at the actual
paired point. No assumed side or chosen new pairing is used. -/
theorem OriginalFNRealization.reference_germ_interior_exterior
    (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve)
    (E : OpenPartialHomeomorph (D.pants (inc.copy (j, 0)).1).Extension
      (D.pants (inc.copy (j, 1)).1).Extension)
    (hz : z.val ∈ E.source) (hpoint : E z.val = (D.referenceCuffBoundaryMap j z).val)
    (hsquare : ∀ x ∈ E.source, (D.pants (inc.copy (j, 1)).1).projection (E x) =
      (D.pants (inc.copy (j, 0)).1).projection x) :
    ∀ᶠ x in 𝓝 z.val, x ∈ (D.pants (inc.copy (j, 0)).1).kernel →
      E x ∉ closure (D.pants (inc.copy (j, 1)).1).kernel := by
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  let A := Σ a, (D.pants a).Extension
  have hn : (Sigma.mk (inc.copy (j, 0)).1 z.val : A) ≠ Sigma.mk (inc.copy (j, 1)).1 (E z.val) := by
    rw [hpoint]
    exact D.reference_paired_tagged_points_ne j z
  have hnear : ∀ᶠ x in 𝓝 z.val,
      (Sigma.mk (inc.copy (j, 0)).1 x : A) ≠ Sigma.mk (inc.copy (j, 1)).1 (E x) := by
    have h₀ : ContinuousAt (fun x => (Sigma.mk (inc.copy (j, 0)).1 x : A)) z.val :=
      continuous_sigmaMk.continuousAt
    have h₁ : ContinuousAt (fun x => (Sigma.mk (inc.copy (j, 1)).1 (E x) : A)) z.val :=
      continuous_sigmaMk.continuousAt.comp (E.continuousAt hz)
    have ho : IsOpen {p : A × A | p.1 ≠ p.2} := isClosed_eq continuous_fst continuous_snd |>.isOpen_compl
    exact (h₀.prodMk h₁).tendsto.eventually (ho.mem_nhds hn)
  filter_upwards [hnear, E.open_source.mem_nhds hz] with x hne hx
  intro hK hL
  let a : D.CompletedCut := ⟨(inc.copy (j, 0)).1, ⟨x, subset_closure hK⟩⟩
  let b : D.CompletedCut := ⟨(inc.copy (j, 1)).1, ⟨E x, hL⟩⟩
  have he : a = b := D.completedCutProjection_injective_off_cut a b
    (D.kernel_projection_off_cut _ x hK) (hsquare x hx).symm
  exact hne (congrArg (fun t : D.CompletedCut => (Sigma.mk t.1 t.2.val : A)) he)

/-- The two actual closed kernels cover a neighborhood under the SAME
projection-compatible germ. This is produced from the compact completed
cut and its exact two-point cuff fibres, including self-gluing. -/
theorem OriginalFNRealization.reference_germ_closed_sectors_cover
    (j : Fin (3 * g - 3))
    (z : range ((D.pants (inc.copy (j, 0)).1).cuff (inc.copy (j, 0)).2).curve)
    (E : OpenPartialHomeomorph (D.pants (inc.copy (j, 0)).1).Extension
      (D.pants (inc.copy (j, 1)).1).Extension)
    (hz : z.val ∈ E.source) (hpoint : E z.val = (D.referenceCuffBoundaryMap j z).val)
    (hsquare : ∀ x ∈ E.source, (D.pants (inc.copy (j, 1)).1).projection (E x) =
      (D.pants (inc.copy (j, 0)).1).projection x) :
    ∀ᶠ x in 𝓝 z.val, x ∈ closure (D.pants (inc.copy (j, 0)).1).kernel ∨
      E x ∈ closure (D.pants (inc.copy (j, 1)).1).kernel := by
  let := R.t2Space
  let := D.completedCut_compactSpace
  let P := D.pants (inc.copy (j, 0)).1
  let Q := D.pants (inc.copy (j, 1)).1
  let H := D.referenceCuffBoundaryMap j
  let l := P.projection_isLocalHomeomorph.localInverseAt z.val
  let r := Q.projection_isLocalHomeomorph.localInverseAt (H z).val
  let W₀ : Set (closure P.kernel) := Subtype.val ⁻¹' l.target
  let W₁ : Set (closure Q.kernel) := Subtype.val ⁻¹' r.target
  let N : Set D.CompletedCut :=
    (Sigma.mk (inc.copy (j, 0)).1 '' W₀) ∪ (Sigma.mk (inc.copy (j, 1)).1 '' W₁)
  have hN₀ : IsOpen (Sigma.mk (inc.copy (j, 0)).1 '' W₀ : Set D.CompletedCut) :=
    isOpenMap_sigmaMk _ (l.open_target.preimage continuous_subtype_val)
  have hN₁ : IsOpen (Sigma.mk (inc.copy (j, 1)).1 '' W₁ : Set D.CompletedCut) :=
    isOpenMap_sigmaMk _ (r.open_target.preimage continuous_subtype_val)
  have hN : IsOpen N := hN₀.union hN₁
  let c₀ := D.copyCuffProjectionHomeomorph (j, 0)
  let v := c₀ z
  let w₀ : D.CompletedCut := ⟨(inc.copy (j, 0)).1, ⟨z.val, D.reference_cuff_trace _ _ z.property⟩⟩
  let w₁ : D.CompletedCut := ⟨(inc.copy (j, 1)).1,
    ⟨(H z).val, D.reference_cuff_trace _ _ (H z).property⟩⟩
  have hc₀ : D.completedCopyPoint j v 0 = w₀ := by
    rw [D.completedCopyPoint_eq]
    exact congrArg (fun u : range (P.cuff (inc.copy (j, 0)).2).curve =>
      (Sigma.mk (inc.copy (j, 0)).1 ⟨u.val, D.reference_cuff_trace _ _ u.property⟩ : D.CompletedCut))
      (c₀.symm_apply_apply z)
  have hc₁ : D.completedCopyPoint j v 1 = w₁ := rfl
  have hcover (w : D.CompletedCut) (hw : D.completedCutProjection w = v.val) : w ∈ N := by
    obtain ⟨c, hc⟩ := D.completedCopyPoint_surjective_fiber j v w hw
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [hc₀] at hc
      rw [← hc]
      exact Or.inl ⟨w₀.2, P.projection_isLocalHomeomorph.self_mem_localInverseAt_target, rfl⟩
    · rw [hc₁] at hc
      rw [← hc]
      exact Or.inr ⟨w₁.2, Q.projection_isLocalHomeomorph.self_mem_localInverseAt_target, rfl⟩
  let O := (D.completedCutProjection '' Nᶜ)ᶜ
  have hO : IsOpen O := (D.completedCutProjection.continuous.isClosedMap _ hN.isClosed_compl).isOpen_compl
  have hvO : v.val ∈ O := by
    rintro ⟨w, hw, he⟩
    exact hw (hcover w he)
  have hproj : P.projection z.val = v.val := (D.copyCuffProjectionHomeomorph_val (j, 0) z).symm
  have hnear : ∀ᶠ x in 𝓝 z.val, P.projection x ∈ O :=
    P.projection.continuous.tendsto z.val |>.eventually (hO.mem_nhds (hproj.symm ▸ hvO))
  have hright : ∀ᶠ x in 𝓝 z.val, E x ∈ r.target :=
    (E.continuousAt hz).tendsto.eventually (r.open_target.mem_nhds
      (hpoint.symm ▸ Q.projection_isLocalHomeomorph.self_mem_localInverseAt_target))
  filter_upwards [hnear, hright, E.open_source.mem_nhds hz,
    l.open_target.mem_nhds P.projection_isLocalHomeomorph.self_mem_localInverseAt_target] with x hxO hxR hxE hxL
  obtain ⟨w, hw⟩ := D.completedCutProjection_surjective (P.projection x)
  have hwN : w ∈ N := by
    by_contra hn
    exact hxO ⟨w, hn, hw⟩
  rcases hwN with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · left
    have hyx : y.val = x := P.projection_isLocalHomeomorph.injOn_localInverseAt_target hy hxL hw
    exact hyx ▸ y.property
  · right
    have hyx : y.val = E x := Q.projection_isLocalHomeomorph.injOn_localInverseAt_target hy hxR
      (hw.trans (hsquare x hxE).symm)
    exact hyx ▸ y.property

end LowDimensionalTopology.Geometry.Teichmuller
