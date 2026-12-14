/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreOpenCharts
public import LowDimensionalTopology.Geometry.Surfaces.AnalyticSeamAtlas
public import LowDimensionalTopology.Geometry.Surfaces.RetainedPresentationEmbedding
public import Mathlib.Analysis.Normed.Module.Connected

/-! The original analytic atlas and the new disk charts define a compact Riemann surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

variable [T2Space X]

theorem connectedSpace (hK : IsConnected K) : ConnectedSpace D.Space := by
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK
  have hc := isConnected_range D.isClosedEmbedding_core.continuous
  obtain ⟨p, hp⟩ := hc.nonempty
  refine connectedSpace_iff_connectedComponent.mpr ⟨p, eq_univ_of_forall fun y => ?_⟩
  have hy : y ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
  rcases hy with hy | ⟨⟨i, w⟩, rfl⟩
  · exact hc.isPreconnected.subset_connectedComponent hp hy
  · let : ConnectedSpace Disk := isConnected_iff_connectedSpace.mp
      ⟨⟨0, by simp⟩, (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected⟩
    let F : Disk → D.Space := fun z => D.caps (i, z)
    have hF : Continuous F := D.isClosedEmbedding_caps.continuous.comp
      (continuous_const.prodMk continuous_id)
    have hmeet : (range D.core ∩ range F).Nonempty :=
      ⟨_, ⟨D.seam (i, 1), D.core_seam (i, 1)⟩,
        ⟨(rim (i, (1 : Circle))).2, rfl⟩⟩
    exact (hc.union hmeet (isConnected_range hF)).isPreconnected.subset_connectedComponent
      (Or.inl hp) (Or.inr (mem_range_self w))

/-- Compatible boundary coordinates suffice to construct the closed surface.
All overlap checks are in the original atlas. -/
theorem exists_analytic_surface (R : RiemannSurface X) (hK : IsConnected K)
    (hne : (interior K).Nonempty)
    (ha : ∀ i, ∀ c ∈ R.charts, AnalyticOnNhd ℂ ((D.e i).trans c) ((D.e i).trans c).source) :
    ∃ (T : ClosedRiemannSurface D.Space) (b : Fin D.count → OpenPartialHomeomorph ℂ D.Space),
      (∀ i, (b i).source = Metric.ball (0 : ℂ) (D.r i)) ∧
      (∀ i, EqOn (b i) (D.patch i) (b i).source) ∧
      (∀ i, (b i).symm ∈ T.charts) ∧
      ∀ {Z : Type} [TopologicalSpace Z] {A : RiemannAtlas Z} (f : Z → K),
        (∀ z, (f z).val ∈ interior K) → RiemannAnalyticMap A R.toRiemannAtlas
          (Subtype.val ∘ f) → RiemannAnalyticMap A T.toRiemannAtlas (D.core ∘ f) := by
  choose b hb he using D.exists_cap_chart
  obtain ⟨a, hsource, hold⟩ := D.exists_old_chart hne
  have ht (i : Fin D.count) : (b i).target = D.patch i '' Metric.ball (0 : ℂ) (D.r i) := by
    rw [← (b i).image_source_eq_target, image_congr (he i), hb]
  have hdis : Pairwise fun i j => Disjoint (b i).target (b j).target := by
    intro i j hij
    rw [ht, ht]
    exact D.patch_images_disjoint hij
  have hcover (y : D.Space) : y ∈ a.target ∨ ∃ i, y ∈ (b i).target := by
    by_cases hc : y ∈ range D.caps
    · obtain ⟨p, rfl⟩ := hc
      right
      refine ⟨p.1, ?_⟩
      rw [ht]
      exact mem_preimage.mp ((D.cap_preimage_patch p.1).symm.subset (show p ∈
        Prod.fst ⁻¹' ({p.1} : Set (Fin D.count)) from rfl))
    · left
      have hy : y ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
      obtain ⟨x, rfl⟩ := hy.resolve_right hc
      have hx := not_not.mp (mt (D.core_mem_caps_iff_not_interior x).mpr hc)
      exact (hold x hx) ▸ a.map_source (hsource.symm.subset hx)
  have hac (i : Fin D.count) (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ R.charts) :
      AnalyticOnNhd ℂ ((b i).trans (a.symm.trans c))
        ((b i).trans (a.symm.trans c)).source := by
    let t := (b i).trans (a.symm.trans c)
    have hcomp (z : ℂ) (hz : z ∈ t.source) :
        z ∈ ((D.e i).trans c).source ∧ t z = ((D.e i).trans c) z := by
      have h₁ : z ∈ (b i).source := hz.1
      have hr : ‖z‖ < D.r i := by simpa using (hb i).subset h₁
      have h₂ : b i z ∈ a.target := hz.2.1
      have hy := hsource.subset (a.map_target h₂)
      let x : K := ⟨a.symm (b i z), interior_subset hy⟩
      have hzx : D.patch i z = D.core x :=
        (he i h₁).symm.trans ((a.right_inv h₂).symm.trans (hold x hy))
      obtain ⟨hs, hx⟩ := (D.patch_eq_core_iff i hr.le x).mp hzx
      have hxc : x.val ∈ c.source := hz.2.2
      exact ⟨⟨D.band i z hs hr.le, show D.e i z ∈ c.source from hx.symm ▸ hxc⟩, congrArg c hx.symm⟩
    intro z hz
    apply (ha i c hc z (hcomp z hz).1).congr
    filter_upwards [t.open_source.mem_nhds hz] with w hw
    exact (hcomp w hw).2.symm
  let G : AnalyticSeamAtlas Unit (Fin D.count) X D.Space :=
    { atlas := fun _ => R.toRiemannAtlas
      sheet := fun _ => a
      patch := b
      sheets_disjoint := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
      patches_disjoint := hdis
      cover := fun y => (hcover y).imp_left fun h => ⟨(), h⟩
      analytic := fun i _ => hac i }
  let T : ClosedRiemannSurface D.Space :=
    { toRiemannAtlas := G.glued
      t2Space := D.t2Space
      connectedSpace := D.connectedSpace hK
      compactSpace := D.compactSpace }
  refine ⟨T, b, hb, he, G.patch_mem, ?_⟩
  intro Z _ A f hf hfa
  have h := G.analytic_comp_sheet () hfa (fun z => hsource.symm.subset (hf z))
  have heq : D.core ∘ f = G.sheet () ∘ (Subtype.val ∘ f) :=
    funext fun z => (hold (f z) (hf z)).symm
  rw [heq]
  exact h

end RoundCoreCollars


end LowDimensionalTopology.Geometry.Surfaces
