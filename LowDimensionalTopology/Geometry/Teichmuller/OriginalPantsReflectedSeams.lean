module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectedCuffs
/-!
# Transport the actual original geodesic arcs by a genuine covering isometry

The original all-rectifiable local minimum definition yields its actual line
lift. The existing monotone coordinate theorem then transports that whole
curve through the given covering isometry, retaining its arbitrary clock.
Arc injectivity and the genuine two-sided geodesic extension are preserved.
The FN consumer maps the SAME selected seam curve and derives its kernel,
closure and permuted-cuff endpoints from the constructed original reflection.
Shortest-seam and orthogonal-foot matching remain subsequent steps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

private theorem original_minimizing_monotone_coordinate
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {α : ℝ → X}
    (hα : IsOriginalLocallyMinimizingArc M α) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ), IsHGeodesicParam γ ∧
      Continuous κ ∧ StrictMono κ ∧ ∀ t, M.halfPlaneCover (γ (κ t)) = α t := by
  obtain ⟨f, S, hproj, hS, hfS⟩ := hα.exists_hLine_lift
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hS
  obtain ⟨γ, hγiso, hγrange⟩ := L.exists_isometric_param
  have hγ : IsHGeodesicParam γ := ⟨hγiso, hγrange.symm ▸ L.isHLine⟩
  have hfinj : IsLocallyInjective f := by
    obtain ⟨_hc, hlocal⟩ := hα
    intro x
    obtain ⟨_U, a, b, _hU, _hxU, hax, hxb, _hαU, hinj, _hmin⟩ := hlocal x
    refine ⟨Ioo a b, isOpen_Ioo, ⟨hax, hxb⟩, ?_⟩
    intro s hs t ht he
    exact hinj hs ht ((hproj s).symm.trans ((congrArg M.halfPlaneCover he).trans (hproj t)))
  obtain ⟨κ, hc, hm | ha, hpoint⟩ := exists_monotone_coordinate_on_isometric_line f.continuous hfinj hγiso
    (by rw [hγrange, hL]; exact hfS)
  · exact ⟨γ, κ, hγ, hc, hm, fun t => (congrArg M.halfPlaneCover (hpoint t)).trans (hproj t)⟩
  · let δ : ℝ → ℍ := fun t => γ (-t)
    have hrange : range δ = range γ := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨-t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨-t, by simp [δ]⟩
    have hδ : IsHGeodesicParam δ := ⟨hγiso.comp isometry_neg, hrange.symm ▸ hγ.2⟩
    refine ⟨δ, fun t => -κ t, hδ, hc.neg, (fun s t hst => neg_lt_neg (ha hst)), ?_⟩
    intro t
    change M.halfPlaneCover (γ (- -κ t)) = α t
    rw [neg_neg, hpoint, hproj]

/-- The full original all-rectifiable locally minimizing curve definition
is preserved by a genuine covering isometry, including arbitrary clocks. -/
theorem IsOriginalLocallyMinimizingArc.map_covering_isometry
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (F : X → Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z, N.halfPlaneCover (ι z) = F (M.halfPlaneCover z))
    {α : ℝ → X} (hα : IsOriginalLocallyMinimizingArc M α) :
    IsOriginalLocallyMinimizingArc N (F ∘ α) := by
  obtain ⟨γ, κ, hγ, hc, hm, hproj⟩ := original_minimizing_monotone_coordinate hα
  let δ : ℝ → ℍ := fun t => ι (γ t)
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  obtain ⟨K, hK⟩ := Hyperbolic.Isometry.halfPlane_image_hLine ι.isometry L
  have hδ : IsHGeodesicParam δ := by
    refine ⟨ι.isometry.comp hγ.1, ?_⟩
    have he : range δ = K.carrier := by
      change range ((ι : ℍ → ℍ) ∘ γ) = K.carrier
      rw [range_comp, ← hL, hK]
    exact he.symm ▸ K.isHLine
  have heq : (fun t => N.halfPlaneCover (δ (κ t))) = F ∘ α := by
    funext t
    exact (hcover (γ (κ t))).trans (congrArg F (hproj t))
  rw [← heq]
  exact N.original_locallyMinimizingArc_projected_monotone_geodesic hδ hc hm

/-- Map the same finite embedded original geodesic arc, retaining its
actual parameter and extension through both endpoints. -/
theorem IsOriginalGeodesicArc.map_covering_isometry
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (F : X ≃ₜ Y) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z, N.halfPlaneCover (ι z) = F (M.halfPlaneCover z))
    {c : I → X} (hc : IsOriginalGeodesicArc M c) :
    IsOriginalGeodesicArc N (F ∘ c) := by
  obtain ⟨hinj, α, hα, hpoint⟩ := hc
  refine ⟨F.injective.comp hinj, F ∘ α, hα.map_covering_isometry F ι hcover, ?_⟩
  intro t
  exact congrArg F (hpoint t)
end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {genus : ℕ}
  {inc : OriginalFNCuffIncidence genus}

/-- The given original reflection maps the literal selected FN seam to a
real geodesic arc with the derived intrinsic-copy endpoints. -/
theorem OriginalFNRealization.exists_reflected_seam_arc
    (D : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJP : ∀ a, J '' (D.component a).val = (D.component a).val)
    (s : Fin (3 * genus - 3) × Fin 2) :
    let P := D.pants (inc.copy s).1
    let c := (D.seam s).curve
    ∃ (F : P.Extension ≃ₜ P.Extension) (perm : Equiv.Perm (Fin 3)) (g : GL (Fin 2) ℝ),
      g.val.det < 0 ∧ (∀ x, P.projection (F x) = J (P.projection x)) ∧
      Function.Involutive F ∧ F '' P.kernel = P.kernel ∧
      F '' closure P.kernel = closure P.kernel ∧
      (∀ i, F '' range (P.cuff i).curve = range (P.cuff (perm i)).curve) ∧
      (∀ z, P.model.halfPlaneCover (g • z) = F (P.model.halfPlaneCover z)) ∧
      (∀ x y, P.model.distance (F x) (F y) = P.model.distance x y) ∧
      IsOriginalGeodesicArc P.model (F ∘ c) ∧ range (F ∘ c) ⊆ closure P.kernel ∧
      (∀ t ∈ Ioo (0 : I) 1, F (c t) ∈ P.kernel) ∧
      F (c 0) ∈ range (P.cuff (perm (inc.copy s).2)).curve ∧
      F (c 1) ∈ range (P.cuff (perm (inc.other s))).curve := by
  let P := D.pants (inc.copy s).1
  obtain ⟨F, perm, g, hg, hπ, hinv, hK, hcl, hperm, hcover, hdist⟩ :=
    P.exists_negative_matrix_induced_reflection J hJ (hJP (inc.copy s).1)
  refine ⟨F, perm, g, hg, hπ, hinv, hK, hcl, hperm, hcover, hdist, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsOriginalGeodesicArc.map_covering_isometry F (hGLIsometry g) hcover
      (D.seam_geodesic s)
  · rintro y ⟨t, rfl⟩
    exact hcl ▸ mem_image_of_mem F (D.seam_closed s (mem_range_self t))
  · intro t ht
    exact hK ▸ mem_image_of_mem F (D.seam_interior s t ht)
  · exact hperm (inc.copy s).2 ▸ mem_image_of_mem F (D.seam_start s)
  · exact hperm (inc.other s) ▸ mem_image_of_mem F (D.seam_end s)
end LowDimensionalTopology.Geometry.Teichmuller
