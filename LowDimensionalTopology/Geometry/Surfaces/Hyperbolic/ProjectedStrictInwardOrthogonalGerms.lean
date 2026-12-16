module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ProjectedInwardOrthogonalGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RegularOrthogonalInwardGerms

/-! Regular projected endpoint germs retain membership in the open segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

/-- Enlarging the two traces retains the same regular inward germs. -/
theorem HasRegularOrthogonalInwardGerms.mono
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {A L A' L' : Set X} {x : X}
    (h : HasRegularOrthogonalInwardGerms R A L x)
    (hA : A ⊆ A') (hL : L ⊆ L') :
    HasRegularOrthogonalInwardGerms R A' L' x := by
  obtain ⟨α, β, g, v, w, hg, hx, hα, hβ, hcα, hcβ, hdα, hdβ,
    hv, hw, hangle, ε, hε, hin⟩ := h
  exact ⟨α, β, g, v, w, hg, hx, hα, hβ, hcα, hcβ, hdα, hdβ,
    hv, hw, hangle, ε, hε, fun t ht => ⟨hA (hin t ht).1, hL (hin t ht).2⟩⟩

/-- Orthogonal native segments give actual regular germs in the original
atlas, with the first germ strictly inside the finite projected segment. -/
theorem HyperbolicSurfaceModel.regularOrthogonalInwardGerms_projected
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L N : HalfPlaneLine) (z w v : ℍ)
    (horth : L.OrthogonalAt N z) (hzw : z ≠ w) (hzv : z ≠ v)
    (hw : w ∈ L.carrier) (hv : v ∈ N.carrier) :
    HasRegularOrthogonalInwardGerms R
      (M.halfPlaneCover '' openHSegment z w)
      (M.halfPlaneCover '' N.carrier) (M.halfPlaneCover z) := by
  obtain ⟨g, hg, hgz⟩ := R.toRiemannAtlas.cover (M.halfPlaneCover z)
  obtain ⟨γ, a, ha, hγ0, hγ, hDγ, _, ε, hε, hclipγ⟩ :=
    L.exists_inward_regular_endpoint_germ z w hzw horth.1 hw
  obtain ⟨σ, b, hb, hσ0, hσ, hDσ, _, η, hη, hclipσ⟩ :=
    N.exists_inward_regular_endpoint_germ z v hzv horth.2.1 hv
  obtain ⟨d, _hd, hpγ, hpσ, hnγ, hnσ, hangle⟩ :=
    M.projected_orthogonal_curve_derivatives L N z horth γ σ 0 a b ha hb
      hγ hσ hγ0 hσ0 hDγ hDσ g hg hgz
  refine ⟨(fun t => M.halfPlaneCover (γ t)), (fun t => M.halfPlaneCover (σ t)),
    g, d * (a • L.tangentAt z), d * (b • N.tangentAt z), hg, hgz,
    congrArg M.halfPlaneCover hγ0, congrArg M.halfPlaneCover hσ0,
    M.halfPlaneCover_covering.continuous.continuousAt.comp hγ,
    M.halfPlaneCover_covering.continuous.continuousAt.comp hσ,
    hpγ, hpσ, ?_, ?_, hangle, min ε η, lt_min_iff.mpr ⟨hε, hη⟩, ?_⟩
  · simpa only [hpγ.deriv] using hnγ
  · simpa only [hpσ.deriv] using hnσ
  · intro t ht
    have htγ : t ∈ Ioo (0 : ℝ) ε := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have htσ : t ∈ Ioo (0 : ℝ) η := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    exact ⟨⟨γ t, hclipγ t htγ, rfl⟩,
      ⟨σ t, N.hConvex z horth.2.1 v hv
        ((mem_openHSegment_iff hzv).mp (hclipσ t htσ)).1, rfl⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
