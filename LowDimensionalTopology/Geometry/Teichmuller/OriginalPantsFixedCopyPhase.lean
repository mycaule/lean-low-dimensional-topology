module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsKernelLiftConnected
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisRegionOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffReflectionClock
/-! Actual phase reversal on every fixed intrinsic cuff copy of the given
original pants reflection. The original arclength clock is produced from the
original closed geodesic. A genuine same-cover deck normalization preserves
its full axis; the same entire kernel preimage supplies its actual physical
side, so negative orientation derives reversal. All BV feet are arbitrary.
The final consumer produces the SAME quotient action and covering matrix
from the given original J. Exchanged intrinsic copies and the selected seam
foot half-period law remain separate parts of the full marked FN target. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

private theorem clock_surjective {Y : Type} [TopologicalSpace Y]
    {S : RiemannSurface Y} {B : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic B) {κ : ℝ → ℝ}
    (hcont : Continuous κ) (hmono : StrictMono κ)
    (hperiod : ∀ t, κ (t+1) = κ t + q.length.toReal) : Function.Surjective κ := by
  let L := q.length.toReal
  have hL : 0 < L := q.length_toReal_pos
  let K : CircleDeg1Lift :=
    { toOrderHom := ⟨fun t => κ t / L, fun _ _ h =>
        div_le_div_of_nonneg_right (hmono.monotone h) hL.le⟩
      map_add_one' := fun t => by
        change κ (t + 1) / L = κ t / L + 1
        rw [hperiod, add_div, div_self hL.ne'] }
  intro y
  obtain ⟨t, ht⟩ := K.continuous_iff_surjective.mp (hcont.div_const L) (y / L)
  exact ⟨t, (div_left_inj₀ hL.ne').mp ht⟩

theorem OriginalFNIntrinsicPants.phase_inverse_of_fixed_copy
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3))
    (hkernel : F '' D.kernel = D.kernel)
    (hcopies : ∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve)
    (g : GL (Fin 2) ℝ) (hg : g.val.det < 0)
    (hcover : ∀ z, D.model.halfPlaneCover (g • z) = F (D.model.halfPlaneCover z))
    (i : Fin 3) (hi : perm i = i)
    (c₀ c₁ : range (D.cuff i).curve) :
    originalCuffTwistPhase (D.cuff i) (D.simple i)
      (originalCuffReflectionFoot (D.cuff i) F (by simpa only [hi] using hcopies i) c₀)
      (originalCuffReflectionFoot (D.cuff i) F (by simpa only [hi] using hcopies i) c₁) =
      (originalCuffTwistPhase (D.cuff i) (D.simple i) c₀ c₁)⁻¹ := by
  let q := D.cuff i
  have hFq : F '' range q.curve = range q.curve := by simpa only [hi] using hcopies i
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hproj, hperiod⟩ := q.exists_actual_arclength_coordinate
  have hκsurj := clock_surjective q hκcont hκmono hperiod
  obtain ⟨L, hLγ⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  have haxis : range q.curve = D.model.halfPlaneCover '' L.carrier := by
    rw [hLγ]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨γ (κ t), mem_range_self _, hproj t⟩
    · rintro ⟨u, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hκsurj t
      exact ⟨s, (hproj s).symm.trans (congrArg (fun v => D.model.halfPlaneCover (γ v)) hs)⟩
  have hm : range q.curve ∈ range (fun j => range (D.cuff j).curve) := mem_range_self i
  rw [D.frontier_census] at hm
  obtain ⟨x, hx, htrace⟩ := hm
  obtain ⟨B, _hB, hkneg, hkcover, hkL⟩ :=
    D.model.exists_negative_geodesic_axis_normalization D.kernel_isHyperbolicPairOfPants
      q hx htrace.symm L haxis F hFq g hg hcover
  let k : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ B * g
  let V := D.model.halfPlaneCover ⁻¹' D.kernel
  obtain ⟨hV, hVne⟩ := D.halfPlane_kernel_preconnected
  have hoff : Disjoint V L.carrier := by
    apply disjoint_left.mpr
    intro u huV huL
    have hpu : D.model.halfPlaneCover u ∈ range q.curve := haxis.symm ▸ ⟨u, huL, rfl⟩
    have hf := connectedComponentIn_subset (frontier D.kernel) x (htrace ▸ hpu)
    rw [D.kernel_isHyperbolicPairOfPants.1.frontier_eq] at hf
    exact hf.2 huV
  have hpre : (k • ·) ⁻¹' V = V := by
    ext z
    change D.model.halfPlaneCover (k • z) ∈ D.kernel ↔ D.model.halfPlaneCover z ∈ D.kernel
    rw [hkcover]
    have h : F (D.model.halfPlaneCover z) ∈ F '' D.kernel ↔
        D.model.halfPlaneCover z ∈ D.kernel := F.injective.mem_set_image
    rwa [hkernel] at h
  have himage : (k • ·) '' V = V := by
    have h := (hGLIsometry k).toHomeomorph.image_preimage V
    change (k • ·) '' ((k • ·) ⁻¹' V) = V at h
    rwa [hpre] at h
  obtain ⟨c, hline⟩ := negative_realGL_geodesic_reversal_of_preconnected_region
    k hkneg L hkL V hV hVne hoff himage γ hγ.1 hLγ.symm
  exact originalCuffTwistPhase_of_axis_reflection q (D.simple i) F hFq
    (hGLIsometry k) hkcover hγ hκcont hκmono hproj hperiod c hline c₀ c₁

/-- Directly from the given original reflection, produce the same actual
quotient action and its full phase inversion on every fixed intrinsic copy. -/
theorem OriginalFNIntrinsicPants.exists_reflection_fixed_copy_phases
    (D : OriginalFNIntrinsicPants M C globalCuff) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J) (hJC : J '' C = C) :
    ∃ (F : D.Extension ≃ₜ D.Extension) (perm : Equiv.Perm (Fin 3)) (g : GL (Fin 2) ℝ),
      g.val.det < 0 ∧ (∀ x, D.projection (F x) = J (D.projection x)) ∧
      Function.Involutive F ∧ F '' D.kernel = D.kernel ∧
      F '' closure D.kernel = closure D.kernel ∧
      (∀ i, F '' range (D.cuff i).curve = range (D.cuff (perm i)).curve) ∧
      (∀ z, D.model.halfPlaneCover (g • z) = F (D.model.halfPlaneCover z)) ∧
      (∀ x y, D.model.distance (F x) (F y) = D.model.distance x y) ∧
      ∀ i, perm i = i → ∃ hc : F '' range (D.cuff i).curve = range (D.cuff i).curve,
        ∀ c₀ c₁ : range (D.cuff i).curve,
          originalCuffTwistPhase (D.cuff i) (D.simple i)
            (originalCuffReflectionFoot (D.cuff i) F hc c₀)
            (originalCuffReflectionFoot (D.cuff i) F hc c₁) =
            (originalCuffTwistPhase (D.cuff i) (D.simple i) c₀ c₁)⁻¹ := by
  obtain ⟨F, perm, g, hg, hprojection, hFF, hK, hcl, hcopies, hcover, hdist⟩ :=
    D.exists_negative_matrix_induced_reflection J hJ hJC
  refine ⟨F, perm, g, hg, hprojection, hFF, hK, hcl, hcopies, hcover, hdist, ?_⟩
  intro i hi
  refine ⟨by simpa only [hi] using hcopies i, ?_⟩
  intro c₀ c₁
  exact D.phase_inverse_of_fixed_copy F perm hK hcopies g hg hcover i hi c₀ c₁

end LowDimensionalTopology.Geometry.Teichmuller
