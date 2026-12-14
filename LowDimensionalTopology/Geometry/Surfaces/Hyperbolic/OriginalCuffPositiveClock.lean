module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionPhase
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceStrips
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisRegionOrientation
/-!
# Original full BV phase under an actual positive cuff-axis clock

The original simple cuff's genuine arclength lift is aligned to any specified
complete covering line by an actual same-cover deck transformation. A positive
axis clock is unchanged under either orientation of a unit parameter. The
full original length-coordinate then proves preservation of every pair of
ordered actual feet, including singular original clocks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

theorem OriginalClosedGeodesic.exists_arclength_coordinate_on_covering_line
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier) :
    ∃ (γ : ℝ → ℍ) (κ : ℝ → ℝ),
      IsHGeodesicParam γ ∧ range γ = L.carrier ∧ Continuous κ ∧ StrictMono κ ∧
      (∀ t, M.halfPlaneCover (γ (κ t)) = q.curve t) ∧
      ∀ t, κ (t + 1) = κ t + q.length.toReal := by
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ht, hAΓ, hcov, _f, _hf, _hperiod, _hfull⟩ :=
    q.exists_actual_hyperbolic_axis_lift hp
  obtain ⟨η, κ, hη, hηrange, hκcont, hκmono, hproj, hperiod⟩ :=
    q.exists_arclength_coordinate_of_covers hp A hAΓ hA ht hcov
  let L₀ := hHyperbolicAxis A hA ht
  have hsrc : range q.curve = M.halfPlaneCover '' L₀.carrier :=
    q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  have hq₀ : q.curve 0 ∈ M.halfPlaneCover '' L.carrier := haxis ▸ mem_range_self 0
  obtain ⟨v, hv, hpv⟩ := hq₀
  obtain ⟨B, hBΓ, hBpoint⟩ := (hp.2.2.2 (η (κ 0)) v).mp ((hproj 0).trans hpv.symm)
  have hB := (hΓ B).mp hBΓ
  let K := L₀.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
  have hK : K.carrier = (B • · : ℍ → ℍ) '' L₀.carrier := L₀.realGLMap_carrier _
  have hvK : v ∈ K.carrier := by
    rw [hK]
    exact ⟨η (κ 0), hηrange ▸ mem_range_self _, hBpoint⟩
  have hKtrace (w : ℍ) (hw : w ∈ K.carrier) : M.halfPlaneCover w ∈ range q.curve := by
    rw [hK] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [hB]
    exact hsrc.symm ▸ ⟨a, ha, rfl⟩
  have hLtrace (w : ℍ) (hw : w ∈ L.carrier) : M.halfPlaneCover w ∈ range q.curve :=
    haxis.symm ▸ ⟨w, hw, rfl⟩
  obtain ⟨H, O, hO, hvO, _hHO, hlocal⟩ := q.trace_preimage_isolated_line hq v (hLtrace v hv)
  have hKH : K = H := halfPlaneLine_eq_of_open_segment H K O hO ⟨v, hvK, hvO⟩ (by
    rintro w ⟨hwK, hwO⟩
    exact hlocal ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' range q.curve from ⟨hwO, hKtrace w hwK⟩))
  have hLH : L = H := halfPlaneLine_eq_of_open_segment H L O hO ⟨v, hv, hvO⟩ (by
    rintro w ⟨hwL, hwO⟩
    exact hlocal ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' range q.curve from ⟨hwO, hLtrace w hwL⟩))
  have hKL : K = L := hKH.trans hLH.symm
  let γ : ℝ → ℍ := fun t => B • η t
  have hγrange : range γ = L.carrier := by
    change range ((B • · : ℍ → ℍ) ∘ η) = _
    rw [range_comp, hηrange, ← hK, hKL]
  have hγ : IsHGeodesicParam γ := ⟨(hSLIsometry B).isometry.comp hη.1, by
    rw [hγrange]
    exact L.isHLine⟩
  exact ⟨γ, κ, hγ, hγrange, hκcont, hκmono, fun t => (hB _).trans (hproj t), hperiod⟩

/-- A translation on the actual axis remains a translation in every unit
parameter of the same complete line, with either possible orientation. -/
theorem geodesic_translation_of_normalizer
    (k n : GL (Fin 2) ℝ) (hn : 0 < n.val.det) (c : ℝ)
    (hc : ∀ t, k • normalizerGeodesic n t = normalizerGeodesic n (c + t))
    (γ : ℝ → ℍ) (hγ : Isometry γ)
    (hγrange : range γ = range (normalizerGeodesic n)) :
    ∃ a : ℝ, ∀ t, k • γ t = γ (a + t) := by
  let f : ℝ → ℝ := fun t => Real.log (n • γ t).im
  have hpoint (t : ℝ) : normalizerGeodesic n (f t) = γ t := by
    have hm : γ t ∈ range (normalizerGeodesic n) := hγrange ▸ mem_range_self t
    obtain ⟨s, hs⟩ := hm
    dsimp only [f]
    rw [← hs]
    change normalizerGeodesic n (Real.log (n • (n⁻¹ • imaginaryAxisParam s)).im) = _
    simp only [smul_inv_smul, imaginaryAxisParam, UpperHalfPlane.mk_im, Real.log_exp]
  have hf : Isometry f := Isometry.of_dist_eq (fun s t => by
    rw [← (normalizerGeodesic_isometry n hn).dist_eq, hpoint, hpoint, hγ.dist_eq])
  rcases real_isometry_affine_cases f hf with h | h
  · refine ⟨c, ?_⟩
    intro t
    rw [← hpoint t, hc, ← hpoint (c + t)]
    congr 1
    rw [h t, h (c + t)]
    ring
  · refine ⟨-c, ?_⟩
    intro t
    rw [← hpoint t, hc, ← hpoint (-c + t)]
    congr 1
    rw [h t, h (-c + t)]
    ring

/-- A genuine translation of the same original covering axis preserves the
full BV phase of the same two ordered original feet. -/
theorem originalCuffTwistPhase_of_axis_translation
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJq : J '' range q.curve = range q.curve)
    (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, M.halfPlaneCover (ι u) = J (M.halfPlaneCover u))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t, M.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (c : ℝ) (hline : ∀ t, ι (γ t) = γ (c + t))
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJq c₀)
        (originalCuffReflectionFoot q J hJq c₁) = originalCuffTwistPhase q hq c₀ c₁ := by
  let L := q.length.toReal
  have hL : 0 < L := q.length_toReal_pos
  let F : CircleDeg1Lift :=
    { toOrderHom := ⟨fun t => κ t / L, fun _ _ h =>
        div_le_div_of_nonneg_right (hκmono.monotone h) hL.le⟩
      map_add_one' := fun t => by
        change κ (t + 1) / L = κ t / L + 1
        rw [hperiod, add_div, div_self hL.ne'] }
  have hsurj : Function.Surjective κ := by
    intro y
    obtain ⟨t, ht⟩ := F.continuous_iff_surjective.mp (hκcont.div_const L) (y / L)
    exact ⟨t, (div_left_inj₀ hL.ne').mp ht⟩
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ hκmono hsurj
  let τ : ℝ → ℝ := fun t => K.symm (c + κ t)
  have hcoord (t : ℝ) : κ (τ t) = c + κ t := K.apply_symm_apply _
  have hcoordinate (p : range q.curve) :
      ((originalCuffLengthCoordinate q hq (originalCuffReflectionFoot q J hJq p) : ℝ) :
        AddCircle q.length.toReal) =
      ((κ (τ (originalCuffPointTime q hq p)) - κ 0 : ℝ) : AddCircle q.length.toReal) := by
    apply originalCuffLengthCoordinate_coe_of_arclength_parameter q hq hγ hκcont hκmono hproj hperiod
    change q.curve (τ (originalCuffPointTime q hq p)) = J p.val
    rw [← hproj, hcoord, ← hline, hcover, hproj, originalCuffPointTime_spec]
  have hdiff :
      (κ (τ (originalCuffPointTime q hq c₁)) - κ 0) -
        (κ (τ (originalCuffPointTime q hq c₀)) - κ 0) =
      (κ (originalCuffPointTime q hq c₁) - κ 0) -
        (κ (originalCuffPointTime q hq c₀) - κ 0) := by rw [hcoord, hcoord]; ring
  have hclass := congrArg (fun t : ℝ => (t : AddCircle q.length.toReal)) hdiff
  simp only [AddCircle.coe_sub] at hclass
  unfold originalCuffTwistPhase originalCuffSignedDisplacement
  simp only [AddCircle.coe_sub]
  rw [hcoordinate c₁, hcoordinate c₀,
    originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj c₁,
    originalCuffLengthCoordinate_of_arclength_coordinate q hq hγ hκcont hκmono hproj c₀]
  simp only [AddCircle.coe_sub]
  rw [hclass]

/-- The original full BV phase is preserved by the actually produced positive
axis clock, for any original simple full-period parametrization of that cuff. -/
theorem originalCuffTwistPhase_of_normalizer_translation
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X) (hJq : J '' range q.curve = range q.curve)
    (k n : GL (Fin 2) ℝ) (hn : 0 < n.val.det)
    (hcover : ∀ u, M.halfPlaneCover (k • u) = J (M.halfPlaneCover u))
    (htrace : range q.curve = M.halfPlaneCover '' range (normalizerGeodesic n))
    (c : ℝ) (hclock : ∀ t, k • normalizerGeodesic n t = normalizerGeodesic n (c + t))
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJq c₀)
        (originalCuffReflectionFoot q J hJq c₁) = originalCuffTwistPhase q hq c₀ c₁ := by
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine (normalizerGeodesic_isHLine n hn)
  have haxis : range q.curve = M.halfPlaneCover '' L.carrier := htrace.trans (congrArg _ hL.symm)
  obtain ⟨γ, κ, hγ, hγrange, hκcont, hκmono, hproj, hperiod⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L haxis
  obtain ⟨a, ha⟩ := geodesic_translation_of_normalizer k n hn c hclock γ hγ.1 (hγrange.trans hL)
  exact originalCuffTwistPhase_of_axis_translation q hq J hJq (hGLIsometry k) hcover
    hγ hκcont hκmono hproj hperiod a ha c₀ c₁

end LowDimensionalTopology.Geometry.Surfaces
