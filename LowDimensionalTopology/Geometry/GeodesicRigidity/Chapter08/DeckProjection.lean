module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.NativeLineCharts

@[expose] public section
noncomputable section

open Set Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

variable {L M : HalfPlaneLine}

def movedForm (c : NativeLineChart L) (g : SL(2, ℝ)) : Plane →ₗ[ℝ] ℝ :=
  c.ell.comp (kleinDeckEquiv g).symm.toLinearMap

def movedEmbed (c : NativeLineChart L) (g : SL(2, ℝ)) : Line →ₗ[ℝ] Plane :=
  (kleinDeckEquiv g).toLinearMap.comp c.embed

def movedRead (c : NativeLineChart L) (g : SL(2, ℝ)) : Plane →ₗ[ℝ] Line :=
  c.read.comp (kleinDeckEquiv g).symm.toLinearMap

theorem movedForm_carrier (c : NativeLineChart L) (g : SL(2, ℝ)) (z : ℍ) :
    z ∈ L.carrier ↔ movedForm c g (pointColumn (g • z)) = 0 := by
  obtain ⟨a, ha, h⟩ := kleinDeckEquiv_column g z
  have h' := congrArg (movedForm c g) h
  rw [map_smul] at h'
  change c.ell ((kleinDeckEquiv g).symm (kleinDeckEquiv g (pointColumn z))) =
    a * movedForm c g (pointColumn (g • z)) at h'
  rw [LinearEquiv.symm_apply_apply] at h'
  rw [c.carrier, h', mul_eq_zero, or_iff_right ha.ne']

private theorem proportional_of_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {v w : V} (h : a • v = b • w) :
    ∃ s : ℝ, s ≠ 0 ∧ v = s • w := by
  refine ⟨b/a, div_ne_zero hb ha, smul_right_injective V ha ?_⟩
  change a • v = a • ((b / a) • w)
  rw [smul_smul, mul_comm a, div_mul_cancel₀ _ ha]
  exact h

theorem movedEmbed_at (c : NativeLineChart L) (g : SL(2, ℝ)) (z : ℍ) (hz : z ∈ L.carrier) :
    ∃ s : ℝ, s ≠ 0 ∧ movedEmbed c g (param (c.coord z)) = s • pointColumn (g • z) := by
  obtain ⟨a, ha, h⟩ := kleinDeckEquiv_column g z
  apply proportional_of_smul (c.finite z hz) ha.ne'
  change _ • kleinDeckEquiv g (c.embed _) = _
  rw [← map_smul, ← c.embed_column z hz]
  exact h

theorem movedRead_at (c : NativeLineChart L) (g : SL(2, ℝ)) (z : ℍ) (hz : z ∈ L.carrier) :
    ∃ s : ℝ, s ≠ 0 ∧ movedRead c g (pointColumn (g • z)) = s • param (c.coord z) := by
  obtain ⟨a, ha, h⟩ := kleinDeckEquiv_column g z
  apply proportional_of_smul ha.ne' (c.finite z hz)
  have h' := congrArg (movedRead c g) h
  rw [map_smul] at h'
  calc
    _ = movedRead c g (kleinDeckEquiv g (pointColumn z)) := h'.symm
    _ = c.read (pointColumn z) := by simp [movedRead]
    _ = _ := c.read_column z hz

def deckProjectionMatrix (c : NativeLineChart L) (e : NativeLineChart M)
    (g k : SL(2, ℝ)) : Plane →ₗ[ℝ] Mat :=
  projectionMatrixLinearCenter (movedForm e k) (movedEmbed c g) (movedRead e k)

theorem deckProjectionMatrix_det (c : NativeLineChart L) (e : NativeLineChart M)
    (g k : SL(2, ℝ)) {B : Plane} (hg : movedForm c g B ≠ 0) (hk : movedForm e k B ≠ 0) :
    (deckProjectionMatrix c e g k B).det ≠ 0 := by
  apply projectionMatrixLinearCenter_det_ne_zero (movedForm c g) _ _ _ B hg hk
    ((kleinDeckEquiv g).injective.comp c.embed_injective)
  · intro u
    simpa [movedForm, movedEmbed] using c.embed_mem u
  · intro u hu v hv h
    apply (kleinDeckEquiv k).symm.injective
    exact e.read_injOn hu hv h

theorem centralProjection_on_native_connector (Q : HalfPlaneLine) (ell : Plane →ₗ[ℝ] ℝ)
    {B u v : ℍ} (hBu : B ≠ u) (hBv : B ≠ v)
    (hB : B ∈ Q.carrier) (hu : u ∈ Q.carrier) (hv : v ∈ Q.carrier)
    (hoff : ell (pointColumn B) ≠ 0) (hline : ell (pointColumn v) = 0) :
    ∃ s : ℝ, s ≠ 0 ∧ centralProjection ell (pointColumn B) (pointColumn u) = s • pointColumn v := by
  obtain ⟨a, b, h⟩ := nativeLine_span_pair Q hBu hB hu hv
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, zero_smul, add_zero] at h
    have h₂ := congrFun h (2 : Fin 3)
    change a * 1 = 1 at h₂
    rw [mul_one] at h₂
    rw [h₂, one_smul] at h
    exact hBv (pointColumn_injective h)
  have hh := congrArg (centralProjection ell (pointColumn B)) h
  rw [map_add, map_smul, map_smul, centralProjection_apply ell _ (pointColumn B),
    sub_self, smul_zero, zero_add, centralProjection_apply ell _ (pointColumn v),
    hline, zero_smul, sub_zero] at hh
  exact proportional_of_smul hb hoff hh

def matrixProjectivity (A : Mat) : PGL(2, ℝ) :=
  if hd : A.det ≠ 0 then Matrix.ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero A hd) else 1

theorem matrixProjectivity_at {A : Mat} (hd : A.det ≠ 0) {t w s : ℝ} (hs : s ≠ 0)
    (he : A.mulVec (param t) = s • param w) :
    matrixProjectivity A • (t : OnePoint ℝ) = (w : OnePoint ℝ) := by
  have h₁ : A 1 0 * t + A 1 1 = s := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, param] using congrFun he (1 : Fin 2)
  have h₀ : A 0 0 * t + A 0 1 = s*w := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, param] using congrFun he (0 : Fin 2)
  rw [matrixProjectivity, dite_eq_left hd, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  change (if A 1 0*t + A 1 1 = 0 then _ else
    (((A 0 0*t + A 0 1)/(A 1 0*t + A 1 1) : ℝ) : OnePoint ℝ)) = _
  rw [h₁, h₀, ite_eq_right hs, mul_div_cancel_left₀ _ hs]

theorem deckProjectionMatrix_at (c : NativeLineChart L) (e : NativeLineChart M)
    (g k : SL(2, ℝ)) (Q : HalfPlaneLine) {B u v : ℍ}
    (hu : u ∈ L.carrier) (hv : v ∈ M.carrier) (hBu : B ≠ g • u) (hBv : B ≠ k • v)
    (hB : B ∈ Q.carrier) (hgu : g • u ∈ Q.carrier) (hkv : k • v ∈ Q.carrier)
    (hg : movedForm c g (pointColumn B) ≠ 0) (hk : movedForm e k (pointColumn B) ≠ 0) :
    matrixProjectivity (deckProjectionMatrix c e g k (pointColumn B)) •
      (c.coord u : OnePoint ℝ) = (e.coord v : OnePoint ℝ) := by
  obtain ⟨a, ha, h₁⟩ := movedEmbed_at c g u hu
  obtain ⟨b, hb, h₂⟩ := centralProjection_on_native_connector Q (movedForm e k) hBu hBv
    hB hgu hkv hk ((movedForm_carrier e k v).mp hv)
  obtain ⟨d, hd, h₃⟩ := movedRead_at e k v hv
  apply matrixProjectivity_at (deckProjectionMatrix_det c e g k hg hk)
    (mul_ne_zero (mul_ne_zero ha hb) hd)
  rw [deckProjectionMatrix, projectionMatrixLinearCenter_mulVec, h₁, map_smul, h₂, map_smul,
    map_smul, h₃, smul_smul, smul_smul, mul_assoc]

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
