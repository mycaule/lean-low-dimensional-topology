module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscAutomorphismKernel
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyDiscNormalization
public import LowDimensionalTopology.External.LiZhongQC.Ch05.S20_SchwarzDomains
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The actual disc kernel is independent of the two normalization choices

The existing same-coefficient comparison gives a conformal disc automorphism.
Its finite Blaschke kernel identity cancels the normalization at every pair of
disc points where the actual native map is real differentiable. The original
quasiconformal map supplies this precise locus almost everywhere.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami LiZhongQC

variable {Γ : Subgroup Deck}

/-- The actual source and native kernels agree on the real differentiability
locus of the native map, for the same transported coefficient. -/
theorem nativeCayleyMap_source_kernel_eq_of_differentiable
    (ν : Ball Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    {u v : ℂ} (hu : u ∈ unitDisc) (hv : v ∈ unitDisc)
    (hdu : DifferentiableAt ℝ (nativeCayleyMap ν) u)
    (hdv : DifferentiableAt ℝ (nativeCayleyMap ν) v) :
    dz (TakhtajanTeo.wD κ) u * conj (dz (TakhtajanTeo.wD κ) v) /
        (1 - TakhtajanTeo.wD κ u * conj (TakhtajanTeo.wD κ v)) ^ 2 =
      dz (nativeCayleyMap ν) u * conj (dz (nativeCayleyMap ν) v) /
        (1 - nativeCayleyMap ν u * conj (nativeCayleyMap ν v)) ^ 2 := by
  obtain ⟨A, hA, hWA⟩ := nativeCayleyMap_source_normalization_of_ae ν κ hκae
  obtain ⟨c, a, hc, ha, hAform⟩ := exists_rotation_blaschke_of_isConformalOnto_unitDisc hA
  let M : ℂ → ℂ := fun z => c * blaschke a z
  have hmaps : ∀ z ∈ unitDisc, nativeCayleyMap ν z ∈ unitDisc := by
    intro z hz
    rw [← nativeCayleyMap_image ν]
    exact mem_image_of_mem _ hz
  have hrel : ∀ z ∈ unitDisc, TakhtajanTeo.wD κ z = M (nativeCayleyMap ν z) := by
    intro z hz
    exact (hWA z hz).trans (hAform (hmaps z hz))
  have hM : ∀ z ∈ unitDisc,
      HasDerivAt M (c * ((1 - a * conj a) / (1 - conj a * z) ^ 2)) z := by
    intro z hz
    exact (hasDerivAt_blaschke ha (mem_ball_zero_iff.mp hz)).const_mul c
  have hderiv : ∀ z ∈ unitDisc, DifferentiableAt ℝ (nativeCayleyMap ν) z →
      dz (TakhtajanTeo.wD κ) z =
        (c * ((1 - a * conj a) / (1 - conj a * nativeCayleyMap ν z) ^ 2)) *
          dz (nativeCayleyMap ν) z := by
    intro z hz hdz
    have he : TakhtajanTeo.wD κ =ᶠ[𝓝 z] M ∘ nativeCayleyMap ν := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hrel w hw
    calc
      dz (TakhtajanTeo.wD κ) z = dz (M ∘ nativeCayleyMap ν) z :=
        (t203_c1_dz_congr he).1
      _ = deriv M (nativeCayleyMap ν z) * dz (nativeCayleyMap ν) z :=
        (eq6_5 hdz (hM _ (hmaps z hz)).differentiableAt).1
      _ = _ := by rw [(hM _ (hmaps z hz)).deriv]
  rw [hderiv u hu hdu, hderiv v hv hdv, hrel u hu, hrel v hv]
  dsimp only [M]
  calc
    _ = (dz (nativeCayleyMap ν) u * conj (dz (nativeCayleyMap ν) v)) *
        ((c * ((1 - a * conj a) / (1 - conj a * nativeCayleyMap ν u) ^ 2)) *
          conj (c * ((1 - a * conj a) / (1 - conj a * nativeCayleyMap ν v) ^ 2)) /
          (1 - c * blaschke a (nativeCayleyMap ν u) *
            conj (c * blaschke a (nativeCayleyMap ν v))) ^ 2) := by
      simp only [map_mul]
      ring
    _ = _ := by
      rw [TakhtajanTeo.s8g_c_mob hc ha
        (mem_ball_zero_iff.mp (hmaps u hu)) (mem_ball_zero_iff.mp (hmaps v hv))]
      ring

/-- The same original quasiconformal map supplies both real differentiability
points almost everywhere for the product of the two disc area measures. -/
theorem nativeCayleyMap_source_kernel_ae_of_ae
    (ν : Ball Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ) :
    ∀ᵐ uv ∂((volume.restrict unitDisc).prod (volume.restrict unitDisc)),
      dz (TakhtajanTeo.wD κ) uv.1 * conj (dz (TakhtajanTeo.wD κ) uv.2) /
          (1 - TakhtajanTeo.wD κ uv.1 * conj (TakhtajanTeo.wD κ uv.2)) ^ 2 =
        dz (nativeCayleyMap ν) uv.1 * conj (dz (nativeCayleyMap ν) uv.2) /
          (1 - nativeCayleyMap ν uv.1 * conj (nativeCayleyMap ν uv.2)) ^ 2 := by
  obtain ⟨K, hK⟩ := nativeCayleyMap_quasiconformal ν
  have hgood : ∀ᵐ z ∂(volume.restrict unitDisc),
      z ∈ unitDisc ∧ DifferentiableAt ℝ (nativeCayleyMap ν) z := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      thm9_3_differentiable_ae hK] with z hz hdz
    exact ⟨hz, hdz⟩
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict unitDisc)
      (ν := volume.restrict unitDisc)).ae hgood,
     (Measure.quasiMeasurePreserving_snd (μ := volume.restrict unitDisc)
      (ν := volume.restrict unitDisc)).ae hgood] with uv hu hv
  exact nativeCayleyMap_source_kernel_eq_of_differentiable ν κ hκae hu.1 hv.1 hu.2 hv.2

/-- The source map for the actual original transported coefficient has the
same almost-everywhere kernel as the actual Cayley-conjugated native map. -/
theorem nativeCayleyMap_source_kernel_ae (ν : Ball Γ) :
    ∀ᵐ uv ∂((volume.restrict unitDisc).prod (volume.restrict unitDisc)),
      dz (TakhtajanTeo.wD (nativeCayleyCoefficient ν)) uv.1 *
          conj (dz (TakhtajanTeo.wD (nativeCayleyCoefficient ν)) uv.2) /
          (1 - TakhtajanTeo.wD (nativeCayleyCoefficient ν) uv.1 *
            conj (TakhtajanTeo.wD (nativeCayleyCoefficient ν) uv.2)) ^ 2 =
        dz (nativeCayleyMap ν) uv.1 * conj (dz (nativeCayleyMap ν) uv.2) /
          (1 - nativeCayleyMap ν uv.1 * conj (nativeCayleyMap ν uv.2)) ^ 2 :=
  nativeCayleyMap_source_kernel_ae_of_ae ν (nativeCayleyCoefficient ν) EventuallyEq.rfl

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
