import D5GeoKMFrameProduct
import HigherReconstruction.D5NativeKMSpec

/-! The literal D(P_u) reversed first K–M chart is covered by its H-unit
and V-unit opens; every V=0 residue point belongs to it. This is the
sixth-chart denominator step only. It does not construct the extension
of the four projective morphisms or identify the global graph cut. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v
variable {K : Type u} [Field K]

abbrev nativeUChartRing (c : K) (i : {z : K // z ^ 2 = -1}) : CommRingCat.{u} :=
  chartRing c (actual c i).rev

def nativeUChartRatio (c : K) (i : {z : K // z ^ 2 = -1}) : nativeUChartRing c i :=
  coord (actual c i).rev

def nativeUChartZ (c : K) (i : {z : K // z ^ 2 = -1}) : nativeUChartRing c i :=
  (chartCoeff c (actual c i).rev) (-Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X V.y))

def nativeUChartProduct (c : K) (i : {z : K // z ^ 2 = -1}) : nativeUChartRing c i :=
  ∏ j : Fin 5, (1 + (chartCoeff c (actual c i).rev) (frameArcCoeff c j) * nativeUChartRatio c i)

def nativeUChartH (c : K) (i : {z : K // z ^ 2 = -1}) : nativeUChartRing c i :=
  1 + nativeUChartRatio c i ^ 2 * nativeUChartZ c i

theorem nativeUChart_zeroRatio_reads_ones {F : Type v} [Field F]
    (c : K) (i : {z : K // z ^ 2 = -1}) (point : nativeUChartRing c i →+* F)
    (h : point (nativeUChartRatio c i) = 0) :
    point (nativeUChartProduct c i) = 1 ∧ point (nativeUChartH c i) = 1 := by
  constructor
  · simp [nativeUChartProduct, map_prod, h]
  · simp [nativeUChartH, h]

theorem nativeUChart_sixth_denominator_cover
    (c : K) (i : {z : K // z ^ 2 = -1}) :
    PrimeSpectrum.basicOpen (nativeUChartProduct c i) ≤
      PrimeSpectrum.basicOpen (nativeUChartProduct c i * nativeUChartH c i) ⊔
      PrimeSpectrum.basicOpen (nativeUChartProduct c i * nativeUChartRatio c i) := by
  rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul]
  intro p hp
  change
    (p ∈ PrimeSpectrum.basicOpen (nativeUChartProduct c i) ∧
      p ∈ PrimeSpectrum.basicOpen (nativeUChartH c i)) ∨
    (p ∈ PrimeSpectrum.basicOpen (nativeUChartProduct c i) ∧
      p ∈ PrimeSpectrum.basicOpen (nativeUChartRatio c i))
  by_cases hv : nativeUChartRatio c i ∈ p.asIdeal
  · refine Or.inl ⟨hp, (PrimeSpectrum.mem_basicOpen _ _).mpr ?_⟩
    intro hH
    have hv2 : nativeUChartRatio c i ^ 2 ∈ p.asIdeal := by
      rw [pow_two]
      exact p.asIdeal.mul_mem_left _ hv
    have hz : nativeUChartRatio c i ^ 2 * nativeUChartZ c i ∈ p.asIdeal :=
      p.asIdeal.mul_mem_right _ hv2
    have h1 : (1 : nativeUChartRing c i) ∈ p.asIdeal := by
      simpa only [nativeUChartH, add_sub_cancel_right] using p.asIdeal.sub_mem hH hz
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · exact Or.inr ⟨hp, (PrimeSpectrum.mem_basicOpen _ _).mpr hv⟩

#print axioms nativeUChart_zeroRatio_reads_ones
#print axioms nativeUChart_sixth_denominator_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
