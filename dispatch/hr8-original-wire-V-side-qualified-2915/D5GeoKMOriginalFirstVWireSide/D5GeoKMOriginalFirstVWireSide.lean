import HROriginalKMWireBase
import D5GeoKMOverlap

/-! The literal original v=1 wire side over the original contraction
surface. Its two incidences are the old first V cut, read on the
unchanged X̂, Ŷ, Ẑ and root coordinates, before taking the arc or
completing. This is the source presentation for comparing to actual c i. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open HROriginalWireBase
universe u
variable (K : Type u) [Field K]

def rawA : Raw K := x K - MvPolynomial.C (p K)
def rawB : Raw K := y K - MvPolynomial.C (s K)
def rawC : Raw K := x K + MvPolynomial.C (p K)
def rawD : Raw K :=
  MvPolynomial.C (z K) * (y K + MvPolynomial.C (s K)) + MvPolynomial.C (2 * sigma K 5)

def originalVWireSide : HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Side
    (HROriginalWireBase.Surface K) :=
  ⟨Ideal.Quotient.mk (EquationIdeal K) (rawA K), Ideal.Quotient.mk (EquationIdeal K) (rawB K),
    Ideal.Quotient.mk (EquationIdeal K) (rawC K), Ideal.Quotient.mk (EquationIdeal K) (rawD K)⟩

private theorem originalVCoeff_z : coeffInAmbient K (z K) = oldUZ K :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem originalVCoeff_root (j : Fin 5) : coeffInAmbient K (root K j) = oldURoot K j :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem originalVCoeff_sigma (n : ℕ) : coeffInAmbient K (sigma K n) = oldUSigma K n := by
  simp only [sigma, oldUSigma, map_sum, map_prod, originalVCoeff_root]
private theorem originalVCoeff_p : coeffInAmbient K (p K) = oldUP K := by
  simp only [p, oldUP, map_pow, map_sub, map_mul, map_add, originalVCoeff_z, originalVCoeff_sigma]
private theorem originalVCoeff_s : coeffInAmbient K (s K) = oldUS K := by
  simp only [s, oldUS, map_sub, map_mul, originalVCoeff_z, originalVCoeff_sigma]

private theorem originalV_raw_readsA : rawInAmbient K (rawA K) = firstUProdA K := by
  simp only [rawA, rawInAmbient, firstUProdA, firstUProdX, x, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, originalVCoeff_p]
private theorem originalV_raw_readsB : rawInAmbient K (rawB K) = firstUProdB K := by
  simp only [rawB, rawInAmbient, firstUProdB, firstUProdY, y, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, originalVCoeff_s]
private theorem originalV_raw_readsC : rawInAmbient K (rawC K) = firstUProdC K := by
  simp only [rawC, rawInAmbient, firstUProdC, firstUProdX, x, map_add, MvPolynomial.map_X,
    MvPolynomial.map_C, originalVCoeff_p]
private theorem originalV_raw_readsD : rawInAmbient K (rawD K) = firstUProdD K := by
  simp only [rawD, rawInAmbient, firstUProdD, firstUProdY, y, map_add, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, map_ofNat, originalVCoeff_s, originalVCoeff_z, originalVCoeff_sigma]

theorem originalVSurface_mk (a : Raw K) :
    vRead K (Ideal.Quotient.mk (EquationIdeal K) a) =
      firstVProductCutRead K (rawInAmbient K a) := by
  rw [vRead, readSurface, Ideal.Quotient.lift_mk, RingHom.comp_apply]

theorem originalVSurface_read_A : vRead K (originalVWireSide K).a = firstVProductCutRead K (firstUProdA K) :=
  (originalVSurface_mk K (rawA K)).trans (congrArg (firstVProductCutRead K) (originalV_raw_readsA K))
theorem originalVSurface_read_B : vRead K (originalVWireSide K).b = firstVProductCutRead K (firstUProdB K) :=
  (originalVSurface_mk K (rawB K)).trans (congrArg (firstVProductCutRead K) (originalV_raw_readsB K))
theorem originalVSurface_read_C : vRead K (originalVWireSide K).c = firstVProductCutRead K (firstUProdC K) :=
  (originalVSurface_mk K (rawC K)).trans (congrArg (firstVProductCutRead K) (originalV_raw_readsC K))
theorem originalVSurface_read_D : vRead K (originalVWireSide K).e = firstVProductCutRead K (firstUProdD K) :=
  (originalVSurface_mk K (rawD K)).trans (congrArg (firstVProductCutRead K) (originalV_raw_readsD K))

def originalVSurface_ratio : FirstVProductCut K :=
  firstVProductCutRead K (MvPolynomial.C (oldUV K))

theorem originalVSurface_firstCut_relA :
    vRead K (originalVWireSide K).a -
      originalVSurface_ratio K * vRead K (originalVWireSide K).b = 0 := by
  rw [originalVSurface_read_A, originalVSurface_read_B, originalVSurface_ratio, ← map_mul, ← map_sub]
  change firstVProductCutRead K (firstVProdWireA K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem originalVSurface_firstCut_relD :
    originalVSurface_ratio K * vRead K (originalVWireSide K).c +
      vRead K (originalVWireSide K).e = 0 := by
  rw [originalVSurface_read_C, originalVSurface_read_D, originalVSurface_ratio, ← map_mul, ← map_add]
  change firstVProductCutRead K (firstVProdWireD K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

#print axioms originalVSurface_mk
#print axioms originalVSurface_read_A
#print axioms originalVSurface_read_B
#print axioms originalVSurface_read_C
#print axioms originalVSurface_read_D
#print axioms originalVSurface_firstCut_relA
#print axioms originalVSurface_firstCut_relD
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
