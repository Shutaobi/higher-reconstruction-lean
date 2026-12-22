import D5GeoKMOriginalFirstVWireSide

/-! The original reciprocal u=1 wire cut over the very same surface.
Switching the first ratio reverses the two pairs of wire coefficients:
(B,A,D,C). Consequently its two relations are the literal B−VA and
VD+C, not the v-side equations with a renamed coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HROriginalWireBase HROriginalFirstVWireSide
universe u
variable (K : Type u) [Field K]

def originalUWireSide : KMOverlap.Side (HROriginalWireBase.Surface K) :=
  (originalVWireSide K).rev

theorem originalUSurface_mk (a : Raw K) :
    uRead K (Ideal.Quotient.mk (EquationIdeal K) a) =
      firstUProductCutRead K (rawInAmbient K a) := by
  rw [uRead, readSurface, Ideal.Quotient.lift_mk, RingHom.comp_apply]

private theorem uWireCoeff_z : coeffInAmbient K (z K) = oldUZ K :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem uWireCoeff_root (j : Fin 5) : coeffInAmbient K (root K j) = oldURoot K j :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem uWireCoeff_sigma (n : ℕ) : coeffInAmbient K (sigma K n) = oldUSigma K n := by
  simp only [sigma, oldUSigma, map_sum, map_prod, uWireCoeff_root]
private theorem uWireCoeff_p : coeffInAmbient K (p K) = oldUP K := by
  simp only [p, oldUP, map_pow, map_sub, map_mul, map_add, uWireCoeff_z, uWireCoeff_sigma]
private theorem uWireCoeff_s : coeffInAmbient K (s K) = oldUS K := by
  simp only [s, oldUS, map_sub, map_mul, uWireCoeff_z, uWireCoeff_sigma]

theorem rawUA_read : rawInAmbient K (rawA K) = firstUProdA K := by
  simp only [rawA, rawInAmbient, firstUProdA, firstUProdX, x, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, uWireCoeff_p]
theorem rawUB_read : rawInAmbient K (rawB K) = firstUProdB K := by
  simp only [rawB, rawInAmbient, firstUProdB, firstUProdY, y, map_sub, MvPolynomial.map_X,
    MvPolynomial.map_C, uWireCoeff_s]
theorem rawUC_read : rawInAmbient K (rawC K) = firstUProdC K := by
  simp only [rawC, rawInAmbient, firstUProdC, firstUProdX, x, map_add, MvPolynomial.map_X,
    MvPolynomial.map_C, uWireCoeff_p]
theorem rawUD_read : rawInAmbient K (rawD K) = firstUProdD K := by
  simp only [rawD, rawInAmbient, firstUProdD, firstUProdY, y, map_add, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, map_ofNat, uWireCoeff_s, uWireCoeff_z, uWireCoeff_sigma]

theorem originalUSurface_read_A : uRead K (originalUWireSide K).a = firstUProductCutRead K (firstUProdB K) :=
  (originalUSurface_mk K (rawB K)).trans (congrArg (firstUProductCutRead K) (rawUB_read K))
theorem originalUSurface_read_B : uRead K (originalUWireSide K).b = firstUProductCutRead K (firstUProdA K) :=
  (originalUSurface_mk K (rawA K)).trans (congrArg (firstUProductCutRead K) (rawUA_read K))
theorem originalUSurface_read_C : uRead K (originalUWireSide K).c = firstUProductCutRead K (firstUProdD K) :=
  (originalUSurface_mk K (rawD K)).trans (congrArg (firstUProductCutRead K) (rawUD_read K))
theorem originalUSurface_read_D : uRead K (originalUWireSide K).e = firstUProductCutRead K (firstUProdC K) :=
  (originalUSurface_mk K (rawC K)).trans (congrArg (firstUProductCutRead K) (rawUC_read K))

def originalUSurface_ratio : FirstUProductCut K :=
  firstUProductCutRead K (MvPolynomial.C (oldUV K))

theorem originalUSurface_firstCut_relA :
    uRead K (originalUWireSide K).a -
      originalUSurface_ratio K * uRead K (originalUWireSide K).b = 0 := by
  rw [originalUSurface_read_A, originalUSurface_read_B, originalUSurface_ratio, ← map_mul, ← map_sub]
  change firstUProductCutRead K (firstUProdWireB K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem originalUSurface_firstCut_relD :
    originalUSurface_ratio K * uRead K (originalUWireSide K).c +
      uRead K (originalUWireSide K).e = 0 := by
  rw [originalUSurface_read_C, originalUSurface_read_D, originalUSurface_ratio, ← map_mul, ← map_add]
  rw [add_comm]
  change firstUProductCutRead K (firstUProdWireC K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

#print axioms originalUSurface_mk
#print axioms originalUSurface_read_A
#print axioms originalUSurface_read_B
#print axioms originalUSurface_read_C
#print axioms originalUSurface_read_D
#print axioms originalUSurface_firstCut_relA
#print axioms originalUSurface_firstCut_relD
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
