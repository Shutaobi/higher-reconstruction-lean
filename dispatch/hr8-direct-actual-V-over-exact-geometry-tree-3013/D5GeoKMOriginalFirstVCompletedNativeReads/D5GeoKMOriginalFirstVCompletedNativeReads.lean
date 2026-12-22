import D5GeoKMOriginalFirstVCompletedNativePushout
import D5GeoKMW4NativeSpecialization

/-! Generator reads of the actual first V completed pushout. This uses
the original raw V cut, not a comparison map selected after the fact.
The corrected X′ = B+2G and Y′ = Z+U² are the same head coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open W4Universal HROriginalWireBase
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalVCompletedOnCut : FirstVProductCut K →+* VChart c i :=
  (originalOldVNativeCompletedRead c i).comp (actualFirstVCutEquiv K).toRingHom

theorem originalVCompletedOnCut_wire (a : Raw K) :
    originalVCompletedOnCut c i (firstVProductCutRead K (rawInAmbient K a)) =
      vChartScalar c i (originalVCompleteRead c i a) := by
  rw [← originalVSurface_mk]
  exact originalOldVNativeCompletedRead_surface c i (Ideal.Quotient.mk (EquationIdeal K) a)

theorem originalVCompletedOnCut_U :
    originalVCompletedOnCut c i (firstVCutCoeff K (oldUV K)) = coord (actual c i) :=
  originalOldVNativeCompletedRead_cutRatio c i

private theorem originalVCompleteRead_k (a : K) :
    originalVCompleteRead c i (MvPolynomial.C (MvPolynomial.C a)) =
      Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C a) := by
  change (morphism c) ((wireToAffineArc c i.1 i.2)
    (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (MvPolynomial.C a)))) = _
  rw [wireToAffineArc_mk, wireArcRaw_C, wireArcCoeff, MvPolynomial.eval₂Hom_C,
    RingHom.comp_apply, morphism_disk, Section.axis_C]

theorem originalVCompletedOnCut_k (a : K) :
    originalVCompletedOnCut c i (firstVCutCoeff K (MvPolynomial.C a)) =
      vChartScalar c i (Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.C a)) := by
  have h : rawInAmbient K (MvPolynomial.C (MvPolynomial.C a)) = MvPolynomial.C (MvPolynomial.C a) := by
    rw [rawInAmbient, MvPolynomial.map_C, coeffInAmbient, MvPolynomial.eval₂Hom_C]
  change originalVCompletedOnCut c i (firstVProductCutRead K (MvPolynomial.C (MvPolynomial.C a))) = _
  rw [← h, originalVCompletedOnCut_wire, originalVCompleteRead_k]

theorem originalVCompletedOnCut_Z :
    originalVCompletedOnCut c i (firstVCutCoeff K (oldUZ K)) =
      vChartScalar c i (originalVCompletedZ c) := by
  have hZ : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
  have h : rawInAmbient K (MvPolynomial.C (z K)) = MvPolynomial.C (oldUZ K) := by
    rw [rawInAmbient, MvPolynomial.map_C, hZ]
  change originalVCompletedOnCut c i (firstVProductCutRead K (MvPolynomial.C (oldUZ K))) = _
  rw [← h, originalVCompletedOnCut_wire, originalVCompleteRead_Z]

theorem originalVCompletedOnCut_root (j : Fin 5) :
    originalVCompletedOnCut c i (firstVCutCoeff K (oldURoot K j)) = vChartRoot c i j := by
  have hroot : coeffInAmbient K (root K j) = oldURoot K j := MvPolynomial.eval₂Hom_X' _ _ _
  have h : rawInAmbient K (MvPolynomial.C (root K j)) = MvPolynomial.C (oldURoot K j) := by
    rw [rawInAmbient, MvPolynomial.map_C, hroot]
  change originalVCompletedOnCut c i (firstVProductCutRead K (MvPolynomial.C (oldURoot K j))) = _
  rw [← h, originalVCompletedOnCut_wire, originalVCompleteRead_root]
  rfl

theorem originalVCompletedOnCut_B :
    originalVCompletedOnCut c i (firstVCutB K) = vChartScalar c i (actual c i).b := by
  change originalVCompletedOnCut c i (firstVProductCutRead K (firstUProdB K)) = _
  rw [← originalVSurface_read_B]
  exact (originalOldVNativeCompletedRead_surface c i (originalVWireSide K).b).trans
    (congrArg (vChartScalar c i) (originalVCompleteRead_B c i))

private theorem originalVCompletedOnCut_sigma (n : ℕ) :
    originalVCompletedOnCut c i (firstVCutCoeff K (oldUSigma K n)) =
      vChartScalar c i (elementary (c := c) (originalVCompletedRoots c) n) := by
  have hroot (j : Fin 5) : coeffInAmbient K (root K j) = oldURoot K j := MvPolynomial.eval₂Hom_X' _ _ _
  have h0 : coeffInAmbient K (sigma K n) = oldUSigma K n := by
    simp only [sigma, oldUSigma, map_sum, map_prod, hroot]
  have h : rawInAmbient K (MvPolynomial.C (sigma K n)) = MvPolynomial.C (oldUSigma K n) := by
    rw [rawInAmbient, MvPolynomial.map_C, h0]
  change originalVCompletedOnCut c i (firstVProductCutRead K (MvPolynomial.C (oldUSigma K n))) = _
  rw [← h, originalVCompletedOnCut_wire]
  exact congrArg (vChartScalar c i) (originalVCompleteCoeff_sigma c i n)

private theorem originalVCompletedOnCut_G :
    originalVCompletedOnCut c i (firstVCutCoeff K (firstVParamG K)) = headG c i := by
  let f := (originalVCompletedOnCut c i).comp (firstVCutCoeff K)
  have hu : f (oldUV K) = coord (actual c i) := originalVCompletedOnCut_U c i
  have hz : f (oldUZ K) = vChartScalar c i (originalVCompletedZ c) := originalVCompletedOnCut_Z c i
  have hs (n : ℕ) : f (oldUSigma K n) =
      vChartScalar c i (elementary (c := c) (originalVCompletedRoots c) n) :=
    originalVCompletedOnCut_sigma c i n
  change f (firstVParamG K) = _
  rw [firstVParamG, map_sub, map_sub, map_mul, map_mul, map_add, map_sub, map_pow, hu, hz, hs, hs, hs]
  rfl

theorem originalVCompletedOnCut_XPrime :
    originalVCompletedOnCut c i (firstVCutXPrime K) = headXPrime c i := by
  rw [firstVCutXPrime, map_add, map_mul, map_ofNat, originalVCompletedOnCut_B, originalVCompletedOnCut_G]
  rfl

theorem originalVCompletedOnCut_YPrime :
    originalVCompletedOnCut c i (firstVCutYPrime K) = headYPrime c i := by
  let f := (originalVCompletedOnCut c i).comp (firstVCutCoeff K)
  have hu : f (oldUV K) = coord (actual c i) := originalVCompletedOnCut_U c i
  have hz : f (oldUZ K) = vChartScalar c i (originalVCompletedZ c) := originalVCompletedOnCut_Z c i
  change f (oldUZ K + oldUV K ^ 2) = _
  rw [map_add, map_pow, hu, hz]
  rfl

#print axioms originalVCompletedOnCut_wire
#print axioms originalVCompletedOnCut_U
#print axioms originalVCompletedOnCut_k
#print axioms originalVCompletedOnCut_Z
#print axioms originalVCompletedOnCut_root
#print axioms originalVCompletedOnCut_B
#print axioms originalVCompletedOnCut_XPrime
#print axioms originalVCompletedOnCut_YPrime
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
