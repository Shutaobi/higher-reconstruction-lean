import HROriginalKMOriginalWireOffArcReads
import D5GeoKMUniversalFirstActualVCutEquiv

/-! On the actual old V branch, original raw Z and Y and all five
roots are read through the very same original wire surface. The
left and right legs of the affine arc compare to those elements,
not to new independently parameterized variables. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalResidualOffWireReads
open W4Universal HROriginalWireBase HROriginalFirstVWireSide
open HROriginalKMOriginalWireArcEquation HROriginalWireOffArcReads
open HigherReconstruction.D5Contact.Formal.Geometry Weyl
universe u
variable (K : Type u) [Field K]

def residualWireRead : HROriginalWireBase.Surface K →+* OldVChart K :=
  (actualFirstVCutEquiv K).toRingHom.comp (vRead K)

def originalWireRootMark (j : Fin 5) : HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (root K j))
def originalWireZMark : HROriginalWireBase.Surface K :=
  Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (z K))
def originalWireYMark : HROriginalWireBase.Surface K := Ideal.Quotient.mk (EquationIdeal K) (y K)

theorem residualWire_root_read (j : Fin 5) :
    residualWireRead K (originalWireRootMark K j) = oldVCoeff K (MvPolynomial.X (some j)) := by
  change actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (root K j)))) = _
  rw [originalVSurface_mk, rawInAmbient, MvPolynomial.map_C]
  have he : coeffInAmbient K (root K j) = oldURoot K j := MvPolynomial.eval₂Hom_X' _ _ _
  rw [he]
  change firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C (oldURoot K j))) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_C, firstVBase_read_root]

theorem residualWire_Z_read :
    residualWireRead K (originalWireZMark K) = originalOldVZ K := by
  change actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) (MvPolynomial.C (z K)))) = _
  rw [originalVSurface_mk, rawInAmbient, MvPolynomial.map_C]
  have he : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
  rw [he]
  change firstVProductCutToChart K (firstVProductCutRead K (MvPolynomial.C (oldUZ K))) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_C, firstVBase_read_Z]

theorem residualWire_Y_read :
    residualWireRead K (originalWireYMark K) =
      originalOldVB K + firstVBaseToOldV K (oldUS K) := by
  change actualFirstVCutEquiv K (vRead K (Ideal.Quotient.mk (EquationIdeal K) (y K))) = _
  rw [originalVSurface_mk, rawInAmbient, y, MvPolynomial.map_X]
  change firstVProductCutToChart K (firstVProductCutRead K (firstUProdY K)) = _
  rw [firstVProductCutToChart_read, firstVRawToOldV_Y]

variable (c i : K) (hi : i ^ 2 = -1)

theorem affineWire_root_mark_read (j : Fin 5) :
    wireToAffineArc c i hi (originalWireRootMark K j) = arcWireRoot c j := by
  rw [originalWireRootMark, wireToAffineArc_mk, wireArcRaw_C, wireArcCoeff_root]
  rfl

theorem affineWire_Z_mark_read :
    wireToAffineArc c i hi (originalWireZMark K) = arcWireZ c := by
  rw [originalWireZMark, wireToAffineArc_mk, wireArcRaw_C, wireArcCoeff_z, map_neg]
  rfl

theorem affineWire_Y_mark_read :
    wireToAffineArc c i hi (originalWireYMark K) = arcWireY c := by
  rw [originalWireYMark, wireToAffineArc_mk, wireArcRaw_Y, map_neg]
  rfl

#print axioms residualWire_root_read
#print axioms residualWire_Z_read
#print axioms residualWire_Y_read
#print axioms affineWire_root_mark_read
#print axioms affineWire_Z_mark_read
#print axioms affineWire_Y_mark_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalResidualOffWireReads
