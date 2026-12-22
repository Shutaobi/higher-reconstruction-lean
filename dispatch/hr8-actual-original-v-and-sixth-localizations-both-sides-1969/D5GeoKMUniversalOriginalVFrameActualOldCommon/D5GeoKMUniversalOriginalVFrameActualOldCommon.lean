import D5GeoKMOriginalGraphCutCoefficientLocalization
import D5GeoKMUniversalOriginalVFrameCutCover
import D5GeoKMUniversalSixthActualOldVDoubleOverlapBase

/-! The actual intersection of an arbitrary original v frame with the
sixth common locus: first localize the existing old frame quotient at its
original P_v, then at its original U, and identify this with the single
principal open D(P_v U). Every original ambient polynomial, including
each original base coefficient and each of the four marked coordinates,
has its exact existing old dense evaluation on this common ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.ActualOriginalVFrameCommon

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

local instance commonOldChartRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance commonOldChartModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance commonOldChartAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (commonOldChartModule K).toDistribMulAction

def cutRead (frame : Fin 4 → Bool) : ResidualAmbient K →+* ActualOriginalVFrameCut K frame :=
  Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))

def cutCoeff (frame : Fin 4 → Bool) : OldVChart K →+* ActualOriginalVFrameCut K frame :=
  (cutRead K frame).comp MvPolynomial.C

def pSlot (frame : Fin 4 → Bool) : ActualOriginalVFrameCut K frame :=
  cutCoeff K frame (oldVProduct K)

def uSlot (frame : Fin 4 → Bool) : ActualOriginalVFrameCut K frame :=
  cutCoeff K frame (oldVCoeff K (MvPolynomial.X none))

abbrev Pv (frame : Fin 4 → Bool) := Localization.Away (pSlot K frame)

def pvRead (frame : Fin 4 → Bool) : ActualOriginalVFrameCut K frame →+* Pv K frame := algebraMap _ _

private theorem reads_old_scalar (frame : Fin 4 → Bool) :
    (actualOriginalVFrameRead K frame).comp MvPolynomial.C = oldVOpen K := by
  apply RingHom.ext
  intro a
  exact MvPolynomial.eval₂Hom_C _ _ _

def pvEquiv (frame : Fin 4 → Bool) : Pv K frame ≃+* OldVDense K :=
  OriginalGraphCutCoefficient.coefficientLocalizationEquiv MvPolynomial.C
    (actualOriginalVFrameRead K frame) (oldVProduct K) (reads_old_scalar K frame)

theorem pvEquiv_ambient (frame : Fin 4 → Bool) (a : ResidualAmbient K) :
    pvEquiv K frame (pvRead K frame (cutRead K frame a)) = actualOriginalVFrameRead K frame a :=
  OriginalGraphCutCoefficient.coefficientLocalizationEquiv_reads_ambient MvPolynomial.C
    (actualOriginalVFrameRead K frame) (oldVProduct K) (reads_old_scalar K frame) a

theorem pvEquiv_coeff (frame : Fin 4 → Bool) (a : OldVChart K) :
    pvEquiv K frame (pvRead K frame (cutCoeff K frame a)) = oldVOpen K a := by
  change pvEquiv K frame (pvRead K frame (cutRead K frame (MvPolynomial.C a))) = _
  rw [pvEquiv_ambient]
  exact MvPolynomial.eval₂Hom_C _ _ _

def pvU (frame : Fin 4 → Bool) : Pv K frame := pvRead K frame (uSlot K frame)

abbrev PvU (frame : Fin 4 → Bool) := Localization.Away (pvU K frame)

def pvURead (frame : Fin 4 → Bool) : Pv K frame →+* PvU K frame := algebraMap _ _

def denominator (frame : Fin 4 → Bool) : ActualOriginalVFrameCut K frame := pSlot K frame * uSlot K frame

abbrev Product (frame : Fin 4 → Bool) := Localization.Away (denominator K frame)

def productRead (frame : Fin 4 → Bool) : ActualOriginalVFrameCut K frame →+* Product K frame :=
  algebraMap _ _

theorem pvU_isLocalization (frame : Fin 4 → Bool) :
    IsLocalization.Away (denominator K frame) (PvU K frame) := by
  letI : IsLocalization.Away
      ((algebraMap (ActualOriginalVFrameCut K frame) (Pv K frame)) (uSlot K frame)) (PvU K frame) := by
    change IsLocalization.Away (pvU K frame) (Localization.Away (pvU K frame))
    infer_instance
  exact IsLocalization.Away.mul' (Pv K frame) (PvU K frame) (pSlot K frame) (uSlot K frame)

private theorem pvU_localizer (frame : Fin 4 → Bool) :
    (Submonoid.powers (pvU K frame)).map (pvEquiv K frame).toMonoidHom =
      Submonoid.powers (gCoeff K (MvPolynomial.X none)) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (pvEquiv_coeff K frame (oldVCoeff K (MvPolynomial.X none)))

def pvUEquiv (frame : Fin 4 → Bool) : PvU K frame ≃+* OldVDenseU K :=
  IsLocalization.ringEquivOfRingEquiv (PvU K frame) (OldVDenseU K)
    (pvEquiv K frame) (pvU_localizer K frame)

theorem pvUEquiv_read (frame : Fin 4 → Bool) (a : Pv K frame) :
    pvUEquiv K frame (pvURead K frame a) = exactOldVDenseURead K (pvEquiv K frame a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := PvU K frame) (Q := OldVDenseU K)
    (pvU_localizer K frame) a

private theorem product_localizer (frame : Fin 4 → Bool) :
    (Submonoid.powers (denominator K frame)).map (RingEquiv.refl (ActualOriginalVFrameCut K frame)).toMonoidHom =
      Submonoid.powers (denominator K frame) := by
  rw [Submonoid.map_powers]
  rfl

def productToPvU (frame : Fin 4 → Bool) : Product K frame ≃+* PvU K frame := by
  letI := pvU_isLocalization K frame
  exact IsLocalization.ringEquivOfRingEquiv (Product K frame) (PvU K frame)
    (RingEquiv.refl (ActualOriginalVFrameCut K frame)) (product_localizer K frame)

theorem productToPvU_read (frame : Fin 4 → Bool) (a : ActualOriginalVFrameCut K frame) :
    productToPvU K frame (productRead K frame a) = pvURead K frame (pvRead K frame a) := by
  letI := pvU_isLocalization K frame
  change IsLocalization.ringEquivOfRingEquiv (Product K frame) (PvU K frame)
    (RingEquiv.refl (ActualOriginalVFrameCut K frame)) (product_localizer K frame)
    (algebraMap (ActualOriginalVFrameCut K frame) (Product K frame) a) =
      algebraMap (ActualOriginalVFrameCut K frame) (PvU K frame) a
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := Product K frame) (Q := PvU K frame)
    (product_localizer K frame) a

def equiv (frame : Fin 4 → Bool) : Product K frame ≃+* OldVDenseU K :=
  (productToPvU K frame).trans (pvUEquiv K frame)

theorem equiv_ambient (frame : Fin 4 → Bool) (a : ResidualAmbient K) :
    equiv K frame (productRead K frame (cutRead K frame a)) =
      exactOldVDenseURead K (actualOriginalVFrameRead K frame a) := by
  change pvUEquiv K frame (productToPvU K frame (productRead K frame (cutRead K frame a))) = _
  rw [productToPvU_read, pvUEquiv_read, pvEquiv_ambient]

theorem equiv_C (frame : Fin 4 → Bool) (a : OldVChart K) :
    equiv K frame (productRead K frame (cutCoeff K frame a)) = exactOldVDenseURead K (oldVOpen K a) := by
  change equiv K frame (productRead K frame (cutRead K frame (MvPolynomial.C a))) = _
  rw [equiv_ambient]
  have h : actualOriginalVFrameRead K frame (MvPolynomial.C a) = oldVOpen K a :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [h]

theorem equiv_X (frame : Fin 4 → Bool) (j : Fin 4) :
    equiv K frame (productRead K frame (cutRead K frame (MvPolynomial.X j))) =
      exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := by
  rw [equiv_ambient]
  have h : actualOriginalVFrameRead K frame (MvPolynomial.X j) = actualOriginalVFrameVar K frame j :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [h]

#print axioms pvEquiv_ambient
#print axioms pvU_isLocalization
#print axioms productToPvU_read
#print axioms equiv_ambient
#print axioms equiv_C
#print axioms equiv_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.ActualOriginalVFrameCommon
