import D5ActualKMSpinPlusMixedWallLineCutV2Read
import D5ActualKMSpinPlusMixedWallV2Principal

/-! The actual mixed line inverts the image of the old V₂ principal
denominator: the unit is transported through the verified ambient
localization and the exact same line-cut square. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusMixedV2LineDenom : Polynomial (ActualKMSpinPlusWallBase K) :=
  actualKMSpinPlusWallV2PlaneAxis K (actualKMSpinPlusMixedWallV2Denom K)

theorem actualKMSpinPlusMixedV2LineDenom_isUnit :
    IsUnit (actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusMixedV2LineDenom K)) := by
  let A := ActualKMSpinPlusWallVPlane K
  let d := actualKMSpinPlusMixedWallV2Denom K
  let L := Localization.Away d
  let e := actualKMSpinPlusMixedWallV2PrincipalEquiv K
  have h : IsUnit (algebraMap A L d) := IsLocalization.Away.algebraMap_isUnit (S := L) d
  have he : IsUnit (e (algebraMap A L d)) := IsUnit.map e.toRingHom h
  have hm : IsUnit (actualKMSpinPlusMixedWallFromV2 K d) :=
    actualKMSpinPlusMixedWallV2PrincipalEquiv_reads K d ▸ he
  have hh : actualKMSpinPlusMixedWallLineCut K (actualKMSpinPlusMixedWallFromV2 K d) =
      actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusMixedV2LineDenom K) :=
    RingHom.congr_fun (actualKMSpinPlusMixedWallLineCut_reads_V2 K) d
  exact hh ▸ IsUnit.map (actualKMSpinPlusMixedWallLineCut K) hm

def actualKMSpinPlusMixedV2LineAwayToMixed :
    Localization.Away (actualKMSpinPlusMixedV2LineDenom K) →+* ActualKMSpinPlusWallUMixed K :=
  IsLocalization.Away.lift (S := Localization.Away (actualKMSpinPlusMixedV2LineDenom K))
    (g := actualKMSpinPlusWallVLineToMixed K) (actualKMSpinPlusMixedV2LineDenom K)
    (actualKMSpinPlusMixedV2LineDenom_isUnit K)

theorem actualKMSpinPlusMixedV2LineAwayToMixed_reads (a : Polynomial (ActualKMSpinPlusWallBase K)) :
    actualKMSpinPlusMixedV2LineAwayToMixed K (algebraMap _ _ a) =
      actualKMSpinPlusWallVLineToMixed K a :=
  IsLocalization.Away.lift_eq (S := Localization.Away (actualKMSpinPlusMixedV2LineDenom K))
    (g := actualKMSpinPlusWallVLineToMixed K) (actualKMSpinPlusMixedV2LineDenom K)
    (actualKMSpinPlusMixedV2LineDenom_isUnit K) a

#print axioms actualKMSpinPlusMixedV2LineDenom_isUnit
#print axioms actualKMSpinPlusMixedV2LineAwayToMixed_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
