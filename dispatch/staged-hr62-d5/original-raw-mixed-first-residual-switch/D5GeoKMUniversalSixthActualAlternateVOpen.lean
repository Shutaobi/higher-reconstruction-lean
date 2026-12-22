import D5GeoKMUniversalSixthActualAlternateToCommon

/-! On every actual sixth alternate frame, inverting exactly the
original V gives the fixed old sixth reciprocal ring. This is proved
by the two canonical localization lifts over OldUPrincipal, without
classifying which alternate frames already force V to be a unit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]
variable (f : Fin 4 → Bool)

def actualSixthAlternateVmark : SixthActualAlternateLocalization K f :=
  algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K f) (oldUBaseToPu K (oldUV K))

abbrev ActualSixthAlternateVOpen := Localization.Away (actualSixthAlternateVmark K f)

private theorem actualSixthAlternateVRead_unit :
    IsUnit (sixthActualAlternateToCommon K f (actualSixthAlternateVmark K f)) := by
  rw [actualSixthAlternateVmark, sixthActualAlternateToCommon_base]
  exact IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

private def actualSixthAlternateVToCommon : ActualSixthAlternateVOpen K f →+* OldUPrincipalV K :=
  IsLocalization.Away.lift (S := ActualSixthAlternateVOpen K f) (g := sixthActualAlternateToCommon K f)
    (actualSixthAlternateVmark K f) (actualSixthAlternateVRead_unit K f)

private theorem actualSixthAlternateVToCommon_read (x : SixthActualAlternateLocalization K f) :
    actualSixthAlternateVToCommon K f
      (algebraMap (SixthActualAlternateLocalization K f) (ActualSixthAlternateVOpen K f) x) =
      sixthActualAlternateToCommon K f x :=
  IsLocalization.Away.lift_eq (S := ActualSixthAlternateVOpen K f) (g := sixthActualAlternateToCommon K f)
    (actualSixthAlternateVmark K f) (actualSixthAlternateVRead_unit K f) x

private def actualSixthAltBaseToVOpen : OldUPrincipal K →+* ActualSixthAlternateVOpen K f :=
  (algebraMap (SixthActualAlternateLocalization K f) (ActualSixthAlternateVOpen K f)).comp
    (algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K f))

private theorem actualSixthAltBaseToVOpen_unit :
    IsUnit (actualSixthAltBaseToVOpen K f (oldUBaseToPu K (oldUV K))) :=
  IsLocalization.Away.algebraMap_isUnit (S := ActualSixthAlternateVOpen K f) (actualSixthAlternateVmark K f)

private def actualSixthCommonToAlternateV : OldUPrincipalV K →+* ActualSixthAlternateVOpen K f :=
  IsLocalization.Away.lift (S := OldUPrincipalV K) (g := actualSixthAltBaseToVOpen K f)
    (oldUBaseToPu K (oldUV K)) (actualSixthAltBaseToVOpen_unit K f)

private theorem actualSixthCommonToAlternateV_read (x : OldUPrincipal K) :
    actualSixthCommonToAlternateV K f (oldUPrincipalVRead K x) = actualSixthAltBaseToVOpen K f x :=
  IsLocalization.Away.lift_eq (S := OldUPrincipalV K) (g := actualSixthAltBaseToVOpen K f)
    (oldUBaseToPu K (oldUV K)) (actualSixthAltBaseToVOpen_unit K f) x

private theorem actualSixthAlternateV_roundtrip_common :
    (actualSixthAlternateVToCommon K f).comp (actualSixthCommonToAlternateV K f) = RingHom.id (OldUPrincipalV K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldUBaseToPu K (oldUV K)))
  apply RingHom.ext
  intro x
  change actualSixthAlternateVToCommon K f (actualSixthCommonToAlternateV K f (oldUPrincipalVRead K x)) =
    oldUPrincipalVRead K x
  rw [actualSixthCommonToAlternateV_read, actualSixthAltBaseToVOpen, RingHom.comp_apply,
    actualSixthAlternateVToCommon_read, sixthActualAlternateToCommon_base]

private theorem actualSixthAlternateV_roundtrip_alternate :
    (actualSixthCommonToAlternateV K f).comp (actualSixthAlternateVToCommon K f) =
      RingHom.id (ActualSixthAlternateVOpen K f) := by
  letI : IsLocalization.Away (sixthActualAlternateDenominator K f) (SixthActualAlternateLocalization K f) := by
    change IsLocalization.Away
      (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) f)
      (Localization.Away (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) f))
    infer_instance
  apply IsLocalization.ringHom_ext (Submonoid.powers (actualSixthAlternateVmark K f))
  apply IsLocalization.ringHom_ext (Submonoid.powers (sixthActualAlternateDenominator K f))
  apply RingHom.ext
  intro x
  change actualSixthCommonToAlternateV K f (actualSixthAlternateVToCommon K f (actualSixthAltBaseToVOpen K f x)) =
      actualSixthAltBaseToVOpen K f x
  have h : actualSixthAlternateVToCommon K f (actualSixthAltBaseToVOpen K f x) =
      oldUPrincipalVRead K x := by
    rw [actualSixthAltBaseToVOpen, RingHom.comp_apply,
      actualSixthAlternateVToCommon_read, sixthActualAlternateToCommon_base]
  rw [h, actualSixthCommonToAlternateV_read]

def actualSixthAlternateVOpenEquiv : ActualSixthAlternateVOpen K f ≃+* OldUPrincipalV K :=
  RingEquiv.ofRingHom (actualSixthAlternateVToCommon K f) (actualSixthCommonToAlternateV K f)
    (actualSixthAlternateV_roundtrip_common K f) (actualSixthAlternateV_roundtrip_alternate K f)

theorem actualSixthAlternateVOpenEquiv_read (x : SixthActualAlternateLocalization K f) :
    actualSixthAlternateVOpenEquiv K f
      (algebraMap (SixthActualAlternateLocalization K f) (ActualSixthAlternateVOpen K f) x) =
      sixthActualAlternateToCommon K f x :=
  actualSixthAlternateVToCommon_read K f x

#print axioms actualSixthAlternateVOpenEquiv
#print axioms actualSixthAlternateVOpenEquiv_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
