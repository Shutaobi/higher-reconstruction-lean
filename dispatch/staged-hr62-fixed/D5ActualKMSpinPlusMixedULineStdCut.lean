import D5ActualKMSpinPlusMixedULineDenom
import D5GeoKMNamedPrincipalLocalizationPushout

/-! Standard localization coordinates for the two actual rings on the
U overlap. The target equivalence uses the checked literal u denominator,
not an unrelated localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K]

private def actualKMSpinPlusMixedULineEquiv_at (s : ActualKMSpinPlusWallUSixthOpen K)
    (hs : s = actualKMSpinPlusMixedULineCoordinate K) :
    Localization.Away s ≃+* ActualKMSpinPlusWallUMixed K := by
  subst s
  exact (actualKMSpinPlusMixedULineAwayAlgEquiv K).toRingEquiv

private theorem actualKMSpinPlusMixedULineEquiv_at_reads (s : ActualKMSpinPlusWallUSixthOpen K)
    (hs : s = actualKMSpinPlusMixedULineCoordinate K) (x : ActualKMSpinPlusWallUSixthOpen K) :
    actualKMSpinPlusMixedULineEquiv_at K s hs (algebraMap _ _ x) = actualKMSpinPlusWallUOpenToMixed K x := by
  subst s
  exact actualKMSpinPlusMixedULineAwayAlgEquiv_reads K x

variable [CharZero K]

abbrev ActualKMSpinPlusMixedUWallStd :=
  Localization.Away (actualKMSpinPlusMixedWallUDenom K)

abbrev ActualKMSpinPlusMixedULineStd :=
  Localization.Away (actualKMSpinPlusWallULocalizedAxis K (actualKMSpinPlusMixedWallUDenom K))

def actualKMSpinPlusMixedULineStdEquiv :
    ActualKMSpinPlusMixedULineStd K ≃+* ActualKMSpinPlusWallUMixed K :=
  actualKMSpinPlusMixedULineEquiv_at K _ (actualKMSpinPlusMixedULineDenom_reads K)

theorem actualKMSpinPlusMixedULineStdEquiv_reads (x : ActualKMSpinPlusWallUSixthOpen K) :
    actualKMSpinPlusMixedULineStdEquiv K (algebraMap _ _ x) =
      actualKMSpinPlusWallUOpenToMixed K x :=
  actualKMSpinPlusMixedULineEquiv_at_reads K _ (actualKMSpinPlusMixedULineDenom_reads K) x

def actualKMSpinPlusMixedULineStdCut :
    ActualKMSpinPlusMixedUWallStd K →+* ActualKMSpinPlusMixedULineStd K :=
  localizeAlong (actualKMSpinPlusWallULocalizedAxis K) (actualKMSpinPlusMixedWallUDenom K)

theorem actualKMSpinPlusMixedULineStdCut_reads (x : ActualKMSpinPlusWallUAmbientOpen K) :
    actualKMSpinPlusMixedULineStdCut K (algebraMap _ _ x) =
      algebraMap _ _ (actualKMSpinPlusWallULocalizedAxis K x) :=
  localizeAlong_read (actualKMSpinPlusWallULocalizedAxis K) (actualKMSpinPlusMixedWallUDenom K) x

#print axioms actualKMSpinPlusMixedULineStdEquiv_reads
#print axioms actualKMSpinPlusMixedULineStdCut_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
