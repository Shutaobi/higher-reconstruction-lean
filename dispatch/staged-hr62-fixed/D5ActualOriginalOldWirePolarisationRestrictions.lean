import D5ActualOriginalOldWirePolarisationWindows
import HigherReconstruction.HR67SameFActualModuleDirectImagePostcompose
import HigherReconstruction.HR67SameFActualModuleDirectImageCompositeIso
import D5ActualRelativeStructureUnitCanonical

/-! Actual structure-module restriction maps from the two preimage
charts of each original projective factor to its same preimage
overlap. The comparison uses the literal equality of old arrows. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev nativeD5OriginalOldPolarisationChartPush (j : Option (Fin 4)) (b : Bool) :
    (independentOldRawScheme K).Modules :=
  nativeActualModuleDirectImage (originalOldWirePolarisationChartIncl K j b)
    (nativeStructureModule (OriginalOldWirePolarisationChart K j b))

abbrev nativeD5OriginalOldPolarisationOverlapPush (j : Option (Fin 4)) :
    (independentOldRawScheme K).Modules :=
  nativeActualModuleDirectImage (originalOldWirePolarisationOverlapIncl K j)
    (nativeStructureModule (OriginalOldWirePolarisationOverlap K j))

def nativeD5OriginalOldPolarisationChartToOverlap (j : Option (Fin 4)) (b : Bool) :
    nativeD5OriginalOldPolarisationChartPush K j b ⟶ nativeD5OriginalOldPolarisationOverlapPush K j := by
  let g := originalOldWirePolarisationChartIncl K j b
  let h := originalOldWirePolarisationOverlapToChart K j b
  let O := nativeStructureModule (OriginalOldWirePolarisationOverlap K j)
  let e : h ≫ g = originalOldWirePolarisationOverlapIncl K j :=
    originalOldWirePolarisationOverlapToChart_reads_old K j b
  exact (nativeSameFActualModuleDirectImageMap g
      (nativeActualRelativeStructureUnit h).toDirectImageHom ≫
    (nativeSameFActualModuleDirectImageCompositeIso g h O).inv) ≫
      (eqToIso (congrArg (fun f : OriginalOldWirePolarisationOverlap K j ⟶ independentOldRawScheme K =>
        nativeActualModuleDirectImage f O) e)).hom

#print axioms nativeD5OriginalOldPolarisationChartToOverlap
end HigherReconstruction.D5ActualAffine
end
