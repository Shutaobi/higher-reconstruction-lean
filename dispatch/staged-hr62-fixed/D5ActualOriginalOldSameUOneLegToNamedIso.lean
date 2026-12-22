import D5ActualBundleTransportModuleEquivalence
import D5ActualOriginalOldSameUPinnedDirectImageIso
import D5ActualIndependentOldChosenBundleScalars

/-! The one-leg old transported module of the actual arc/completion
construction and the named two-leg module of the original six-cover
are related by the literal original old comparison. The map is the
transpose of the checked canonical unit for that same U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSameUOneLegToNamedIso (U : (independentOldRawScheme K).Modules) :
    nativeD5IndependentOldTransportedBundle K U ≅
      (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U := by
  let E := nativeActualBundleTransportModuleEquivalence (nativeToIndependentOldRawIso K)
  let T := (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U
  let a : U ≅ E.inverse.obj T := nativeD5OriginalOldSameUPinnedDirectImageIso K U
  change E.functor.obj U ≅ T
  exact E.functor.mapIso a ≪≫ E.counitIso.app T

#print axioms nativeD5OriginalOldSameUOneLegToNamedIso
end HigherReconstruction.D5ActualAffine
end
