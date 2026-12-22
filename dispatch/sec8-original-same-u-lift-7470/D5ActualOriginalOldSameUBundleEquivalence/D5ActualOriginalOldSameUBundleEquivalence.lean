import D5ActualBundleTransportModuleEquivalence
import D5ActualNamedOldClosureCanonicalChosenUnit

/-! Bind the ordinary module equivalence to the actual original old
wire resolution and the same chosen U, before any self-extension
splitting or derived/cohomological assertion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSameUBundleEquivalence :
    (independentOldRawScheme K).Modules ≌ (literalSixChartScheme K).Modules :=
  (nativeActualBundleTransportModuleEquivalence (nativeD5IndependentOldActualGraphInput K).independentIso).trans
    (nativeActualBundleTransportModuleEquivalence (nativeToIndependentOldRawIso K))

theorem nativeD5OriginalOldSameUBundleEquivalence_obj (U : (independentOldRawScheme K).Modules) :
    (nativeD5OriginalOldSameUBundleEquivalence K).functor.obj U =
      (nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U :=
  rfl

theorem nativeD5OriginalOldSameUBundleEquivalence_end (U : (independentOldRawScheme K).Modules)
    (f : End U) :
    (nativeD5OriginalOldSameUBundleEquivalence K).functor.map f =
      (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U f :=
  rfl

#print axioms nativeD5OriginalOldSameUBundleEquivalence
#print axioms nativeD5OriginalOldSameUBundleEquivalence_obj
#print axioms nativeD5OriginalOldSameUBundleEquivalence_end
end HigherReconstruction.D5ActualAffine
end
