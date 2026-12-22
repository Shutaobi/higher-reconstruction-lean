import D5ActualOriginalOldSameUBundleEquivalence
import D5ActualBundleStructureIsoAlongIso

/-! The structure-module comparison for the actual old-to-native
bundle equivalence, using its very same two scheme isomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSameUStructureTransport :
    (nativeD5OriginalOldSameUBundleEquivalence K).functor.obj
      (nativeStructureModule (independentOldRawScheme K)) ≅
    nativeStructureModule (literalSixChartScheme K) := by
  let e₁ := (nativeD5IndependentOldActualGraphInput K).independentIso
  let e₂ := nativeToIndependentOldRawIso K
  change (nativeActualBundleTransportAlongIso e₂).obj
      ((nativeActualBundleTransportAlongIso e₁).obj
        (nativeStructureModule (independentOldRawScheme K))) ≅
    nativeStructureModule (literalSixChartScheme K)
  exact (nativeActualBundleTransportAlongIso e₂).mapIso
    (nativeActualBundleStructureIsoAlongIso e₁) ≪≫
      nativeActualBundleStructureIsoAlongIso e₂

#print axioms nativeD5OriginalOldSameUStructureTransport
end HigherReconstruction.D5ActualAffine
end
