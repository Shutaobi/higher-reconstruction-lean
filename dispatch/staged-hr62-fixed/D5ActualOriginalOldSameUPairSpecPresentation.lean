import D5ActualSpecOpenPresentationAlongIso
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualOriginalOldSameUFunctionalTransportRead

/-! The precise old open on which dual span is tested is an actual
affine. Its Spec ring is that of the original finite pair, with the
same two inverse scheme identifications used to transport U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalOldSameUPairSpecPresentation (s : Intersection 6 1) :
    NativeActualSpecOpenPresentation
      (nativeD5OriginalOldSameUOldWindow K (nativeD5OriginalCechWindow K ⊤ s.val)) := by
  have hs : s.val.Nonempty :=
    Finset.card_pos.mp (by simpa only [s.property] using (by decide : 0 < (1 : ℕ) + 1))
  let Q : NativeActualSpecOpenPresentation (nativeD5OriginalCechWindow K ⊤ s.val) := by
    simpa only [nativeD5OriginalCechWindow, top_inf_eq] using
      nativeD5OriginalFiniteFaceSpecPresentation K s.val hs
  exact (Q.alongIso (nativeToIndependentOldRawIso K)).alongIso
    (nativeD5IndependentOldActualGraphInput K).independentIso

#print axioms nativeD5OriginalOldSameUPairSpecPresentation
end HigherReconstruction.D5ActualAffine
end
