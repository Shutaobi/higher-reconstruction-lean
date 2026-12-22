import D5ActualKMSpinPlusWallWireRawCuts

/-! Before the original V₂ target scalar is imported, the actual V raw
reading is exactly the composition through the genuine first cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallFirstVCutRead : FirstVProductCut K →+* Polynomial (ActualKMSpinPlusWallBase K) :=
  (actualKMSpinPlusWallOldVRead K).comp (firstVProductCutToChart K)

theorem actualKMSpinPlusWallVRaw_firstCut :
    actualKMSpinPlusWallVRawWireRead K =
      (actualKMSpinPlusWallFirstVCutRead K).comp (firstVProductCutRead K) :=
  RingHom.ext (fun z => congrArg (actualKMSpinPlusWallOldVRead K) (firstVProductCutToChart_read K z).symm)

#print axioms actualKMSpinPlusWallVRaw_firstCut
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
