import D5ActualKMChainSimpleWallGlobalRawFactor
import D5ActualKMChainSimpleWallPointMono

/-! Each actual relative wall line is a monomorphism into the
original resolution itself. The base equality is reflected by the
genuine surjective original Wire point. No arbitrary chosen scheme
pullback of the contraction is needed for this result. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

theorem actualKMChainSimpleWallLineToOriginal_mono :
    Mono (actualKMChainSimpleWallLineToOriginal K j) := by
  letI : Mono (actualKMChainSimpleWallPointToWire K j) := actualKMChainSimpleWallPointToWire_mono K j
  constructor
  intro Y a b h
  apply (lineStandardBaseChange_isPullback (actualKMChainSimpleWallRawPointRead K j)).hom_ext
  · simpa only [Category.assoc, actualKMChainSimpleWallLineToOriginal_reads_factor] using
      congrArg (fun f : Y ⟶ literalSixChartScheme K => f ≫ actualKMChainSimpleWallRawFactor K j) h
  · apply (cancel_mono (actualKMChainSimpleWallPointToWire K j)).mp
    simpa only [Category.assoc, actualKMChainSimpleWallLineToOriginal_wire] using
      congrArg (fun f : Y ⟶ literalSixChartScheme K => f ≫ originalSixWireProjection K) h

#print axioms actualKMChainSimpleWallLineToOriginal_mono
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
