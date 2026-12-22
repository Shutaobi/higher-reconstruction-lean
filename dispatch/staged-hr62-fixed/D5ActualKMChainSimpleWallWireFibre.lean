import D5ActualKMChainSimpleWallLineContraction

/-! The four actual marked relative P¹ families lift to the
actual original Wire fibre over their respective wall sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

abbrev ActualKMChainSimpleWallWireFibre :=
  pullback (originalSixWireProjection K) (actualKMChainSimpleWallPointToWire K j)

def actualKMChainSimpleWallLineToWireFibre :
    markedP1 (ActualKMChainSimpleWallBase K j) ⟶ ActualKMChainSimpleWallWireFibre K j :=
  pullback.lift (actualKMChainSimpleWallLineToOriginal K j)
    (lineToBase (ActualKMChainSimpleWallBase K j)) (actualKMChainSimpleWallLineToOriginal_wire K j)

theorem actualKMChainSimpleWallLineToWireFibre_fst :
    actualKMChainSimpleWallLineToWireFibre K j ≫ pullback.fst _ _ = actualKMChainSimpleWallLineToOriginal K j := by
  simp only [actualKMChainSimpleWallLineToWireFibre, pullback.lift_fst]

theorem actualKMChainSimpleWallLineToWireFibre_snd :
    actualKMChainSimpleWallLineToWireFibre K j ≫ pullback.snd _ _ = lineToBase (ActualKMChainSimpleWallBase K j) := by
  simp only [actualKMChainSimpleWallLineToWireFibre, pullback.lift_snd]

#print axioms actualKMChainSimpleWallLineToWireFibre_fst
#print axioms actualKMChainSimpleWallLineToWireFibre_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
