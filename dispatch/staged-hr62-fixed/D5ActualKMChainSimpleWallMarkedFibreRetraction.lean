import D5ActualKMChainSimpleWallRawFactorAffine
import D5ActualKMChainSimpleWallWireFibre
import D5ActualMarkedRelativeLineFibreRetraction

/-! The same actual marked jth original ambient factor gives a
retraction of the genuine relative P¹ in its original Wire fibre.
The two affine leg identities imply this on the whole glued line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

theorem actualKMChainSimpleWallLineToOriginal_reads_factor :
    actualKMChainSimpleWallLineToOriginal K j ≫ actualKMChainSimpleWallRawFactor K j =
      lineStandardBaseChangeMap (actualKMChainSimpleWallRawPointRead K j) := by
  apply nativeMarkedP1_hom_ext (ActualKMChainSimpleWallBase K j)
  intro b
  cases b
  · simpa only [← Category.assoc, actualKMChainSimpleWallLineToOriginal_left, actualKMChainWallLineLeftMap] using
      actualKMChainSimpleWallRawFactor_affine K j false
  · simpa only [← Category.assoc, actualKMChainSimpleWallLineToOriginal_right, actualKMChainWallLineRightMap] using
      actualKMChainSimpleWallRawFactor_affine K j true

def actualKMChainSimpleWallWireFibreFactor :
    ActualKMChainSimpleWallWireFibre K j ⟶ markedP1 (ActualKMChainSimpleWallBase K j) :=
  nativeLineFibreFactor (originalSixWireProjection K)
    (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)) (actualKMChainSimpleWallWirePointRead K j)
    (actualKMChainSimpleWallRawFactor K j) (actualKMChainSimpleWallRawFactor_over_wire K j)

theorem actualKMChainSimpleWallWireFibreFactor_section :
    actualKMChainSimpleWallLineToWireFibre K j ≫ actualKMChainSimpleWallWireFibreFactor K j =
      𝟙 (markedP1 (ActualKMChainSimpleWallBase K j)) := by
  unfold actualKMChainSimpleWallWireFibreFactor
  apply nativeLineFibreFactor_retracts
  · calc
      _ = actualKMChainSimpleWallLineToOriginal K j ≫ actualKMChainSimpleWallRawFactor K j := by
        rw [← Category.assoc, actualKMChainSimpleWallLineToWireFibre_fst K j]
      _ = _ := actualKMChainSimpleWallLineToOriginal_reads_factor K j
  · exact actualKMChainSimpleWallLineToWireFibre_snd K j

#print axioms actualKMChainSimpleWallLineToOriginal_reads_factor
#print axioms actualKMChainSimpleWallWireFibreFactor_section
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
