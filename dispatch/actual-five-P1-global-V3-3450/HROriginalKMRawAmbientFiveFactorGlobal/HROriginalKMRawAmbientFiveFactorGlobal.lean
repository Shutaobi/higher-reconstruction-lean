import HROriginalKMRawAmbientFiveFactorPair
import HROriginalKMOriginalRawAmbientGlobalPolynomial
import HROriginalKMOriginalRawGraphGlobalClosed
import HROriginalKMNativeGlueDescend

/-! The five marked relative projective factors are actual morphisms
out of the independent old before-wire ambient. All original 32
open-chart reads and the common polynomial structural arrow are fixed. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalKMNativeGlueDescend
open HROriginalKMOriginalRawAmbientRefinement HROriginalKMOriginalRawAmbientExactSwitch
open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientPairAlignment HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMRawOriginalCoversSix HROriginalKMOriginalRawGraphIntoAmbient
universe u
variable (K : Type u) [Field K]

theorem rawChartToLine_originalPair (a b : RawOriginalProjectiveFrame) (j : Option (Fin 4)) :
    originalRawAmbientPairIncl K a b ≫ rawChartToLine K a j =
      (originalRawAmbientPairSwitch K a b ≫ originalRawAmbientPairIncl K b a) ≫ rawChartToLine K b j := by
  rw [originalRawAmbientPair_right_read, Category.assoc]
  change rawAmbientExactIncl K (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1 ≫
      rawChartToLine K a j =
    rawAmbientExactSwitch K a b (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1 ≫
      rawAmbientExactIncl K (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1 ≫
        rawChartToLine K b j
  refine rawChartToLine_exactPair K a b _ _ ?_
    (originalRawAmbientPairDescriptor_reverseSlots a b) j
  intro h
  change decide (a.firstV ≠ b.firstV) = false at h
  by_contra hn
  rw [show decide (a.firstV ≠ b.firstV) = true from decide_eq_true hn] at h
  cases h

def rawAmbientToLine (j : Option (Fin 4)) :
    literalOriginalRawAmbient K ⟶ markedP1 (HROriginalWireBase.Raw K) :=
  nativeGlueDescend (literalOriginalRawAmbientGlueData K)
    (fun a => rawChartToLine K a.down j)
    (fun a b => rawChartToLine_originalPair K a.down b.down j)

theorem rawAmbientToLine_on_chart (a : RawOriginalProjectiveFrame) (j : Option (Fin 4)) :
    literalOriginalRawAmbientIncl K a ≫ rawAmbientToLine K j = rawChartToLine K a j :=
  nativeGlueDescend_reads (literalOriginalRawAmbientGlueData K)
    (fun a => rawChartToLine K a.down j)
    (fun a b => rawChartToLine_originalPair K a.down b.down j) (ULift.up a)

variable [CharZero K]

theorem rawAmbientToLine_over_polynomial (j : Option (Fin 4)) :
    rawAmbientToLine K j ≫ lineToBase (HROriginalWireBase.Raw K) = originalRawAmbientToPolynomial K := by
  apply (literalOriginalAmbientOpenCover K).hom_ext
  intro a
  change literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) ≫
      (rawAmbientToLine K j ≫ lineToBase (HROriginalWireBase.Raw K)) =
    literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) ≫ originalRawAmbientToPolynomial K
  rw [← Category.assoc, rawAmbientToLine_on_chart, rawChartToLine_over_base, originalRawAmbientToPolynomial_reads]

#print axioms rawChartToLine_originalPair
#print axioms rawAmbientToLine_on_chart
#print axioms rawAmbientToLine_over_polynomial
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
