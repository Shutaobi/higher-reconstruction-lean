import HROriginalKMPublishedCompletedAmbientStandardProduct
import HROriginalKMMarkedAffineFactorNaturality

/-! In each exact actual completed chart, each of the five standard
P¹ factors reads the literal corresponding affine coordinate and
chooses precisely the original frame mark. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme
open HROriginalRawAmbientFiveFactor HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalKMRawAllExactPullbacks HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalCompletedStandardFactor_on_actual_chart (a : OriginalPublishedFrameIndex) (j : P1Slot) :
    completedOriginalAmbientIncl K c i hi a ≫ completedAmbientStandardFactor K c i hi j =
      markedAffineFactor (Local.BaseRing c) P1Slot j ≫
        lineInclude (Local.BaseRing c) (frameMarks (asOriginalRawProjectiveFrame a) j) := by
  let s := completedAmbientBaseRead K c i hi
  let m := frameMarks (asOriginalRawProjectiveFrame a) j
  have hOld : completedAmbientStandardFactor K c i hi j ≫ lineStandardBaseChangeMap s =
      completedOriginalAmbientToOld K c i hi ≫ rawAmbientToLine K j := by
    change (completedAmbientFactor K c i hi j ≫ markedP1PulledToStandard s) ≫ lineStandardBaseChangeMap s = _
    rw [Category.assoc, markedP1PulledToStandard_old, completedAmbientFactor_reads_old]
  have hChart : (literalOriginalAmbientOpenCover K).f a ≫ rawAmbientToLine K j =
      rawChartToLine K (asOriginalRawProjectiveFrame a) j :=
    rawAmbientToLine_on_chart K (asOriginalRawProjectiveFrame a) j
  apply (lineStandardBaseChange_isPullback s).hom_ext
  · calc
      _ = completedAmbientLocalToOld K c i hi ≫ rawChartToLine K (asOriginalRawProjectiveFrame a) j := by
        rw [Category.assoc, hOld, ← Category.assoc, completedOriginalAmbientIncl_reads_old, Category.assoc, hChart]
      _ = (exactSpecMap (MvPolynomial.map s :
          MvPolynomial P1Slot (HROriginalWireBase.Raw K) →+* MvPolynomial P1Slot (Local.BaseRing c)) ≫
          markedAffineFactor (HROriginalWireBase.Raw K) P1Slot j) ≫
          lineInclude (HROriginalWireBase.Raw K) m := by
        change (exactSpecMap (MvPolynomial.map s :
          MvPolynomial P1Slot (HROriginalWireBase.Raw K) →+* MvPolynomial P1Slot (Local.BaseRing c)) ≫
          (rawAmbientAffineProductIso K).inv) ≫ rawChartToLine K (asOriginalRawProjectiveFrame a) j = _
        rw [Category.assoc, rawAmbientAffineProductIso_invToChart, Category.assoc]
      _ = (markedAffineFactor (Local.BaseRing c) P1Slot j ≫ lineStdAffineMap s) ≫
          lineInclude (HROriginalWireBase.Raw K) m :=
        congrArg (fun f => f ≫ lineInclude (HROriginalWireBase.Raw K) m)
          (markedAffineFactor_baseChange s j).symm
      _ = _ := by
        change _ = (markedAffineFactor (Local.BaseRing c) P1Slot j ≫
          lineInclude (Local.BaseRing c) m) ≫ lineStandardBaseChangeMap s
        simp only [Category.assoc, lineStandardBaseChangeMap_chart]
  · calc
      _ = markedAffineToBase (Local.BaseRing c) P1Slot := by
        rw [Category.assoc, completedAmbientStandardFactor_overBase, completedOriginalAmbientIncl_reads_base]
      _ = _ := by
        simp only [Category.assoc, lineInclude_toBase, markedAffineFactor_over_base]

#print axioms originalCompletedStandardFactor_on_actual_chart
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
