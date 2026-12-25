import HigherReconstruction.PaperJoins.Sec081KMPrintedExactDenseRatios81
import D5GeoKMUniversalOriginalRawFrameDenseComparison
import HROriginalKMOriginalRawClosureCandidate
import HROriginalKMIndependentOldRawCandidate

/-! Bind the literal printed KM graph to the *one* actual common dense Spec
inside the original five-P¹ product. All five coordinates and the contraction
base are jointly read by a single polynomial homomorphism, not a list of
abstract point equalities. A named input asserting equality of whole schemes
is not needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry CategoryTheory
open W4Universal UniversalResidual
open HROriginalKMRawAllExactPullbacks HROriginalKMOriginalRawClosureCandidate
open HROriginalKMRawWholeDenseAgreement HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMOriginalRawAmbientGlue HROriginalKMIndependentOldRawAtlas
universe u
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
variable (K : Type u) [Field K] [CharZero K]
local instance kmPrintedDenseRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance kmPrintedDenseTargetRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

/-- One independently written evaluation of the printed v=1 graph.
The constant part is the original two-variable KM blowup substitution
(X−P)=(Y−S)u on the *same* wire and original b's. The four new
variables are the printed p.22 residual ratio formulae with the
appropriate reciprocal standard affine frame. -/
def printedKMActualCommonVRead (frame : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OldVDenseU K :=
  MvPolynomial.eval₂Hom ((exactOldVDenseURead K).comp ((oldVOpen K).comp (firstVRawToOldV K)))
    (fun j => exactOldVDenseURead K
      (if frame j = true then originalKMPrintedVBaseDense K (originalKMPrintedVTail K j) * gInvY K
       else originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2) * oldInvSuffix K j.castSucc))

omit [CharZero K] in
theorem printedKMActualCommonVRead_native (frame : Fin 4 → Bool) :
    printedKMActualCommonVRead K frame = firstOriginalVFrameCommon_read K frame := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [printedKMActualCommonVRead, firstOriginalVFrameCommon_read, MvPolynomial.eval₂Hom_C]
    rfl
  · intro j
    rw [printedKMActualCommonVRead, firstOriginalVFrameCommon_read,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    apply congrArg (exactOldVDenseURead K)
    unfold actualOriginalVFrameVar
    rw [originalKMPrintedV_gY, originalKMPrintedV_suffix]

/-- On the common dense chart all the printed v=1 tail denominators
are invertible. Therefore this single actual affine frame computes the
global graph morphism in the relative product, including its first P¹
factor. -/
def printedKMActualDenseGraph :
    NativeOriginalDenseScheme K ⟶ literalOriginalRawAmbient K :=
  Spec.map (CommRingCat.ofHom (printedKMActualCommonVRead K (fun _ => false))) ≫
    literalOriginalRawAmbientIncl K
      (asOriginalRawProjectiveFrame (true, fun _ => false))

theorem printedKMActualDenseGraph_reads_native :
    printedKMActualDenseGraph K =
      originalSixDenseLanding K ≫ originalRawGraphToGluedAmbient K := by
  let a : OriginalPublishedFrameIndex := (true, fun _ => false)
  calc
    printedKMActualDenseGraph K =
      originalDenseToRawAmbientChart (K := K) a ≫
        literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) := by
      unfold printedKMActualDenseGraph originalDenseToRawAmbientChart
      rw [originalRawFrameDenseToClosure_ambient, printedKMActualCommonVRead_native]
      rfl
    _ = _ := originalDenseToRawAmbientChart_read (K := K) a

/-- Schematic closure on the actual independently constructed thirty-two
standard frames. Those kernels belong to the previous verified atlas;
the dense map now proven equal is the literal printed KM map. -/
theorem independentOldRaw_is_closure_of_printed_KM_graph :
    independentOldRawDense K ≫ independentOldRawInAmbient K =
      printedKMActualDenseGraph K :=
  (independentOldRawDense_same_ambient K).trans
    (printedKMActualDenseGraph_reads_native K).symm

#print axioms printedKMActualCommonVRead_native
#print axioms printedKMActualDenseGraph_reads_native
#print axioms independentOldRaw_is_closure_of_printed_KM_graph
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
