import HROriginalKMClosedVActualPolynomialRead
import HROriginalKMClosedVNilActualGlue
import HROriginalKMClosedVPairDenominators

/-! The two adjacently restricted polynomial reads, on the exact
published adjacent field-pair ring. The orientation and actual
denominator are retained. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface HROriginalKMOriginalFieldFibrePairs
open HROriginalKMSixChartActualPrincipalRings HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
open HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

local instance closedVAdjFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

local instance closedVAdjPairRing : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K (some j.castSucc) (some j.succ)) i hi (residue c)

abbrev closedVAdjFst := originalSixFieldPairFst K c i hi (residue c) (some j.castSucc) (some j.succ)
abbrev closedVAdjSnd := originalSixFieldPairSnd K c i hi (residue c) (some j.castSucc) (some j.succ)
abbrev closedVAdjDen := originalSixFieldPairFstDen K c i hi (residue c) (some j.castSucc) (some j.succ)
abbrev closedVAdjScalar := originalChartFieldFibre_scalar c
  (originalSixSurfacePair K (some j.castSucc) (some j.succ)) i hi (residue c)

def closedVAdjPolyFst : ClosedVPivotPoly K →+* OriginalClosedAdjacentPairRing K c i hi j :=
  (closedVAdjFst K c i hi j).comp (closedVActualPolynomialRead K c i hi j.castSucc)

def closedVAdjPolySnd : ClosedVPivotPoly K →+* OriginalClosedAdjacentPairRing K c i hi j :=
  (closedVAdjSnd K c i hi j).comp (closedVActualPolynomialRead K c i hi j.succ)

theorem closedVAdjPolyFst_C (a : K) :
    closedVAdjPolyFst K c i hi j (MvPolynomial.C a) = closedVAdjScalar K c i hi j a := by
  change closedVAdjFst K c i hi j (closedVActualPolynomialRead K c i hi j.castSucc (MvPolynomial.C a)) = _
  rw [closedVActualPolynomialRead_C]
  exact originalChartFieldFibreMap_scalar c _ _ _ rfl i hi (residue c) a

theorem closedVAdjPolySnd_C (a : K) :
    closedVAdjPolySnd K c i hi j (MvPolynomial.C a) = closedVAdjScalar K c i hi j a := by
  change closedVAdjSnd K c i hi j (closedVActualPolynomialRead K c i hi j.succ (MvPolynomial.C a)) = _
  rw [closedVActualPolynomialRead_C]
  exact originalChartFieldFibreMap_scalar c _ _ _
    (originalSixSurfacePair_snd K (some j.castSucc) (some j.succ)) i hi (residue c) a

theorem closedVAdjPolyFst_X (b : Bool) :
    closedVAdjPolyFst K c i hi j (MvPolynomial.X b) =
      originalClosedAdjacentPairLeft K c i hi j (eAtMk K j.castSucc (MvPolynomial.X b)) := by
  change closedVAdjFst K c i hi j (closedVActualPolynomialRead K c i hi j.castSucc (MvPolynomial.X b)) = _
  rw [closedVActualPolynomialRead_X]
  exact originalClosedAdjacentPairLeft_reads K c i hi j _

theorem closedVAdjPolySnd_X (b : Bool) :
    closedVAdjPolySnd K c i hi j (MvPolynomial.X b) =
      originalClosedAdjacentPairRight K c i hi j (eAtMk K j.succ (MvPolynomial.X b)) := by
  change closedVAdjSnd K c i hi j (closedVActualPolynomialRead K c i hi j.succ (MvPolynomial.X b)) = _
  rw [closedVActualPolynomialRead_X]
  exact originalClosedAdjacentPairRight_reads K c i hi j _

theorem closedVAdjDen_read :
    closedVAdjDen K c i hi j = closedVActualPolynomialRead K c i hi j.castSucc (closedVq K) := by
  let e := closedVActualFibreEquiv K c i hi j.castSucc
  have h₁ : e (closedVAdjDen K c i hi j) = closedVHypersurfaceRead K j.castSucc
      (closedVPivotSpecialize K j.castSucc (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ))) :=
    closedVActualFibreEquiv_read K c i hi j.castSucc _
  have h₂ : e (closedVActualPolynomialRead K c i hi j.castSucc (closedVq K)) =
    closedVHypersurfaceRead K j.castSucc (closedVq K) :=
    closedVActualPolynomialRead_equiv K c i hi j.castSucc (closedVq K)
  exact e.injective (h₁.trans ((congrArg (closedVHypersurfaceRead K j.castSucc)
    (closedVSwitchDen_adjacentLeft K j)).trans h₂.symm))

theorem closedVAdjPoly_inverse :
    closedVAdjPolyFst K c i hi j (closedVq K) * closedVAdjPolySnd K c i hi j (closedVp K) = 1 := by
  unfold closedVq closedVp
  rw [closedVAdjPolyFst_X, closedVAdjPolySnd_X]
  exact originalClosedAdjacentPair_inversePQ K c i hi j

#print axioms closedVAdjPolyFst_C
#print axioms closedVAdjPolySnd_C
#print axioms closedVAdjDen_read
#print axioms closedVAdjPoly_inverse
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
