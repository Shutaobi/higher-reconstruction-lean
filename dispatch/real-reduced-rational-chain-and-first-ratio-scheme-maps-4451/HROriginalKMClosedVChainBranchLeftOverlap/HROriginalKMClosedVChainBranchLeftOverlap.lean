import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedVActualAdjacentCoordinates
import HROriginalKMClosedNilLaurentPolynomialCech

/-! The G_m of each of the four original chain components maps
to the exact published adjacent field pair, with the original
left diagram reading q. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

local instance closedVChainFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance closedVChainPairRing : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ))
    i hi (residue c)

private def closedVChainLeftTorusRead : ClosedVField K c i hi j.castSucc →+* ClosedVReferenceTorus K :=
  (closedVReferenceRead K).comp (closedVActualLeftBranch K c i hi j)

private theorem closedVChainLeftTorusOpen_unit :
    IsUnit (closedVChainLeftTorusRead K c i hi j (closedVAdjDen K c i hi j)) := by
  rw [closedVAdjDen_read]
  have h : closedVActualLeftBranch K c i hi j (closedVActualPolynomialRead K c i hi j.castSucc (closedVq K)) =
      closedVAxisRead K false 0 (closedVq K) :=
    closedVActualBranchRead_poly K c i hi j.castSucc _ _ (closedVq K)
  change IsUnit (closedVReferenceRead K (closedVActualLeftBranch K c i hi j
    (closedVActualPolynomialRead K c i hi j.castSucc (closedVq K))))
  rw [h, show closedVAxisRead K false 0 (closedVq K) = Polynomial.X from closedVAxisRead_other K false 0]
  exact IsLocalization.Away.algebraMap_isUnit (S := ClosedVReferenceTorus K) Polynomial.X

private def closedVChainPairFromLoc :
    Localization.Away (closedVAdjDen K c i hi j) →+* ClosedVReferenceTorus K :=
  IsLocalization.Away.lift (g := closedVChainLeftTorusRead K c i hi j) (closedVAdjDen K c i hi j)
    (closedVChainLeftTorusOpen_unit K c i hi j)

def closedVChainPairTorus : OriginalClosedAdjacentPairRing K c i hi j →+* ClosedVReferenceTorus K :=
  (closedVChainPairFromLoc K c i hi j).comp
    (originalSixFieldPairFstEquiv K c i hi (residue c) (some j.castSucc) (some j.succ)).symm.toRingHom

theorem closedVChainPairTorus_fst (a : ClosedVField K c i hi j.castSucc) :
    closedVChainPairTorus K c i hi j (closedVAdjFst K c i hi j a) =
      closedVReferenceRead K (closedVActualLeftBranch K c i hi j a) := by
  rw [← originalSixFieldPairFstEquiv_read K c i hi (residue c) (some j.castSucc) (some j.succ) a]
  change closedVChainPairFromLoc K c i hi j
    ((originalSixFieldPairFstEquiv K c i hi (residue c) (some j.castSucc) (some j.succ)).symm
      (originalSixFieldPairFstEquiv K c i hi (residue c) (some j.castSucc) (some j.succ) (algebraMap _ _ a))) = _
  rw [RingEquiv.symm_apply_apply]
  exact IsLocalization.Away.lift_eq (g := closedVChainLeftTorusRead K c i hi j)
    (closedVAdjDen K c i hi j) (closedVChainLeftTorusOpen_unit K c i hi j) a

theorem closedVChainPairTorus_fst_polynomial (P : ClosedVPivotPoly K) :
    closedVChainPairTorus K c i hi j (closedVAdjPolyFst K c i hi j P) =
      closedVReferenceRead K (closedVAxisRead K false 0 P) := by
  change closedVChainPairTorus K c i hi j (closedVAdjFst K c i hi j
    (closedVActualPolynomialRead K c i hi j.castSucc P)) = _
  rw [closedVChainPairTorus_fst]
  exact congrArg (closedVReferenceRead K) (closedVActualBranchRead_poly K c i hi j.castSucc
    (closedVAxisRead K false 0) (closedVLeftAxis_kills K j) P)

#print axioms closedVChainPairTorus
#print axioms closedVChainPairTorus_fst
#print axioms closedVChainPairTorus_fst_polynomial
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
