import HROriginalKMClosedVAdjacentPolynomialEvaluation
import HROriginalKMClosedNilLaurentEvaluation

/-! These are actual Laurent evaluations in the two surviving nil
overlaps: the first variable is p₂=q₁⁻¹ and the second q₂=p₃⁻¹.
All four polynomial restrictions are the independent original legs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVNilLaurentPairRing (j : Fin 4) : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ))
    i hi (residue c)

private theorem closedVNilLaurentFirstUnit :
    IsUnit (closedVAdjPolySnd K c i hi 1 (closedVp K)) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (closedVAdjPoly_inverse K c i hi 1))

private theorem closedVNilLaurentSecondUnit :
    IsUnit (closedVAdjPolyFst K c i hi 2 (closedVq K)) :=
  isUnit_of_mul_eq_one _ _ (closedVAdjPoly_inverse K c i hi 2)

def closedVNilLaurentFirst : ClosedVReferenceTorus K →+* OriginalClosedAdjacentPairRing K c i hi 1 :=
  closedNilLaurentEval K (closedVAdjScalar K c i hi 1) (closedVAdjPolySnd K c i hi 1 (closedVp K))
    (closedVNilLaurentFirstUnit K c i hi)

def closedVNilLaurentSecond : ClosedVReferenceTorus K →+* OriginalClosedAdjacentPairRing K c i hi 2 :=
  closedNilLaurentEval K (closedVAdjScalar K c i hi 2) (closedVAdjPolyFst K c i hi 2 (closedVq K))
    (closedVNilLaurentSecondUnit K c i hi)

theorem closedVNilLaurentFirst_fst (P : Polynomial K) :
    closedVNilLaurentFirst K c i hi (closedVReferenceNegative K P) =
      closedVAdjPolyFst K c i hi 1 (closedVAxisRestore K false P) :=
  (closedNilLaurentEval_negative K (closedVAdjScalar K c i hi 1) (closedVAdjPolySnd K c i hi 1 (closedVp K))
    (closedVNilLaurentFirstUnit K c i hi) (closedVAdjPolyFst K c i hi 1 (closedVq K))
    ((mul_comm _ _).trans (closedVAdjPoly_inverse K c i hi 1)) P).trans
      (closedVAdjPolyFst_axis K c i hi 1 false P).symm

theorem closedVNilLaurentFirst_snd (P : Polynomial K) :
    closedVNilLaurentFirst K c i hi (closedVReferenceRead K P) =
      closedVAdjPolySnd K c i hi 1 (closedVAxisRestore K true P) :=
  (closedNilLaurentEval_read K (closedVAdjScalar K c i hi 1) (closedVAdjPolySnd K c i hi 1 (closedVp K))
    (closedVNilLaurentFirstUnit K c i hi) P).trans (closedVAdjPolySnd_axis K c i hi 1 true P).symm

theorem closedVNilLaurentSecond_fst (P : Polynomial K) :
    closedVNilLaurentSecond K c i hi (closedVReferenceRead K P) =
      closedVAdjPolyFst K c i hi 2 (closedVAxisRestore K false P) :=
  (closedNilLaurentEval_read K (closedVAdjScalar K c i hi 2) (closedVAdjPolyFst K c i hi 2 (closedVq K))
    (closedVNilLaurentSecondUnit K c i hi) P).trans (closedVAdjPolyFst_axis K c i hi 2 false P).symm

theorem closedVNilLaurentSecond_snd (P : Polynomial K) :
    closedVNilLaurentSecond K c i hi (closedVReferenceNegative K P) =
      closedVAdjPolySnd K c i hi 2 (closedVAxisRestore K true P) :=
  (closedNilLaurentEval_negative K (closedVAdjScalar K c i hi 2) (closedVAdjPolyFst K c i hi 2 (closedVq K))
    (closedVNilLaurentSecondUnit K c i hi) (closedVAdjPolySnd K c i hi 2 (closedVp K))
    (closedVAdjPoly_inverse K c i hi 2) P).trans (closedVAdjPolySnd_axis K c i hi 2 true P).symm

theorem closedVNilLaurentFirst_invDen :
    closedVAdjPolyFst K c i hi 1 (closedVq K) *
      closedVNilLaurentFirst K c i hi (closedVReferenceCoord K) = 1 := by
  have h : closedVNilLaurentFirst K c i hi (closedVReferenceCoord K) = closedVAdjPolySnd K c i hi 1 (closedVp K) :=
    closedNilLaurentEval_X K _ _ (closedVNilLaurentFirstUnit K c i hi)
  rw [h]
  exact closedVAdjPoly_inverse K c i hi 1

theorem closedVNilLaurentSecond_invDen :
    closedVAdjPolyFst K c i hi 2 (closedVq K) *
      closedVNilLaurentSecond K c i hi (closedVReferenceInv K) = 1 := by
  have h : closedVNilLaurentSecond K c i hi (closedVReferenceCoord K) = closedVAdjPolyFst K c i hi 2 (closedVq K) :=
    closedNilLaurentEval_X K _ _ (closedVNilLaurentSecondUnit K c i hi)
  have e := congrArg (closedVNilLaurentSecond K c i hi) (closedVReference_mul_inv K)
  change closedVNilLaurentSecond K c i hi (closedVReferenceCoord K * closedVReferenceInv K) =
    closedVNilLaurentSecond K c i hi 1 at e
  simpa only [map_mul, map_one, h] using e

#print axioms closedVNilLaurentFirst_fst
#print axioms closedVNilLaurentFirst_snd
#print axioms closedVNilLaurentSecond_fst
#print axioms closedVNilLaurentSecond_snd
#print axioms closedVNilLaurentFirst_invDen
#print axioms closedVNilLaurentSecond_invDen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
