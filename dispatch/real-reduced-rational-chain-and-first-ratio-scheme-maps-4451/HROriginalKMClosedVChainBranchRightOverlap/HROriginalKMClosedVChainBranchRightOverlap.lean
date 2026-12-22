import HROriginalKMClosedVChainBranchLeftOverlap

/-! On the same actual pair and the same component G_m, the right
original p restricts to q⁻¹, and the right original q vanishes.
Thus the two branches really are the standard reciprocal line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)

local instance closedVChainRightFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance closedVChainRightPairRing : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ))
    i hi (residue c)

private theorem closedVAdjPoly_next_q :
    closedVAdjPolySnd K c i hi j (closedVq K) =
      closedVAdjPolyFst K c i hi j (closedVq K) *
      (closedVAdjPolyFst K c i hi j (closedVp K) * closedVAdjPolyFst K c i hi j (closedVq K)) := by
  unfold closedVq closedVp
  rw [closedVAdjPolyFst_X, closedVAdjPolyFst_X, closedVAdjPolySnd_X]
  exact (originalClosedAdjacentPair_q_equal K c i hi j).trans
    (congrArg (fun z => originalClosedAdjacentPairLeft K c i hi j (qAt K j.castSucc)*z)
      (originalClosedAdjacentPair_left_pq K c i hi j).symm)

private theorem closedVChainPairTorus_fst_q :
    closedVChainPairTorus K c i hi j (closedVAdjPolyFst K c i hi j (closedVq K)) = closedVReferenceCoord K := by
  rw [closedVChainPairTorus_fst_polynomial]
  exact congrArg (closedVReferenceRead K) (closedVAxisRead_other K false 0)

theorem closedVChainPairTorus_snd_p :
    closedVChainPairTorus K c i hi j (closedVAdjPolySnd K c i hi j (closedVp K)) = closedVReferenceInv K := by
  let T := closedVChainPairTorus K c i hi j
  have h := congrArg T (closedVAdjPoly_inverse K c i hi j)
  rw [T.map_mul, T.map_one] at h
  change closedVChainPairTorus K c i hi j (closedVAdjPolyFst K c i hi j (closedVq K)) *
    T (closedVAdjPolySnd K c i hi j (closedVp K)) = 1 at h
  rw [closedVChainPairTorus_fst_q] at h
  have u : IsUnit (closedVReferenceCoord K) :=
    IsLocalization.Away.algebraMap_isUnit (S := ClosedVReferenceTorus K) Polynomial.X
  exact u.mul_left_cancel (h.trans (closedVReference_mul_inv K).symm)

theorem closedVChainPairTorus_snd_q :
    closedVChainPairTorus K c i hi j (closedVAdjPolySnd K c i hi j (closedVq K)) = 0 := by
  rw [closedVAdjPoly_next_q]
  let T := closedVChainPairTorus K c i hi j
  rw [T.map_mul, T.map_mul, closedVChainPairTorus_fst_polynomial]
  have h : closedVAxisRead K false 0 (closedVp K) = 0 := by
    change closedVAxisRead K false 0 (MvPolynomial.X false) = _
    rw [closedVAxisRead_selected, map_zero]
  have hp : T (closedVAdjPolyFst K c i hi j (closedVp K)) = 0 := by
    rw [closedVChainPairTorus_fst_polynomial, h, map_zero]
  rw [hp, zero_mul, mul_zero]

theorem closedVChainPairTorus_snd_polynomial (P : ClosedVPivotPoly K) :
    closedVChainPairTorus K c i hi j (closedVAdjPolySnd K c i hi j P) =
      closedVReferenceNegative K (closedVAxisRead K true 0 P) := by
  have h : (closedVChainPairTorus K c i hi j).comp (closedVAdjPolySnd K c i hi j) =
      (closedVReferenceNegative K).comp (closedVAxisRead K true 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change closedVChainPairTorus K c i hi j (closedVAdjPolySnd K c i hi j (MvPolynomial.C a)) =
        closedVReferenceNegative K (closedVAxisRead K true 0 (MvPolynomial.C a))
      rw [closedVAdjPolySnd_C, ← closedVAdjPolyFst_C, closedVChainPairTorus_fst_polynomial,
        closedVAxisRead_C, closedVAxisRead_C, closedVReferenceNegative_C]
    · intro b
      cases b
      · change closedVChainPairTorus K c i hi j (closedVAdjPolySnd K c i hi j (closedVp K)) =
          closedVReferenceNegative K (closedVAxisRead K true 0 (MvPolynomial.X (!true)))
        rw [closedVChainPairTorus_snd_p, closedVAxisRead_other, closedVReferenceNegative_X]
      · change closedVChainPairTorus K c i hi j (closedVAdjPolySnd K c i hi j (closedVq K)) =
          closedVReferenceNegative K (closedVAxisRead K true 0 (MvPolynomial.X true))
        rw [closedVChainPairTorus_snd_q, closedVAxisRead_selected, map_zero, map_zero]
  exact DFunLike.congr_fun h P

theorem closedVChainPairTorus_snd (a : ClosedVField K c i hi j.succ) :
    closedVChainPairTorus K c i hi j (closedVAdjSnd K c i hi j a) =
      closedVReferenceNegative K (closedVActualRightBranch K c i hi j a) := by
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi j.succ a
  have h : closedVActualRightBranch K c i hi j (closedVActualPolynomialRead K c i hi j.succ P) =
      closedVAxisRead K true 0 P :=
    closedVActualBranchRead_poly K c i hi j.succ _ _ P
  rw [h]
  exact closedVChainPairTorus_snd_polynomial K c i hi j P

#print axioms closedVChainPairTorus_snd_p
#print axioms closedVChainPairTorus_snd_q
#print axioms closedVChainPairTorus_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
