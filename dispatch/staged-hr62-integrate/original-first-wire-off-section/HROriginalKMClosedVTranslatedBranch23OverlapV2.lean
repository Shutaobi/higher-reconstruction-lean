import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedVActualAdjacentCoordinates

/-! The translated branch of V₂ is the *entire same branch* of
V₃ on their genuine overlap, because the actual denominator
q₂ reads 1 there. Both independent polynomial restrictions
read the same p₂=q₃ with q₂=p₃=1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedVSpecialization HROriginalKMOriginalFieldFibrePairs W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance translatedBranchFieldChart (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)
local instance translatedBranchFieldPair : CommRing (OriginalClosedAdjacentPairRing K c i hi 2) :=
  originalChartFieldFibreCommRing c (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some 2) (some 3))
    i hi (residue c)

private theorem closedVTranslatedTwo_den_isOne :
    closedVActualTranslatedTwo K c i hi (closedVAdjDen K c i hi 2) = 1 := by
  rw [closedVAdjDen_read]
  have h : closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi 2 (closedVq K)) =
      closedVAxisRead K true 1 (closedVq K) :=
    closedVActualBranchRead_poly K c i hi 2 _ _ (closedVq K)
  change closedVActualTranslatedTwo K c i hi (closedVActualPolynomialRead K c i hi (2 : Fin 5) (closedVq K)) = 1
  rw [h]
  change closedVAxisRead K true 1 (MvPolynomial.X true) = _
  rw [closedVAxisRead_selected, map_one]

private theorem closedVTranslatedTwo_den_unit :
    IsUnit (closedVActualTranslatedTwo K c i hi (closedVAdjDen K c i hi 2)) := by
  rw [closedVTranslatedTwo_den_isOne]
  exact isUnit_one

private def closedVTranslatedOverlapLocRead :
    Localization.Away (closedVAdjDen K c i hi 2) →+* Polynomial K :=
  IsLocalization.Away.lift (g := closedVActualTranslatedTwo K c i hi) (closedVAdjDen K c i hi 2)
    (closedVTranslatedTwo_den_unit K c i hi)

def closedVTranslatedOverlapRead : OriginalClosedAdjacentPairRing K c i hi 2 →+* Polynomial K :=
  (closedVTranslatedOverlapLocRead K c i hi).comp
    (originalSixFieldPairFstEquiv K c i hi (residue c) (some 2) (some 3)).symm.toRingHom

theorem closedVTranslatedOverlapRead_fst (a : ClosedVField K c i hi 2) :
    closedVTranslatedOverlapRead K c i hi (closedVAdjFst K c i hi 2 a) = closedVActualTranslatedTwo K c i hi a := by
  have h := originalSixFieldPairFstEquiv_read K c i hi (residue c) (some 2) (some 3) a
  change originalSixFieldPairFstEquiv K c i hi (residue c) (some 2) (some 3) (algebraMap _ _ a) =
    closedVAdjFst K c i hi 2 a at h
  rw [← h]
  change closedVTranslatedOverlapLocRead K c i hi
    ((originalSixFieldPairFstEquiv K c i hi (residue c) (some 2) (some 3)).symm
      (originalSixFieldPairFstEquiv K c i hi (residue c) (some 2) (some 3) (algebraMap _ _ a))) = _
  rw [RingEquiv.symm_apply_apply]
  exact IsLocalization.Away.lift_eq (g := closedVActualTranslatedTwo K c i hi) (closedVAdjDen K c i hi 2)
    (closedVTranslatedTwo_den_unit K c i hi) a

private theorem closedVTranslatedOverlapRead_fst_poly (P : ClosedVPivotPoly K) :
    closedVTranslatedOverlapRead K c i hi (closedVAdjPolyFst K c i hi 2 P) =
      closedVAxisRead K true 1 P := by
  change closedVTranslatedOverlapRead K c i hi (closedVAdjFst K c i hi 2
    (closedVActualPolynomialRead K c i hi 2 P)) = _
  rw [closedVTranslatedOverlapRead_fst]
  exact closedVActualBranchRead_poly K c i hi 2 _ _ P

theorem closedVTranslatedOverlapRead_p3 :
    closedVTranslatedOverlapRead K c i hi (closedVAdjPolySnd K c i hi 2 (closedVp K)) = 1 := by
  let F := closedVTranslatedOverlapRead K c i hi
  have h := congrArg F (closedVAdjPoly_inverse K c i hi 2)
  rw [F.map_mul, F.map_one, closedVTranslatedOverlapRead_fst_poly] at h
  have hq : closedVAxisRead K true 1 (closedVq K) = 1 := by
    change closedVAxisRead K true 1 (MvPolynomial.X true) = _
    rw [closedVAxisRead_selected, map_one]
  rwa [hq, one_mul] at h

theorem closedVTranslatedOverlapRead_q3 :
    closedVTranslatedOverlapRead K c i hi (closedVAdjPolySnd K c i hi 2 (closedVq K)) = Polynomial.X := by
  let s := closedVAdjPolySnd K c i hi 2
  let f := closedVAdjPolyFst K c i hi 2
  have hl : s (closedVq K) = f (closedVq K) * (f (closedVp K) * f (closedVq K)) := by
    unfold s f closedVq closedVp
    rw [closedVAdjPolySnd_X, closedVAdjPolyFst_X, closedVAdjPolyFst_X]
    exact (originalClosedAdjacentPair_q_equal K c i hi 2).trans (congrArg
      (fun z => originalClosedAdjacentPairLeft K c i hi 2 (qAt K 2)*z) (originalClosedAdjacentPair_left_pq K c i hi 2).symm)
  rw [hl, map_mul, map_mul]
  have hp := closedVTranslatedOverlapRead_fst_poly K c i hi (closedVp K)
  have hq := closedVTranslatedOverlapRead_fst_poly K c i hi (closedVq K)
  change closedVTranslatedOverlapRead K c i hi (f (closedVp K)) = closedVAxisRead K true 1 (closedVp K) at hp
  change closedVTranslatedOverlapRead K c i hi (f (closedVq K)) = closedVAxisRead K true 1 (closedVq K) at hq
  rw [hp,hq]
  have hP : closedVAxisRead K true 1 (closedVp K) = Polynomial.X := closedVAxisRead_other K true 1
  have hQ : closedVAxisRead K true 1 (closedVq K) = 1 := by
    change closedVAxisRead K true 1 (MvPolynomial.X true) = _
    rw [closedVAxisRead_selected, map_one]
  rw [hP,hQ,mul_one,one_mul]

theorem closedVTranslatedOverlapRead_snd (a : ClosedVField K c i hi 3) :
    closedVTranslatedOverlapRead K c i hi (closedVAdjSnd K c i hi 2 a) = closedVActualTranslatedThree K c i hi a := by
  obtain ⟨P,rfl⟩ := closedVActualPolynomialRead_surjective K c i hi 3 a
  have h : (closedVTranslatedOverlapRead K c i hi).comp (closedVAdjPolySnd K c i hi 2) = closedVAxisRead K false 1 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change closedVTranslatedOverlapRead K c i hi (closedVAdjPolySnd K c i hi 2 (MvPolynomial.C a)) =
        closedVAxisRead K false 1 (MvPolynomial.C a)
      rw [closedVAdjPolySnd_C, ← closedVAdjPolyFst_C, closedVTranslatedOverlapRead_fst_poly,
        closedVAxisRead_C, closedVAxisRead_C]
    · intro b
      cases b
      · change closedVTranslatedOverlapRead K c i hi (closedVAdjPolySnd K c i hi 2 (closedVp K)) =
          closedVAxisRead K false 1 (MvPolynomial.X false)
        rw [closedVTranslatedOverlapRead_p3, closedVAxisRead_selected, map_one]
      · change closedVTranslatedOverlapRead K c i hi (closedVAdjPolySnd K c i hi 2 (closedVq K)) =
          closedVAxisRead K false 1 (MvPolynomial.X (!false))
        rw [closedVTranslatedOverlapRead_q3, closedVAxisRead_other]
  exact (DFunLike.congr_fun h P).trans
    (closedVActualBranchRead_poly K c i hi 3 (closedVAxisRead K false 1) (closedVTranslatedThree_kills K) P).symm

#print axioms closedVTranslatedOverlapRead_fst
#print axioms closedVTranslatedOverlapRead_p3
#print axioms closedVTranslatedOverlapRead_q3
#print axioms closedVTranslatedOverlapRead_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
