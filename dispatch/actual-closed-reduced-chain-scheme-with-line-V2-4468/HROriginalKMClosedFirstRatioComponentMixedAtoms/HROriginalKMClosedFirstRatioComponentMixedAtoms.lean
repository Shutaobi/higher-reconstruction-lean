import HROriginalKMClosedSixthMixedReciprocal
import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedNilLaurentPolynomialCech

/-! The fifth component uses the actual sixth/Pu chart and the
q₂=1 branch of the third V chart. Its two affine coordinates
read V and v=V⁻¹ in the very same original mixed pair. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open W4Universal GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalFieldFibrePairs HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
open HROriginalChartFieldFibre HROriginalKMClosedWireOrigin HROriginalSecondChartOriginalSurface
open HROriginalKMClosedAdjacentVPair HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVMixedAtomsChartRing : CommRing (ClosedVField K c i hi 2) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K 2) i hi (residue c)
local instance closedVMixedAtomsPairRing : CommRing (ClosedSixthMixedField K c i hi 2) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K none (some 2)) i hi (residue c)

theorem closedSixthFieldPolynomialEquiv_scalar (a : K) :
    closedSixthFieldPolynomialEquiv K c i hi
      (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi (residue c) a) = Polynomial.C a := by
  let q := originalSixthSurfaceScalar K
  let E := closedSixthActualPolynomialIso K c i hi
  let H := originalChartFieldFibre_isPushout_overWire c q i hi (residue c)
  let P := closedSixthPolynomial_isPushout K c i hi
  have h := H.inr_isoIsPushout_hom _ _ P
  change CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi (residue c)) ≫ E.hom =
      CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) at h
  exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of (Polynomial K) => f.hom a) h

theorem closedSixthMixedFieldEquiv_snd_ratio (r : Fin 5) :
    closedSixthMixedFieldEquiv K c i hi r
      (originalSixFieldPairSnd K c i hi (residue c) none (some r) (originalClosedVFibre_v K c i hi r)) =
    closedVReferenceInv K := by
  let E := closedSixthMixedFieldEquiv K c i hi r
  let d := originalSixFieldPairFstDen K c i hi (residue c) none (some r)
  let U := originalSixFieldPairSnd K c i hi (residue c) none (some r) (originalClosedVFibre_v K c i hi r)
  have h := congrArg E (closedSixthMixed_marks_mul K c i hi r)
  rw [E.map_mul, E.map_one] at h
  have hV : E (originalSixFieldPairFst K c i hi (residue c) none (some r) d) = closedVReferenceCoord K :=
    (closedSixthMixedFieldEquiv_fst K c i hi r d).trans
      (congrArg (closedVReferenceRead K) (closedSixthMixedFieldDen_read K c i hi r))
  rw [hV] at h
  exact (IsLocalization.Away.algebraMap_isUnit (S := ClosedVReferenceTorus K) Polynomial.X).mul_left_cancel
    (h.trans (closedVReference_mul_inv K).symm)

def closedFirstRatioMixedRead : ClosedVPivotPoly K →+* ClosedVReferenceTorus K :=
  (closedSixthMixedFieldEquiv K c i hi 2).toRingHom.comp
    ((originalSixFieldPairSnd K c i hi (residue c) none (some 2)).comp (closedVActualPolynomialRead K c i hi 2))

private theorem closedFirstRatioMixedRead_v :
    closedFirstRatioMixedRead K c i hi (closedVv K) = closedVReferenceInv K := by
  have h : closedVActualPolynomialRead K c i hi 2 (closedVv K) = originalClosedVFibre_v K c i hi 2 :=
    (closedVActualFibreEquiv K c i hi 2).injective
      ((closedVActualPolynomialRead_equiv K c i hi 2 (closedVv K)).trans (originalClosedVFibre_v_read K c i hi 2).symm)
  change closedSixthMixedFieldEquiv K c i hi 2
    (originalSixFieldPairSnd K c i hi (residue c) none (some 2) (closedVActualPolynomialRead K c i hi 2 (closedVv K))) = _
  rw [h, closedSixthMixedFieldEquiv_snd_ratio]

private theorem mixedAtoms_eq_zero_from_equiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (z : A) (hz : e z = 0) : z = 0 :=
  e.injective (hz.trans e.map_zero.symm)

private theorem closedFirstRatioMixedRead_equation :
    closedFirstRatioMixedRead K c i hi (closedVv K ^ 2 * (closedVq K-1)) = 0 := by
  let w := closedVActualPolynomialRead K c i hi 2
  let E := closedVActualFibreEquiv K c i hi 2
  let P := closedVv K ^ 2 * (closedVq K-1)
  have hP : P = closedVPrincipalEquation 2 (closedVp K) (closedVq K) := by
    change (closedVp K * closedVq K)^2 * (closedVq K-1) = closedVp K^2*closedVq K^2*(closedVq K-1)
    ring
  have hu : E (w P) = 0 := by
    change closedVActualFibreEquiv K c i hi 2 (closedVActualPolynomialRead K c i hi 2 P) = 0
    rw [closedVActualPolynomialRead_equiv, hP]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h : w P = 0 := mixedAtoms_eq_zero_from_equiv E _ hu
  let f := (closedSixthMixedFieldEquiv K c i hi 2).toRingHom.comp
    (originalSixFieldPairSnd K c i hi (residue c) none (some 2))
  change f (w P) = 0
  rw [h, map_zero]

theorem closedFirstRatioMixedRead_q :
    closedFirstRatioMixedRead K c i hi (closedVq K) = 1 := by
  let F := closedFirstRatioMixedRead K c i hi
  have h := closedFirstRatioMixedRead_equation K c i hi
  rw [F.map_mul, F.map_pow, F.map_sub, F.map_one, closedFirstRatioMixedRead_v] at h
  have hv : IsUnit (closedVReferenceInv K) :=
    isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (closedVReference_mul_inv K))
  exact sub_eq_zero.mp ((hv.pow 2).mul_right_inj.mp (h.trans (mul_zero _).symm))

theorem closedFirstRatioMixedRead_p :
    closedFirstRatioMixedRead K c i hi (closedVp K) = closedVReferenceInv K := by
  have h := closedFirstRatioMixedRead_v K c i hi
  rw [closedVv, map_mul, closedFirstRatioMixedRead_q, mul_one] at h
  exact h

theorem closedFirstRatioMixedRead_C (a : K) :
    closedFirstRatioMixedRead K c i hi (MvPolynomial.C a) = closedVReferenceRead K (Polynomial.C a) := by
  let q := originalSixSurfacePair K none (some (2 : Fin 5))
  let t := originalChartFieldFibre_scalar c q i hi (residue c)
  let T := closedSixthMixedFieldEquiv K c i hi 2
  have hS : originalSixFieldPairSnd K c i hi (residue c) none (some 2)
      (originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K 2) i hi (residue c) a) = t a :=
    originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K (some 2)) q
      (originalSixPairSndRing K none (some 2)).hom (originalSixSurfacePair_snd K none (some 2)) i hi (residue c) a
  have hF : originalSixFieldPairFst K c i hi (residue c) none (some 2)
      (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi (residue c) a) = t a :=
    originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K none) q
      (originalSixPairFstRing K none (some 2)).hom rfl i hi (residue c) a
  change T (originalSixFieldPairSnd K c i hi (residue c) none (some 2)
    (closedVActualPolynomialRead K c i hi 2 (MvPolynomial.C a))) = _
  rw [closedVActualPolynomialRead_C, hS, ← hF]
  change closedSixthMixedFieldEquiv K c i hi 2 (originalSixFieldPairFst K c i hi (residue c) none (some 2)
      (originalChartFieldFibre_scalar c (originalSixthSurfaceScalar K) i hi (residue c) a)) = _
  rw [closedSixthMixedFieldEquiv_fst, closedSixthFieldPolynomialEquiv_scalar]

#print axioms closedSixthFieldPolynomialEquiv_scalar
#print axioms closedSixthMixedFieldEquiv_snd_ratio
#print axioms closedFirstRatioMixedRead_q
#print axioms closedFirstRatioMixedRead_p
#print axioms closedFirstRatioMixedRead_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
