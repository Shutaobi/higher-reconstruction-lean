import HROriginalKMClosedVActualReducedOuterSections
import HROriginalKMClosedVActualReducedOriginNodeSections
import HROriginalKMClosedVActualReducedNodalSections
import HROriginalKMClosedVLaurentReciprocalLine

/-! Lift matching normalization sections through the actual
reduced chart and then through its original polynomial read.
The Laurent parameter here is the fifth component's V, hence
the actual reciprocal of the V-chart parameter v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVActualReducedRead_surjective (r : Fin 5) :
    Function.Surjective (closedVActualReducedRead K c i hi r) :=
  Ideal.Quotient.mk_surjective.comp (closedVActualPolynomialRead_surjective K c i hi r)

include c i hi

theorem closedVOuterNormalizationPolynomialLift (r : Fin 5) (hr : r=0 ∨ r=4)
    (A : Polynomial K) (T : ClosedVReferenceTorus K) :
    ∃ P : ClosedVPivotPoly K, closedVAxisRead K (closedVOuterKilledAxis r) 0 P = A ∧
      closedVReferenceInvert K (closedVToTorusPoly K r P) = T := by
  obtain ⟨B,hB⟩ := closedVReferenceInvert_surjective K T
  obtain ⟨E,hE⟩ := closedVActualReducedOuterSections K r c i hi hr
  obtain ⟨P,hP⟩ := closedVActualReducedRead_surjective K c i hi r (E.symm (A,B))
  have h := hE P
  rw [hP, E.apply_symm_apply] at h
  exact ⟨P,(congrArg Prod.fst h).symm, (congrArg (closedVReferenceInvert K) (congrArg Prod.snd h).symm).trans hB⟩

theorem closedVOriginNormalizationPolynomialLift (A B : Polynomial K) (T : ClosedVReferenceTorus K)
    (hval : Polynomial.constantCoeff A = Polynomial.constantCoeff B) :
    ∃ P : ClosedVPivotPoly K, closedVAxisRead K true 0 P = A ∧ closedVAxisRead K false 0 P = B ∧
      closedVReferenceInvert K (closedVToTorusPoly K 1 P) = T := by
  obtain ⟨D,hD⟩ := closedVReferenceInvert_surjective K T
  obtain ⟨f,_,hf,hr⟩ := closedVActualReducedOriginNodeSections K c i hi
  have h : closedVOriginNodeDifference K ((A,B),D) = 0 := sub_eq_zero.mpr hval
  obtain ⟨x,hx⟩ := (hr ((A,B),D)).mpr h
  obtain ⟨P,hP⟩ := closedVActualReducedRead_surjective K c i hi 1 x
  have hread := hf P
  rw [hP,hx] at hread
  have h₀ : (A,B) = (closedVAxisRead K true 0 P,closedVAxisRead K false 0 P) := congrArg Prod.fst hread
  have h₁ : D = closedVToTorusPoly K 1 P := congrArg Prod.snd hread
  exact ⟨P,(congrArg Prod.fst h₀).symm,(congrArg Prod.snd h₀).symm,
    (congrArg (closedVReferenceInvert K) h₁.symm).trans hD⟩

theorem closedVNodalNormalizationPolynomialLift (j : Bool) (A B C : Polynomial K)
    (h₀ : closedVPointValue K 0 A = closedVPointValue K 0 B)
    (h₁ : closedVPointValue K 1 A = closedVPointValue K 0 C) :
    ∃ P : ClosedVPivotPoly K, closedVAxisRead K (!j) 0 P = A ∧
      closedVAxisRead K j 0 P = B ∧ closedVAxisRead K j 1 P = C := by
  have h : closedVParallelNodeDifference K (A,(B,C)) = 0 :=
    Prod.ext (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₁)
  obtain ⟨x,hx⟩ := (closedVActualReducedNodalSections_range K c i hi j (A,(B,C))).mpr h
  obtain ⟨P,hP⟩ := closedVActualReducedRead_surjective K c i hi (closedVParallelNodeIndex j) x
  have hr := closedVActualReducedNodalSections_read K c i hi j P
  rw [hP,hx] at hr
  have hd : (B,C) = (closedVAxisRead K j 0 P,closedVAxisRead K j 1 P) := congrArg Prod.snd hr
  exact ⟨P,(congrArg Prod.fst hr).symm,(congrArg Prod.fst hd).symm,(congrArg Prod.snd hd).symm⟩

#print axioms closedVOuterNormalizationPolynomialLift
#print axioms closedVOriginNormalizationPolynomialLift
#print axioms closedVNodalNormalizationPolynomialLift
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
