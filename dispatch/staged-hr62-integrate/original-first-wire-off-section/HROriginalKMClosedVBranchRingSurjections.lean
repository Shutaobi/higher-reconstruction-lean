import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedFieldOrdinaryLineCompare

/-! Every specified axis branch map is a genuine affine
quotient after the verified polynomial identifications.
The ordinary affine line is compared to the exact native
marked affine chart, not a nominal replacement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K]

def closedLineToOrdinaryPolynomial : LineAffineRing K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

theorem closedOrdinaryPolynomialLineEquiv_right :
    (closedOrdinaryPolynomialToLine K).comp (closedLineToOrdinaryPolynomial K) = RingHom.id (LineAffineRing K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change closedOrdinaryPolynomialToLine K (closedLineToOrdinaryPolynomial K (MvPolynomial.C a)) = MvPolynomial.C a
    have h : closedLineToOrdinaryPolynomial K (MvPolynomial.C a) = Polynomial.C a := MvPolynomial.eval₂Hom_C _ _ _
    rw [h, closedOrdinaryPolynomialToLine_C]
  · rintro ⟨⟩
    change closedOrdinaryPolynomialToLine K (closedLineToOrdinaryPolynomial K (lineX K)) = lineX K
    have h : closedLineToOrdinaryPolynomial K (lineX K) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
    rw [h, closedOrdinaryPolynomialToLine_X]

theorem closedOrdinaryPolynomialLineEquiv_left :
    (closedLineToOrdinaryPolynomial K).comp (closedOrdinaryPolynomialToLine K) = RingHom.id (Polynomial K) := by
  apply Polynomial.ringHom_ext
  · intro a
    change closedLineToOrdinaryPolynomial K (closedOrdinaryPolynomialToLine K (Polynomial.C a)) = Polynomial.C a
    rw [closedOrdinaryPolynomialToLine_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  · change closedLineToOrdinaryPolynomial K (closedOrdinaryPolynomialToLine K Polynomial.X) = Polynomial.X
    rw [closedOrdinaryPolynomialToLine_X]
    exact MvPolynomial.eval₂Hom_X' _ _ _

def closedOrdinaryPolynomialLineEquiv : Polynomial K ≃+* LineAffineRing K :=
  RingEquiv.ofRingHom (closedOrdinaryPolynomialToLine K) (closedLineToOrdinaryPolynomial K)
    (closedOrdinaryPolynomialLineEquiv_right K) (closedOrdinaryPolynomialLineEquiv_left K)

theorem closedOrdinaryPolynomialToLine_surjective : Function.Surjective (closedOrdinaryPolynomialToLine K) :=
  (closedOrdinaryPolynomialLineEquiv K).surjective

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVActualLeftBranch_surjective (j : Fin 4) :
    Function.Surjective (closedVActualLeftBranch K c i hi j) := by
  intro z
  obtain ⟨P,hP⟩ := closedVAxisRead_surjective K false 0 z
  exact ⟨closedVActualPolynomialRead K c i hi j.castSucc P,
    (closedVActualBranchRead_poly K c i hi j.castSucc _ _ P).trans hP⟩

theorem closedVActualRightBranch_surjective (j : Fin 4) :
    Function.Surjective (closedVActualRightBranch K c i hi j) := by
  intro z
  obtain ⟨P,hP⟩ := closedVAxisRead_surjective K true 0 z
  exact ⟨closedVActualPolynomialRead K c i hi j.succ P,
    (closedVActualBranchRead_poly K c i hi j.succ _ _ P).trans hP⟩

theorem closedVActualTranslatedTwo_surjective :
    Function.Surjective (closedVActualTranslatedTwo K c i hi) := by
  intro z
  obtain ⟨P,hP⟩ := closedVAxisRead_surjective K true 1 z
  exact ⟨closedVActualPolynomialRead K c i hi 2 P,
    (closedVActualBranchRead_poly K c i hi 2 _ _ P).trans hP⟩

theorem closedVActualTranslatedThree_surjective :
    Function.Surjective (closedVActualTranslatedThree K c i hi) := by
  intro z
  obtain ⟨P,hP⟩ := closedVAxisRead_surjective K false 1 z
  exact ⟨closedVActualPolynomialRead K c i hi 3 P,
    (closedVActualBranchRead_poly K c i hi 3 _ _ P).trans hP⟩

#print axioms closedOrdinaryPolynomialLineEquiv
#print axioms closedVActualLeftBranch_surjective
#print axioms closedVActualRightBranch_surjective
#print axioms closedVActualTranslatedTwo_surjective
#print axioms closedVActualTranslatedThree_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
