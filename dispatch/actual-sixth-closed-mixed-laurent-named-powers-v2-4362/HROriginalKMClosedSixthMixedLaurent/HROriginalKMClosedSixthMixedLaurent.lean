import HROriginalKMOriginalFieldFibrePairs
import HROriginalKMClosedSixthPolynomial
import HROriginalKMClosedVTorusCoordinates

/-! The actual sixth–pivot closed pair is the principal Laurent
chart in the sixth variable.  Its original sixth projection, not
a ring-map inferred from points, becomes the polynomial inclusion. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
open W4Universal GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixChartActualPrincipalRings
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMClosedWireOrigin HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev ClosedSixthField := originalSixFieldWhole K c i hi (residue c) none
abbrev ClosedSixthMixedField (r : Fin 5) :=
  originalSixFieldPair K c i hi (residue c) none (some r)

def closedSixthFieldPolynomialEquiv : ClosedSixthField K c i hi ≃+* Polynomial K := by
  let j := closedSixthActualPolynomialIso K c i hi
  refine RingEquiv.ofRingHom j.hom.hom j.inv.hom ?_ ?_
  · apply RingHom.ext
    intro x
    exact congrArg
      (fun f : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of (Polynomial K) => f.hom x)
      j.inv_hom_id
  · apply RingHom.ext
    intro x
    exact congrArg
      (fun f : CommRingCat.of (ClosedSixthField K c i hi) ⟶
        CommRingCat.of (ClosedSixthField K c i hi) => f.hom x)
      j.hom_inv_id

private theorem closedSixthFieldPolynomialEquiv_apply (x : ClosedSixthField K c i hi) :
    closedSixthFieldPolynomialEquiv K c i hi x = (closedSixthActualPolynomialIso K c i hi).hom.hom x :=
  rfl

theorem closedSixthMixedFieldDen_read (r : Fin 5) :
    closedSixthFieldPolynomialEquiv K c i hi
      (originalSixFieldPairFstDen K c i hi (residue c) none (some r)) = Polynomial.X := by
  rw [closedSixthFieldPolynomialEquiv_apply]
  exact closedSixthActualPolynomialIso_ratio K c i hi

private theorem closedSixthMixedPowersEq (r : Fin 5) :
    (Submonoid.powers (originalSixFieldPairFstDen K c i hi (residue c) none (some r))).map
        (closedSixthFieldPolynomialEquiv K c i hi).toMonoidHom =
      Submonoid.powers (Polynomial.X : Polynomial K) :=
  (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers (closedSixthMixedFieldDen_read K c i hi r))

private def closedSixthMixedLocEquiv (r : Fin 5) :
    Localization.Away (originalSixFieldPairFstDen K c i hi (residue c) none (some r)) ≃+*
      ClosedVReferenceTorus K :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (originalSixFieldPairFstDen K c i hi (residue c) none (some r)))
    (T := Submonoid.powers (Polynomial.X : Polynomial K))
    (Localization.Away (originalSixFieldPairFstDen K c i hi (residue c) none (some r)))
    (ClosedVReferenceTorus K) (closedSixthFieldPolynomialEquiv K c i hi)
    (closedSixthMixedPowersEq K c i hi r)

private theorem closedSixthMixedLocEquiv_read (r : Fin 5) (x : ClosedSixthField K c i hi) :
    closedSixthMixedLocEquiv K c i hi r (algebraMap _ _ x) =
      closedVReferenceRead K (closedSixthFieldPolynomialEquiv K c i hi x) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (M := Submonoid.powers (originalSixFieldPairFstDen K c i hi (residue c) none (some r)))
    (T := Submonoid.powers (Polynomial.X : Polynomial K))
    (S := Localization.Away (originalSixFieldPairFstDen K c i hi (residue c) none (some r)))
    (Q := ClosedVReferenceTorus K) (j := closedSixthFieldPolynomialEquiv K c i hi) (closedSixthMixedPowersEq K c i hi r) x

def closedSixthMixedFieldEquiv (r : Fin 5) : ClosedSixthMixedField K c i hi r ≃+* ClosedVReferenceTorus K :=
  (originalSixFieldPairFstEquiv K c i hi (residue c) none (some r)).symm.trans
    (closedSixthMixedLocEquiv K c i hi r)

theorem closedSixthMixedFieldEquiv_fst (r : Fin 5) (x : ClosedSixthField K c i hi) :
    closedSixthMixedFieldEquiv K c i hi r (originalSixFieldPairFst K c i hi (residue c) none (some r) x) =
      closedVReferenceRead K (closedSixthFieldPolynomialEquiv K c i hi x) := by
  rw [← originalSixFieldPairFstEquiv_read K c i hi (residue c) none (some r) x]
  change closedSixthMixedLocEquiv K c i hi r
    ((originalSixFieldPairFstEquiv K c i hi (residue c) none (some r)).symm
      (originalSixFieldPairFstEquiv K c i hi (residue c) none (some r) (algebraMap _ _ x))) = _
  rw [RingEquiv.symm_apply_apply]
  exact closedSixthMixedLocEquiv_read K c i hi r x

#print axioms closedSixthMixedFieldDen_read
#print axioms closedSixthMixedFieldEquiv
#print axioms closedSixthMixedFieldEquiv_fst
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedSixthMixedLaurent
