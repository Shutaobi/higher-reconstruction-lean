import D5ActualKMSpinPlusWallMixedLineRead
import D5ActualOrdinaryPolynomialToNativeRelativeLine

/-! Factor the actual V-line mixed polynomial arrow through the ordinary standard Laurent overlap. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open Polynomial
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallMixedFromOrdinaryLaurent :
    NativeOrdinaryLineLaurent (ActualKMSpinPlusWallBase K) →+* ActualKMSpinPlusWallUMixed K :=
  IsLocalization.Away.lift (g := actualKMSpinPlusWallUMixedBase K) X (actualKMSpinPlusWallUMixed_u_isUnit K)

theorem actualKMSpinPlusWallMixedFromOrdinaryLaurent_read (a : Polynomial (ActualKMSpinPlusWallBase K)) :
    actualKMSpinPlusWallMixedFromOrdinaryLaurent K
      (algebraMap _ (NativeOrdinaryLineLaurent (ActualKMSpinPlusWallBase K)) a) =
      actualKMSpinPlusWallUMixedBase K a :=
  IsLocalization.Away.lift_eq (S := NativeOrdinaryLineLaurent (ActualKMSpinPlusWallBase K))
    (g := actualKMSpinPlusWallUMixedBase K) X (actualKMSpinPlusWallUMixed_u_isUnit K) a

theorem actualKMSpinPlusWallMixedFromOrdinaryLaurent_inv :
    actualKMSpinPlusWallMixedFromOrdinaryLaurent K
      (IsLocalization.Away.invSelf (S := NativeOrdinaryLineLaurent (ActualKMSpinPlusWallBase K))
        (X : Polynomial (ActualKMSpinPlusWallBase K))) =
      actualKMSpinPlusWallUMixedInvU K := by
  let B := ActualKMSpinPlusWallBase K
  let f := actualKMSpinPlusWallMixedFromOrdinaryLaurent K
  let u := actualKMSpinPlusWallUMixedBase K (X : Polynomial B)
  let v := f (IsLocalization.Away.invSelf (S := NativeOrdinaryLineLaurent B) (X : Polynomial B))
  let w := actualKMSpinPlusWallUMixedInvU K
  have h0 : f (algebraMap (Polynomial B) (NativeOrdinaryLineLaurent B) X) = u :=
    actualKMSpinPlusWallMixedFromOrdinaryLaurent_read K X
  have h1 : u*v = 1 := by
    change u * f (IsLocalization.Away.invSelf (S := NativeOrdinaryLineLaurent B) (X : Polynomial B)) = 1
    rw [← h0, ← map_mul, IsLocalization.Away.mul_invSelf (S := NativeOrdinaryLineLaurent B) (X : Polynomial B), map_one]
  have h2 : w*u = 1 := (mul_comm _ _).trans (actualKMSpinPlusWallUMixed_u_mul_inv K)
  calc
    _ = (w*u)*v := by rw [h2, one_mul]
    _ = w*(u*v) := mul_assoc _ _ _
    _ = _ := by rw [h1, mul_one]

theorem actualKMSpinPlusWallVLineToMixed_factors :
    (actualKMSpinPlusWallMixedFromOrdinaryLaurent K).comp
      (nativeOrdinaryLineInverseRead (ActualKMSpinPlusWallBase K)) =
      actualKMSpinPlusWallVLineToMixed K := by
  apply Polynomial.ringHom_ext
  · intro a
    change actualKMSpinPlusWallMixedFromOrdinaryLaurent K (nativeOrdinaryLineInverseRead _ (C a)) =
      actualKMSpinPlusWallVLineToMixed K (C a)
    rw [show nativeOrdinaryLineInverseRead _ (C a) = algebraMap _ _ (C a) from Polynomial.eval₂_C _ _,
      actualKMSpinPlusWallMixedFromOrdinaryLaurent_read, actualKMSpinPlusWallVLineToMixed_C]
  · change actualKMSpinPlusWallMixedFromOrdinaryLaurent K (nativeOrdinaryLineInverseRead _ X) =
      actualKMSpinPlusWallVLineToMixed K X
    exact (congrArg (fun z => actualKMSpinPlusWallMixedFromOrdinaryLaurent K z)
      (Polynomial.eval₂_X _ _)).trans ((actualKMSpinPlusWallMixedFromOrdinaryLaurent_inv K).trans
        (actualKMSpinPlusWallVLineToMixed_X K).symm)

#print axioms actualKMSpinPlusWallMixedFromOrdinaryLaurent_read
#print axioms actualKMSpinPlusWallMixedFromOrdinaryLaurent_inv
#print axioms actualKMSpinPlusWallVLineToMixed_factors
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
