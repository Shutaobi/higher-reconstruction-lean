import D5ActualKMSpinPlusWallCartanOrigin
import D5ActualKMSpinPlusWallOriginalUSixthOpen
import D5ActualKMSpinPlusWallV2Affine

/-! Exact same fifth component coordinate readings at the old
Cartan origin, before comparing with the separate actual κ-fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinPlusWallOriginDeno_unit :
    IsUnit ((Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K)) (actualKMSpinPlusWallUSixthDenom K)) := by
  rw [actualKMSpinPlusWallOriginDeno_literal]
  exact isUnit_one

def actualKMSpinPlusWallOriginUOpenRead : ActualKMSpinPlusWallUSixthOpen K →+* Polynomial K :=
  IsLocalization.Away.lift (S := ActualKMSpinPlusWallUSixthOpen K)
    (g := Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K))
    (actualKMSpinPlusWallUSixthDenom K) (actualKMSpinPlusWallOriginDeno_unit K)

theorem actualKMSpinPlusWallOriginUOpenRead_base (a : Polynomial (ActualKMSpinPlusWallBase K)) :
    actualKMSpinPlusWallOriginUOpenRead K (algebraMap _ _ a) =
      Polynomial.map (actualKMSpinPlusWallCartanOrigin K) a :=
  IsLocalization.Away.lift_eq (S := ActualKMSpinPlusWallUSixthOpen K)
    (g := Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K))
    (actualKMSpinPlusWallUSixthDenom K) (actualKMSpinPlusWallOriginDeno_unit K) a

def actualKMSpinPlusWallOriginVPivotRead : EAt K 2 →+* Polynomial K :=
  (Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K)).comp (actualKMSpinPlusWallPivotRead K)

theorem actualKMSpinPlusWallOriginVPivotRead_p :
    actualKMSpinPlusWallOriginVPivotRead K (pAt K 2) = Polynomial.X := by
  let g := Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K)
  have hx : g Polynomial.X = Polynomial.X := Polynomial.map_X _
  have hc : g (C (actualKMSpinPlusWallRead K (MvPolynomial.X (2 : Fin 5)))) = 0 := by
    change Polynomial.map (actualKMSpinPlusWallCartanOrigin K)
      (C (actualKMSpinPlusWallRead K (MvPolynomial.X (2 : Fin 5)))) = 0
    rw [Polynomial.map_C, actualKMSpinPlusWallCartanOrigin_root, map_zero]
  change g (actualKMSpinPlusWallPivotRead K (pAt K 2)) = _
  rw [actualKMSpinPlusWallPivotRead_p, actualKMSpinPlusWallCoeff_factor, map_add, hx, hc, add_zero]

theorem actualKMSpinPlusWallOriginVPivotRead_q :
    actualKMSpinPlusWallOriginVPivotRead K (qAt K 2) = 1 := by
  change (Polynomial.mapRingHom (actualKMSpinPlusWallCartanOrigin K))
    (actualKMSpinPlusWallPivotRead K (qAt K 2)) = _
  rw [actualKMSpinPlusWallPivotRead_q, map_one]

#print axioms actualKMSpinPlusWallOriginUOpenRead_base
#print axioms actualKMSpinPlusWallOriginVPivotRead_p
#print axioms actualKMSpinPlusWallOriginVPivotRead_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
