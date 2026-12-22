import D5ActualKMSpinPlusMixedAmbientUnits
import D5ActualKMSpinPlusMixedAmbientY
import D5ActualKMSpinPlusMixedConormalAlgebra

/-! The actual fifth original mixed ambient, specialized only to the
literal plus-spin wall, has the stated conormal frame residual. Its
source chart kernels still have to be shown to be Cartier. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u v
variable (K : Type u) [Field K] [CharZero K] {R : Type v} [CommRing R]
  (f : OldVDenseU K →+* R)

theorem actualKMSpinPlusMixedAmbient_conormal
    (hWall : f (actualKMSpinPlusAmbientRoot K 3) + f (actualKMSpinPlusAmbientRoot K 4) = 0) :
    let v := f (exactOldVDenseU_U K)
    let z := f (exactOldVDenseU_Z K)
    let b := f (actualKMSpinPlusAmbientRoot K 3)
    let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
    let H := f (exactOldUBaseToVDenseU K (oldUH K))
    ∃ Hinv : R, Hinv*H = 1 ∧ IsUnit (v^2-b^2) ∧
      z+b^2 = (q-1)*(v^2-b^2) ∧
      Hinv*(z+b^2) - v^2*(q-1) = (q-1)^2*(-Hinv*(v^2-b^2)) := by
  let u := f (exactOldUBaseToVDenseU K (oldUV K))
  let v := f (exactOldVDenseU_U K)
  let z := f (exactOldVDenseU_Z K)
  let b := f (actualKMSpinPlusAmbientRoot K 3)
  let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
  let H := f (exactOldUBaseToVDenseU K (oldUH K))
  have huv : u*v = 1 := by
    simpa only [map_mul, map_one] using congrArg f (actualKMSpinPlusMixedAmbient_reciprocal K)
  have hH : H = 1+u^2*z := by
    simpa only [map_add, map_one, map_mul, map_pow] using congrArg f (actualKMSpinPlusMixedAmbient_H K)
  have hY : v^2+z = q*(v^2-b^2) := actualKMSpinPlusMixedAmbient_Y K f hWall
  have hUnit : IsUnit H := IsUnit.map f (actualKMSpinPlusMixedAmbient_H_isUnit K)
  let Hinv : R := ↑(hUnit.unit⁻¹)
  have hInv : Hinv*H = 1 := by
    simpa only [hUnit.unit_spec] using hUnit.unit.inv_val
  exact ⟨Hinv, hInv, actualSpinPlus_mixed_conormal_algebra u v z b q H Hinv huv hH hY hInv⟩

#print axioms actualKMSpinPlusMixedAmbient_conormal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
