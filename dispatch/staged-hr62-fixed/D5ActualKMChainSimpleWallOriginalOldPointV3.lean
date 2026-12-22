import D5ActualKMChainSimpleWallAffineLines
import D5ActualKMChainSimpleWallResidualProducts
import D5GeoKMUniversalResidualOldMap

/-! The two actual affine line maps over each simple wall really
land above the indicated old V-chart point: their original X′ and Y′
both vanish, and the original ratio variable is −b_j. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def actualKMChainSimpleWallOldRead (j : Fin 4) (right : Bool) :
    OldVChart K →+* Polynomial (ActualKMChainSimpleWallBase K j) :=
  (actualKMChainSimpleWallPivotRead K j right).comp (oldToResidual K (actualKMChainSimpleWallPivotIndex j right))

theorem actualKMChainSimpleWallOldRead_coeff (j : Fin 4) (right : Bool) (a : W4Universal.Cartan K) :
    actualKMChainSimpleWallOldRead K j right (oldVCoeff K a) = actualKMChainSimpleWallCoeff K j a := by
  rw [actualKMChainSimpleWallOldRead, RingHom.comp_apply, oldToResidual_C, actualKMChainSimpleWallPivotRead_coeff]

theorem actualKMChainSimpleWallOldRead_X (j : Fin 4) (right : Bool) :
    actualKMChainSimpleWallOldRead K j right (oldVX K) = 0 := by
  simp only [actualKMChainSimpleWallOldRead, RingHom.comp_apply, oldToResidual_X, oldXAt, map_neg, map_mul,
    actualKMChainSimpleWallPivotRead_coeff, actualKMChainSimpleWallPivotRead_p]
  cases right
  · simp [actualKMChainSimpleWallPivotVariable]
  · have h : actualKMChainSimpleWallCoeff K j (prefixAt K (actualKMChainSimpleWallPivotIndex j true)) = 0 :=
      actualKMChainSimpleWallCoeff_prefix_right K j
    rw [h, mul_zero, zero_mul, neg_zero]

theorem actualKMChainSimpleWallOldRead_Y (j : Fin 4) (right : Bool) :
    actualKMChainSimpleWallOldRead K j right (oldVY K) = 0 := by
  simp only [actualKMChainSimpleWallOldRead, RingHom.comp_apply, oldToResidual_Y, oldYAt, map_mul,
    actualKMChainSimpleWallPivotRead_coeff, actualKMChainSimpleWallPivotRead_q]
  cases right
  · rw [show actualKMChainSimpleWallPivotIndex j false = j.castSucc from rfl,
      actualKMChainSimpleWallCoeff_suffix_left, mul_zero]
  · simp [actualKMChainSimpleWallPivotVariable]

#print axioms actualKMChainSimpleWallOldRead_coeff
#print axioms actualKMChainSimpleWallOldRead_X
#print axioms actualKMChainSimpleWallOldRead_Y
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
