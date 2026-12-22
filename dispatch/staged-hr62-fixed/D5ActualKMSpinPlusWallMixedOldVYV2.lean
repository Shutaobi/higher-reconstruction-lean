import D5ActualKMSpinPlusWallMixedOldVCartan
import Mathlib.Tactic.Ring

/-! The actual old common Y′ is V²+Z on this reciprocal line, and
its existing original dense inverse survives the ring map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal Polynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallMixedOldVRead_Y :
    actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseU_Y K) =
      actualKMSpinPlusWallVLineToMixed K
        (X^2 - C ((actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2)) := by
  let f := actualKMSpinPlusWallMixedOldVRead K
  let g := actualKMSpinPlusWallVLineToMixed K
  let a := (actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5)))^2
  have hV : f (exactOldVDenseU_U K) = g X :=
    (actualKMSpinPlusWallMixedOldVRead_cartan K (MvPolynomial.X none)).trans
      (congrArg (fun z => g z) (actualKMSpinPlusWallCoeff_X K none))
  have hZ : f (exactOldVDenseU_Z K) = g (-C a) := by
    calc
      _ = f (exactOldUBaseToVDenseU K (oldUZ K)) :=
        congrArg (fun z => f z) (exactOldUBaseToVDenseU_Z K).symm
      _ = actualKMSpinPlusWallUMixedBase K (actualKMSpinPlusWallUSixthBaseRead K (oldUZ K)) :=
        actualKMSpinPlusWallMixedOldVRead_old_base K (oldUZ K)
      _ = actualKMSpinPlusWallUMixedBase K (-C a) :=
        congrArg (fun z => actualKMSpinPlusWallUMixedBase K z) (actualKMSpinPlusWallUSixthBaseRead_Z K)
      _ = _ := (map_neg (actualKMSpinPlusWallUMixedBase K) _).trans
        ((congrArg (fun z : ActualKMSpinPlusWallUMixed K => -z)
          (actualKMSpinPlusWallVLineToMixed_C K a).symm).trans (map_neg g _).symm)
  have hsum : f (exactOldVDenseU_Z K) + f (exactOldVDenseU_U K)^2 = f (exactOldVDenseU_Y K) := by
    rw [exactOldVDenseU_Z, map_sub, map_pow, sub_add_cancel]
  calc
    _ = f (exactOldVDenseU_Z K) + f (exactOldVDenseU_U K)^2 := hsum.symm
    _ = g X ^ 2 - g (C a) := by rw [hZ, hV, map_neg]; ring
    _ = _ := ((map_sub g (X^2) (C a)).trans
      (congrArg (fun z : ActualKMSpinPlusWallUMixed K => z - g (C a)) (map_pow g X 2))).symm

def actualKMSpinPlusWallMixedOldVYInv : ActualKMSpinPlusWallUMixed K :=
  actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseURead K (gInvY K))

theorem actualKMSpinPlusWallMixedOldVRead_Y_mul_inv :
    actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseU_Y K) * actualKMSpinPlusWallMixedOldVYInv K = 1 := by
  let f := (actualKMSpinPlusWallMixedOldVRead K).comp (exactOldVDenseURead K)
  exact (map_mul f _ _).symm.trans
    ((congrArg (fun a : OldVDense K => f a) (universal_w4_old_dense_y_unit K)).trans (map_one f))

#print axioms actualKMSpinPlusWallMixedOldVRead_Y
#print axioms actualKMSpinPlusWallMixedOldVRead_Y_mul_inv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
