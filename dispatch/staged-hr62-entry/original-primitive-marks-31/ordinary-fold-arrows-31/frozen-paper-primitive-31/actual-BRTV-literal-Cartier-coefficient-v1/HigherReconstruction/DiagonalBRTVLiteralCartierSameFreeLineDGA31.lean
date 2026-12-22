import HigherReconstruction.DiagonalBRTVLiteralCartierAugReadback31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermPsi31

/-! Identify the genuine two coefficients of the old strict free line
with K(P,F), and transport its printed square-zero multiplication to
that very carrier. The already existing augmentation is multiplicative
for this product and the real two components read back d and ε. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] (F : P k I)
local notation "Q" => Z2.freeLineLabel31 F

def actualCartierFreeLineCoeffCoords31 :
    twoTermPsiCarrier31 Q ≃ₗ[P k I] actualCartierCoeff31 k I where
  toFun x := ⟨actualCartierNativeEvenCoeff31 F x.1,actualCartierNativeOddCoeff31 F x.2⟩
  invFun y := ((actualCartierNativeEvenCoeff31 F).symm y.fst,
      (actualCartierNativeOddCoeff31 F).symm y.snd)
  left_inv x := Prod.ext ((actualCartierNativeEvenCoeff31 F).symm_apply_apply x.1)
    ((actualCartierNativeOddCoeff31 F).symm_apply_apply x.2)
  right_inv y := TrivSqZeroExt.ext ((actualCartierNativeEvenCoeff31 F).apply_symm_apply y.fst)
    ((actualCartierNativeOddCoeff31 F).apply_symm_apply y.snd)
  map_add' x y := TrivSqZeroExt.ext ((actualCartierNativeEvenCoeff31 F).map_add x.1 y.1)
    ((actualCartierNativeOddCoeff31 F).map_add x.2 y.2)
  map_smul' a x := TrivSqZeroExt.ext ((actualCartierNativeEvenCoeff31 F).map_smul a x.1)
    ((actualCartierNativeOddCoeff31 F).map_smul a x.2)

theorem actualCartierFreeLineCoeff_d31 (x : twoTermPsiCarrier31 Q) :
    actualCartierFreeLineCoeffCoords31 F (twoTermPsiD31 Q x) =
      actualCartierCoeffD31 F (actualCartierFreeLineCoeffCoords31 F x) := by
  apply TrivSqZeroExt.ext
  · exact actualCartierNativeD_coeff31 F x.2
  · change actualCartierNativeOddCoeff31 F (0 : (literalKoszulComplex31 Q).cochain.X (-1)) = 0
    exact map_zero _

theorem actualCartierFreeLineCoeff_h31 (x : twoTermPsiCarrier31 Q) :
    actualCartierFreeLineCoeffCoords31 F (twoTermPsiH31 Q x) =
      actualCartierCoeffEpsilon31 * actualCartierFreeLineCoeffCoords31 F x := by
  apply TrivSqZeroExt.ext
  · change actualCartierNativeEvenCoeff31 F (0 : (literalKoszulComplex31 Q).cochain.X 0) =
      0 * actualCartierNativeEvenCoeff31 F x.1
    rw [map_zero,zero_mul]
  · change actualCartierNativeOddCoeff31 F (twoTermPsiHComponent31 Q x.1) =
      0 * actualCartierNativeOddCoeff31 F x.2 + 1 * actualCartierNativeEvenCoeff31 F x.1
    rw [zero_mul,zero_add,one_mul]
    exact actualCartierNativeH_coeff31 F x.1

def actualCartierFreeLineCoeffMul31 (x y : twoTermPsiCarrier31 Q) : twoTermPsiCarrier31 Q :=
  (actualCartierFreeLineCoeffCoords31 F).symm
    (actualCartierFreeLineCoeffCoords31 F x * actualCartierFreeLineCoeffCoords31 F y)

theorem actualCartierFreeLineCoeffMul_read31 (x y : twoTermPsiCarrier31 Q) :
    actualCartierFreeLineCoeffCoords31 F (actualCartierFreeLineCoeffMul31 F x y) =
      actualCartierFreeLineCoeffCoords31 F x * actualCartierFreeLineCoeffCoords31 F y :=
  (actualCartierFreeLineCoeffCoords31 F).apply_symm_apply _

namespace Fibre
variable {R : Type u} [CommRing R] [Algebra k R] (s : Fibre k R F)

def actualCartierAugFreeLineTotal31 (x : twoTermPsiCarrier31 Q) : R :=
  s.freeLineEntryMap31 ((literalKoszulAugChain31 s Q).app 0 x.1)

theorem actualCartierAugFreeLineTotal_read31 (x : twoTermPsiCarrier31 Q) :
    actualCartierAugFreeLineTotal31 F s x = actualCartierCoeffAug31 s (actualCartierFreeLineCoeffCoords31 F x) :=
  actualCartierFreeLineAug_even31 s x.1

theorem actualCartierAugFreeLineTotal_mul31 (x y : twoTermPsiCarrier31 Q) :
    actualCartierAugFreeLineTotal31 F s (actualCartierFreeLineCoeffMul31 F x y) =
      actualCartierAugFreeLineTotal31 F s x * actualCartierAugFreeLineTotal31 F s y := by
  rw [actualCartierAugFreeLineTotal_read31,actualCartierFreeLineCoeffMul_read31,map_mul,
    ← actualCartierAugFreeLineTotal_read31,← actualCartierAugFreeLineTotal_read31]
end Fibre

#print axioms actualCartierFreeLineCoeffCoords31
#print axioms actualCartierFreeLineCoeff_d31
#print axioms actualCartierFreeLineCoeff_h31
#print axioms actualCartierFreeLineCoeffMul_read31
#print axioms Fibre.actualCartierAugFreeLineTotal_mul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
