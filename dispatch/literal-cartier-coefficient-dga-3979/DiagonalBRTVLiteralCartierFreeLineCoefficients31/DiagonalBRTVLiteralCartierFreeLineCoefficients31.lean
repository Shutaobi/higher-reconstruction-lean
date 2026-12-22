import HigherReconstruction.DiagonalBRTVLiteralFreeLineCoker31
import HigherReconstruction.DiagonalBRTVLiteralTwoTermPsiComponents31

/-! Both coefficients of the already existing literal free-line K
module. Its degree -1 differential is multiplication by the very
same F, and its homogeneous h is literal left multiplication by ε. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open scoped BigOperators
universe u
variable {S : Type u} [CommRing S]

def cartierFreeEvenCoord31 : freeLineShape31.part S 0 ≃ₗ[S] S where
  toFun x := x.val false
  invFun := freeLineEvenVector31
  left_inv x := by
    apply Subtype.ext
    funext i
    change Bool at i
    cases i with
    | false => rfl
    | true =>
      have h : (2:ℤ)*((0+freeLineShape31.w true)/2) ≠ 0+freeLineShape31.w true := by decide
      exact (x.property true h).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cartierFreeOddCoord31 : freeLineShape31.part S (-1) ≃ₗ[S] S where
  toFun x := x.val true
  invFun := freeLineOddVector31
  left_inv x := by
    apply Subtype.ext
    funext i
    change Bool at i
    cases i with
    | false =>
      have h : (2:ℤ)*((-1+freeLineShape31.w false)/2) ≠ -1+freeLineShape31.w false := by decide
      exact (x.property false h).symm
    | true => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cartierFreeLine_d₀_coord31 (F : S) (x : (freeLineFactor31 F).size.part S 0) :
    ((freeLineFactor31 F).d₀ x).val true = x.val false := by
  change (∑ j : Bool, freeLineMatrix31 F true j * x.val j) = x.val false
  simp [freeLineMatrix31]

#print axioms cartierFreeEvenCoord31
#print axioms cartierFreeOddCoord31
#print axioms cartierFreeLine_d₀_coord31
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] (F : P k I)
local notation "Q" => Z2.freeLineLabel31 F

def actualCartierNativeEvenCoeff31 : (literalKoszulComplex31 Q).cochain.X 0 ≃ₗ[P k I] P k I :=
  (literalKoszulZero31 Q).trans Z2.cartierFreeEvenCoord31

def actualCartierNativeOddCoeff31 : (literalKoszulComplex31 Q).cochain.X (-1) ≃ₗ[P k I] P k I :=
  (literalKoszulMinusOne31 Q).trans Z2.cartierFreeOddCoord31

theorem actualCartierNativeD_coeff31 (x : (literalKoszulComplex31 Q).cochain.X (-1)) :
    actualCartierNativeEvenCoeff31 F (twoTermPsiDComponent31 Q x) =
      F * actualCartierNativeOddCoeff31 F x := by
  change (literalKoszulZero31 Q (twoTermPsiDComponent31 Q x)).val false =
    F * (literalKoszulMinusOne31 Q x).val true
  rw [twoTermPsiDComponent31_read]
  exact Z2.freeLine_d₁_coord31 F (literalKoszulMinusOne31 Q x)

theorem actualCartierNativeH_coeff31 (x : (literalKoszulComplex31 Q).cochain.X 0) :
    actualCartierNativeOddCoeff31 F (twoTermPsiHComponent31 Q x) =
      actualCartierNativeEvenCoeff31 F x := by
  change (literalKoszulMinusOne31 Q (twoTermPsiHComponent31 Q x)).val true =
    (literalKoszulZero31 Q x).val false
  rw [twoTermPsiHComponent31_read]
  exact Z2.cartierFreeLine_d₀_coord31 F (literalKoszulZero31 Q x)

#print axioms actualCartierNativeEvenCoeff31
#print axioms actualCartierNativeOddCoeff31
#print axioms actualCartierNativeD_coeff31
#print axioms actualCartierNativeH_coeff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
