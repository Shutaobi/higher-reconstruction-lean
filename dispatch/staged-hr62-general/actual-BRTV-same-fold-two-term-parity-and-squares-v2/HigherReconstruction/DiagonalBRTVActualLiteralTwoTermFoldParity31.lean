import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldTotal31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31

/-! Identify the *actual* two parity images used in framed Cohs Fold
with the original literal matrix blocks, using the degree 0 and -1 slot
inclusions and the genuine modulo 2 projectors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4300

theorem literalFoldTwoTermProject_even31 (Q : Z2.Label F)
    (z : foldTotalCarrier31 (literalKoszulObj31 Q)) :
    foldParityProject31 (literalKoszulObj31 Q) 0 z =
      foldTotalIn31 (literalKoszulObj31 Q) 0 (literalFoldTwoTermOutOfTotal31 Q z).1 := by
  let A := literalKoszulObj31 Q
  let y := literalFoldTwoTermOutOfTotal31 Q z
  have e : z = foldTotalIn31 A 0 y.1 + foldTotalIn31 A (-1) y.2 :=
    (literalFoldTwoTermOutOfTotal_left31 Q z).symm.trans (literalFoldTwoTermIntoTotal_read31 Q y)
  change foldParityProject31 A 0 z = foldTotalIn31 A 0 y.1
  calc
    _ = foldParityProject31 A 0 (foldTotalIn31 A 0 y.1 + foldTotalIn31 A (-1) y.2) :=
      congrArg (foldParityProject31 A 0) e
    _ = _ := by rw [map_add,foldParityProject_on31,foldParityProject_on31,
      if_pos rfl,if_neg (show (-1:ℤ)%2 ≠ (0:ℤ)%2 by decide),add_zero]

theorem literalFoldTwoTermProject_odd31 (Q : Z2.Label F)
    (z : foldTotalCarrier31 (literalKoszulObj31 Q)) :
    foldParityProject31 (literalKoszulObj31 Q) 1 z =
      foldTotalIn31 (literalKoszulObj31 Q) (-1) (literalFoldTwoTermOutOfTotal31 Q z).2 := by
  let A := literalKoszulObj31 Q
  let y := literalFoldTwoTermOutOfTotal31 Q z
  have e : z = foldTotalIn31 A 0 y.1 + foldTotalIn31 A (-1) y.2 :=
    (literalFoldTwoTermOutOfTotal_left31 Q z).symm.trans (literalFoldTwoTermIntoTotal_read31 Q y)
  change foldParityProject31 A 1 z = foldTotalIn31 A (-1) y.2
  calc
    _ = foldParityProject31 A 1 (foldTotalIn31 A 0 y.1 + foldTotalIn31 A (-1) y.2) :=
      congrArg (foldParityProject31 A 1) e
    _ = _ := by rw [map_add,foldParityProject_on31,foldParityProject_on31,
      if_neg (show (0:ℤ)%2 ≠ (1:ℤ)%2 by decide),if_pos (show (-1:ℤ)%2 = (1:ℤ)%2 by decide),zero_add]

def literalFoldTwoTermEvenIn31 (Q : Z2.Label F) :
    (literalKoszulComplex31 Q).cochain.X 0 →ₗ[P k I] foldParityRange31 (literalKoszulObj31 Q) 0 :=
  (foldParityRangeProject31 (literalKoszulObj31 Q) 0).comp (foldTotalIn31 (literalKoszulObj31 Q) 0)

def literalFoldTwoTermOddIn31 (Q : Z2.Label F) :
    (literalKoszulComplex31 Q).cochain.X (-1) →ₗ[P k I] foldParityRange31 (literalKoszulObj31 Q) 1 :=
  (foldParityRangeProject31 (literalKoszulObj31 Q) 1).comp (foldTotalIn31 (literalKoszulObj31 Q) (-1))

theorem literalFoldTwoTermEvenIn_val31 (Q : Z2.Label F) (x : (literalKoszulComplex31 Q).cochain.X 0) :
    (literalFoldTwoTermEvenIn31 Q x).val = foldTotalIn31 (literalKoszulObj31 Q) 0 x := by
  change foldParityProject31 (literalKoszulObj31 Q) 0 (foldTotalIn31 (literalKoszulObj31 Q) 0 x) = _
  rw [foldParityProject_on31,if_pos rfl]

theorem literalFoldTwoTermOddIn_val31 (Q : Z2.Label F) (x : (literalKoszulComplex31 Q).cochain.X (-1)) :
    (literalFoldTwoTermOddIn31 Q x).val = foldTotalIn31 (literalKoszulObj31 Q) (-1) x := by
  change foldParityProject31 (literalKoszulObj31 Q) 1 (foldTotalIn31 (literalKoszulObj31 Q) (-1) x) = _
  rw [foldParityProject_on31,if_pos (show (-1:ℤ)%2 = (1:ℤ)%2 by decide)]

private theorem literalFoldTwoTermParityPoint_fixed31 (Q : Z2.Label F) (p : ℤ)
    (x : foldParityRange31 (literalKoszulObj31 Q) p) :
    foldParityProject31 (literalKoszulObj31 Q) p x.val = x.val := by
  obtain ⟨y,hy⟩ := x.property
  change foldParityProject31 (literalKoszulObj31 Q) p y = x.val at hy
  rw [← hy]
  exact LinearMap.congr_fun (foldParityProject_square31 (literalKoszulObj31 Q) p) y

def literalFoldTwoTermEvenEquiv31 (Q : Z2.Label F) :
    foldParityRange31 (literalKoszulObj31 Q) 0 ≃ₗ[P k I] (literalKoszulComplex31 Q).cochain.X 0 where
  toLinearMap := (LinearMap.fst _ _ _).comp
    ((literalFoldTwoTermOutOfTotal31 Q).domRestrict (foldParityRange31 (literalKoszulObj31 Q) 0))
  invFun := literalFoldTwoTermEvenIn31 Q
  left_inv := by
    intro x
    apply Subtype.ext
    change (literalFoldTwoTermEvenIn31 Q (literalFoldTwoTermOutOfTotal31 Q x.val).1).val = x.val
    rw [literalFoldTwoTermEvenIn_val31]
    exact (literalFoldTwoTermProject_even31 Q x.val).symm.trans (literalFoldTwoTermParityPoint_fixed31 Q 0 x)
  right_inv := by
    intro x
    change (literalFoldTwoTermOutOfTotal31 Q (literalFoldTwoTermEvenIn31 Q x).val).1 = x
    have e := congrArg (literalFoldTwoTermOutOfTotal31 Q) (literalFoldTwoTermEvenIn_val31 Q x)
    exact congrArg (fun y : twoTermPsiCarrier31 Q => y.1) (e.trans (literalFoldTwoTermOutOfTotal_zero31 Q x))

def literalFoldTwoTermOddEquiv31 (Q : Z2.Label F) :
    foldParityRange31 (literalKoszulObj31 Q) 1 ≃ₗ[P k I] (literalKoszulComplex31 Q).cochain.X (-1) where
  toLinearMap := (LinearMap.snd _ _ _).comp
    ((literalFoldTwoTermOutOfTotal31 Q).domRestrict (foldParityRange31 (literalKoszulObj31 Q) 1))
  invFun := literalFoldTwoTermOddIn31 Q
  left_inv := by
    intro x
    apply Subtype.ext
    change (literalFoldTwoTermOddIn31 Q (literalFoldTwoTermOutOfTotal31 Q x.val).2).val = x.val
    rw [literalFoldTwoTermOddIn_val31]
    exact (literalFoldTwoTermProject_odd31 Q x.val).symm.trans (literalFoldTwoTermParityPoint_fixed31 Q 1 x)
  right_inv := by
    intro x
    change (literalFoldTwoTermOutOfTotal31 Q (literalFoldTwoTermOddIn31 Q x).val).2 = x
    have e := congrArg (literalFoldTwoTermOutOfTotal31 Q) (literalFoldTwoTermOddIn_val31 Q x)
    exact congrArg (fun y : twoTermPsiCarrier31 Q => y.2) (e.trans (literalFoldTwoTermOutOfTotal_minus31 Q x))

def literalFoldTwoTermEvenPart31 (Q : Z2.Label F) :
    foldParityRange31 (literalKoszulObj31 Q) 0 ≃ₗ[P k I] Q.down.size.part (P k I) 0 :=
  (literalFoldTwoTermEvenEquiv31 Q).trans (literalKoszulZero31 Q)

def literalFoldTwoTermOddPart31 (Q : Z2.Label F) :
    foldParityRange31 (literalKoszulObj31 Q) 1 ≃ₗ[P k I] Q.down.size.part (P k I) (-1) :=
  (literalFoldTwoTermOddEquiv31 Q).trans (literalKoszulMinusOne31 Q)

#print axioms literalFoldTwoTermProject_even31
#print axioms literalFoldTwoTermProject_odd31
#print axioms literalFoldTwoTermEvenPart31
#print axioms literalFoldTwoTermOddPart31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
